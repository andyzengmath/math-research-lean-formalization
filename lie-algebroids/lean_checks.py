"""Small Windows-compatible checks for the GlobalResolutions Lake package."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULE = re.compile(r"GlobalResolutions(?:\.[\w']+)*")
SUMMARY = re.compile(r"^Inspected (\d+) declarations from (\d+) modules\. Axioms used (.+)$", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def inventory(package):
    files = [package / "GlobalResolutions.lean", *(package / "GlobalResolutions").rglob("*.lean")]
    return {
        file.relative_to(package).as_posix(): hashlib.sha256(file.read_bytes()).hexdigest()
        for file in files
    }


def compare(package, other):
    before, after = inventory(package), inventory(other)
    only_here = sorted(before.keys() - after.keys())
    only_there = sorted(after.keys() - before.keys())
    changed = sorted(name for name in before.keys() & after.keys() if before[name] != after[name])
    return {
        "modules": len(before), "other_modules": len(after),
        "only_here": len(only_here), "only_there": len(only_there), "changed": len(changed),
        "sample": (changed + only_here + only_there)[:5],
    }


def digest(logs):
    # Compare actual reports. Normalize only text transport differences.
    hashes = set()
    for path in logs:
        raw = path.read_bytes()
        encoding = "utf-16" if raw.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
        text = raw.decode(encoding).replace("\r\n", "\n")
        hashes.add(hashlib.sha256(text.encode("utf-8")).hexdigest())
    if len(hashes) != 1:
        raise ValueError("Audit reports differ. Compare the saved logs.")
    summaries = SUMMARY.findall(text)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.M)
    axiom_free = re.findall(r"^'[^']+' does not depend on any axioms\s*$", text, re.M)
    if len(summaries) != 1 or not (reports or axiom_free) or re.search(r"\berror[( :]|sorryAx", text):
        raise ValueError("Missing, failed or incomplete axiom report.")
    count, module_count, names = summaries[0]
    if not int(count) or not int(module_count) or len(reports) != text.count("depends on axioms:"):
        raise ValueError("Empty or truncated axiom report.")
    axioms = set(re.findall(r"[\w.]+", names))
    for _, deps in reports:
        axioms.update(re.findall(r"[\w.]+", deps))
    if axioms - ALLOWED_AXIOMS:
        raise ValueError(f"Unexpected axioms: {sorted(axioms - ALLOWED_AXIOMS)}")
    return {
        "declarations": int(count), "modules": int(module_count), "reports": len(reports) + len(axiom_free),
        "axioms": sorted(axioms), "sha256": hashes.pop(),
    }


def lake_env(package, bin_dir):
    env = os.environ.copy()
    search_path = env.get("PATH", "")
    if bin_dir:
        search_path = str(bin_dir.resolve(strict=True))
        env["PATH"] = search_path + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=search_path)
    lean = shutil.which("lean", path=search_path)
    if not lake or not lean:
        raise ValueError("Use elan or pass --lean-bin with the pinned Lean and Lake binaries.")
    toolchain = (package / "lean-toolchain").read_text(encoding="utf-8").strip()
    pin = toolchain.split(":")[-1].removeprefix("v")
    version = subprocess.run([lean, "--version"], cwd=package, env=env, capture_output=True, text=True)
    if version.returncode or f"version {pin}," not in version.stdout:
        raise ValueError(f"Expected Lean {pin}. Check the selected toolchain.")
    env["LEAN_NUM_THREADS"] = "1"
    return lake, env


def run_step(package, lake, env, command, log):
    with log.open("xb") as output:
        result = subprocess.run(
            [lake, *command], cwd=package, env=env, stdout=output, stderr=subprocess.STDOUT
        )
    if result.returncode:
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
        first = next(
            (i for i, s in enumerate(lines) if re.search(r"error[: (]|exception|failed", s, re.I)), None
        )
        details = lines[-5:] if first is None else lines[first:first + 6]
        raise RuntimeError(f"Lake exited {result.returncode}. See {log}\n" + "\n".join(details)[:900])


def check(args, package, working):
    if not MODULE.fullmatch(args.module):
        raise ValueError("Pass a qualified GlobalResolutions module name.")
    if args.audit and args.module != "GlobalResolutions":
        raise ValueError("Run --audit with the whole GlobalResolutions root.")
    lake, env = lake_env(package, args.lean_bin)
    working.mkdir(parents=True, exist_ok=True)
    logs = Path(tempfile.mkdtemp(prefix="lean-check-", dir=working))
    result = {"module": args.module, "logs": str(logs)}
    run_step(package, lake, env, ["--wfail", "build", args.module], logs / "build.log")
    result["build"] = "passed"
    if args.audit:
        log = logs / "audit.log"
        run_step(package, lake, env, ["env", "lean", "-j1", "Audit.lean"], log)
        report = digest([log])
        if report["modules"] != len(inventory(package)):
            raise ValueError(f"Audit coverage differs from the module inventory. See {log}")
        expected = (package / "Audit.lean").read_text(encoding="utf-8").count("#print axioms ")
        if report["reports"] != expected:
            raise ValueError(f"Named axiom reports differ from the expected {expected}. See {log}")
        result["audit"] = report
    for index, example in enumerate(args.example):
        path = example.resolve(strict=True)
        run_step(package, lake, env, ["env", "lean", "-j1", str(path)], logs / f"example-{index}.log")
        result.setdefault("examples", []).append(path.name)
    if args.replay:
        run_step(package, lake, env, ["env", "leanchecker", "--verbose", args.module], logs / "replay.log")
        result["replay"] = "passed"
    return result


def add_commands(commands):
    build = commands.add_parser("check", help="Build the target and run requested checks serially")
    build.add_argument("module", nargs="?", default="GlobalResolutions")
    build.add_argument("--lean-bin", type=Path)
    build.add_argument("--audit", action="store_true")
    build.add_argument("--example", type=Path, action="append", default=[])
    build.add_argument("--replay", action="store_true")
    comparison = commands.add_parser("compare", help="Compare library sources with a second checkout")
    comparison.add_argument("other", type=Path)
    for sub in (build, comparison):
        sub.add_argument("--package", type=Path)
    summary = commands.add_parser("digest", help="Summarize successful audit logs")
    summary.add_argument("logs", type=Path, nargs="+")


def execute(args, project_dir, working):
    if args.command == "digest":
        return digest(args.logs)
    default = project_dir
    if not (default / "GlobalResolutions.lean").is_file():
        default = project_dir / "lean-global-resolutions"
    package = (args.package or default).resolve(strict=True)
    if args.command == "compare":
        return compare(package, args.other.resolve(strict=True))
    return check(args, package, working)
