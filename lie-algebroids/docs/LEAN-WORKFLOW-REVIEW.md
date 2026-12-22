# Lean formalization workflow review

**Choose one specialist for each bounded task and verify the proposed proof in Lean.**
Codex can coordinate one claim at a time using a short progress report,
then open the precise evidence needed for a proof edit or acceptance decision.

This review covers the three-paper library at
[revision `8eaa6e8`](https://github.com/andyzengmath/math-research-lean-formalization/tree/8eaa6e8b394fb0f97a9465d3d87d131432b987aa/lie-algebroids).
The [proof guide](../README.md#results-and-verification) records the mathematical scope.

## Optional Lean specialists

The [coordinator](../lean_workflow.py) sends one specialist's instructions,
a question and the UTF-8 files you select. A native agent can handle the
whole assignment without an M365 account. The [host instructions](../AGENTS.md)
describe dispatch and recovery. You can also build the library directly
with the [Lake commands](#local-checks).

Use Python 3.10 or later. Install the complete Deep Think skill in
`~/.agents/skills/deep-think`, including `scripts/` for local packet and
receipt handling. Install the Lean skills you need in the host's skill
directory. The toolkit includes `lean-workflow` and `lean-naming-style`.
The `debug` and `formalize` phases use separately installed `lean4` and
`aris:lean-formalize` skills. [Deep Think](https://github.com/andyzengmath/deep-think)
and [Lean specialist toolkit](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).

From `lie-algebroids`, check which skills are installed and try one naming
review. Give each new assignment a unique action ID.

```sh
python -B -X utf8 lean_workflow.py plan
python -B -X utf8 lean_workflow.py plan style
python -B -X utf8 lean_workflow.py run style --backend native --action edge-names-01 --source GlobalResolutions/AffineHolonomy.lean --prompt "Check the names and namespace. Cite one exact declaration."
python -B -X utf8 lean_workflow.py status edge-names-01
```

- `--backend native` skips M365 discovery. The CLI returns a packet
  and a `message`. An agent host sends that message to a fresh worker,
  binds the returned ID with `attach` and imports the full answer with
  `collect`. A shell on its own stops at the handoff.
- `--backend auto` is the default. Use it when authorized to send the
  selected inputs to M365 and spend credits. It checks the live catalog
  through `m365-copilot-api` and Deep Think's `ensemble-ultra` profile.
  A missing CLI, unavailable account or missing capability selects the
  native route and reports the reason. `--backend m365` requires M365.
  Collect the original M365 request with `collect ACTION --wait`. A busy
  dispatcher or uncertain launch pauses further dispatch.
- For an independent statement review, use `run statement` with
  `--candidate FILE`, one `--scope ID` per obligation, the manuscript
  excerpts as `--source FILE` and a question explaining each scope.
  A stale source, incomplete delivery or inconclusive grade fails the
  check. Review the evidence and verify the result in Lean.

After setting up the pinned Lake package, run a focused kernel replay or
audit the library and its example. Both commands keep full logs under
`deep-think-transcripts/` and return a compact summary.

```sh
python -B -X utf8 lean_workflow.py check GlobalResolutions.AffineHolonomy --replay
python -B -X utf8 lean_workflow.py check --audit --example examples/LeanAffineHolonomy.lean
python -B -X utf8 -m unittest test_lean_workflow
```

## Findings

| Observation | Effect | Recommended change |
| --- | --- | --- |
| The two-form and holonomy stages each used M365 for construction and a fresh audit. The coordinator also read long responses and repeated source extracts. | Repeating a full answer for status checks consumes Codex context. | Keep full packets and answers in the research workspace. Use the scope index below for progress and inspect the complete evidence at review time. |
| All 340 modules, including the root, were reachable from the package entry point. The audit iterates over loaded modules. | A new file omitted from the import graph can escape a passing audit. | Compare the module inventory with the import closure at each release. Export each new result and add a named signature and axiom check. [Root](../GlobalResolutions.lean) · [Audit](../Audit.lean) |
| Three axiom runs produced byte-identical logs of 409,324 bytes each. Windows also exhausted memory during one combined check. | Full logs duplicate information. Concurrent Lean processes can force retries. | Save each log locally, compare digests, and show the first failing declaration. Run heavy checks serially under memory pressure. [Build record](https://github.com/andyzengmath/singularfol/blob/10023a62e5b5f0d15f31f8de1634d73b6f15d796/Liealgebroids/reviews/global-algebroid-resolutions/lean-affine-holonomy.md) |
| The release records two dependency-ordered kernel replays. The distribution contains the axiom checker and examples but omits the driver used for those two runs. | A reader can replay individual modules. Reproducing the exact aggregate counts needs that driver. | Include the ordered replay driver and its command in a future release, together with its rules for duplicate declarations and generated helpers. |

## One claim from manuscript to release

1. **Fix the claim.** Record the paper revision, equation, Lean name, types, quantifiers and edge cases. For affine holonomy, check the orientation from $p$ to $q$, the left equation $P'=A(\dot\gamma)P$, the initial value $P(0)=1$ and derivatives through both endpoints. [Source equation](https://github.com/andyzengmath/singularfol/blob/10023a62e5b5f0d15f31f8de1634d73b6f15d796/Liealgebroids/paper-affine-rh/affine-integration.tex#L259)
2. **Delegate construction once.** Give the specialist the complete required sources, the existing Lean interfaces and one bounded goal. Ask it to lead with the proposed declaration, exact dependencies and first unresolved obligation, followed by the proof. Keep its complete answer with the request.
3. **Elaborate locally.** Use the pinned toolchain and manifest. Build the affected module first. During repair, give Codex the failing goal, local context and first diagnostic. Check whether an existing lemma closes it before requesting another specialist turn.
4. **Check fidelity and executable examples.** Compare the elaborated signature with the source. Check for extra hypotheses and assumptions hidden in structures. Here uniqueness quantifies over arbitrary competing matrices. The triangle at the singular origin still has scale $e$. [ODE](../GlobalResolutions/AffineEdgeODE.lean) · [Gauge formula](../GlobalResolutions/AffineHolonomy.lean) · [Example](../examples/LeanAffineHolonomy.lean)
5. **Verify and publish the candidate.** Check the root, transitive axioms, examples, and kernel replays. Record the verified files and results in the research graph. Commit only publishable changes, push, and verify the remote commit before the next research action.
6. **Audit independently.** Send a fresh reviewer the frozen candidate, required source closure and explicit review scopes. Match the returned digest and scopes to the exact input. Reconcile findings with Lean and the manuscript. Record the decision and repeat publication and remote verification. If the candidate changes, review the revised bytes. [Holonomy review](https://github.com/andyzengmath/singularfol/blob/10023a62e5b5f0d15f31f8de1634d73b6f15d796/Liealgebroids/reviews/global-algebroid-resolutions/lean-affine-holonomy-audit.md)

### Local checks

From `lie-algebroids/` after [dependency setup](../README.md#build-and-check),
use the first command for focused work. The remaining commands exercise the
package, axiom guard, one application and one module replay.

```sh
lake build GlobalResolutions.AffineHolonomy
lake --wfail build
lake env lean -j1 Audit.lean
lake env lean -j1 examples/LeanAffineHolonomy.lean
lake env leanchecker --verbose GlobalResolutions.AffineHolonomy
```

For the reviewed revision, the guard examined 6,709 entries and reported
only `propext`, `Classical.choice` and `Quot.sound`. Each full replay checked
6,703 safe total entries. The guard also covers the six generated helpers
excluded by the replay primitive. The counts belong to this revision.

## Reducing Codex context with M365

The research repository already routes substantive proof work through
`m365-copilot-api`. Use the existing `global-algebroid-resolutions` project
and the `ensemble-ultra` profile. Use `deep_think.py m365 diagnose`
to check live capabilities before selection. The project prefers Astra
at `max` for construction and independent audit. Run one M365 call at a
time through the project runner with `--authorize-m365` on launches.
Collect the original task and message. Reconcile an uncertain launch
before retrying. Keep the complete records in the private workspace.
[Repository rules](https://github.com/andyzengmath/singularfol/blob/10023a62e5b5f0d15f31f8de1634d73b6f15d796/AGENTS.md) ·
[M365 runner](https://github.com/andyzengmath/singularfol/blob/10023a62e5b5f0d15f31f8de1634d73b6f15d796/.github/skills/deep-think/references/m365-backend.md)

Read each complete result once at the relevant decision point. For later
updates, return the claim, stage, scope grades, failing
declaration if any, and next action. For a repair, reopen the relevant
argument and diagnostics. For acceptance, inspect the full graph, required
evidence and independent review. Track Codex tokens and M365 credits
separately. The sampled M365 receipts reported credits and left token
counts empty.

### Two tested PowerShell helpers

The table measures the size of a progress update in UTF-8 bytes before
the final newline. Token usage depends on the model and the rest of the
conversation.

| Holonomy check | Files kept locally | Text returned to Codex |
| --- | ---: | ---: |
| Independent review | 12,737-byte answer and its receipts | 134-byte scope index |
| Three matching axiom checks | 3 × 409,324-byte logs | 184-byte digest |

<details>
<summary>Preview an existing M365 review</summary>

Set `$requestFolder` to the local review request directory containing the
three JSON records. Use the preview for triage. Inspect any gap, defect or
inconclusive scope in the full report before deciding what to change.

```powershell
function Show-ReviewIndex([string]$RequestDir) {
    function Read-Record($name) {
        $file = Join-Path $RequestDir "$name.json"
        Get-Content -Raw -Encoding utf8 -LiteralPath $file -ErrorAction Stop | ConvertFrom-Json
    }
    $request = Read-Record request
    $receipt = Read-Record completion
    $delivery = Read-Record delivery
    $review = $receipt.model_review
    if ($receipt.status -ne 'delivered' -or !$review -or
        $delivery.read_complete -ne $true -or $delivery.context_loss -ne $false -or
        $receipt.request_id -ne $request.request_id -or $delivery.request_id -ne $request.request_id -or
        !$request.candidate_sha256 -or $review.candidate_sha256 -ne $request.candidate_sha256 -or
        $delivery.packet_sha256 -ne $request.packet_sha256 -or
        $receipt.packet_sha256 -ne $request.packet_sha256) {
        throw 'Inspect the request, completion and delivery records.'
    }
    if (Compare-Object $request.scopes $review.scopes.id) {
        throw 'Inspect missing, duplicated or unexpected review scopes.'
    }
    $grades = $review.scopes | ForEach-Object { "$($_.id)=$($_.grade)" }
    "$($request.action_id) | $($review.verdict) | $($grades -join ' ')"
}

Show-ReviewIndex $requestFolder
```

</details>

<details>
<summary>Compare successful axiom reports</summary>

Check each process exit code first. On failure, retain the log and inspect
the first error. For successful checks of the same revision, pass the file
paths as `$auditLogs`. This helper compares raw bytes, so encoding or line
ending changes also trigger a comparison.

```powershell
function Show-AuditDigest([string[]]$Logs) {
    $hashes = Get-FileHash -Algorithm SHA256 -LiteralPath $Logs -ErrorAction Stop
    if (@($hashes.Hash | Sort-Object -Unique).Count -ne 1) {
        throw 'Audit reports differ. Compare the saved reports locally.'
    }
    $lines = Get-Content -LiteralPath $Logs[0] -Encoding utf8 -ErrorAction Stop
    $summary = @($lines -match '^Inspected \d+ declarations from \d+ modules\.')
    $reports = @($lines -match 'depends on axioms:').Count
    if ($summary.Count -ne 1 -or !$reports) { throw 'Inspect the audit log.' }
    "$($summary[0]) | $reports named reports | $($hashes[0].Hash)"
}

Show-AuditDigest $auditLogs
```

</details>

## Next proof

At this revision, `MCSimplex.rooted_composition` uses the negative
opposite-edge integral. The next claim identifies the integral of the
radial primitive along $[p,q]$ with the oriented integral of $\beta$
over $[o,p,q]$. Include a collapsed triangle and a nonzero signed example
in the review. [Remaining formalization](../README.md#remaining-formalization)
