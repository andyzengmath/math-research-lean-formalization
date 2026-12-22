# Working on the Lie algebroids library

Use the pinned Lean toolchain and Lake manifest. Build the smallest
affected module, then check the public import, changed examples and
the transitive axiom audit. Keep theorem statements aligned with the
manuscripts. The [proof guide](README.md#results-and-verification)
records the scope of the formalization.

## Optional Lean specialists

Use the [specialist workflow](docs/LEAN-WORKFLOW-REVIEW.md#optional-lean-specialists)
when delegating. Run `python -B -X utf8 lean_workflow.py` from this
directory with the commands below. Use `plan start` to find the workflow
skill and `plan PHASE` for the relevant specialist. Read the indicated
entry when working locally. The ordinary Lake commands work independently.

1. Use `run PHASE` for a single question with a unique action ID and
   the required UTF-8 sources. Use `--backend auto` for authorized M365
   work. Use `--backend native` for host-only delegation.
2. For an M365 request, run `collect ACTION --wait`. If interrupted,
   inspect `status ACTION` and reconcile the original launch before
   another submission.
3. For `native_dispatch_required`, invoke the host's agent API once
   with the returned `message`, a fresh context and the host default
   model. In Codex use `spawn_agent` with `fork_context=false`. Record
   the actual ID with `attach ACTION --agent-id ID` and wait on that
   agent. Save its complete response in the ignored transcript directory,
   then run `collect ACTION --agent-id ID --answer-file FILE`. Recover an
   interrupted job by its recorded ID or host history. If the host lacks
   an agent API, report the pending handoff.
4. If assigned a packet as a worker, read the packet in full and return
   only the requested response and delivery report. Leave delegation,
   edits and acceptance to the coordinator.

Use a fresh worker for each independent review. Read the full evidence,
verify the exact source version and check proposed proofs with Lean.
Keep packets, logs, responses and credentials out of commits.
