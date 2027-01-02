# Lakatos Research Project v1

A research project lets a second scientist check two different claims.

- **Validity.** Under the stated assumptions, how often could this research procedure make a false report?
- **Result.** Given the actual record, which reports did the procedure authorize?

Use [Monitoring](../LakatosExamples/Monitoring/README.md) for a study with a combined budget or [Rain](../LakatosExamples/Rain/README.md) to compare alternative designs. This specification describes the reviewable contents. File names, discovery strategies and statistical methods are open.

## What to hand off

| Part | Required information | Example |
|---|---|---|
| Question | The goal, target, unit, population, direction, error event and risk limit. Distinguish exploration from formal reporting. | [Study README](../LakatosExamples/Monitoring/README.md) |
| Game | The possible actions, signals, inputs, reporting and stopping rules. Include the timing of decisions and what participating agents can share. Pin the definitions and parameters used. | [Host rules](../LakatosExamples/SequentialEnvironments.lean) |
| Validity | State the sampling and information assumptions. Prove each guarantee in Lean and show how the reporting rules jointly respect the project budget. | [One bound for two streams](../LakatosExamples/Monitoring/Validity.lean) |
| Evidence | Identify the input versions, commitments and recorded decisions that the result depends on. Provide a reproduction path for authorized reviewers, including private inputs when needed. | [Synthetic records and replay](../LakatosExamples/Monitoring.lean) |
| Statements and result proofs | State each supported conclusion precisely. Connect each conclusion or formal refutation to its rule and evidence. Keep unresolved hypotheses and missing evidence visible in the README. | [Forecast](../LakatosExamples/Monitoring/Forecast.lean) and [sensor](../LakatosExamples/Monitoring/Sensor.lean) |
| Verification | Give a clean build command, exact dependencies, review commands and expected results. State which facts rely on the host or external evidence. | [Pinned Lean](../lean-toolchain), [dependencies](../lake-manifest.json) and [checks](../check.sh) |

A deterministic fixture can establish a calculation. It cannot establish that the real data satisfy a sampling assumption. When a game reports `certified = false`, the claim stays open unless a separate argument establishes its opposite.

## Evidence boundary

Name the inputs the study takes as given. Provide those records to authorized reviewers and specify how they become the observations used by the game. For a claim about the original inputs, prove in Lean both that the transformation produced the recorded observations and that the statistical guarantee transfers to the original target. State any assumptions about the world separately. Checking a finite record cannot establish a bound on all possible future observations.

For example, a sensor clips readings above 100. A recorded value of 100 could come from a reading of 100 or 130. Replay of the clipped record cannot distinguish them. A claim about the mean of the clipped readings can start there. A claim about the original mean needs a justified link to it. If a necessary premise fails, disclose the failure and withhold that certification.

## One budget for the project

Fix the project risk limit before using protected feedback. For a limit on **any false certification**, define the event of at least one such report, including both directions if both can be published. Include all branches, restarts and agents in scope. Use a single probability model for the combined study. Every component guarantee must hold in that model, with the information actually available.

Choose a proof suited to the design.

- [`Project.combine`](../Lakatos/Project.lean) combines two bounds whenever their events cover the project error. Dependence is allowed. A shared table can invalidate a component bound before the two are combined.
- [`Project.valid`](../Lakatos/Project.lean) handles countably many opportunities and adaptive allocations. Prove that the probability of each component error is at most its expected charge. Then prove that the charges sum to at most the project limit on every possible path.
- [`Sequential.all_analysts`](../Lakatos/Sequential/ErrorControl.lean) derives those local bounds from predictable allocations and conditionally safe evidence multipliers. It now uses the same project theorem. [Rows](../LakatosTest/Rows.lean) shows a budget that depends on prior submissions.
- A single simultaneous guarantee can cover many reports. For example, a confidence sequence covers every monitored time for its stated target. Merely looking again does not require another allocation. Changing the target needs justification.

A ledger can show the spending on one path. A proof must also cover the other paths. Keep failed attempts and disclosures in scope. In the built-in spending game an accepted allocation remains spent even if the test fails.

## Independent review

Read the formal target before accepting its proof. Check the versioned source and run the [axiom audit](../LakatosTest/Audit.lean). Confirm that the reported parameters match those in the validity theorem. Reproduce the result from its inputs under the specified rule.

The [local host](../LakatosRuntime.lean) offers two levels of review. `replay` recomputes replies for the supplied record. `replayAgainst` additionally checks the full ordered actions and private inputs against the record used by a result proof, including its length. Neither can prove provenance or prevent a host from concealing another run. Protect the record, establish the history of access and account for external information separately.

If a procedure or dataset changes, identify which proof obligations still hold. Include previous feedback in the argument whenever it can affect the new report.
