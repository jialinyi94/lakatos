# Rain forecast selection

Can an agent find a feature threshold that predicts rain more accurately than always predicting dry? We allow at most a 5% chance of ever certifying a threshold with population accuracy no better than that baseline.

This synthetic project studies **alternative designs**. Only one would be used for certification. Running them all and publishing any success needs a new joint bound.

## What the agent could choose

| Design | Allowed use of feedback | Formal guarantee |
|---|---|---|
| Forward | Use all exploratory observations and the leaderboard. Choose a nominee before its own fresh panel. Up to five panels. | `forward` gives 5%. |
| Fixed menu | Fix five thresholds and the test in advance. Inspect the full table and report any passing subset. | `fixed_menu` gives 5%. |
| Hidden table | Choose up to five thresholds from independent exploration and previous pass/fail replies. Stop at the first pass. | `project_valid` gives 5%. |
| Noisy hint and hidden table | Ask one fixed diagnostic once, using a fresh independent coin with 75% truth probability. Try up to three thresholds on the same table and stop at the first pass. | `hinted_valid` and `designs` give 4.5%. |

[Model and fixed test](Model.lean) · [Validity proofs](Validity.lean) · [Experimental choices and evidence](Record.lean) · [Result proofs](Statement.lean)

Each panel is assumed to contain 1,100 independent draws from one population. A passing model must make at least 108 more correct predictions than the baseline. Its fixed-candidate false pass bound is 1%. In the forward design, each nominee must be independent of its own panel. In the hint design, the agent receives no other information about the table. [The derivations](../../docs/examples.md) explain the tradeoffs.

## Reproduce the results

From the repository root, run `bash check.sh` and then `lake env lean -DwarningAsError=true LakatosExamples/Rain.lean`. The latter displays the four records checked by the kernel.

- In order, the leaderboard losses in hundredths are 30, 26, 22, 20 and 20.
- Threshold 3 fails on its forward panel. Threshold 4 passes on the next one.
- When the coin preserves the diagnostic, threshold 4 passes on the first attempt.
- When it reverses the diagnostic, 3 and 2 fail before 4 passes.

The panels and both coin values are deliberate fixtures. The result proofs establish these outcomes. Whether a threshold improves a real forecast remains open. A field study would need versioned point-in-time inputs, commitments before release and a defensible sampling model for weather dependence.
