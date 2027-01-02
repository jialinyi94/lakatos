# Research decisions

Start with a decision that could change the study. These examples show different ways to meet the [same review criteria](../AGENTS.md). For commands and sample inputs, see the [eleven runtime demos](runtime.md).

## When is a model ready for a forward test?

**Goal.** Find a rain forecast more accurate than always predicting dry. Keep the chance of certifying even one forecast that is no better at or below 5%.

A model predicts rain when the measured feature falls below a threshold. On a panel of 1,100 independent draws from one population, it passes if it makes at least 108 more correct predictions than the baseline. For any **fixed** threshold that is no better in the population, [`Rain.test_valid`](../LakatosExamples/Rain/Model.lean) bounds the chance of passing by 1%.

Suppose fresh observations will keep arriving. The agent can afford five formal attempts. It wants rich feedback while it searches.

| Stage | What the agent sees | What the agent decides |
|---|---|---|
| Exploration | All training rows and labels | Propose thresholds 0 through 4 from the observed feature bins. |
| Validation | A rounded [Ladder](../Lakatos/Mechanisms/Ladder.lean) score on a separate table | The scores are 30, 26, 22, 20, 20. Nominate 3, the first threshold to reach 20. |
| Forward test | A new panel after the nomination is fixed | Threshold 3 gains 107 hits. No certification. Return to the shortlist. |
| Forward test after revision | Another new panel, collected after nominating 4 | Threshold 4 gains 109 hits. Report the pass and stop. |

The board shows the best loss so far in hundredths. A repeated 20 leaves open which model is better. The agent could return to exploration, inspect why 3 failed, and propose another threshold instead. In either case, it can learn from the failed attempt. Its replacement needs a qualifying panel of its own.

**Where the 5% comes from.** Only a forward pass authorizes a report in this design. Each nominated threshold must be independent of its own panel, and each panel must follow the stated sampling law. [`RainStudy.forward`](../LakatosExamples/Rain/Validity.lean) covers any nomination strategy satisfying those conditions, including one that uses earlier failures. [`any_report`](../Lakatos/Selection.lean) combines five 1% bounds across all five opportunities, even if the agent stops early. A failed attempt uses a slot. The demonstration uses two.

The leaderboard guides search. No claim about its population accuracy is certified here. The project would need to cover such a report separately. In a real time series, later dates alone do not establish independence.

## Can one mechanism give a hint and then test a claim?

**Same goal, different constraint.** There is only one private table. Can the agent learn something useful about it before submitting a model for certification?

[`RainStudy.hinted`](../LakatosExamples/Rain/Validity.lean) makes [randomized response](../Lakatos/Mechanisms/RandomizedResponse.lean) the initial signal of [Generic Holdout](../Lakatos/Mechanisms/Holdout.lean). The agent interacts with one `ResearchGame`.

1. Fix a yes-or-no diagnostic before seeing the table. In the demo it asks whether threshold 4 gets more hits than 3.
2. Use a private coin independent of the table. Return the true answer with probability `p` and its opposite otherwise. The analyst sees just the released bit.
3. Accept up to `m` threshold proposals, answering only pass or fail on the same table. Stop at the first pass. Only that pass can certify a threshold.

On the synthetic table the true answer is yes. Here is what one analyst does under each possible reply.

| Released hint | Submissions in order |
|---|---|
| Yes | 4 passes. |
| No | 3 fails, 2 fails, 4 passes. |

The example analyst tries the suggested threshold, then 2, then the other threshold, stopping at a pass. The guarantee allows **any** analyst choosing thresholds from the permitted feedback, even one that invents different proposals on each branch.

**Why the combination is safe.** The hint depends on the table, so the usual independent-exploration premise of the holdout theorem is unavailable. Before a first pass, every previous test reply must be a failure. For each attempt number there is therefore only one choice per hint value along a path still eligible to pass. That choice is covered by the [leakage-to-risk bound](../Lakatos/Leakage.lean).

For `p ≥ 1/2` the hint's leakage factor is at most `2p`. [`RainStudy.hinted_valid`](../LakatosExamples/Rain/Validity.lean) bounds the probability of **any false pass** by `m × 2p × 1%`. This gives the designer a choice.

| Attempts | Probability of a truthful hint | Upper bound |
|---:|---:|---:|
| 3 | 3/4 | 4.5% |
| 3 | 5/6 | 5% |
| 2 | 1 | 4% |

With three attempts, 5/6 is the largest truth probability this bound justifies at 5%. The theorem does not establish optimality. Revealing the coin, giving diagnostic scores after failures, or continuing after a pass changes the argument.

### Check the two designs

After [building the library and tests](runtime.md#run-the-checks), run from the checkout root.

~~~sh
lake env lean -DwarningAsError=true LakatosExamples/Rain.lean
~~~

The [entry point](../LakatosExamples/Rain.lean) displays the [records](../LakatosExamples/Rain/Record.lean) checked by the [result proofs](../LakatosExamples/Rain/Statement.lean). In order, it prints the leaderboard, the two forward attempts, and both possible hint paths. In the last three lines, each pair is a threshold and its pass status.

~~~text
[(0, 30), (1, 26), (2, 22), (3, 20), (4, 20)]
[(3, false), (4, true)]
[(4, true)]
[(3, false), (2, false), (4, true)]
~~~

The examples use deterministic fixtures, including both values of the hidden coin. The theorems use probability laws. A real study must justify those laws, the information boundary and the timing of nominations. The designs are alternatives. Running both and reporting either success needs a joint bound.

## Who gets to see the table?

For the same rain test, compare two other ways of reusing one table. Which freedom is more valuable to the agent?

| | Choose new thresholds as you go | Inspect all observations |
|---|---|---|
| Fixed before observing the table | Test, five attempts, first pass ends the study | Test and five specific thresholds |
| Feedback | Independent exploration data, then one bit per attempt | The entire validation table |
| Permitted report | First threshold that passes | Any subset of the five that pass |
| Why 5% holds | [`Rain.project_valid`](../LakatosExamples/Rain/Model.lean) uses the first-pass rule | [`any_report`](../Lakatos/Selection.lean) covers all five false-pass events simultaneously |

**Where they diverge.** On the [synthetic data](../LakatosExamples/Rain/Model.lean), threshold 3 gains 107 hits and threshold 4 gains 108. In the first design the agent hears only “fail” and can try 4 next. In the second it can inspect every mistake, but can certify 4 only if 4 was already on the list. Both designs support a useful search. The 5% bounds are alternatives. Running both and publishing either success requires a combined argument.

**Why full access works.** Even an analyst who can read every row can report a false pass only if at least one of the five fixed tests produces a false pass. The sum of those five bounds is 5%. The five tests may be dependent because they use the same rows. Choosing the five *after* reading the table would change the argument. [`Holdout.peeking`](../LakatosTest/Holdout.lean) gives a separate, extreme example where disclosing the table lets an analyst pass a false claim on the first attempt every time.

[`RainStudy.fixed_menu`](../LakatosExamples/Rain/Validity.lean) derives the full-access result from the forward theorem. A threshold fixed in advance is independent of every table, so the same panel can fill all five slots. The choice of which passing thresholds to publish can still depend on the entire panel.

**What a reviewer can check.** [Replay the first design](../README.md#run-a-game) to see three failures and a pass. [`Rain.result`](../LakatosExamples/Environments.lean) establishes that calculation for the example table. The table is synthetic. A real forecast claim needs a justification for its sampling assumptions and evidence of which choices were fixed before access.

## When should the agent get an answer?

**Goal.** Give an agent two questions and one report. Maximize the probability of publishing a valid discovery under a 5% false publication limit.

There are four candidates grouped into two pairs. Exactly one is valid. The validation data point to one candidate. The agent can ask whether the data point to a particular candidate or to someone in a particular pair. Its final report is published only if it matches the data.

- **Answer immediately.** Ask which pair contains the candidate, then ask about one member of that pair. The two answers identify the candidate the data point to.
- **Answer together.** The second question must be chosen without the first answer. Under these allowed questions, the two answers can distinguish at most three cases.

In [`TwoRounds.comparison`](../LakatosTest/TwoRounds.lean), each candidate has probability 19/80 of being both valid and indicated by the data. Both protocols limit false publication to 5% for every analyst. The best attainable chance of a valid publication is **95% with immediate replies** and **71.25% with delayed replies**.

**What changes the conclusion?** Knowing only that the data are right 95% of the time loses the per-candidate condition. In the same file, `calibration_matters` gives a population where the delayed strategy reaches 75%. The timing comparison depends on the specified population and question set.

### Combine feedback

Now consider a different design. The agent asks two adaptive yes-or-no questions about a hidden table. It starts with a constant signal and sees only the replies. Each reply tells the truth with probability 3/4 using a new coin independent of the table and all earlier coins.

Suppose the agent finally selects one claim from a fixed countable family. Each fixed claim's false certification event depends only on the table and has probability at most 2%.

- [`respond_view`](../Lakatos/Mechanisms/RandomizedResponse.lean) bounds the leakage factor by `(2 × 3/4)² = 2.25`. [`selectionRisk_le_leakage`](../Lakatos/Leakage.lean) gives `2.25 × 2% = 4.5%`.
- A third such reply raises this bound to 6.75%. That bound alone no longer certifies a 5% limit. It does not show that the actual error exceeds 5%.
- For other mechanisms, bound the next disclosure **given the previous replies** before applying [composition](../Lakatos/Leakage/Composition.lean). [`together`](../LakatosTest/RandomizedResponse.lean) shows why marginal bounds can fail. [Approximate max-information](../Lakatos/Leakage/MaxInformation.lean) offers another route with an additive error.

## What if the next claim is unknown?

**Goal.** Let researchers keep proposing claims while keeping the chance of any false report at or below 5%. A predetermined list of five targets may be a poor fit.

In [`Rows.lean`](../LakatosTest/Rows.lean), the agent sees a new row of instrument outcomes every round. Rows are independent draws from one distribution. Instruments in a row can be dependent. The agent may propose that one side wins more often than half the time, skip, or pause tests.

| Decision before the next row | Share for a new claim | Unallocated budget |
|---|---:|---:|
| Open claim A | 2.5% | 2.5% |
| Observe without opening a claim | 0% | 2.5% |
| Use what you saw to open claim B | 1.25% | 1.25% |

Claim B can use the next row. The row that suggested B is already known. [`backdated`](../LakatosTest/Pitfalls.lean) shows how counting one already seen coin flip changes an error probability from 1/32 to 1/16.

**What makes the design valid?** The allocation halves the remaining budget with every new claim. [`halving_budget`](../LakatosTest/Rows.lean) covers every sequence of actions. The proof of [`rows_halving`](../LakatosTest/Rows.lean) also checks the evidence rule against the available information. The budget calculation alone cannot establish that the evidence is valid.

**What can change?** Replace halving with any allocation meeting the premise of `rows_safe`. If researchers share results, include those signals in the argument. Two separate 5% studies can breach a joint 5% limit even when independent, as [`overspent`](../LakatosTest/Pitfalls.lean) demonstrates.

## What does an improvement mean?

**Goal.** Estimate how much the new forecast improves average expected loss over time. The agent wants to inspect the estimate every day.

[`PairedComparison.crosses_le`](../Lakatos/Mechanisms/PairedComparison.lean) controls a false alarm under the hypothesis that the candidate has no conditional advantage in any round. One day with a small advantage and nine days with larger disadvantages can violate that hypothesis while leaving the candidate worse on average.

[`ForecastComparison.covers`](../Lakatos/Mechanisms/ForecastComparison.lean) addresses the average. Compare forecasts committed before each outcome, using a loss between 0 and 1. Subtract the candidate's loss from the baseline's loss. The interval covers the running average of the conditional expected differences at all times, except on an event bounded by the chosen error allocation. The forecasts can adapt to past feedback. The target follows the predictions actually made.

In [Monitoring](../LakatosExamples/Monitoring/README.md), the observed Brier gain after 40 rounds is 0.45. The lower limit is 29/300. The statement concerns the predictions over those rounds. Predicting how the final model will do next season takes a different argument.

## How can two teams share one limit?

One team can ask about forecast gains and the other about a sensor mean. Include both teams' past information when stating the sampling assumptions. [The combined proof](../LakatosExamples/Monitoring/Validity.lean) adds the two error bounds, 3% and 2%, and covers both teams at every time. Neither team has to reserve a new allocation each time it inspects the same confidence sequence.

A new target can change this calculation. [Project review](project.md) explains how to include new claims, multiple branches and adaptive spending.
