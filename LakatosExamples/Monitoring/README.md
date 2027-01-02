# Two questions, one 5% limit

Can an AI team monitor the improvement of a rain forecast and the bias of a sensor, inspect both streams after every update, and keep the chance of any false report across the project at most 5%?

[`project_valid`](Validity.lean) proves that bound under the conditions below. All data here are synthetic. The two records illustrate the procedure and make the calculations independently checkable.

## Findings on the supplied records

| Statement | Evidence and proof | Error allocation |
|---|---|---:|
| The forecast procedure reports a positive lower bound at observation 40. | [Forecast.lean](Forecast.lean) fixes 40 outcomes and the two predictions. The observed mean gain is 9/20. The interval is [29/300, 259/300]. | 3% |
| The sensor procedure reports a mean above 0 and below 6, starting at observation 3. | [Sensor.lean](Sensor.lean) supplies 3, 2, 4, 3 and the questions. Both answers are false at first, then both are true at readings 3 and 4. | 2% for both directions together |

The forecast score is the baseline's squared probability error minus the candidate's. Both predict the same outcome, with probabilities 1/4 and 3/4 respectively. The target is the average of the conditional expected gains up to the report time. A positive lower limit supports improvement over that period. It says nothing about every individual day or a future deployment.

The sensor reports two comparisons with a constant conditional mean. Each false bit withholds a claim. This example uses a tuning of 1, an upper bound of 1 on conditional variance and a 1% allocation per direction.

## What must hold

- One probability law and timeline describe **both** streams and the information the agents share. The measurements can be dependent.
- Forecast pairs and sensor tuning must be chosen before the next observations. Both readings become available by the following step. All decisions may use the available past.
- The sensor's conditional mean must stay fixed and the variance bound must hold given the entire shared past. The sensor result allows unbounded observations with finite second moments.
- Only the two stated reporting rules are covered. A separate subgroup or newly chosen target needs its own justification.

The [joint proof](Validity.lean) controls any missed forecast interval or incorrect affirmative sensor comparison, at any time. It combines [the forecast sequence](../../Lakatos/Mechanisms/ForecastComparison.lean) and [the Catoni comparison theorem](../../Lakatos/Sequential/Catoni.lean) with [`Project.combine`](../../Lakatos/Project.lean). Neither the signal values nor the unspent part of a particular run determine the project bound.

## Reproduce and independently review

Run these commands from the repository root with [elan](https://github.com/leanprover/elan) installed. Check the [supplied ledgers](Evidence) directly, then use a temporary directory to reproduce the experiment from scratch. The two modes of the [runner](../Monitoring.lean) can run in separate processes.

~~~sh
bash check.sh
lake env lean --run LakatosExamples/Monitoring.lean verify LakatosExamples/Monitoring/Evidence
study=$(mktemp -d)
lake env lean --run LakatosExamples/Monitoring.lean create "$study"
lake env lean --run LakatosExamples/Monitoring.lean verify "$study"
~~~

The full check compiles the proofs, audits their axioms and runs the supplied records. The `verify` command opens the two files read-only, recomputes every reply and checks the ordered actions and private inputs against the Lean records. It rejects missing rows and substitutions even when the last signal matches. For independent review, use an existing study directory with the same source revision and run only the verification mode after building.

Both modes print the same final reports.

~~~text
monitoring-synthetic/v1/forecast-brier-k5/v1  n=40  last=[[9,20],[[29,300],[259,300]]]
monitoring-synthetic/v1/catoni-mean-v1-alpha2/v1  n=4  last=[true,true]
~~~

These are exact fractions. The [local demo](../../docs/runtime.md) draws fresh synthetic observations, so it has a different bundle identifier. Keep private ledgers out of public reports in a real deployment.

**Still open.** Whether real instruments satisfy the variance and information assumptions, and whether a real forecast will retain its advantage, require external evidence. A field study could start by recording time-stamped forecasts and calibrating sensor error against an independent reference before enrollment.
