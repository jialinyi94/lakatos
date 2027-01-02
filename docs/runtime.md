# Local runtime demos

These eleven demos show the local interface. For choices about experimental design, see [Research decisions](examples.md).

Run the commands from the repository root. You act as the trusted host. In a protected study, give the analyst access only to the allowed signals.

## Run the checks

Install [elan](https://github.com/leanprover/elan), the Lean version manager. From the root of the Lakatos checkout, run the full check.

~~~sh
bash check.sh
~~~

The first run downloads the Lean version named in `lean-toolchain`, [Mathlib](https://github.com/leanprover-community/mathlib4) and the compiled Mathlib files that Lakatos needs. Expect about 3.5 GB in `.lake`, plus the Lean toolchain and a download cache. The script builds the library and the tests, runs all eleven games on the local host and verifies the two [Monitoring ledgers](../LakatosExamples/Monitoring/Evidence), and ends with `All checks passed.` It fails if a proof is unfinished, or if a theorem on the acceptance list is missing or uses an axiom other than Lean's three standard ones.

To run `lake build` directly, first run `lake exe cache get`. Otherwise Lake compiles Mathlib from source, which can take hours.

## Rain forecasts

Follow the [rain commands](../README.md#run-a-game) to create a private ledger, submit four thresholds, and replay the recorded responses.

For repeated runs, build the optional native executable with `lake build lakatos-demo`. Use `.lake/build/bin/lakatos-demo` in place of `lake env lean --run Demo.lean`. The first native build also compiles the imported Mathlib modules.

In the rain game the initial signal is `null`. Each number proposes a forecast threshold. The host replies `false`, `false`, `false`, then `true`, and the first pass closes the study. Replay checks each recorded answer and prints `[false,false,false,true]`. The [test](../LakatosExamples/Rain/Model.lean) requires at least 108 more correct predictions than an always-dry baseline on 1,100 cases. Thresholds 3 and 4 improve by 107 and 108 respectively. The Lean kernel checks all four replies in [`Rain.result`](../LakatosExamples/Environments.lean). The 5% bound in `project_valid` assumes independent draws from one distribution and independent exploration.

## Randomized response

Try a different rule on the same host. Each boolean selects one of two trials. A private random bit determines whether to keep the true answer (probability 3/4) or flip it.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean response "$study/response" create
printf 'false\ntrue\n' | lake env lean --run Demo.lean response "$study/response" run
lake env lean --run Demo.lean response "$study/response" replay
~~~

Replies vary across studies. Replay uses the original bits. The [two-round theorem](../LakatosTest/RandomizedResponse.lean) bounds the leakage factor by 9/4 under its independence assumptions.

These are trusted host commands. A researcher sends one JSON action per line to `run` and receives only the replies. Keep the ledger private. See [the trust assumptions](design.md#local-execution) before working with protected data.

## Eight more games

For each synthetic study, substitute its game name for `response` and use a fresh path. Send one action from the table at a time. A rational number is a pair of integers `[numerator,denominator]` with a positive denominator. Shares and forecasts must be in [0,1]. Replies use reduced fractions.

| Game | One JSON action | Private input in the example | Reply |
|---|---|---|---|
| [`bernoulli`](../Lakatos/Mechanisms/BernoulliTesting.lean) | `[1,2]` stakes half | Fair bit | Cumulative evidence against a success probability at most 1/2 |
| [`mean`](../Lakatos/Mechanisms/SequentialMean.lean) | `[1,2]` stakes half | Uniform byte divided by 255 | Cumulative evidence against a mean at most 1/2 |
| [`paired`](../Lakatos/Mechanisms/PairedComparison.lean) | `[[[3,4],[1,2]],[1,1]]` forecasts 3/4 versus 1/2 and stakes all | One fair bit for both forecasts | Evidence against the null that the candidate has no conditional advantage in any round |
| [`forecast`](../Lakatos/Mechanisms/ForecastComparison.lean) | `[[3,4],[1,4]]` forecasts 3/4 versus 1/4 | One fair bit for both forecasts | Observed mean gain and a confidence interval |
| [`catoni`](../Lakatos/Mechanisms/CatoniMean.lean) | `[[1,1],[[0,1],[6,1]]]` uses tuning 1 and cutoffs 0 and 6 | 2 or 4 with equal probability | Two bits for mean above 0 and mean below 6 |
| [`alpha`](../Lakatos/Mechanisms/AlphaSpending.lean) | `[true,[1,40]]` requests 1/40 for the upper tail | Fresh uniform byte | Remaining budget and whether the claim passed |
| [`ladder`](../Lakatos/Mechanisms/Ladder.lean) | `3` submits a rain threshold | Fixed rain table | Best board score in hundredths of loss |
| [`disclosure`](../Lakatos/Mechanisms/Disclosure.lean) | `null` requests one disclosure | Fixed world 1 and a coin with probability 4/5 of heads | A randomized parity bit |

Compare two probability forecasts on two successive observations.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean paired "$study/pairs" create
printf '[[[3,4],[1,2]],[1,1]]\n[[[3,4],[1,2]],[1,2]]\n' |
  lake env lean --run Demo.lean paired "$study/pairs" run
lake env lean --run Demo.lean paired "$study/pairs" replay
~~~

The `bernoulli`, `mean` and `paired` evidence processes start at 1. Under their [conditional null hypotheses](design.md#sequential-tests), the chance of ever reaching 20 is at most 5% for one process. The `alpha` game handles a stream of new claims with a shared 5% budget. Each accepted request spends its allocation even if the claim fails. To control the chance of any false report across ledgers, justify the [combined study](examples.md#what-if-the-next-claim-is-unknown).

### Monitor effect sizes over time

`forecast` reports `[mean,[lower,upper]]` using exact fractions. The gain is the baseline Brier loss minus the candidate's. The interval covers the running average of the conditional expected gains under [the timing assumptions](design.md#confidence-sequences). The initial three zero fractions mark an empty history and make no empirical assertion. Here `k = 5` gives an error bound of at most 3%.

`catoni` takes `[tuning,[lo,hi]]` as rational numbers. The tuning can be any nonnegative rational chosen before the reading. Each true bit supports its own comparison. A false bit makes no claim. The initial signal is `[false,false]`. The 2% error limit covers both directions at all times under the common conditional mean and conditional variance bound of 1.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean forecast "$study/forecast" create
printf '[[3,4],[1,4]]\n' | lake env lean --run Demo.lean forecast "$study/forecast" run
lake env lean --run Demo.lean forecast "$study/forecast" replay
lake env lean --run Demo.lean catoni "$study/sensor" create
printf '[[1,1],[[0,1],[6,1]]]\n' | lake env lean --run Demo.lean catoni "$study/sensor" run
lake env lean --run Demo.lean catoni "$study/sensor" replay
~~~

These demos draw fresh inputs. To review a fixed project, use the [Monitoring example](../LakatosExamples/Monitoring/README.md). Its proof accounts for the shared information and combines both bounds. The command below checks all 44 recorded rounds against the evidence used by the result proofs.

~~~sh
lake env lean --run LakatosExamples/Monitoring.lean verify LakatosExamples/Monitoring/Evidence
~~~

## Try Thresholdout

Use the rain table again, this time with an accuracy estimate from a training set. Each action is a feature threshold and a rational guess. The host compares the guess with accuracy on the private table using a noisy boundary. If the guess is close it returns the guess. Otherwise it spends a correction and returns the table accuracy plus noise. A reply different from the guess signals a correction. A matching reply can also come from a correction that happened to land on the guess.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean thresholdout "$study/board" create
printf '[0,[7,10]]\n[4,[1,2]]\n' |
  lake env lean --run Demo.lean thresholdout "$study/board" run
lake env lean --run Demo.lean thresholdout "$study/board" replay
~~~

`create` returns `null`. The two requests use the same baseline as the rain example and then a new threshold of 4. Each reply is a reduced fraction, which can fall outside [0,1] because of the noise. After two corrections the next query returns `null` and closes the study. Replaying a study returns its replies without drawing new noise.

The [discrete guarantee](design.md#thresholdout-on-a-grid) applies to binary row scores. The synthetic table illustrates the protocol. It does not meet the sample size and noise conditions for an accuracy claim. There is also an [optional check against SampCert](../integrations/SampCert/README.md).

## Use Lakatos from another project

In a project that requires Lakatos, `import Lakatos` provides the core. Import the optional modules by name, for example `import Lakatos.Sequential`.

The demo accepts `create`, `run` and `replay`. For the former `Demo.lean check` command, use `bash check.sh` or run `lake env lean --run LakatosTest/Run.lean` after building.

Earlier versions defined certificates, replay and finite protocols. Those definitions have been removed. Projects that use them can stay on commit [`61e4d3a`](https://github.com/jialinyi94/lakatos/tree/61e4d3a55272bcb58887941da1bc992b82493017).
