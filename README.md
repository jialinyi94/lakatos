# Lakatos

**Define your ResearchGame once. Get execution, recording, and replay for free.**

Lakatos is a [Lean 4](https://lean-lang.org/) library for stating and proving guarantees about adaptive research. It gives a mathematical definition of an interaction in which a researcher, human or AI, chooses each step after seeing earlier results.

The [local host](LakatosRuntime.lean) runs nine examples, including adaptive tests, a leaderboard and a shared error budget. The proofs, live replies and replay all use the same Lean rules. Other games need an executable rule and a source of inputs.

A reported result does not say how it was chosen. Suppose two researchers each compare instruments A and B in five independent trials with no ties, and A wins all five. Under the null hypothesis, each instrument is equally likely to win each trial.

- The first researcher decided in advance to report support only if A won all five. The chance of a false alarm is 1/32.
- The second would have reported whichever instrument won all five. The chance is 2/32.

Their reports look identical. The difference lies in what each would have done had the data come out otherwise. A guarantee must therefore cover every possible world and every possible reply, so a log of one run is not enough to state it. Both counts are proved in [`FivePairs.lean`](LakatosTest/FivePairs.lean).

## Run a game

After [running the checks](#run-the-checks), try the synthetic rain experiment. These commands start three separate processes. Use a fresh directory for the private ledger.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean rain "$study/rain" create
printf '1\n2\n3\n4\n' | lake env lean --run Demo.lean rain "$study/rain" run
lake env lean --run Demo.lean rain "$study/rain" replay
~~~

For repeated runs, build the optional native executable with `lake build lakatos-demo`. Use `.lake/build/bin/lakatos-demo` in place of `lake env lean --run Demo.lean`. The first native build also compiles the imported Mathlib modules.

The initial signal is `null`. Each number proposes a forecast threshold. The host replies `false`, `false`, `false`, then `true`, and the first pass closes the study. Replay checks each recorded answer and prints `[false,false,false,true]`. The [test](LakatosTest/Rain.lean) requires at least 108 more correct predictions than an always-dry baseline on 1,100 cases. Thresholds 3 and 4 improve by 107 and 108 respectively. The Lean kernel checks all four replies in [`Rain.result`](LakatosTest/Environments.lean). The 5% bound in `project_valid` assumes independent draws from one distribution and independent exploration.

Try a different rule on the same host. Each boolean selects one of two trials. A private random bit determines whether to keep the true answer (probability 3/4) or flip it.

~~~sh
lake env lean --run Demo.lean response "$study/response" create
printf 'false\ntrue\n' | lake env lean --run Demo.lean response "$study/response" run
lake env lean --run Demo.lean response "$study/response" replay
~~~

Replies vary across studies. Replay uses the original bits. The [two-round theorem](LakatosTest/RandomizedResponse.lean) bounds the leakage factor by 9/4 under its independence assumptions.

These are trusted host commands. A researcher sends one JSON action per line to `run` and receives only the replies. Keep the ledger private. See [the trust assumptions](docs/design.md#local-execution) before working with protected data.

### Six more games

Use the same commands with a fresh file for each study. A rational number is a pair of integers `[numerator,denominator]` with a positive denominator. Shares and forecasts must be in [0,1]. Replies use reduced fractions.

| Game | One JSON action | Private input in the example | Reply |
|---|---|---|---|
| [`bernoulli`](Lakatos/Mechanisms/BernoulliTesting.lean) | `[1,2]` stakes half | Fair bit | Cumulative evidence against a success probability at most 1/2 |
| [`mean`](Lakatos/Mechanisms/SequentialMean.lean) | `[1,2]` stakes half | Uniform byte divided by 255 | Cumulative evidence against a mean at most 1/2 |
| [`paired`](Lakatos/Mechanisms/PairedComparison.lean) | `[[[3,4],[1,2]],[1,1]]` forecasts 3/4 versus 1/2 and stakes all | One fair bit for both forecasts | Cumulative evidence that the candidate improves on the baseline in squared error |
| [`alpha`](Lakatos/Mechanisms/AlphaSpending.lean) | `[true,[1,40]]` requests 1/40 for the upper tail | Fresh uniform byte | Remaining budget and whether the claim passed |
| [`ladder`](Lakatos/Mechanisms/Ladder.lean) | `3` submits a rain threshold | Fixed rain table | Best board score in hundredths of loss |
| [`disclosure`](Lakatos/Mechanisms/Disclosure.lean) | `null` requests one disclosure | Fixed world 1 and a coin with probability 4/5 of heads | A randomized parity bit |

For example, compare two probability forecasts on two successive observations.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean paired "$study/pairs" create
printf '[[[3,4],[1,2]],[1,1]]\n[[[3,4],[1,2]],[1,2]]\n' |
  lake env lean --run Demo.lean paired "$study/pairs" run
lake env lean --run Demo.lean paired "$study/pairs" replay
~~~

The three evidence processes start at 1. Under their [conditional null hypotheses](docs/design.md#sequential-tests), the chance of ever reaching 20 is at most 5% for one process. The `alpha` game handles a stream of new claims with a shared 5% budget. Each accepted request spends its allocation even if the claim fails. Separate ledgers have separate guarantees.

### Try Thresholdout

Use the rain table again, this time with an accuracy estimate from a training set. Each action is a feature threshold and a rational guess. The host compares the guess with accuracy on the private table using a noisy boundary. If the guess is close it returns the guess. Otherwise it spends a correction and returns the table accuracy plus noise. A reply different from the guess signals a correction. A matching reply can also come from a correction that happened to land on the guess.

~~~sh
study=$(mktemp -d)
lake env lean --run Demo.lean thresholdout "$study/board" create
printf '[0,[7,10]]\n[4,[1,2]]\n' |
  lake env lean --run Demo.lean thresholdout "$study/board" run
lake env lean --run Demo.lean thresholdout "$study/board" replay
~~~

`create` returns `null`. The two requests use the same baseline as the rain example and then a new threshold of 4. Each reply is a reduced fraction, which can fall outside [0,1] because of the noise. After two corrections the next query returns `null` and closes the study. Replaying a study returns its replies without drawing new noise.

The [discrete guarantee](docs/design.md#thresholdout-on-a-grid) applies to binary row scores. The synthetic table illustrates the protocol. It does not meet the sample size and noise conditions for an accuracy claim. There is also an [optional check against SampCert](integrations/SampCert/README.md).

## The definition

A **research game** says what the analyst sees next, for every world and every sequence of past actions. An **analyst** says what to do next, for every sequence of signals seen so far. Both are families of measurable maps:

~~~text
signal n = G n (world, actions before n)
action n = A n (signals up to and including n)
~~~

The library proves that these equations have exactly one solution for each world, that a longer interaction extends a shorter one, and that the visible signals generate the smallest filtration describing what the analyst knows. It also compares feedback mechanisms: if one game shows only what can be computed from the signals of another, a guarantee about worlds and actions that holds for every analyst of the richer game holds for every analyst of the coarser one. An interaction may continue forever. No probability law, hypothesis or stopping rule is built in. A theorem that needs one takes it as an argument.

## Guarantees for every analyst

The optional module `Lakatos.Sequential` proves a bound that holds however the analyst chooses. Each claim collects evidence only from results that come after it, and receives a share of a fixed error budget when it is made. The analyst may look and stop at any time, and choose each claim after seeing all earlier results. The chance that the study ever reports a false claim is at most 5% if there are countably many possible actions and:

- one timeline of available information covers the whole study, and no signal reveals more than it allows at that time;
- each new result multiplies the evidence by a factor that is known by the next round;
- for each fixed sequence of actions so far, the next factor for a false claim has conditional mean at most one, given all information available at that time;
- the shares never add up to more than 5%, whatever the actions.

The third condition is about the conditional mean. A mean of at most one before any information arrives is not enough, because a hint can then make a false claim likely to succeed.

The theorem is `all_analysts` in [`ErrorControl.lean`](Lakatos/Sequential/ErrorControl.lean). [`Rows.lean`](LakatosTest/Rows.lean) applies it, and [`Pitfalls.lean`](LakatosTest/Pitfalls.lean) shows what goes wrong without its conditions, for instance when a signal reveals the next result. [The design document](docs/design.md) states the conditions in full.

## Choosing after seeing feedback

The optional module `Lakatos.Selection` measures what feedback is worth and what it risks. `choiceValue` is the best expected gain from one choice made with given information, and `selectionRisk` is the greatest chance that one chosen claim is wrong. Showing less never raises either, and both have exact formulas for any given feedback. Two signals of one fair bit each can carry different risks, as [`Feedback.lean`](LakatosTest/Feedback.lean) shows. Reporting several claims is different: even with no feedback, reporting all of them is wrong whenever one is. For that case `any_report` bounds the chance of any error by the sum of the separate error bounds over a family of claims fixed in advance.

`Lakatos.Selection.Disclosure` asks for the best feedback when this risk is limited. For a task that is to name a yes or no fact, and two claims that are wrong equally often, each for one value of the fact, it gives the greatest chance of success over all feedback mechanisms, and a mechanism that reaches it. In [`Disclosure.lean`](LakatosTest/Disclosure.lean), with 32 worlds and a 5% limit, that chance is 98.75%.

[`TwoRounds.lean`](LakatosTest/TwoRounds.lean) compares two ways to answer over two rounds of questions, with the same data and one report. Whether answers come at once or only after the second question, a wrong candidate is published with chance at most 5%, for every analyst. The best analyst finds the valid candidate with chance 95% if answers come at once, and 71.25% if they are delayed.

`Lakatos.Leakage` bounds the same risk from less information. The leakage factor of a signal with countably many values measures how much it reveals about the data. If every fixed claim has error probability at most β and each error depends only on the data, the error probability of one claim selected from the signal is at most the leakage factor times β. Post-processing does not raise the factor, and may use noise independent of the data and signal jointly. A signal with at most M possible values has factor at most M.

`Lakatos.Leakage.Composition` covers questions that depend on earlier answers. The product of uniform bounds on the conditional leakage factors bounds the leakage of the full history. `Lakatos.Mechanisms.RandomizedResponse` applies `Lakatos.Leakage.Composition` to yes or no questions answered truthfully with chance p.

`Lakatos.Leakage.MaxInformation` states approximate max-information, a bound with a factor and an additive error. It also fits signals with uncountably many values.

`Lakatos.Mechanisms.Holdout` tests adaptive claims on holdout data and replies only pass or fail. Suppose the holdout is independent of the exploration data, and each fixed false claim passes with chance at most β. If at most m claims are tested and testing stops at the first pass, a false claim is ever passed with chance at most mβ. There are also bounds for up to k passes.

`Lakatos.Privacy` defines differential privacy for mechanisms that read a table of rows. `Lakatos.Privacy.Generalization` is about a table whose rows are independent draws from one population. If a private mechanism chooses a statistic with values in [0,1], then its mean over the rows is close to its population mean with high chance. The sample size and the privacy parameters needed are explicit.

`Lakatos.Mechanisms.Thresholdout` is the Thresholdout mechanism for answering many queries about means from one holdout table. Its record of answers is proved private, with a parameter that depends on the budget and not on the number of queries. If the rows are independent draws from one population and there are enough of them, then with high chance every query gets an answer close to its population mean, until the budget's number of guesses have been far off. The continuous version has two explicit sample bounds. The executable grid version has a bound linear in the correction budget and requires binary row scores.

`Lakatos.Mechanisms.Ladder` is the Ladder mechanism for a leaderboard. The score changes only when a submission beats it by more than a fixed step, and it is then rounded to a step. Fix an analyst before drawing the table, and a limit k on submissions. The analyst may react to every score. With enough independent rows from one population, the score stays close to the best population loss so far throughout the first k submissions with high probability. The sample size is explicit and grows with the logarithm of k. Showing the exact score of every submission can fail, as [`Ladder.lean`](LakatosTest/Ladder.lean) shows.

## Run the checks

Install [elan](https://github.com/leanprover/elan), the Lean version manager. Then, from the root of a checkout:

~~~sh
bash check.sh
~~~

The first run downloads the Lean version named in `lean-toolchain`, [Mathlib](https://github.com/leanprover-community/mathlib4) and the compiled Mathlib files that Lakatos needs. Expect about 3.5 GB in `.lake`, plus the Lean toolchain and a download cache. The script builds the library and the tests, runs all nine examples on the local host, and ends with `All checks passed.` It fails if a proof is unfinished, or if a theorem on the acceptance list is missing or uses an axiom other than Lean's three standard ones.

To run `lake build` directly, first run `lake exe cache get`. Otherwise Lake compiles Mathlib from source, which can take hours.

## What is here

| Path | Contents |
|---|---|
| [`Lakatos/Game.lean`](Lakatos/Game.lean) | Games, analysts and the interaction they determine |
| [`Lakatos/Information.lean`](Lakatos/Information.lean) | The analyst's information as a filtration |
| [`Lakatos/Coarsen.lean`](Lakatos/Coarsen.lean) | Comparing two feedback mechanisms |
| [`Lakatos/Inputs.lean`](Lakatos/Inputs.lean) | Optional. Supplying private inputs to a rule and proving that replay reproduces its signals |
| [`LakatosRuntime/Thresholdout.lean`](LakatosRuntime/Thresholdout.lean) | Optional. Draw private integer inputs from fresh random bytes |
| [`LakatosRuntime.lean`](LakatosRuntime.lean) | Optional. Local host with an append-only ledger |
| [`Lakatos/Sequential/`](Lakatos/Sequential) | Optional. Evidence collected over time, and a bound on false reports for every analyst |
| [`Lakatos/Selection.lean`](Lakatos/Selection.lean) | Optional. The value and the risk of choosing after seeing feedback |
| [`Lakatos/Selection/Disclosure.lean`](Lakatos/Selection/Disclosure.lean) | Optional. The best feedback under a limit on the risk |
| [`Lakatos/Leakage.lean`](Lakatos/Leakage.lean) | Optional. How much a signal reveals, and the risk that follows |
| [`Lakatos/Leakage/Composition.lean`](Lakatos/Leakage/Composition.lean) | Optional. Leakage over several rounds |
| [`Lakatos/Mechanisms/`](Lakatos/Mechanisms) | Optional. Specific ways to answer questions |
| [`Lakatos/Means.lean`](Lakatos/Means.lean) | Optional. Means over a table and over a population |
| [`Lakatos/Privacy.lean`](Lakatos/Privacy.lean) and [`Lakatos/Privacy/`](Lakatos/Privacy) | Optional. Differential privacy and population means |
| [`LakatosTest/`](LakatosTest) | Small worked games and the list of theorems that `check.sh` requires |
| [`docs/design.md`](docs/design.md) | Definitions, what is left out and why |

In a project that requires Lakatos, `import Lakatos` provides the core. Import the optional modules by name, for example `import Lakatos.Sequential`.

Earlier versions defined certificates, replay and finite protocols. Those definitions have been removed. Projects that use them can stay on commit [`61e4d3a`](https://github.com/jialinyi94/lakatos/tree/61e4d3a55272bcb58887941da1bc992b82493017).

## What a proof does not show

A theorem here is about the game as written. It cannot show that a real study followed that game, that the data were collected honestly, or that nothing else was disclosed to the researcher.

## License

[Apache-2.0](LICENSE)
