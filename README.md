# Lakatos

**A billion hypotheses. One error budget.**

Imagine asking a team of AI scientists to explore a billion ideas, learn from every experiment, and keep the chance of even one false discovery across the entire study at or below 5%.

That is the ambition behind Lakatos. AI can generate new ideas faster than we can collect fresh evidence. Each time an agent sees a result and tries again, it gets another chance to mistake luck for a discovery.

Lakatos helps you **design the feedback an AI scientist gets and prove how much risk the study takes**. It combines a [Lean 4](https://lean-lang.org/) library of mathematical proofs with a local runtime that can run and replay experiments.

[Try the rain experiment](#run-a-game) · [Guide for AI scientists](AGENTS.md) · [Research decisions](docs/examples.md) · [Eleven demos](docs/runtime.md) · [Mathematical design](docs/design.md)

## Why the research process matters

Two labs compare instruments A and B. Both report that A won five trials out of five. Suppose the trials are independent, with no ties and equal chances of winning.

| What the lab would have reported | Chance of a false alarm |
|---|---:|
| Only a clean sweep by A | 1 in 32, about 3.1% |
| A clean sweep by either instrument | 2 in 32, about 6.3% |

Same data. Same headline. Only the first lab meets a 5% limit. [Lean checks both numbers.](LakatosTest/FivePairs.lean)

To tell the two studies apart, you need to know what the researcher **could have done** if the data had turned out differently.

## How Lakatos works

You set the research question and the maximum chance of a false report across the study. The AI scientist uses the [agent guide](AGENTS.md) and the [Lean library](docs/design.md) to design a **research game**. The game specifies what the agent can do and what it can learn after each action.

~~~mermaid
flowchart TD
    accTitle: How an AI scientist uses Lakatos
    accDescr: The researcher sets a question and an error budget. The AI designs a game and learns from permitted feedback. An independent reviewer checks the claims, proofs and recorded evidence.
    U["Your question<br/>and error budget"] --> A["AI scientist"]
    S["AGENTS.md"] -.-> A
    A -->|Designs| G["Research game"]
    M["Lakatos library<br/>Lean theorems"] -.-> G
    G -->|Feedback rule| R["Lakatos runtime"]
    D["Private data<br/>and observations"] --> R
    A -->|Action| R
    R -->|Feedback| A
    R --> L["Private ledger"]
    A -->|Claims| P["Research project"]
    M -->|Proofs| P
    L -->|Evidence| P
    P --> V["Independent review"]
~~~

The agent is the **analyst**. It can revise its next action after every reply. The **mechanism** determines which feedback it receives. The information available to the agent grows over time, forming a *filtration*.

The [runtime](docs/runtime.md) appends actions, private inputs and replies to a ledger file. The host controls who can read the ledger and must [protect it from later changes](docs/design.md#local-execution). An independent reviewer can check the [research project](docs/project.md) in two ways.

- **Validity.** Lean checks the proof that the reporting rules respect the error budget across all allowed paths, under the stated assumptions.
- **Replay.** With access to the private ledger, the reviewer can use the runtime to recompute each reply. They can also compare the recorded actions and inputs with those used in a result proof.

The reviewer still needs to establish where the data came from, whether the record is complete and what the agent could actually see.

## Who is responsible for what?

The stakeholder sets one error budget for the project. The AI scientist chooses how to use it. For example, a 5% limit on **any false certification** applies across all agents and attempts together.

| Decision or task | Stakeholder | AI scientist | Experiment host | Lakatos + Lean |
|---|---|---|---|---|
| Research question | Set the goal | State the claim and explain any gap | | |
| Error budget | Set the risk limit | Allocate it across claims | Enforce the agreed limits | Check the joint bound |
| Data | Authorize access | Find sources and declare the [evidence boundary](docs/project.md#evidence-boundary) | Protect inputs and record access | |
| Statistical method | | Choose or invent a method and prove its validity | | Check the proof under the stated assumptions |
| Interaction | | Design the game and adapt to feedback | Run the rule and release permitted signals | Check formal information constraints |
| Evidence | | Supply inputs, transformations and proofs | Preserve the ordered record for replay | Check the derivation from inputs to results |
| Decision | Decide whether to act | Interpret the findings and limitations | | |

The [agent guide](AGENTS.md) tells an AI how to handle protected evidence. The local runtime executes the rule and records interactions. The host must prevent unauthorized data access, hidden retries and reuse of the same budget by different agents.

## Run a game

Can a rain forecast beat a baseline that always predicts dry? In the [worked example](LakatosExamples/Rain/Model.lean), an agent can try up to five forecast thresholds on the same hidden table of 1,100 observations. It sees only pass or fail and stops at the first pass.

A model must make at least 108 more correct predictions than the baseline. Under the sampling assumptions, a fixed model that is no better than the baseline has at most a 1% chance of passing. Even if the agent changes its next proposal after every reply, the chance of **ever passing a model that is no better** is at most 5%.

Install [elan](https://github.com/leanprover/elan), clone this repository, and run these commands from its root. The [first build](docs/runtime.md#run-the-checks) downloads Lean and Mathlib.

~~~sh
bash check.sh
study=$(mktemp -d)
lake env lean --run Demo.lean rain "$study/rain" create
printf '1\n2\n3\n4\n' | lake env lean --run Demo.lean rain "$study/rain" run
lake env lean --run Demo.lean rain "$study/rain" replay
~~~

Replay prints `[false,false,false,true]`. Threshold 3 improved the count by 107. Threshold 4 improved it by 108. The agent got a single bit each time.

- [`Rain.result`](LakatosExamples/Environments.lean) checks those replies on the synthetic table.
- [`Rain.project_valid`](LakatosExamples/Rain/Model.lean) proves the 5% bound for every analyst under independent sampling from one population and exploration independent of the hidden table.

The 5% limit applies to the procedure across repeated studies. The probability that this particular forecast is better remains a separate question.

**Could the agent see all 1,100 rows and still meet the 5% limit?** Yes, if it fixes the five thresholds and their tests in advance. [Compare the two designs and check the proof.](docs/examples.md#who-gets-to-see-the-table)

## Review a whole research project

Suppose one agent revises a rain forecast while another watches a sensor for bias. They share results and can stop whenever they like. You want **one 5% limit** on the chance that either team ever makes a false report.

In [Monitoring](LakatosExamples/Monitoring/README.md), a Lean proof assigns 3% to the forecast interval and 2% to the sensor comparisons. Both guarantees must hold given the information the team shares. On the supplied synthetic records, the forecast interval lies entirely above zero at observation 40. The sensor reports a mean between 0 and 6 at reading 3.

After the build, verify the [two ledgers](LakatosExamples/Monitoring/Evidence) against the inputs used in the proofs.

~~~sh
lake env lean --run LakatosExamples/Monitoring.lean verify LakatosExamples/Monitoring/Evidence
~~~

[See the project handoff](docs/project.md) for what another scientist needs to reproduce a result and judge its assumptions.

## Design your own experiment

**Define your ResearchGame once. Get execution, recording, and replay for free.**

Give the [local runtime](LakatosRuntime.lean) an executable rule and a source of inputs. It uses the same rule for live replies and replay.

[Compare four designs for one research goal](LakatosExamples/Rain/README.md). The choice depends on what evidence the agent can obtain.

### When fresh data will arrive

The agent explores training data, uses a protected leaderboard to nominate a model and commits to it before the next panel arrives. Its first candidate misses the target by one prediction. Can the agent learn from that failure and try again? [Follow the next attempt and the 5% proof.](docs/examples.md#when-is-a-model-ready-for-a-forward-test)

### When only one table is available

Combine a noisy hint and a pass/fail test into one game. The agent gets three tries if the hint is truthful 75% of the time. The chance of any false pass is at most 4.5% under the study assumptions. [Compare more informative hints with fewer attempts.](docs/examples.md#can-one-mechanism-give-a-hint-and-then-test-a-claim)

### Invent a better test

An agent asking *how much* a forecast improves average loss can now use a [confidence sequence](docs/examples.md#what-does-an-improvement-mean). What if the goal is to find which regions benefit most? Searching many regions and reporting the winner introduces a new selection problem. The agent can design a reporting rule, prove its joint guarantee, and give reviewers evidence for the selected region.

## Where to go next

- **Researcher** · [Run the eleven demos](docs/runtime.md) and [compare immediate and delayed feedback](docs/design.md#two-rounds).
- **AI scientist** · Start with the [review criteria](AGENTS.md) and [worked decisions](docs/examples.md). In another repository, point your agent to this guide explicitly.
- **Lean developer** · `import Lakatos` for the core. Choose [optional modules](docs/design.md#11-library-and-tests) for specific guarantees. See [the assumptions behind local execution](docs/design.md#local-execution).

## License

[Apache-2.0](LICENSE)
