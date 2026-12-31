# Lakatos design

Lakatos checks statistical claims from interactive research. A reviewer supplies the intended guarantee and protocol. A certificate shows that the protocol meets that guarantee under stated assumptions and that the recorded interaction yields the reported result.

## 1. Design philosophy

Two researchers compare instruments A and B in five independent trials. Under the null hypothesis, each instrument has an equal chance of winning each trial and ties are impossible. Both researchers observe five wins for A. One committed to reporting support only if A won every trial. The other would have reported either instrument if it swept all five. Their reports agree. Their false alarm probabilities are 1/32 and 2/32. Only the first rule meets a 5% limit.

This example motivates four design choices.

- **Make interaction fundamental.** A researcher can choose the next question after seeing a reply. Include feedback, selection, retries and stopping in the guarantee. A single test is a special case.
- **Keep the core stateless.** The same inputs and definitions must yield the same judgment offline. The caller supplies the history, including any previous disclosures relevant to the guarantee.
- **Keep the judgment small.** Lakatos defines two proof obligations, Validity and Replay. Lean checks the proofs. Statistical methods belong in separate libraries.
- **Keep the interface readable.** A researcher should be able to confirm the question, comparison, measurement unit and reporting rule in plain language. An assistant can propose a method. The reviewer must be able to see exactly what was certified. For example, winning more often and having lower mean error are different claims.

## 2. Mathematical definitions

### The certificate

Let `H` be a supplied record and `R` the proposed report. A protocol defines a replay function `M`. A reviewer fixes a predicate `G` on such functions, including the assumptions and the scope of the intended guarantee.

\[
\operatorname{Certified}(G,M,H,R)
\iff G(M)\ \land\ M(H)=\operatorname{some}(R).
\]

~~~lean
structure Certified {History Report : Type}
    (goal : (History → Option Report) → Prop)
    (plan : History → Option Report) (record : History) (report : Report) : Prop where
  valid : goal plan
  replay : plan record = some report
~~~

**Validity** is a reusable theorem about the entire rule. In the interactive example, `G` ties the replay function to the specified protocol and requires that protocol to satisfy its error bound. The reviewer fixes the expected proposition and acceptable axioms independently of the submitted proof.

**Replay** is an equality for this particular record. The example records the protected sample and the ordered requests. Its report contains every reply in order. A verdict of insufficient evidence can pass both checks. A malformed record can yield `none`. A changed reply fails the equality even when the method is valid.

### Adaptive research

Write `A` for an analyst who chooses queries from past visible information. A protocol specifies what the analyst may see. For an error limit α, one possible guarantee is

\[
\forall P\in\mathcal P,\quad \forall A\in\mathcal A,\quad
\Pr_{P,M,A}\bigl(\exists t:\ \mathrm{falseSupport}_t\bigr)\le\alpha.
\]

Here P ranges over the allowed data laws and A over the permitted analysts. The event is at least one false declaration of support anywhere in the interaction, including when the analyst stops early. Other guarantees may use the same certificate type.

In the instrument example all 32 outcomes are equally likely under the null. Any support is a false alarm. An analyst is a well-founded decision tree whose next request depends on earlier replies, so every interaction is finite. The proof covers all such trees. Replay uses the protected sample and actual requests to reconstruct the replies. The researcher's source code stays outside the certificate.

The content of a reply matters. Asking whether two trials had the same winner cannot distinguish five wins for A from five wins for B. Asking who won the first trial can. Both answers take one bit, yet the second lets the analyst choose a direction that catches both sweeps.

### Information and branching

A filtration describes the information available to a participant over time. For visible messages and other authorized information, a library can model it as

\[
\mathcal F_t=\mathcal G_t\vee\sigma(Y_1,\ldots,Y_t).
\]

Here Y denotes the sequence of messages and the increasing family of σ-algebras G represents other visible information. The protocol must account for observable refusals or timing signals that influence later choices. A particular log records one realization.

Two legal continuations of a shared history can jointly exceed an error limit. A `split` operation belongs in a separate `collaborative` library. Its proof must account for the shared past, permitted communication, scheduling and choice of what to report. A simultaneous bound over all eligible branches is one way to justify a split. Assigning branch identifiers or dividing a budget alone provides no such proof.

## 3. Overall architecture

| Component | Responsibility |
|---|---|
| Researcher or AI | Choose the scientific question, propose a method, design observations and decide what to ask next. |
| External host | Own sessions, permissions, authoritative history, data collection, resource use and release of replies. |
| Method libraries | Define protocols, information models, replay functions and proofs of their guarantees. Method authors or automation supply proofs. |
| Lakatos core | Express Validity and Replay for the same approved rule, record and report. |
| Lean kernel | Check the proof terms against the expected proposition in the accepted environment. |

For a live check, the host extends a history prefix with a request and proposes a reply. It checks the resulting certificate privately. It commits the extension only if the previous record is still current, then releases the permitted reply. A failed check can itself disclose information if exposed. Offline review uses the same judgment on the supplied record.

A stateless checker cannot detect an omitted sibling history. When a guarantee requires a single authoritative path, the host must prevent conflicting releases or the reviewer must explicitly assume history completeness and uniqueness. Data provenance and the scientific interpretation of the measurements also remain external obligations.

### Dependencies and licensing

Lakatos uses [Apache-2.0](../LICENSE). The library and its tests need only Lean 4 and its bundled libraries. `lean-toolchain` pins Lean 4.32.2, the release used by the reviewed FormalSLT revision. [Mathlib](https://github.com/leanprover-community/mathlib4) and [FormalSLT](https://github.com/Robby955/FormalSLT) are candidates for method libraries. An external host such as [EvidenceTree](https://github.com/carbonforgeAI/EvidenceTree) may supply records.

The reviewed [FormalSLT license](https://github.com/Robby955/FormalSLT/blob/1f0d416bdd6ea207f545003816b4a4da8e118720/LICENSE) is MIT. Lakatos can depend on it under Apache-2.0. The [Apache Software Foundation's license guidance](https://www.apache.org/legal/resolved.html) lists MIT/X11 in Category A. Retain the upstream copyright and permission notice when distributing copies or substantial portions of FormalSLT. Check the license of the revision actually adopted.

### Open questions

- How should a reviewer identify approved definitions, axioms and protocol versions in a portable certificate?
- Which real measurement protocol should follow the finite example, and what external evidence will its reviewer require?

## 4. Library and tests

The library is a kernel. It contains no probability model and no statistical method. Methods, such as those for adaptive data analysis, belong in separate libraries that depend on Lakatos. Everything in this repository that uses a statistical method is a test.

| Module | Contents |
|---|---|
| `Lakatos.Core` | `Certified`, and `check`, an executable check proved equivalent to it by `check_iff` |
| `Lakatos.Interaction.Defs` | `Protocol`, `Analyst`, `play`, `Record` and `replay` |
| `Lakatos.Interaction.Basic` | `replay_play` and `certified_play` |
| `LakatosTest` | The tests and the acceptance list. The library never imports it. |

Definitions and proofs are in separate files within a topic. A reviewer must read the definitions to know what a certificate says. Lean checks the proofs. `import Lakatos` provides the whole library and none of the tests.

`check` needs a proof that the protocol meets the guarantee and a report type with decidable equality. It then only compares the replayed result with the report.

### Interaction

A protocol works with any types of data, query and reply. It has three parts.

- `valid` says which data are well formed. It does not establish the guarantee.
- `answer` gives the reply to a query from the data and the earlier queries and replies, oldest first. A protocol can therefore enforce a budget or refuse a repeated query.
- `final` says which replies end the interaction. A refusal is a visible reply, and a protocol may make it final.

`replay` computes every reply again from the data and the recorded queries. It never reads earlier replies from the report under review. It gives `none` for invalid data or for a query after a final reply. The helpers `playFrom` and `answersFrom` start from a past that they trust, so they must not be used to check a history supplied by someone else.

`replay_play` proves that replay reproduces any interaction with valid data. `certified_play` turns a proof that a protocol meets a guarantee into a certificate for every such interaction. The guarantee can be any proposition about the replay function.

A randomized method can place its random input in the protected data. Lakatos then checks replay for that input. The method's own proof must cover its distribution and independence, and the host must keep it from the analyst.

### Tests

`bash check.sh` compiles the library and the tests in a temporary directory with `lean` from the environment, or `LEAN_BIN` if set. It then runs `LakatosTest/Audit.lean`, which lists the acceptance theorems by full name. It fails on an unfinished proof, a missing theorem, a changed sample replay or an axiom outside Lean's standard `propext`, `Quot.sound` and `Classical.choice`. It must leave a clean checkout clean.

| Test | What it shows |
|---|---|
| `FivePairs` | The example in section 1. Matching output alone is insufficient. Incomplete input and a substituted verdict are rejected. |
| `Interactive` | Which protocols on five or six fair trials keep a 5% limit for every analyst, and which leak a direction, allow a second attempt or break when two branches are combined. |
| `SignTest` | A bound for every number of tasks `n` and majority threshold `k`, so certificates are not limited to cases small enough to enumerate. |
| `Budget` | Replies that depend on the past. The same query is answered once and then refused. A forged second answer is rejected. |

`FairCoin` and `CoinGame` hold the fair coin null and the protocol that these tests share. They are not a general probability library.

**Scope limit.** The repository has no statistical methods for general use, runtime, session storage, access control, data connectors, method selector, certificate file format or Python SDK.
