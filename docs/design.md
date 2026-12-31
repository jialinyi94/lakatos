# Lakatos design

Lakatos checks statistical claims from interactive research. A reviewer supplies the intended guarantee and protocol. A certificate shows that the protocol meets that guarantee under stated assumptions and that the recorded interaction yields the reported result.

## 1. Design philosophy

Two researchers compare instruments A and B in five independent trials. Under the null hypothesis, each instrument has an equal chance of winning each trial and ties are impossible. Both researchers observe five wins for A. One committed to reporting support only if A won every trial. The other would have reported either instrument if it swept all five. Their reports agree. Their false alarm probabilities are 1/32 and 2/32. Only the first rule meets a 5% limit.

This example motivates four design choices.

- **Make interaction fundamental.** A researcher can choose the next question after seeing a reply. Include feedback, selection, retries and stopping in the guarantee. A single test is a special case.
- **Keep the core stateless.** The same inputs and definitions must yield the same judgment offline. The caller supplies the history, including any previous disclosures relevant to the guarantee.
- **Keep the judgment small.** Lakatos defines two proof obligations, Validity and Replay. Lean checks the proofs. New statistical methods belong in libraries.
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

In the instrument example all 32 outcomes are equally likely under the null. Any support is a false alarm. An analyst is a finite decision tree whose next request depends on earlier replies. The proof covers all such trees. Replay uses the protected sample and actual requests to reconstruct the replies. The researcher's source code stays outside the certificate.

The content of a reply matters. Asking whether two trials had the same winner cannot distinguish five wins for A from five wins for B. Asking who won the first trial can. Both answers take one bit, yet the second lets the analyst choose a direction that catches both sweeps.

### Information and branching

A filtration describes the information available to a participant over time. For visible messages and other authorized information, a library can model it as

\[
\mathcal F_t=\mathcal G_t\vee\sigma(Y_1,\ldots,Y_t).
\]

Here Y denotes the sequence of messages and the increasing family of σ-algebras G represents other visible information. The protocol must account for observable refusals or timing signals that influence later choices. A particular log records one realization.

Two legal continuations of a shared history can jointly exceed an error limit. A `split` operation belongs in the `collaborative` library. Its proof must account for the shared past, permitted communication, scheduling and choice of what to report. A simultaneous bound over all eligible branches is one way to justify a split. Assigning branch identifiers or dividing a budget alone provides no such proof.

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

Lakatos uses [Apache-2.0](../LICENSE). The first example needs only Lean 4 and its bundled libraries. `lean-toolchain` pins Lean 4.32.2, the release used by the reviewed FormalSLT revision. [Mathlib](https://github.com/leanprover-community/mathlib4) and [FormalSLT](https://github.com/Robby955/FormalSLT) are candidates for reusable mathematical results. An external host such as [EvidenceTree](https://github.com/carbonforgeAI/EvidenceTree) may supply records.

The reviewed [FormalSLT license](https://github.com/Robby955/FormalSLT/blob/1f0d416bdd6ea207f545003816b4a4da8e118720/LICENSE) is MIT. Lakatos can depend on it under Apache-2.0. The [Apache Software Foundation's license guidance](https://www.apache.org/legal/resolved.html) lists MIT/X11 in Category A. Retain the upstream copyright and permission notice when distributing copies or substantial portions of FormalSLT. Check the license of the revision actually adopted.

### Open questions

- How should a reviewer identify approved definitions, axioms and protocol versions in a portable certificate?
- Which real measurement protocol should follow the finite example, and what external evidence will its reviewer require?

## 4. First release plan

**Release goal.** An independent reviewer can run one command to check a finite adaptive experiment, a valid certificate and counterexamples.

The core must not depend on any example, and examples must not depend on each other. Code that several examples need goes in its own module.

| Module | Contents | Imports |
|---|---|---|
| `Lakatos.Certificate` | `Lakatos.Certified` | None |
| `Lakatos.Examples.Histories` | `histories`, the enumeration both examples use | None |
| `Lakatos.Examples.FivePairs` | A single report | The two modules above |
| `Lakatos.Examples.Interactive` | An adaptive interaction | The same two modules |

Each example has a namespace matching its module name. `histories` sits directly in `Lakatos.Examples`. The repository is a Lake package without external dependencies. `import Lakatos` provides only the core, and `lake build` builds only the core. Each example is imported by its own name.

Port the two Lean files from the prototype into this layout. The names below refer to their existing declarations. Run the acceptance commands from the repository root with `lake` on the executable search path.

### Step 1. Check a single report

Split the prototype's `Certificate.lean` into the core, `histories` and the `FivePairs` example. Rename `Research.Certified` to `Lakatos.Certified`. Add `#print axioms fixedValid` to the example's audit output.

Run `lake build Lakatos.Examples.FivePairs`. Lean must accept `FivePairs.fixedValid`, `supported` and `insufficient`. The pair `identicalOutput` and `selectedFails` must show why matching output alone is insufficient. `incompleteFails` and `changedReportFails` must rule out incomplete input and a substituted verdict.

### Step 2. Check an adaptive interaction

Port `Interactive.lean` to `Lakatos/Examples/Interactive.lean`. Use the existing finite decision trees, feedback functions and counterexamples.

~~~sh
lake build Lakatos.Examples.Interactive
~~~

The following theorems in `Lakatos.Examples.Interactive` must check.

| Behavior | Evidence |
|---|---|
| Any finite sequence of agreement hints followed by one choice meets the 5% limit on five trials. | `guardedValid` |
| Revealing the first winner or allowing a second direction after failure can break that limit. | `leakFails`, `resetFails` |
| The five-trial rule admits two individually valid branches with a joint error rate of 2/32. Six trials fixed in advance cover both directions at 2/64. | `singlePathOnly`, `fork`, `forkRisk`, `sixSimultaneous`, `exactBranchCounts` |
| Replay agrees with the interaction, and the executable check matches the certificate proposition. | `replayPlay`, `certifyPlay`, `check_iff`, `exampleReceipt` |

### Step 3. Make the checks reproducible

Adapt `check.sh` to compile these four modules in a temporary build directory. Use `lean` from the environment, with an optional `LEAN_BIN` override. Remove machine-specific fallbacks. Generate the proof audit output on each run. `Audit.lean` lists the acceptance theorems by full name. Fail on an unfinished proof, a missing theorem, a changed sample replay or an axiom outside Lean's standard `propext`, `Quot.sound` and `Classical.choice`.

Run `bash check.sh` in a clean checkout. It must exit successfully, show the sample reply sequence `miss, bit true, supported` and leave the checkout clean. Review `#print axioms` for the acceptance theorems. No proof placeholders, `sorryAx` or new project axioms may establish these results.

**Scope limit.** Leave `Continuation.lean` and generated logs out of the port. The finite branching examples serve as tests. This release adds no general filtration or `split` API, runtime, session storage, access control, data connectors, method selector, certificate file format or Python SDK. Searching for the weakest market assumptions is out of scope. Create directories only when they contain implementation files.

## 5. Second release plan

**Release goal.** An independent reviewer can check a paired comparison of two methods against a proposition the reviewer wrote. The core `Lakatos.Certified` does not change.

### The method

Two methods run on the same `n` tasks. The smaller absolute error wins a task. The reviewer fixes `n` and a win threshold `k` in advance, with `n < 2 * k`. The analyst may ask any number of times whether two tasks had the same winner, then tests one direction once. That direction is supported if it won at least `k` tasks.

Under the null hypothesis there are no ties and the `2 ^ n` win-loss records are equally likely. For every analyst,

\[
\Pr(\mathrm{falseSupport})\le\frac{T(n,k)}{2^n},
\qquad
T(n,k)=\sum_{j=k}^{n}\binom{n}{j}.
\]

Swapping every winner leaves all hints unchanged, so the analyst tests the same direction on a record and on its swap. A majority threshold can support that direction on at most one of the two. The proof counts `T` by Pascal's recurrence and does not enumerate the records.

For `n = 8` and `k = 7` the bound is 9/256, within 5%. If everything else is fixed but the direction with more wins is chosen after seeing the outcomes, the probability is 18/256. Neither number covers a search over models or tasks. With `n = k = 5` the method is the `guarded` protocol of the first release.

### Modules

Methods hold reusable protocols and theorems. Examples may import methods, and methods must not import examples. `import Lakatos` still provides only the core.

| Module | Contents |
|---|---|
| `Lakatos.Methods.Histories` | `histories`, moved from the examples, and counting lemmas |
| `Lakatos.Methods.Interaction` | Queries, replies, protocols, analysts and replay, moved from the `Interactive` example. The acceptance rule becomes a field of the protocol. |
| `Lakatos.Methods.PairedComparison` | The method above and its bound for all `n` and `k` |

### The reviewer's file

The reviewer keeps a Lean file that states the expected `Certified G M H R` in full, including the protocol parameters and the record, and imports trusted definitions. It fixes the allowed axioms in the way `Audit.lean` does. A submitted proof must have exactly that type.

The record holds `n` pairs of absolute errors as natural numbers in one unit. Replay computes each winner. A tie or a wrong number of pairs makes the whole record invalid. Dropping or replacing pairs is not allowed.

### External assumptions

- The source, pairing and unit of the errors, and the independence of the tasks.
- The methods, tasks, `n`, `k` and reporting rule were fixed before anyone choosing them saw related results.
- The analyst chose the direction using only permitted replies. An analyst who saw the raw errors knows every winner, so the bound cannot be cited directly.

Replay cannot establish what an analyst had already seen.

### Steps

1. Move the shared definitions into `Lakatos.Methods`. Preserve the first release's guarantees for its original protocols, all of which require a sweep. State that assumption explicitly in results such as `sixSimultaneous`, which fail for a lower threshold. All first-release checks must still pass.
2. Prove the bound for all `n` and `k`, and add it to `Audit.lean`.
3. Add a small made-up record, labeled as such, with its certificate and the reviewer's file. `bash check.sh` must accept the certificate. It must reject a goal that is always true, a different protocol, a changed reply, a tie and a wrong number of pairs.

**Scope limit.** This release includes no real measurements, because a made-up record is enough to test the checker. It adds no certificate file format, service, data connector, or claim about mean error or confidence intervals.
