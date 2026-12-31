# Lakatos

Lakatos makes statistical claims from empirical research machine-checkable. It is built on [Lean 4](https://lean-lang.org/).

A certificate for a reported result contains two proofs:

- **Validity.** The whole research procedure meets the promised guarantee, such as a false alarm rate of at most 5%. This covers feedback, retries, early stopping and the choice of what to report.
- **Replay.** Running that same procedure on the supplied record gives exactly the reported result.

Both are needed. Suppose two researchers each compare instruments A and B in five independent trials with no ties, and A wins all five. Under the null hypothesis, each instrument is equally likely to win each trial.

- The first researcher committed in advance to reporting support only if A won all five. The chance of a false alarm is 1/32, within a 5% limit.
- The second would have reported whichever instrument won all five. The chance is 2/32, which breaks the limit.

Their reports look identical, but only the first can be certified.

## Run the checks

Install [elan](https://github.com/leanprover/elan), the Lean version manager. Then, from the root of a checkout:

~~~sh
bash check.sh
~~~

The first run downloads the Lean version named in `lean-toolchain`. The script checks every proof, prints the axioms used by each theorem on the acceptance list and replays a sample interaction. It ends with `All checks passed.` It fails if a proof is unfinished, or if a listed theorem is missing or uses an axiom other than Lean's three standard ones.

## What is here

| File | Contents |
|---|---|
| [`Lakatos/Certificate.lean`](Lakatos/Certificate.lean) | The core: the certificate type `Lakatos.Certified`. |
| [`Lakatos/Methods/`](Lakatos/Methods) | Reusable protocols, analysts and replay, and an error bound for comparing two methods on any number of paired tasks. |
| [`Lakatos/Examples/FivePairs.lean`](Lakatos/Examples/FivePairs.lean) | The five-trial example above, with its counterexamples. |
| [`Lakatos/Examples/Interactive.lean`](Lakatos/Examples/Interactive.lean) | An analyst who chooses each question after seeing earlier replies. Proves which protocols keep the 5% limit for every such analyst, and which do not. |
| [`Lakatos/Examples/PairedComparison.lean`](Lakatos/Examples/PairedComparison.lean) | The error bound applied to 8 and 100 tasks. |
| [`Audit.lean`](Audit.lean) | The acceptance list: the theorems that must be present and the axioms they may use. |
| [`docs/design.md`](docs/design.md) | Design, definitions and the first release plan. |

The repository is also a Lake package with no external dependencies. In a project that requires it, `import Lakatos` provides the core. Import an example by its own name, such as `import Lakatos.Examples.FivePairs`.

## What a certificate does not show

Lakatos checks the reasoning from a record to a claim. It cannot tell whether the data were collected honestly, whether the trials were really independent, or whether other attempts were left out of the record. A reviewer must establish those separately, and must also choose the guarantee and protocol to check against.

It currently covers comparisons with two equally likely outcomes per trial under the null hypothesis. It has no certificate file format or data connectors.

## License

[Apache-2.0](LICENSE)
