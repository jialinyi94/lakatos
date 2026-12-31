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

| Path | Contents |
|---|---|
| [`Lakatos/Core.lean`](Lakatos/Core.lean) | The certificate type `Lakatos.Certified` and an executable check. |
| [`Lakatos/Interaction/`](Lakatos/Interaction) | Protocols, analysts who choose each query after seeing earlier replies, and replay. Works with any data, query and reply types. |
| [`LakatosTest/`](LakatosTest) | Tests, including the example above and the list of theorems that `check.sh` requires. |
| [`docs/design.md`](docs/design.md) | Design, definitions and scope. |

Lakatos is a kernel. It contains no statistical methods. Those belong in separate libraries built on it.

The repository is a Lake package with no external dependencies. In a project that requires it, `import Lakatos` provides the library without the tests.

## What a certificate does not show

Lakatos checks the reasoning from a record to a claim. It cannot tell whether the data were collected honestly, whether the trials were really independent, or whether other attempts were left out of the record. A reviewer must establish those separately, and must also choose the guarantee and protocol to check against.

Lakatos has no certificate file format or data connectors.

## License

[Apache-2.0](LICENSE)
