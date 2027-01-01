# Checking the geometric sampler against SampCert

The runtime counts consecutive successful blocks of independent uniform bytes. A block succeeds when all its bytes are below the cutoff. The success probability for d bytes is (cutoff / 256) raised to the power d.

[Bridge.lean](Bridge.lean) imports SampCert's `BernoulliSample_apply_true`, `BernoulliSample_apply_false` and `probGeometric_apply`. It proves that the probability of every count k equals the probability assigned to k + 1 by SampCert. Its counter includes the terminating trial. The local count omits it. The check rejects axioms outside the same three allowed by the Lakatos audit.

Run the following from the Lakatos root after `bash check.sh`. Supply a clone that contains [the pinned upstream revision](https://github.com/leanprover/SampCert/tree/e85bd645ac21fd2a533bc77ce53d8962fece851a).

~~~sh
upstream=$(mktemp -d)
git clone https://github.com/leanprover/SampCert.git "$upstream"
bash integrations/SampCert/check.sh "$upstream"
~~~

The script reads a Git archive of that revision, compiles only the 16 modules needed by the two samplers with the Lakatos toolchain and checks the bridge. The upstream project targets Lean 4.33.1. The imported modules also compile with Lean 4.32.2, with some upstream linter warnings. The script does not use the upstream native runtime or modify the supplied checkout.

The standard build uses the [direct proof from uniform bytes](../../Lakatos/Privacy/ByteSampler.lean). The optional check compares the laws. Neither check verifies the operating system's random source, the file system, or the compiled I/O loop.
