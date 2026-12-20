# Strict rise records in OEIS A357604

**English** · [日本語](README.ja.md) · [한국어](README.ko.md) · [Lean theorem](A357604.lean#L644) · [Verification log](verification.txt) · [GitHub Actions](https://github.com/ritsu-works/a357604-lean/actions/workflows/verify.yml)

At which indices does the increase in [A357604](https://oeis.org/A357604) exceed every earlier increase? This Lean 4 proof characterizes **all positive record positions** as the positive nonprime Mersenne numbers in [A135972](https://oeis.org/A135972).

## The theorem

Let $a(n)$ count the integers $1 \le k \le n$ for which $\lfloor n/k \rfloor$ is a positive power of a prime. Each denominator counts separately. Set $\Delta(n)=a(n+1)-a(n)$, using signed differences.

For every $n \ge 1$, [`Upward.A357604_upward`](A357604.lean#L644) proves

$$
\big(\forall i,\ 1\le i \lt n \implies \Delta(i) \lt \Delta(n)\big)
\iff
\big(\exists j\ge 1,\ n=2^j-1\big)\ \land\ n\text{ is not prime}.
$$

The first index qualifies automatically. Ties do not set records. For example, the jump at $n=3$ ties the one at $n=1$. The next strict record occurs at $n=15$, where the count rises from 6 to 8.

| First five record positions | 1 | 15 | 63 | 255 | 511 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Increase | 1 | 2 | 3 | 4 | 5 |

## How the proof works

Write $J(N)=a(N)-a(N-1)$, so $\Delta(n)=J(n+1)$. The shift by one places the candidate maxima at powers of two.

1. [`jump_eq`](A357604.lean#L69) rewrites the change as a sum over divisors of $N$. Only denominators dividing $N$ can change their quotient. A divisor contributes a gain if it is a prime power and a loss if its predecessor is a prime power.
2. [`dyadic_max`](A357604.lean#L539) proves that $J(N) \le J(2^k)$ whenever $2^k \le N \lt 2^{k+1}$. Thus an interior point can tie the left endpoint but cannot set a strict record.
3. [`F_step`](A357604.lean#L456) proves that $J(2^j)-J(2^{j-1})$ is zero when $2^j-1$ is prime and one otherwise. This identifies precisely which left endpoints set records.

The final theorem uses the [direct count](A357604.lean#L625). The proof covers every positive index and reads no sequence data.

## Reproduce the check

Use Bash, Git and [elan](https://github.com/leanprover/elan). From the repository root run

```bash
bash check.sh
```

On each push or pull request, GitHub Actions checks the files listed in `SHA256SUMS` and runs `bash check.sh` on a fresh Ubuntu runner.

The first run needs network access for Lean 4.19.0, Mathlib v4.19.0 and its dependencies. If the matching Lean and compiled Mathlib are already configured on `PATH` and `LEAN_PATH`, run `bash check.sh --env`.

[Replay.lean](Replay.lean) starts a new Lean process, imports the prerequisites and replays the compiled declarations using Lean's kernel. It rejects added axioms and checks the theorem's dependencies against `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) used preinstalled dependencies and replayed 134 declarations. Both checks use the same Lean kernel.

## Prior work and scope

- Thomas Scheuerle's October 2022 [OEIS comment](https://oeis.org/A357604) proposed the forward implication. This repository also proves the converse. The separate conjecture about record drops was [refuted by Chihiro-g](https://github.com/lefttosolve2/open-math-agents/pull/40550).
- A [December 3, 2026 note](https://github.com/globalskymail-ctrl/oeis-proofs/blob/178478394ac490ede9f9ebc64e6fd4967498c14d/proofs/A350000-A359999/A357604.pdf) gives a divisor identity, the jumps at powers of two and an asymptotic estimate for the running maximum. It leaves the full classification open.
- On December 17, 2026, [Chihiro-g reported a locally checked Lean proof of the same equivalence](https://github.com/lefttosolve2/open-math-agents/issues/307204). The [December 19 proposal](https://github.com/lefttosolve2/open-math-agents/pull/321649) requests a separate catalogue entry for this result.

This repository presents an independent, AI-assisted formalization developed with ChatGPT. It makes no claim of priority, peer review or acceptance by Left to Solve.
