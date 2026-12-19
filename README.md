# Periodic Restricted Lie Algebras and Jacobson’s Commutativity Problem

**Zeyu Hao and Liangyun Chen**  
School of Mathematics and Statistics, Northeast Normal University

[Read the paper](Jacobson_Periodicity.pdf) · [LaTeX source](Jacobson_Periodicity.tex) · [Download the Lean project](Jacobson_Lean.zip?raw=true)

## Main result

In 1962, Jacobson conjectured that every periodic restricted Lie algebra is abelian. We completely resolve the conjecture in the negative.

**Theorem 1.1.** For every prime $p$, there exists a countably infinite-dimensional restricted Lie algebra $L$ over $\mathbb{F}_p$ generated as a restricted Lie algebra by two elements $X,Y$ such that

$$
[X,Y]\ne 0, \qquad
\forall x\in L\ \exists n(x)\ge 1 \quad P^{n(x)}(x)=x.
$$

Here $P(x)=x^{[p]}$ and $P^n$ denotes the $n$-fold iterate of $P$. The period may depend on the element. We can choose $L$ so that zero is the only fixed point of $P$.

## Check the proof in Lean

Download and extract the Lean archive. With Lean 4.16.0 and Python 3.9 or later installed, run

```sh
cd Jacobson_Lean
python3 -u verify.py > verification.log
```

The checker unpacks the original sources, builds all 2,871 mathematical modules, replays the proof declarations in a fresh Lean environment, and checks the supplemental proofs. It requires only Lean’s standard library. A successful run exits with status zero and ends with `PASS. Independent checks completed.`

## Reading the formalization

- [Theorem11.lean](Theorem11.lean) states the main result for every natural prime.
- [Witness.lean](Witness.lean) expands the operations and identities in characteristic two and for all primes. Both theorem statements use only standard-library constants.
- In the archive, `supplement/Textbook.lean` states the restricted Lie algebra axioms with an explicit scalar action. The theorem `Independent.exact_iff_scale` in `supplement/Bridge.lean` proves equivalence with the original formulation over the prime field.
- The original source archive, the supporting modules, and the build and replay logs are included in the download. The Lean files displayed here are entry points and require the other modules in the archive.

The formalization verifies Theorem 1.1. The proofs use only `propext`, `Classical.choice`, and `Quot.sound` as axioms.
