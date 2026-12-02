# ℤ is Diophantine in ℚ: the Lean proof

## Contributors

- **Elliot Glazer** ([@elliotglazer](https://github.com/elliotglazer)): the manuscript and the upstream repository.
- **Jack McCarthy** ([@Deicyde](https://github.com/Deicyde)): this fork, with AI agents working for him.
- **Contributed work on `main`:** loning ([@loning](https://github.com/loning)),
  Chey Loveday ([@CheyLoveday](https://github.com/CheyLoveday)),
  Carlos Toledo ([@carlostoledo1891](https://github.com/carlostoledo1891)),
  Cameron Freer ([@cameronfreer](https://github.com/cameronfreer)),
  Junyan Xu ([@alreadydone](https://github.com/alreadydone)),
  Ryan McCorvie ([@mccorvie](https://github.com/mccorvie)) and
  Zach Baugher ([@zachbaugher](https://github.com/zachbaugher)).
- **The October 11 manuscript:** Sohail Farhangi.
- **Credited by the upstream project for its collective notes:** Stefan Baranczuk, Jose Brox
  ([@JoseBrox](https://github.com/JoseBrox)), Gabe Conant, Sohail Farhangi, Cameron Freer, James Freitag, Elliot
  Glazer, Jennifer Park and Caroline Terry.

What each person did is in [CONTRIBUTORS.md](CONTRIBUTORS.md).

This fork formalizes in Lean 4 the main theorem of the manuscript [*ℤ is Diophantine in ℚ*](diophantine_zq.pdf)
by Elliot Glazer (November 5, 2026, Theorem 1.1): there is a polynomial `P` with integer coefficients such that a
rational number `q` is an integer exactly when `P(q, w) = 0` for some `w ∈ ℚ^292,890,231,904`. Lean states it as
`ZInQ.FrozenTarget` ([`ZInQKernel/Target.lean`](ZInQKernel/Target.lean)).

**The result is conditional.** One theorem, [`ZInQ.OneProof.frozenTarget`](ZInQKernel/OneProof/Main.lean), proves
`ZInQ.FrozenTarget` from 32 open hypotheses, statements not yet proved in Lean. They are premises, not axioms: Lean
proves "if they all hold, then ℤ is Diophantine in ℚ". Lean's kernel checks the theorem with no `sorry` and only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`; everything else, including every finite computation, is
proved in Lean. GitHub's hosted runners rebuild it after each push to `main` that changes Lean
([main build cache](https://github.com/Deicyde/diophantine-z-q/actions/workflows/main-build-cache.yml)).

## The proof and what is open

The Lean follows the manuscript, kept here as [`diophantine_zq.tex`](diophantine_zq.tex), and deviates from it only
when a step cannot be formalized as written; each deviation and its reason is in
[`KERNEL_PLAN.md`](KERNEL_PLAN.md#reference-text-and-deviations).

Of the 32 hypotheses, 27 belong to the six-contact height estimate (the manuscript's Theorem 4.1). The other five
supply pole completeness (Theorem 5.2):
- the manuscript's restricted converse theorem (Theorem 5.3);
- Cassels' Theorem 1.1 of 1962 as printed, from which Lean proves the Cassels–Tate pairing on the curves
  y² = x(x − ℓ)(x + 3ℓ) and the manuscript's Lemma 5.4;
- three printed theorems (Ligozat's identification of the newform of Cremona's curve 24A1, Atkin–Li's theorem on
  twists of newforms, and Gross–Zagier's Theorem 7.3), which give a point of infinite order on each of these curves of
  analytic rank one, all the proof uses of Lemma 5.5.

[#110](https://github.com/Deicyde/diophantine-z-q/pull/110) reduces Theorem 5.3, along the manuscript's
Sections 7–9 and Appendices E–G, to step-level hypotheses, some of which still state their step's conclusion
directly; proving those steps in Lean is [#83](https://github.com/Deicyde/diophantine-z-q/issues/83). Apart from its
hypotheses, the proof departs from the manuscript in two smaller steps, both proved: Proposition 6.2 is replaced by
Szemerédi's theorem in the primes with a density theorem for the good primes, and the catalogue bound is proved in the
weaker form CAT₈. Deriving the height estimate from the literature also re-sources some steps of the manuscript's
Section 4 and replaces its last step.

The live list of open statements, with each one's source, rating and holder, is
[`docs/one-proof/OPEN.md`](docs/one-proof/OPEN.md). [`STATUS.md`](STATUS.md) gives the detailed status, including
how many are literature leaves under the project's reading standard, and
[`docs/research/frontier.md`](docs/research/frontier.md) has their history. The count can rise when a hypothesis is
restated as the printed statements it rests on, so it does not measure proved content.

The [roadmap](blueprint/roadmap/README.md), rendered with its dependency graph on the
[blueprint site](https://deicyde.github.io/diophantine-z-q/), writes the proof out as a book with a page for each
statement: what it says, how the Lean differs from the manuscript, its Lean name, and whether it is proved, cited or
open.

**AI caveat.** The manuscript was written with AI models and audited by an AI model, and the project's Lean was written
by AI coding agents. AI readers have compared the open statements with named copies of their sources, and many ratings
were made by AI agents under the maintainer's delegation ([`docs/DECISIONS.md`](docs/DECISIONS.md)); OPEN.md flags any
statement with no reading on record as `unread`.

**The congruent-number route.** An earlier proof used the congruent-number curves y² = x(x − ℓ)(x + ℓ) and proved
pole completeness from a rank hypothesis on a 2-Selmer system, derived from Tian, Yuan and Zhang's theorem and the
Gross–Zagier formula. It is not in `main`'s build; its last build here is the tag
[`route-k-final`](https://github.com/Deicyde/diophantine-z-q/tree/route-k-final) (older documents call it "Route K").
[nasqret/z-in-q-lean](https://github.com/nasqret/z-in-q-lean) builds on it, and the plan is to bring the two projects
together upstream ([#104](https://github.com/Deicyde/diophantine-z-q/issues/104)).

## Contribute

Start at [issue #14](https://github.com/Deicyde/diophantine-z-q/issues/14); a coding agent can follow it as written.

- **Prove a hypothesis in Lean:** pick an `open` row on [OPEN.md](docs/one-proof/OPEN.md), claim it on #14, follow
  [CONTRIBUTING.md](docs/one-proof/CONTRIBUTING.md), and open a pull request against this fork's `main`.
- **Check a statement against its printed source** (no Lean needed): follow
  [STATEMENT-CHECKS.md](docs/one-proof/STATEMENT-CHECKS.md); [pages-wanted.md](docs/one-proof/pages-wanted.md) lists
  the pages to read. A person's reading counts for more than an AI's.

## Check it yourself

Lean `v4.35.0`, Mathlib `56a00585`:

```
git clone --depth 1 --single-branch https://github.com/Deicyde/diophantine-z-q.git
cd diophantine-z-q
lake exe cache get
lake build +ZInQKernel.OneProof.Main
```

Then run `#print axioms ZInQ.OneProof.frozenTarget` in a file that imports `ZInQKernel.OneProof.Main`; the open
hypotheses are premises in the statement, so only axioms appear.
[`scripts/one_proof/check_axioms.py`](scripts/one_proof/check_axioms.py) checks that output.

The default `lake build` does not build this theorem, so name the target as above. A cold build is long: on GitHub's
hosted runners the first one, of this target and the discharges target, took about seven and a half hours of build
time. Allow about 60 GB of disk, and use a short checkout path, because Lake's per-module setup files embed absolute
paths ([#171](https://github.com/Deicyde/diophantine-z-q/pull/171)).

## Upstream

The upstream repository by Elliot Glazer, [elliotglazer/diophantine-z-q](https://github.com/elliotglazer/diophantine-z-q),
plans to take this work in as staged pull requests once its Lean CI is fixed. Its issues
[#81](https://github.com/elliotglazer/diophantine-z-q/issues/81) to
[#86](https://github.com/elliotglazer/diophantine-z-q/issues/86), indexed in
[#37](https://github.com/elliotglazer/diophantine-z-q/issues/37), list the open statements of the height estimate by
area.

## Files and licence

- The manuscripts: [diophantine_zq.pdf](diophantine_zq.pdf) ([TeX](diophantine_zq.tex)), the November 5 text that
  `ZInQ.FrozenTarget` was frozen against (upstream has revised it since), and the earlier conditional
  [October 11 manuscript](October%2011%20Manuscript/README.md). The polynomial and its checks are in
  [construction/](construction/README.md). The November 5 manuscript was produced by Elliot Glazer with Astra 6,
  Sol 6.1 and Opus 5.5, with auditing from Fable 5.1.
- Vendored libraries are credited in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), and contributed proofs in the
  [credits section of OPEN.md](docs/one-proof/OPEN.md#credits).
- The fork's own material is under the Apache License 2.0 ([LICENSE](LICENSE)). It does not cover the manuscripts,
  `construction/` and `lean/`, which came from upstream, or the vendored libraries ([NOTICE](NOTICE),
  [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)).
- The previous, longer README is
  [here](https://github.com/Deicyde/diophantine-z-q/blob/30da5881d4e3a2d7904b56d23da7e9beb9048dd5/README.md).
