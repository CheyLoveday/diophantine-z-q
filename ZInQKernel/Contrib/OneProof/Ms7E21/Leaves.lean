import ZInQKernel.Contrib.OneProof.Ms7E21.Arith
import ZInQKernel.Contrib.OneProof.Ms7E19.Leaves

/-!
# Waldspurger's nonvanishing theorem in the curve vocabulary

Waldspurger, *Sur les valeurs de certaines fonctions L automorphes en leur centre de symétrie*,
Compositio Math. 54 (1985), 173–242, **Théorème 5** (recalled on p. 236, inside the proof of
Lemme 16): "Soient `π ∈ A₀(GL₂)`, `V` un ensemble fini de places de `F`. Supposons `π` de caractère
central trivial, `ε(π, 1/2) = 1`. Alors il existe un caractère quadratique `χ` de `𝐀^×/F^×` tel que
(1) pour toute place `v ∈ V`, `χ_v = 1`, (2) `L(π ⊗ χ, 1/2) ≠ 0`." The character `χ` may be
trivial ("quadratique" is inclusive in the paper).

This file states the printed theorem at `F = ℚ` for the automorphic representation of a modular
elliptic curve, in the curve vocabulary of the tree, with `V = S ∪ {∞}`:

* `WaldspurgerW` (PRINT, curve form, `χ = 1` allowed): for a modular elliptic curve `A/ℚ` of root
  number `+1` and a finite set `S` of primes, either `L(A, 1) ≠ 0` (the case `χ = 1`), or some
  fundamental discriminant `D > 0` (`χ_∞ = 1`) has every prime of `S` split in `ℚ(√D)`
  (`χ_p = 1`) and `L(A^{(D)}, 1) ≠ 0`.
* `WaldspurgerWNontrivial`: the same with `χ ≠ 1` (the stronger form used on p. 238 of the paper).

The passage from the automorphic statement to `WaldspurgerW` is the dictionary between weight-`2`
newforms and automorphic representations of `GL₂(𝐀_ℚ)`; its steps are isolated as exact named
statements in `Dictionary.lean`, and `WaldspurgerW` is PROVED from them there
(`waldspurgerW_of_dictionary`).

Printed forms are hypotheses here, never proved.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E21

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing

/-- **Waldspurger, Théorème 5, curve form, with `χ = 1` allowed** (PRINT; Compositio Math. 54
(1985), p. 236, citing the paper's reference [W2] théorème 4). For a modular elliptic curve `A/ℚ`
of root number `+1` (so its automorphic representation has trivial central character and
`ε(π, 1/2) = 1`) and a finite set `S` of primes, applied with `V = S ∪ {∞}`: either the quadratic
character is trivial and `L(A, 1) ≠ 0`, or it is `χ_D` for a fundamental discriminant `D`, with
`D > 0` (`χ_∞ = 1`), every `p ∈ S` split in `ℚ(√D)` (`χ_p = 1`), and `L(A^{(D)}, 1) ≠ 0`. -/
def WaldspurgerW : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → IsModular A → RootNumber A 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      CentralNonzero A ∨
        ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < D ∧ (∀ p ∈ S, SplitsIn D p) ∧
          CentralNonzero (qtwist A D)

/-- **Waldspurger's theorem with `χ ≠ 1`**: `WaldspurgerW` without its trivial alternative (the
form "on peut choisir un caractère `μ` tel que `μ ≠ 1`, …" used on p. 238 of the paper). -/
def WaldspurgerWNontrivial : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → IsModular A → RootNumber A 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < D ∧ (∀ p ∈ S, SplitsIn D p) ∧
        CentralNonzero (qtwist A D)

/-- The nontrivial form implies the printed form (PROVED). -/
theorem waldspurgerW_of_nontrivial (h : WaldspurgerWNontrivial) : WaldspurgerW :=
  fun A hA hM hw S hS => Or.inr (h A hA hM hw S hS)

end ZInQ.Manuscript.RC.Ms7E21
