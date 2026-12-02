import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Shimura's rational basis of integral-weight cusp forms (Theorem 3.52)

G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
Japan 11 (1971; reprinted 1994), Theorem 3.52, rational-basis half: for a group `Γ` with
`Γ₁(N) ⊂ Γ ⊂ Γ₀(N)` and an integral weight `k ≥ 2`, the space `S_k(Γ)` has a basis consisting of
cusp forms whose Fourier coefficients at `∞` are rational integers.

`Shimura71Thm352` states exactly this half, as a spanning statement (a basis is in particular a
spanning set, and a spanning set of a finite-dimensional space contains a basis). It says nothing
about diamond operators or about the action of `Aut(ℂ)` on characters.

Kind: textbook input. The numbering and content are confirmed by independent citations; the
statement has not been read in a lawful copy of the book.

Reading steps: (i) Mathlib's `CuspForm (Γ.map (mapGL ℝ)) k` is Shimura's `S_k(Γ)` (holomorphic,
weight-`k` slash invariance under `Γ` with the factor `(cz + d)^{-k}`, vanishing at every cusp);
(ii) the 1971 printing and the 1994 reprint carry the same numbering; (iii) the expansion at `∞`
is in `q = e^{2πiz}`, the width of `∞` being `1` because `Γ` contains `T = (1 1; 0 1)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- **Shimura, *Introduction*, Theorem 3.52 (rational-basis half).** For `N > 0`, a subgroup
`Γ` of `SL₂(ℤ)` with `Γ₁(N) ≤ Γ ≤ Γ₀(N)` and an integer weight `k ≥ 2`, the complex space of cusp
forms of weight `k` on `Γ` is spanned by the cusp forms whose `q`-expansion coefficients at `∞`
(width `1`) are all rational integers. -/
def Shimura71Thm352 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (Γ : Subgroup SL(2, ℤ)), Gamma1 N ≤ Γ → Γ ≤ Gamma0 N →
    ∀ k : ℤ, 2 ≤ k →
      Submodule.span ℂ {f : CuspForm (Γ.map (mapGL ℝ)) k |
        ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)} = ⊤

end ZInQ.Manuscript.RC.AppE.IW
