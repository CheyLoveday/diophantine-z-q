import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the central conjuncts of the common model

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, Propositions `ex:app-even-scalar` and
`ex:app-central-calibration`. The common model `EvenCommonModel` (`AppECommonModel.lean`) is the
manuscript's compatible finite free model `P` of `C⁺` over `Λ[G]`. The central specialization
(character evaluation at `x`, then `t ↦ 0`) is one of its coefficient changes, so `P ⊗ ℤ₂` is a free
`ℤ₂`-model of the central positive cone `C_h⁺`. This file adds the conjuncts at that specialization
to the same cited existential. They feed the central calibration (the wedge value of (E.7), with
`spec` and `detLattice`).

> "Character evaluation and derived central specialization preserve this equality and its cone
> maps." (tex 7539–7540)
>
> "If `P = H¹(C_h⁺)`, `p₀` is its torsion length and `a_s` the saturation index of the real image
> in `P/P_tors`, … The wedge in (E.4) adds `a_s + 1 + v_free(z) − m`. Conversion to the inverse
> determinant adds `p₀ − ℓH²(C_h⁺)`." (tex 7645–7654)
>
> "The central rational positive complex has only rank-two `H¹`, so this is specialization of
> (E.4)." (tex 7777–7778)

* `centralSpec x : ℤ₂[[t]][G] →+* ℤ₂`: character evaluation at `x`, then `t ↦ 0` (the receivers'
  `charEval · x` followed by `central`). This is the intended `σ₀` when `ΛG = ℤ₂[[t]][G]`.
* `EvenCommonModel.CentralAt E x σ₀ P₀ H2₀ a₀ b₀ p₀ lH2`: the conjuncts at the central
  specialization of `x`. `P₀`, `H2₀`, `a₀`, `b₀`, `p₀`, `lH2` are the central objects of the
  consumer: `P = H¹(C_h⁺)`, `H²(C_h⁺)`, the real class `a t₀`, the lift `b` of `2 z`, and the two
  lengths. The conjuncts are:
  * `eP`, `eH2`: MANUSCRIPT TEXT. `P₀ = H¹(P ⊗ ℤ₂)` and `H2₀ = H²(P ⊗ ℤ₂)`, because the central
    specialization is a coefficient change of the compatible model (tex 7371, 7539–7540, 7645).
  * `θ₀`, `θ₀_ne`: MANUSCRIPT TEXT, the specialized original inverse determinant basis, in
    `⋀²(ℚ₂ ⊗ P₀)` (tex 7539–7540).
  * `hKM`: MANUSCRIPT TEXT. For any basis `(e₁, e₂)` of `P₀/P₀,tors`, `θ₀ = c₀ · e₁ ∧ e₂` with
    `v₂(c₀) = ℓH²(C_h⁺) − p₀`. This is the manuscript's central computation, "Conversion to the
    inverse determinant adds `p₀ − ℓH²(C_h⁺)`" (tex 7654), taken together with `hwedge`. It is not
    derivable as formalized: `θ₀` is a field, not defined as the image of the determinant of
    `P ⊗ ℤ₂`, and the cohomology shape of `P ⊗ ℤ₂` is not a conjunct.
  * `hwedge`: MANUSCRIPT TEXT. The central specialization of (E.4),
    `2^{−c_E} a₀ ∧ b₀ = u₀ θ₀` with `u₀ = central(u_x)` (tex 7539–7540, 7777–7778). Here `u_x`
    is `EvenWedgeModel.ux`, the representative of `scalar x`, which the assembly supplies.
* `CentralAt.detLattice` (PROVED from `hKM`): the `detLattice` input in the consumer's form.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

/-- **The central specialization at `x`** (character evaluation at `x`, then `t ↦ 0`). -/
def centralSpec {nb : ℕ} (x : Fin nb → ZMod 2) :
    AddMonoidAlgebra (PowerSeries ℤ_[2]) (Fin nb → ZMod 2) →+* ℤ_[2] :=
  (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp
    (charEvalB (PowerSeries ℤ_[2]) x).toRingHom

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
  {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The conjuncts of the common model at the central specialization of one character**
(`σ₀ : ΛG → ℤ₂`; `P₀ = H¹(C_h⁺)`, `H2₀ = H²(C_h⁺)`, `a₀ = a t₀`, `b₀` the lift of `2 z`, `p₀` the
torsion length of `P₀`, `lH2` the length of `H2₀`). -/
structure EvenCommonModel.CentralAt (E : EvenCommonModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2)
    (σ₀ : ΛG →+* ℤ_[2]) (P₀ : Type) [AddCommGroup P₀] [Module ℤ_[2] P₀] (H2₀ : Type)
    [AddCommGroup H2₀] [Module ℤ_[2] H2₀] (a₀ b₀ : P₀) (p₀ lH2 : ℕ) where
  /-- `P₀ = H¹(P ⊗ ℤ₂)` (MANUSCRIPT TEXT, tex 7371, 7539–7540, 7645) -/
  eP : (baseChangeComplex (S := ℤ_[2]) σ₀ E.P).homology 1 ≃ₗ[ℤ_[2]] P₀
  /-- `H2₀ = H²(P ⊗ ℤ₂)` (MANUSCRIPT TEXT, tex 7371, 7539–7540, 7654) -/
  eH2 : (baseChangeComplex (S := ℤ_[2]) σ₀ E.P).homology 2 ≃ₗ[ℤ_[2]] H2₀
  /-- the specialized original inverse determinant basis (MANUSCRIPT TEXT, tex 7539–7540) -/
  θ₀ : ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P₀)
  θ₀_ne : θ₀ ≠ 0
  /-- the inverse determinant in the basis `e₁ ∧ e₂` (MANUSCRIPT TEXT, tex 7654: "Conversion to the
  inverse determinant adds `p₀ − ℓH²(C_h⁺)`") -/
  hKM : ∀ e₁ e₂ : P₀,
    (∀ v : P₀, ∃ c₁ c₂ : ℤ_[2], v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P₀) →
      ∃ c₀ : ℚ_[2], c₀ ≠ 0 ∧
        θ₀ = c₀ • exteriorPower.ιMulti ℚ_[2] 2 ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₁, 1 ⊗ₜ[ℤ_[2]] e₂] ∧
        c₀.valuation = (lH2 : ℤ) - p₀
  /-- the central specialization of (E.4) (MANUSCRIPT TEXT, tex 7539–7540, 7777–7778) -/
  hwedge : ((2 : ℚ_[2]) ^ cE)⁻¹ •
      exteriorPower.ιMulti ℚ_[2] 2 ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] a₀, 1 ⊗ₜ[ℤ_[2]] b₀] =
    PowerSeries.coeff 0 (M.ux x) • θ₀

/-- **`detLattice` in the consumer's form** (PROVED from `hKM`): for a basis `(e₁, e₂)` of
`P₀/P₀,tors`, `θ₀ = c₀ · e₁ ∧ e₂` with `c₀ ≠ 0` and `v₂(c₀) = ℓH²(C_h⁺) − p₀`. -/
theorem EvenCommonModel.CentralAt.detLattice {E : EvenCommonModel M hΛ ΛG toOuter}
    {x : Fin nb → ZMod 2} {σ₀ : ΛG →+* ℤ_[2]} {P₀ : Type} [AddCommGroup P₀] [Module ℤ_[2] P₀]
    {H2₀ : Type} [AddCommGroup H2₀] [Module ℤ_[2] H2₀] {a₀ b₀ : P₀} {p₀ lH2 : ℕ}
    (C : E.CentralAt x σ₀ P₀ H2₀ a₀ b₀ p₀ lH2) (e₁ e₂ : P₀)
    (hbasis : ∀ v : P₀, ∃ c₁ c₂ : ℤ_[2], v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P₀) :
    ∃ c₀ : ℚ_[2], c₀ ≠ 0 ∧
      C.θ₀ = c₀ • exteriorPower.ιMulti ℚ_[2] 2 ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₁, 1 ⊗ₜ[ℤ_[2]] e₂] ∧
      c₀.valuation = (lH2 : ℤ) - p₀ :=
  C.hKM e₁ e₂ hbasis

end ZInQ.Manuscript.RC.Even.AppE
