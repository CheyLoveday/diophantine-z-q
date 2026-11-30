import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterFromModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEFreeModel

/-!
# Theorem 5.3, Lane RC11-even: the outer model from any bounded finite free model

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E (tex 7498–7507), derives (E.3),
`C⁺ ⊗ B ≃ B²[−1]`, from a finite free `B`-model and the residual dimensions. The minimal-model
form (`EvenOuterModel.ofMinimalModel`) needs the model to be minimal. This file uses
`freeModel_homology_two` instead, which holds for every bounded complex `P` of finite free modules
over a local ring whose residual cohomology has dimensions `0, 2, 0`.

* `FreeModelData B` collects these hypotheses: the model `P`, boundedness, the residual dimensions
  over the residue field, and a quasi-isomorphism `g : P → C` to the modelled complex
  `C = C⁺ ⊗ B`.
* `FreeModelData.homology_free` shows that `H¹(C)` is free of rank two (PROVED).
* `EvenOuterModel.ofFreeModel` gives the outer model at `B = 𝒪₀[G]`, and `outer_of_freeModel`
  gives the receivers' field `outer` (PROVED from the labelled data).

LABELLED INPUTS (Galois side or manuscript):
* existence of a bounded finite free model of `C⁺ ⊗ 𝒪₀[G]` (tex 7388–7397);
* the residual dimensions (tex 7487–7500);
* the classes `a_B`, `b_B` and `θ_B = t₀ ∧ t₁`;
* the character-by-character base change `φ x`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE CategoryTheory

attribute [local instance] Nat.fact_prime_two

/-- **The hypotheses of (E.3) for a bounded finite free model** over a local ring `B` (LABELLED
INPUTS when `B = 𝒪₀[G]`; tex 7388–7397, 7487–7507). -/
structure FreeModelData (B : Type u) [CommRing B] [IsLocalRing B] where
  /-- the bounded finite free model -/
  P : CochainComplex (ModuleCat.{u} B) ℤ
  free : ∀ i, Module.Free B (P.X i)
  fin : ∀ i, Module.Finite B (P.X i)
  hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i)
  hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
    ((residualComplex (IsLocalRing.residue B) P).homology i) = if i = 1 then 2 else 0
  /-- the modelled complex `C⁺ ⊗ B` -/
  C : CochainComplex (ModuleCat.{u} B) ℤ
  /-- the quasi-isomorphism from the model -/
  g : P ⟶ C
  qi : QuasiIso g

/-- **`H¹(C)` is free of rank two** (PROVED, by `freeModel_homology_two`). -/
theorem FreeModelData.homology_free {B : Type u} [CommRing B] [IsLocalRing B]
    (D : FreeModelData B) : Nonempty (D.C.homology 1 ≃ₗ[B] (Fin 2 → B)) := by
  have := D.free
  have := D.fin
  have hq := D.qi
  obtain ⟨⟨e⟩, -⟩ := freeModel_homology_two D.P D.hbdd D.hdim
  have hiso : IsIso (HomologicalComplex.homologyMap D.g 1) :=
    (quasiIsoAt_iff_isIso_homologyMap D.g 1).mp (hq.quasiIsoAt 1)
  exact ⟨((asIso (HomologicalComplex.homologyMap D.g 1)).symm ≪≫ e).toLinearEquiv⟩

attribute [local instance] isLocalRing_lamTwoGroupRing

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}

/-- **The outer model from a bounded finite free model of `C⁺ ⊗ 𝒪₀[G]`** (PROVED from the
labelled data; tex 7498–7507). -/
noncomputable def EvenOuterModel.ofFreeModel (D : FreeModelData (LamTwoGroupRing nb))
    (aB bB t₀ t₁ : D.C.homology 1)
    (ht : Submodule.span (LamTwoGroupRing nb)
      {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤)
    (φ : ∀ x, D.C.homology 1 →ₛₗ[baseChangeHom A hΛ x] M.V x) (φ_a : ∀ x, φ x aB = M.a x)
    (φ_b : ∀ x, φ x bB = M.b x)
    (φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁]) :
    EvenOuterModel M hΛ :=
  EvenOuterModel.ofFree (D.C.homology 1) D.homology_free aB bB t₀ t₁ ht φ φ_a φ_b φ_t

/-- **(E.5) from a bounded finite free model of `C⁺ ⊗ 𝒪₀[G]`: the receivers' field `outer` for
`M.u`** (PROVED from the labelled data). -/
theorem outer_of_freeModel (D : FreeModelData (LamTwoGroupRing nb))
    (aB bB t₀ t₁ : D.C.homology 1)
    (ht : Submodule.span (LamTwoGroupRing nb)
      {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤)
    (φ : ∀ x, D.C.homology 1 →ₛₗ[baseChangeHom A hΛ x] M.V x) (φ_a : ∀ x, φ x aB = M.a x)
    (φ_b : ∀ x, φ x bB = M.b x)
    (φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁])
    (hhalf : ∀ x, InLamHalf (M.ux x))
    (hmem : ∀ x, ∃ hx : M.ux x ∈ A, algebraMap A (FractionRing A) ⟨M.ux x, hx⟩ = M.scalar x) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  (EvenOuterModel.ofFreeModel D aB bB t₀ t₁ ht φ φ_a φ_b φ_t).outer hhalf hmem

end ZInQ.Manuscript.RC.Even.Outer
