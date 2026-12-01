import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEGroupRingLocal

/-!
# Theorem 5.3, Lane RC11-even: the outer model from a free model of `C⁺ ⊗ 𝒪₀[G]`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E (tex 7498–7507):

> "A minimal finite free `B`-model has zero residual differential, so the just-computed dimensions
> force exactly two generators in degree one and no others. Consequently `C⁺ ⊗ B ≃ B²[−1]`. (E.3)"

`EvenOuterModel` (AppEOuterModel) takes a basis `e` of `H = H¹(C⁺ ⊗ 𝒪₀[G])` with `θ_B = e₀ ∧ e₁`.
This file derives that basis.

* `EvenOuterModel.ofFree` needs only that `H` is free of rank two and that `θ_B = t₀ ∧ t₁`
  generates `⋀²H`. It produces a basis adapted to `θ_B` (`exists_basis_det_eq_one`).
* `MinimalModelData B k` collects the hypotheses of the minimal-model theorem over a local ring
  `B`: a minimal finite free complex `P` whose residual cohomology has dimensions `0, 2, 0`, and a
  quasi-isomorphism `g : P → C`. `MinimalModelData.homology_free` proves that `H¹(C)` is free of
  rank two (`homology_of_minimalModel`).
* `EvenOuterModel.ofMinimalModel` takes `H = H¹(C)` for such data over `B = 𝒪₀[G]`, which is
  local by `isLocalRing_lamTwoGroupRing`.
* `outer_of_minimalModel` is the receivers' field `outer` from these data.

LABELLED INPUTS of `ofMinimalModel` (Galois side): the complex `C = C⁺ ⊗ 𝒪₀[G]` with its minimal
model `P` (existence of a bounded finite free model: tex 7388–7397; minimality: tex 7502–7504), and
the residual dimensions (tex 7487–7500). Also labelled: the classes `a_B`, `b_B` and
`θ_B = t₀ ∧ t₁`, and the character-by-character base change `φ x` with `a_B ↦ a x`,
`b_B ↦ b x` and `t₀ ∧ t₁ ↦ θ x`.
-/

universe u v

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE CategoryTheory

attribute [local instance] Nat.fact_prime_two

/-- **A basis adapted to a generator of `⋀²`** (PROVED): if `H` is free of rank two over `B` and
`t₀ ∧ t₁` generates `⋀²H`, some basis `e` has `det_e(t₀, t₁) = 1`. -/
theorem exists_basis_det_eq_one {B : Type u} [CommRing B] {H : Type v} [AddCommGroup H]
    [Module B H] (hfree : Nonempty (H ≃ₗ[B] (Fin 2 → B))) {t₀ t₁ : H}
    (ht : Submodule.span B {exteriorPower.ιMulti B 2 ![t₀, t₁]} = ⊤) :
    ∃ e : Module.Basis (Fin 2) B H, e.det ![t₀, t₁] = 1 := by
  obtain ⟨iso⟩ := hfree
  let e' : Module.Basis (Fin 2) B H := (Pi.basisFun B (Fin 2)).map iso.symm
  obtain ⟨ε, hε⟩ := exists_unit_of_span_eq_top e' ht
  have hdet : e'.det ![t₀, t₁] = ε := by
    have h := congrArg (wedgeDet e') hε
    rwa [wedgeDet_ιMulti, map_smul, wedgeDet_basis, smul_eq_mul, mul_one] at h
  refine ⟨e'.unitsSMul ![ε, 1], ?_⟩
  rw [Module.Basis.det_unitsSMul]
  simp [hdet, Fin.prod_univ_two]

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}

/-- **The outer model from a free rank-two `H` and a generator `θ_B = t₀ ∧ t₁`** (PROVED from
the labelled data). -/
noncomputable def EvenOuterModel.ofFree (H : Type) [AddCommGroup H]
    [Module (LamTwoGroupRing nb) H]
    (hfree : Nonempty (H ≃ₗ[LamTwoGroupRing nb] (Fin 2 → LamTwoGroupRing nb)))
    (aB bB t₀ t₁ : H)
    (ht : Submodule.span (LamTwoGroupRing nb)
      {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤)
    (φ : ∀ x, H →ₛₗ[baseChangeHom A hΛ x] M.V x) (φ_a : ∀ x, φ x aB = M.a x)
    (φ_b : ∀ x, φ x bB = M.b x)
    (φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁]) :
    EvenOuterModel M hΛ where
  H := H
  acgH := inferInstance
  modH := inferInstance
  e := Classical.choose (exists_basis_det_eq_one hfree ht)
  aB := aB
  bB := bB
  φ := φ
  φ_a := φ_a
  φ_b := φ_b
  φ_θ := fun x => by
    have hdet := Classical.choose_spec (exists_basis_det_eq_one hfree ht)
    set e := Classical.choose (exists_basis_det_eq_one hfree ht)
    have hw := @semilinear_wedge_eq (LamTwoGroupRing nb) _ H _ _ (FractionRing A) _ (M.V x) _ _
      (baseChangeHom A hΛ x) e (φ x) t₀ t₁
    rw [basis_det_fin_two, mul_comm (e.repr t₁ 0)] at hdet
    rw [φ_t x, hw, hdet, map_one, one_smul]

section MinimalModel

/-- **The hypotheses of the minimal-model theorem for (E.3)** over a local ring `B`
(LABELLED INPUTS when `B = 𝒪₀[G]`; tex 7388–7397, 7487–7507): a residue map `φres : B → k`, a
minimal complex `P` of finite free `B`-modules whose residual cohomology has dimensions `0, 2, 0`
(`2` in degree one), and a quasi-isomorphism `g : P → C` to the complex `C = C⁺ ⊗ B`. -/
structure MinimalModelData (B : Type u) [CommRing B] [IsLocalRing B] (k : Type u) [Field k] where
  /-- the residue map -/
  φres : B →+* k
  hloc : IsLocalHom φres
  /-- the minimal model -/
  P : CochainComplex (ModuleCat.{u} B) ℤ
  free : ∀ i, Module.Free B (P.X i)
  fin : ∀ i, Module.Finite B (P.X i)
  hP : IsMinimalModel P
  hdim : ∀ i, Module.finrank k ((residualComplex φres P).homology i) = if i = 1 then 2 else 0
  /-- the modelled complex `C⁺ ⊗ B` -/
  C : CochainComplex (ModuleCat.{u} B) ℤ
  /-- the quasi-isomorphism from the model -/
  g : P ⟶ C
  qi : QuasiIso g

/-- **`H¹(C)` is free of rank two** (PROVED, by the minimal-model theorem). -/
theorem MinimalModelData.homology_free {B : Type u} [CommRing B] [IsLocalRing B] {k : Type u}
    [Field k] (D : MinimalModelData B k) : Nonempty (D.C.homology 1 ≃ₗ[B] (Fin 2 → B)) := by
  have := D.hloc
  have := D.free
  have := D.fin
  have := D.qi
  obtain ⟨⟨iso⟩, -⟩ := homology_of_minimalModel D.φres D.P D.hP 1 2 D.hdim D.g
  exact ⟨iso.toLinearEquiv⟩

attribute [local instance] isLocalRing_lamTwoGroupRing

/-- **The outer model from a minimal model of `C⁺ ⊗ 𝒪₀[G]`** (PROVED from the labelled data;
tex 7498–7507). -/
noncomputable def EvenOuterModel.ofMinimalModel {k : Type} [Field k]
    (D : MinimalModelData (LamTwoGroupRing nb) k) (aB bB t₀ t₁ : D.C.homology 1)
    (ht : Submodule.span (LamTwoGroupRing nb)
      {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤)
    (φ : ∀ x, D.C.homology 1 →ₛₗ[baseChangeHom A hΛ x] M.V x) (φ_a : ∀ x, φ x aB = M.a x)
    (φ_b : ∀ x, φ x bB = M.b x)
    (φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁]) :
    EvenOuterModel M hΛ :=
  EvenOuterModel.ofFree (D.C.homology 1) D.homology_free aB bB t₀ t₁ ht φ φ_a φ_b φ_t

/-- **(E.5) from a minimal model of `C⁺ ⊗ 𝒪₀[G]`: the receivers' field `outer` for `M.u`**
(PROVED from the labelled data). -/
theorem outer_of_minimalModel {k : Type} [Field k]
    (D : MinimalModelData (LamTwoGroupRing nb) k) (aB bB t₀ t₁ : D.C.homology 1)
    (ht : Submodule.span (LamTwoGroupRing nb)
      {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤)
    (φ : ∀ x, D.C.homology 1 →ₛₗ[baseChangeHom A hΛ x] M.V x) (φ_a : ∀ x, φ x aB = M.a x)
    (φ_b : ∀ x, φ x bB = M.b x)
    (φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁])
    (hhalf : ∀ x, InLamHalf (M.ux x))
    (hmem : ∀ x, ∃ hx : M.ux x ∈ A, algebraMap A (FractionRing A) ⟨M.ux x, hx⟩ = M.scalar x) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  (EvenOuterModel.ofMinimalModel D aB bB t₀ t₁ ht φ φ_a φ_b φ_t).outer hhalf hmem

end MinimalModel

end ZInQ.Manuscript.RC.Even.Outer
