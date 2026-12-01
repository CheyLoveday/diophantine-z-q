import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2LeavesOne
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllTateDet

/-! # `V₂(E_ℓ)` is self-dual: the determinant form

On a `2`-dimensional space, the determinant form of a basis transforms under a linear map by its
determinant. For `V₂(E_ℓ)` the determinant of `g ∈ G_{ℚ₂}` is the cyclotomic character
(`det_v2E_ecurve`): `det ρ = χ_cyc` on the `2`-adic Tate module over `ℚ̄`
(`ecurve_ellTate_det_eq_cyclotomicCharacter`, from Milne's Prop. 8.3) is transported to the Tate
module over the algebraic closure of `ℚ` in `ℚ̄₂`, along an isomorphism of algebraic closures
(`ellTateEquiv_ellTateRep`); the cyclotomic characters match along it and along the inclusion into
`ℚ̄₂` (`TauCeti.cyclotomicCharacter_eq_of_injective`), and `V₂ = ℚ₂ ⊗ T₂` has the same determinant
(`LinearMap.det_baseChange`). Hence `V2SelfDual (E_ℓ)` (`v2SelfDual_ecurve`), and the full Hodge–Tate
leaf for `E_ℓ` follows from its weight-`1` half (`v2HodgeTateLeaf_ecurve_of_one`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

section DetForm

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The determinant form `(v, w) ↦ v₀ w₁ − v₁ w₀` of a basis of a `2`-dimensional space. -/
def detForm (b : Module.Basis (Fin 2) K V) : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K (fun v w => b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0)
    (fun v v' w => by simp only [map_add, Finsupp.add_apply]; ring)
    (fun c v w => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)
    (fun v w w' => by simp only [map_add, Finsupp.add_apply]; ring)
    (fun c v w => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)

theorem detForm_apply (b : Module.Basis (Fin 2) K V) (v w : V) :
    detForm b v w = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := rfl

theorem repr_apply_eq (b : Module.Basis (Fin 2) K V) (A : V →ₗ[K] V) (v : V) (i : Fin 2) :
    b.repr (A v) i = LinearMap.toMatrix b b A i 0 * b.repr v 0 +
      LinearMap.toMatrix b b A i 1 * b.repr v 1 := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b A v) i
  rw [← h]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant form transforms by the determinant. -/
theorem detForm_map (b : Module.Basis (Fin 2) K V) (A : V →ₗ[K] V) (v w : V) :
    detForm b (A v) (A w) = LinearMap.det A * detForm b v w := by
  rw [detForm_apply, detForm_apply, repr_apply_eq b A v 0, repr_apply_eq b A v 1,
    repr_apply_eq b A w 0, repr_apply_eq b A w 1, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  ring

theorem detForm_nondegenerate (b : Module.Basis (Fin 2) K V) : (detForm b).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_of_det_ne_zero (detForm b) b
  rw [Matrix.det_fin_two]
  simp [LinearMap.BilinForm.toMatrix_apply, detForm_apply, Module.Basis.repr_self]

end DetForm

section Det

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16CoeffSheaf

theorem free_ellTate_of (E : WeierstrassCurve ℚ) [E.IsElliptic] {Ω : Type} [Field Ω] [CharZero Ω]
    [IsAlgClosure ℚ Ω] {dΩ : DecidableEq Ω} : Module.Free ℤ_[2] (@ellTate E Ω _ _ dΩ) :=
  @free_ellTate E Ω _ _ dΩ _ _

theorem finite_ellTate_of (E : WeierstrassCurve ℚ) [E.IsElliptic] {Ω : Type} [Field Ω] [CharZero Ω]
    [IsAlgClosure ℚ Ω] {dΩ : DecidableEq Ω} : Module.Finite ℤ_[2] (@ellTate E Ω _ _ dΩ) := by
  let _ := dΩ
  exact Module.finite_of_finrank_pos (by rw [finrank_ellTate E Ω]; norm_num)

variable (ℓ : ℕ) [NeZero ℓ]

/-- `det ρ = χ_cyc` for the `2`-adic Tate module of `E_ℓ` over any algebraic closure of `ℚ`,
transported from `ℚ̄` along an isomorphism of algebraic closures. -/
theorem det_ellTateRep_ecurve_algClosure (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {dΩ : DecidableEq Ω} (σ : Gal(Ω/ℚ)) :
    LinearMap.det (@ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω _ _ dΩ σ :
      @ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω _ _ dΩ →ₗ[ℤ_[2]]
        @ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω _ _ dΩ) =
      ((cyclotomicCharacter Ω 2 σ.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) := by
  let _ := dΩ
  let ι : Qb ≃ₐ[ℚ] Ω := IsAlgClosure.equiv ℚ Qb Ω
  let σ' : Gal(Qb/ℚ) := (ι.trans σ).trans ι.symm
  have hι : ∀ x, σ (ι x) = ι (σ' x) := by
    intro x
    simp [σ']
  have hconj : (ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω σ :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω →ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω) =
      (ellTateEquiv (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ι :
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb →ₗ[ℤ_[2]]
          ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω) ∘ₗ
        (ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb σ' :
          ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb →ₗ[ℤ_[2]]
            ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) ∘ₗ
        ((ellTateEquiv (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ι).symm :
          ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Ω →ₗ[ℤ_[2]]
            ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) := by
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [ellTateEquiv_ellTateRep hι, LinearEquiv.apply_symm_apply]
  have hχ : cyclotomicCharacter Ω 2 σ.toRingEquiv = cyclotomicCharacter Qb 2 σ'.toRingEquiv :=
    TauCeti.cyclotomicCharacter_eq_of_injective 2 (f := (ι : Qb →+* Ω)) ι.injective
      (fun x => hι x) (fun _ i => HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ i))
  rw [hconj, LinearMap.det_conj, ecurve_ellTate_det_eq_cyclotomicCharacter ℓ h83 σ', hχ]

/-- The cyclotomic character of `Gal(ℚ̄₂/ℚ₂)` is that of the restriction to the algebraic closure
of `ℚ` in `ℚ̄₂`. -/
theorem cyclotomicCharacter_galRestrictQbar (g : ZInQ.Contrib.G9.PkgI4.GQp 2) :
    cyclotomicCharacter (↥(algebraicClosure ℚ (PadicAlgCl 2))) 2
      (galRestrictQbar ℚ_[2] (PadicAlgCl 2) g).toRingEquiv = cyc 2 g := by
  have : IsAlgClosed ↥(algebraicClosure ℚ (PadicAlgCl 2)) := IsAlgClosure.isAlgClosed ℚ
  refine (TauCeti.cyclotomicCharacter_eq_of_injective 2
    (f := algebraMap (↥(algebraicClosure ℚ (PadicAlgCl 2))) (PadicAlgCl 2))
    (algebraMap (↥(algebraicClosure ℚ (PadicAlgCl 2))) (PadicAlgCl 2)).injective (fun x => ?_)
    (fun _ i => HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ (2 ^ i))).symm
  exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars ℚ g) _ x).symm

/-- **`det ρ_{V₂(E_ℓ)} = χ` on `G_{ℚ₂}`** (from Milne's Prop. 8.3 through `det ρ = χ_cyc`). -/
theorem det_v2E_ecurve (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (g : GK 2 ⊥) :
    LinearMap.det (((V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)).ρ g :
      V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →L[ℚ_[2]] V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
      V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℚ_[2]] V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) =
      cycPow 2 (g : ZInQ.Contrib.G9.PkgI4.GQp 2) 1 := by
  have := katoK16Ell_isElliptic ℓ
  have hfree : Module.Free ℤ_[2] (T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :=
    free_ellTate_of _
  have hfin : Module.Finite ℤ_[2] (T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :=
    finite_ellTate_of _
  have hbase : (v2Rho (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) g :
      V2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℚ_[2]]
        V2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) =
      LinearMap.baseChange ℚ_[2] ((tateRho (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) g :
        T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →L[ℤ_[2]]
          T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
        T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℤ_[2]]
          T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a t => exact (v2Rho_tmul _ g a t).trans (LinearMap.baseChange_tmul _ _ _).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hdet : LinearMap.det ((tateRho (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) g :
        T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →L[ℤ_[2]]
          T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
        T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℤ_[2]]
          T2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) =
      ((cyclotomicCharacter (↥(algebraicClosure ℚ (PadicAlgCl 2))) 2
        (galRestrictQbar ℚ_[2] (PadicAlgCl 2) (g : ZInQ.Contrib.G9.PkgI4.GQp 2)).toRingEquiv :
          ℤ_[2]ˣ) : ℤ_[2]) :=
    det_ellTateRep_ecurve_algClosure ℓ h83 _
  have h1 : LinearMap.det (v2Rho (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) g :
      V2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℚ_[2]]
        V2Carrier (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) =
      cycPow 2 (g : ZInQ.Contrib.G9.PkgI4.GQp 2) 1 := by
    rw [hbase, LinearMap.det_baseChange, hdet, cyclotomicCharacter_galRestrictQbar]
    simp [cycPow]
  exact h1

/-- **`V₂(E_ℓ)` is self-dual** (PROVED from Milne's Prop. 8.3): the determinant form of any basis
is a perfect pairing `V₂ × V₂ → ℚ₂(1)`. -/
theorem v2SelfDual_ecurve (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) :
    V2SelfDual (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) := by
  have := katoK16Ell_isElliptic ℓ
  have : FiniteDimensional ℚ_[2] (V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :=
    finiteDimensional_V2E _
  let b := Module.finBasisOfFinrankEq ℚ_[2] (V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (finrank_V2E _)
  refine ⟨detForm b, detForm_nondegenerate b, fun g v w => ?_⟩
  have h := detForm_map b (((V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)).ρ g :
      V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →L[ℚ_[2]] V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
      V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →ₗ[ℚ_[2]] V2E (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) v w
  have hd := det_v2E_ecurve ℓ h83 g
  rw [hd] at h
  exact h

/-- **The full Hodge–Tate leaf for `E_ℓ` from its weight-`1` half** (PROVED from Milne's Prop. 8.3
and `TateSenH1`), for any curve equal to `E_ℓ`. -/
theorem v2HodgeTateLeaf_ecurve_of_one (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hTS : TateSenH1) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hE : E = ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h1 : V2HodgeTateLeaf1 E) : V2HodgeTateLeaf E := by
  subst hE
  exact v2HodgeTateLeaf_of_one _ (v2SelfDual_ecurve ℓ h83) hTS h1

end Det

end ZInQ.Manuscript.RC.Even.ExpStar
