import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Native

/-! # The Tate module over `ℚ̄ ∩ Ω` and over `Ω`

Let `E/ℚ` be an elliptic curve and `Ω` an algebraically closed field of characteristic `0` (in the
application `Ω = ℚ̄₂`, the algebraic closure of `ℚ₂`, or `ℂ₂`), and `ℚ̄ = algebraicClosure ℚ Ω` the
algebraic closure of `ℚ` inside `Ω`. The inclusion `ℚ̄ → Ω` induces

* `E(ℚ̄)[2ⁿ] ≃ E(Ω)[2ⁿ]` (`ellTorsionAlgClEquiv`): the point map is injective, and both groups have
  order `4ⁿ`, since `ℚ̄` and `Ω` are algebraically closed of characteristic `0`;
* `T₂E(ℚ̄) ≃ T₂E(Ω)` (`ellTateAlgClEquiv`), a homeomorphism (`continuous_ellTateAlgClEquiv`,
  `continuous_ellTateAlgClEquiv_symm`), compatible with the projections to every level;
* equivariance for `Aut(Ω/F)`: on `T₂E(ℚ̄)` an automorphism acts through its restriction to `ℚ̄`
  (`ellTateRepRestrict`), on `E(Ω)[2ⁿ]` through its action on coordinates
  (`ellTateProj_ellTateAlgClEquiv_restrict`).

For `Ω = ℚ̄₂` this identifies the world's `T₂(E)` (`T2Carrier E`, over `ℚ̄ ∩ ℚ̄₂`) with the Tate
module of `E` over `ℚ̄₂`, `G_{ℚ₂}`-equivariantly (`t2CarrierEquiv`).
-/

open WeierstrassCurve

noncomputable section

namespace ZInQ.Manuscript.RC.Even

section AlgCl

variable (E : WeierstrassCurve ℚ) (Ω : Type*) [Field Ω] [CharZero Ω] [DecidableEq Ω]

/-- The point map `E(ℚ̄) → E(Ω)` of the inclusion `ℚ̄ = algebraicClosure ℚ Ω ⊆ Ω`. -/
def ellPointsAlgCl : ellPoints E (algebraicClosure ℚ Ω) →+ ellPoints E Ω :=
  WeierstrassCurve.Affine.Point.map (W' := E) (algebraicClosure ℚ Ω).val

lemma ellPointsAlgCl_injective : Function.Injective (ellPointsAlgCl E Ω) :=
  WeierstrassCurve.Affine.Point.map_injective _

lemma ellPointsAlgCl_mem_ellTorsion (n : ℕ) {P : ellPoints E (algebraicClosure ℚ Ω)}
    (hP : P ∈ ellTorsion E (algebraicClosure ℚ Ω) n) : ellPointsAlgCl E Ω P ∈ ellTorsion E Ω n := by
  rw [ellTorsion, Submodule.mem_torsionBy_iff] at hP ⊢
  rw [← map_zsmul, hP, map_zero]

/-- The level map `E(ℚ̄)[2ⁿ] → E(Ω)[2ⁿ]`. -/
def ellTorsionAlgCl (n : ℕ) : ellTorsion E (algebraicClosure ℚ Ω) n →+ ellTorsion E Ω n where
  toFun P := ⟨ellPointsAlgCl E Ω P.1, ellPointsAlgCl_mem_ellTorsion E Ω n P.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.1 Q.1)

/-- The map `T₂E(ℚ̄) → T₂E(Ω)`. -/
def ellTateAlgCl : ellTate E (algebraicClosure ℚ Ω) →ₗ[ℤ_[2]] ellTate E Ω :=
  TauCeti.TateModule.mapLinearMap (ellPointsAlgCl E Ω)

lemma ellTateProj_ellTateAlgCl (n : ℕ) (t : ellTate E (algebraicClosure ℚ Ω)) :
    ellTateProj E Ω n (ellTateAlgCl E Ω t) = ellTorsionAlgCl E Ω n (ellTateProj E _ n t) :=
  Subtype.ext <| by
    rw [coe_ellTateProj, ellTateAlgCl, TauCeti.TateModule.mapLinearMap_apply,
      TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
    rfl

variable [IsAlgClosed Ω] [E.IsElliptic]

omit [IsAlgClosed Ω] in
lemma natCard_ellTorsion_isAlgClosed (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (n : ℕ) : Nat.card (ellTorsion E K n) = 4 ^ n := by
  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := K) E (n := 2 ^ n) (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))
  rw [ellTorsion, ← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, ← mul_pow]
  norm_num

lemma ellTorsionAlgCl_bijective (n : ℕ) : Function.Bijective (ellTorsionAlgCl E Ω n) := by
  have hinj : Function.Injective (ellTorsionAlgCl E Ω n) := fun P Q h =>
    Subtype.ext (ellPointsAlgCl_injective E Ω (congrArg Subtype.val h))
  have : IsAlgClosed (algebraicClosure ℚ Ω) := IsAlgClosure.isAlgClosed ℚ
  have h1 := natCard_ellTorsion_isAlgClosed E (algebraicClosure ℚ Ω) n
  have h2 := natCard_ellTorsion_isAlgClosed E Ω n
  have : Finite (ellTorsion E Ω n) := Nat.finite_of_card_ne_zero (by rw [h2]; positivity)
  refine ⟨hinj, ?_⟩
  exact (Function.Injective.bijective_of_nat_card_le hinj (by rw [h1, h2])).2

/-- **`E(ℚ̄)[2ⁿ] ≃ E(Ω)[2ⁿ]`.** -/
def ellTorsionAlgClEquiv (n : ℕ) : ellTorsion E (algebraicClosure ℚ Ω) n ≃+ ellTorsion E Ω n :=
  AddEquiv.ofBijective (ellTorsionAlgCl E Ω n) (ellTorsionAlgCl_bijective E Ω n)

lemma coe_ellTorsionAlgClEquiv (n : ℕ) (P : ellTorsion E (algebraicClosure ℚ Ω) n) :
    (ellTorsionAlgClEquiv E Ω n P : ellPoints E Ω) = ellPointsAlgCl E Ω P.1 := rfl

/-- **Every `2`-power torsion point of `E(Ω)` comes from `E(ℚ̄)`.** -/
lemma exists_ellPointsAlgCl_eq (n : ℕ) (P : ellPoints E Ω) (hP : P ∈ ellTorsion E Ω n) :
    ∃ Q ∈ ellTorsion E (algebraicClosure ℚ Ω) n, ellPointsAlgCl E Ω Q = P := by
  obtain ⟨Q, hQ⟩ := (ellTorsionAlgCl_bijective E Ω n).2 ⟨P, hP⟩
  exact ⟨Q.1, Q.2, congrArg Subtype.val hQ⟩

lemma ellTateAlgCl_injective : Function.Injective (ellTateAlgCl E Ω) := by
  intro s t h
  apply TauCeti.TateModule.ext
  intro n
  have hn := congrArg (ellTateProj E Ω n) h
  rw [ellTateProj_ellTateAlgCl, ellTateProj_ellTateAlgCl] at hn
  have := (ellTorsionAlgCl_bijective E Ω n).1 hn
  exact Subtype.ext (congrArg Subtype.val this)

/-- The level maps of `ellTateAlgCl` are bijective. -/
lemma levelMap_ellPointsAlgCl_bijective (n : ℕ) :
    Function.Bijective (TauCeti.TateModule.levelMap (p := 2) (ellPointsAlgCl E Ω) n) := by
  constructor
  · intro P Q h
    apply Subtype.ext
    apply ellPointsAlgCl_injective E Ω
    have := congrArg Subtype.val h
    rw [TauCeti.TateModule.levelMap_apply, TauCeti.TateModule.levelMap_apply] at this
    exact this
  · intro P
    obtain ⟨Q, hQ, hQP⟩ := exists_ellPointsAlgCl_eq E Ω n P.1 P.2
    refine ⟨⟨Q, hQ⟩, Subtype.ext ?_⟩
    rw [TauCeti.TateModule.levelMap_apply]
    exact hQP

/-- The level bijections `E(ℚ̄)[2ⁿ] ≃ E(Ω)[2ⁿ]` on the levels of the Tate modules. -/
def levelAlgClEquiv (n : ℕ) :
    TauCeti.TateModuleLevel 2 (ellPoints E (algebraicClosure ℚ Ω)) n ≃+
      TauCeti.TateModuleLevel 2 (ellPoints E Ω) n :=
  AddEquiv.ofBijective _ (levelMap_ellPointsAlgCl_bijective E Ω n)

lemma ellTateAlgCl_proj (n : ℕ) (t : ellTate E (algebraicClosure ℚ Ω)) :
    TauCeti.TateModule.proj n (ellTateAlgCl E Ω t) = levelAlgClEquiv E Ω n (TauCeti.TateModule.proj n t) := by
  rw [ellTateAlgCl, TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map]
  rfl

lemma ellTateAlgCl_surjective : Function.Surjective (ellTateAlgCl E Ω) := by
  intro t
  let x : ∀ n, TauCeti.TateModuleLevel 2 (ellPoints E (algebraicClosure ℚ Ω)) n :=
    fun n => (levelAlgClEquiv E Ω n).symm (TauCeti.TateModule.proj n t)
  have hx : ∀ n, TauCeti.tateModuleTransition 2 _ n (x (n + 1)) = x n := by
    intro n
    apply (levelAlgClEquiv E Ω n).injective
    have e1 : levelAlgClEquiv E Ω n (TauCeti.tateModuleTransition 2 _ n (x (n + 1))) =
        TauCeti.tateModuleTransition 2 _ n (levelAlgClEquiv E Ω (n + 1) (x (n + 1))) := by
      apply Subtype.ext
      change ellPointsAlgCl E Ω
          ((TauCeti.tateModuleTransition 2 _ n (x (n + 1)) : ellPoints E (algebraicClosure ℚ Ω))) =
        ((TauCeti.tateModuleTransition 2 _ n (levelAlgClEquiv E Ω (n + 1) (x (n + 1))) :
          ellPoints E Ω))
      rw [TauCeti.tateModuleTransition_apply, TauCeti.tateModuleTransition_apply, map_nsmul]
      rfl
    rw [e1]
    simp only [x, AddEquiv.apply_symm_apply]
    exact TauCeti.TateModule.proj_succ t n
  refine ⟨TauCeti.TateModule.mk x hx, TauCeti.TateModule.ext fun n => ?_⟩
  rw [ellTateAlgCl_proj, TauCeti.TateModule.proj_mk]
  simp only [x, AddEquiv.apply_symm_apply]

/-- **`T₂E(ℚ̄) ≃ T₂E(Ω)`** for `ℚ̄ = algebraicClosure ℚ Ω`. -/
def ellTateAlgClEquiv : ellTate E (algebraicClosure ℚ Ω) ≃ₗ[ℤ_[2]] ellTate E Ω :=
  LinearEquiv.ofBijective (ellTateAlgCl E Ω) ⟨ellTateAlgCl_injective E Ω, ellTateAlgCl_surjective E Ω⟩

lemma ellTateAlgClEquiv_apply (t : ellTate E (algebraicClosure ℚ Ω)) :
    ellTateAlgClEquiv E Ω t = ellTateAlgCl E Ω t := rfl

/-- **Compatibility with the projections.** -/
theorem ellTateProj_ellTateAlgClEquiv (n : ℕ) (t : ellTate E (algebraicClosure ℚ Ω)) :
    ellTateProj E Ω n (ellTateAlgClEquiv E Ω t) =
      ellTorsionAlgClEquiv E Ω n (ellTateProj E _ n t) :=
  ellTateProj_ellTateAlgCl E Ω n t

theorem continuous_ellTateAlgClEquiv : Continuous (ellTateAlgClEquiv E Ω) := by
  have h : (ellTateAlgClEquiv E Ω : ellTate E (algebraicClosure ℚ Ω) → ellTate E Ω) =
      TauCeti.TateModule.map (ellPointsAlgCl E Ω) :=
    funext fun t => (TauCeti.TateModule.mapLinearMap_apply _ _)
  rw [h]
  exact TauCeti.TateModule.continuous_map _

lemma proj_ellTateAlgClEquiv_symm (n : ℕ) (t : ellTate E Ω) :
    TauCeti.TateModule.proj n ((ellTateAlgClEquiv E Ω).symm t) =
      (levelAlgClEquiv E Ω n).symm (TauCeti.TateModule.proj n t) := by
  rw [AddEquiv.eq_symm_apply, ← ellTateAlgCl_proj, ← ellTateAlgClEquiv_apply,
    LinearEquiv.apply_symm_apply]

theorem continuous_ellTateAlgClEquiv_symm : Continuous (ellTateAlgClEquiv E Ω).symm := by
  refine TauCeti.TateModule.continuous_iff.2 fun n => ?_
  have h : (fun t => TauCeti.TateModule.proj n ((ellTateAlgClEquiv E Ω).symm t)) =
      (levelAlgClEquiv E Ω n).symm ∘ TauCeti.TateModule.proj n :=
    funext fun t => proj_ellTateAlgClEquiv_symm E Ω n t
  rw [h]
  exact (TauCeti.TateModule.isLocallyConstant_proj n).comp _

omit [E.IsElliptic] in
/-- **Equivariance on points**: for `σ ∈ Aut(Ω/F)`, the point map intertwines the action of the
restriction of `σ` to `ℚ̄` with the action of `σ` on the coordinates in `Ω`. -/
theorem ellPointsAlgCl_galRestrict (F : Type*) [Field F] [CharZero F] [Algebra F Ω] (σ : Ω ≃ₐ[F] Ω)
    (P : ellPoints E (algebraicClosure ℚ Ω)) :
    ellPointsAlgCl E Ω (galRestrictQbar F Ω σ • P) =
      ellPointMap E Ω (σ.restrictScalars ℚ) (ellPointsAlgCl E Ω P) := by
  cases P with
  | zero =>
    rw [ell_smul_zero_point]
    rfl
  | some x y hP =>
    obtain ⟨h', hσP⟩ := ell_smul_some E (algebraicClosure ℚ Ω) (galRestrictQbar F Ω σ) hP
    rw [hσP]
    simp only [ellPointsAlgCl, ellPointMap, WeierstrassCurve.Affine.Point.map_some]
    congr 1 <;> exact coe_galRestrictQbar_apply F Ω σ _

/-- **Equivariance on `T₂E`** at every level: `Aut(Ω/F)` acts on `T₂E(ℚ̄)` through restriction
(`ellTateRepRestrict`) and on `E(Ω)[2ⁿ]` through its action on coordinates. -/
theorem ellTateProj_ellTateAlgClEquiv_restrict (F : Type*) [Field F] [CharZero F] [Algebra F Ω]
    (σ : Ω ≃ₐ[F] Ω) (t : ellTate E (algebraicClosure ℚ Ω)) (n : ℕ) :
    (ellTateProj E Ω n (ellTateAlgClEquiv E Ω (ellTateRepRestrict E F Ω σ t)) : ellPoints E Ω) =
      ellPointMap E Ω (σ.restrictScalars ℚ) (ellTateProj E Ω n (ellTateAlgClEquiv E Ω t)) := by
  rw [ellTateProj_ellTateAlgClEquiv, ellTateProj_ellTateAlgClEquiv, coe_ellTorsionAlgClEquiv,
    coe_ellTorsionAlgClEquiv, coe_ellTateProj, coe_ellTateProj, ellTateRepRestrict_apply,
    coe_proj_ellTateRep]
  exact ellPointsAlgCl_galRestrict E Ω F σ _

end AlgCl


section T2

open ExpStar ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

attribute [local instance] decEqQ2bar

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **The world's `T₂(E)` is the Tate module of `E` over `ℚ̄₂`**: `T2Carrier E`, built over
`ℚ̄ ∩ ℚ̄₂`, is `T₂E(ℚ̄₂)`. -/
def t2CarrierEquiv : T2Carrier E ≃ₗ[ℤ_[2]] ellTate E (PadicAlgCl 2) :=
  ellTateAlgClEquiv E (PadicAlgCl 2)

theorem continuous_t2CarrierEquiv : Continuous (t2CarrierEquiv E) :=
  continuous_ellTateAlgClEquiv E (PadicAlgCl 2)

theorem continuous_t2CarrierEquiv_symm : Continuous (t2CarrierEquiv E).symm :=
  continuous_ellTateAlgClEquiv_symm E (PadicAlgCl 2)

/-- **`G_{ℚ₂}`-equivariance** of `t2CarrierEquiv` at every level: `g` acts on `T2Carrier E` by
`tateRho`, and on `E(ℚ̄₂)[2ⁿ]` through its action on coordinates. -/
theorem ellTateProj_t2CarrierEquiv_tateRho (g : GK 2 ⊥) (t : T2Carrier E) (n : ℕ) :
    (ellTateProj E (PadicAlgCl 2) n (t2CarrierEquiv E (tateRho E g t)) : ellPoints E (PadicAlgCl 2)) =
      ellPointMap E (PadicAlgCl 2) ((g : GQp 2).restrictScalars ℚ)
        (ellTateProj E (PadicAlgCl 2) n (t2CarrierEquiv E t)) :=
  ellTateProj_ellTateAlgClEquiv_restrict E (PadicAlgCl 2) ℚ_[2] (g : GQp 2) t n

end T2

end ZInQ.Manuscript.RC.Even
