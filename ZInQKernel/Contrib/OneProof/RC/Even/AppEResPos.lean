import ZInQKernel.Contrib.OneProof.RC.Even.AppEResMackey
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE7Bridge

/-!
# E8: the `G_S`-level form of E7, `H^q` of the positive complex `posC S 𝔽₂ Ind_n`

The explicit Shapiro and Mackey statements are transported to `continuousCohomology`. Here
`X = ofDiscreteModule 𝔽₂ G_S Ind_n` (`indRep`), `C = ⟨conjE7 S⟩ = H_ℝ`, and `resInd` is the restriction
of `X` to `C`.

* `shapiroE7_one`, `shapiroE7_two`: `H^q(G_S, Ind_n) ≃ H^q(H_n, 𝔽₂)` (`q = 1, 2`).
* `mackeyRealE7_one`, `mackeyRealE7_two`: `H^q(H_ℝ, Ind_n) ≃ Ind_n`. Then `mackeyE7_one_res`,
  `mackeyE7_two_res`: the coordinate `x` of the restriction to `H_ℝ` of `shapiro⁻¹ z` is the
  `h1C`/`h2C` invariant of `resE7 h2 n x⁻¹ q z`, for every coset `x`.
* `E7G_surj_one`, `E7G_surj_two`: restriction `H^q(G_S, Ind_n) → H^q(H_ℝ, Ind_n)` is onto.
* `E7G_dims`: `dim H¹(posC) = 2^n + s_n - 1` and `dim H²(posC) = s_n - 1`, from the long exact
  sequence of the positive complex, with `H⁰(G_S, Ind_n) = 𝔽₂` (the constants) and
  `H⁰(H_ℝ, Ind_n) = Ind_n`.

A consumer adds `attribute [local instance] ZInQ.Manuscript.RC.Even.E7.indAddCommGroup
ZInQ.Manuscript.RC.Even.E7.indModule ZInQ.Manuscript.RC.Even.E7.indTop
ZInQ.Manuscript.RC.Even.E7.indDiscrete ZInQ.Manuscript.RC.Even.E7.indAction
ZInQ.Manuscript.RC.Even.E7.indSMulComm ZInQ.Manuscript.RC.Even.E7.indContSMulR
ZInQ.Manuscript.RC.Even.E7.indContSMul ZInQ.Manuscript.RC.Even.E7.indFinite`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open CategoryTheory ZInQ.Contrib.GaloisPT TauCeti.ContCohomology ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] HE7_normal discreteTopology_quotE7 finite_quotE7 indAddCommGroup
  indModule indTop indDiscrete indAction indSMulComm indContSMulR indContSMul indFinite trivZ2
  continuousSMul_trivZ2 smulCommClass_trivZ2 GS_t2Space locallyCompactSpace_GS
  discreteTopology_F2E7

/-! ### Linear algebra along an exact sequence -/

section LinAlg

/-- In an exact sequence `A' → B → P → A → B'`, with `B` and `A` finite-dimensional,
`dim P + rank(A' → B) + rank(A → B') = dim B + dim A`. -/
theorem finrank_mid_of_exact {K : Type*} [Field K] {A' B P A B' : Type*} [AddCommGroup A']
    [Module K A'] [AddCommGroup B] [Module K B] [AddCommGroup P] [Module K P] [AddCommGroup A]
    [Module K A] [AddCommGroup B'] [Module K B'] (r : A' →ₗ[K] B) (δ : B →ₗ[K] P)
    (π : P →ₗ[K] A) (r' : A →ₗ[K] B') (h1 : LinearMap.range r = LinearMap.ker δ)
    (h2 : LinearMap.range δ = LinearMap.ker π) (h3 : LinearMap.range π = LinearMap.ker r')
    [FiniteDimensional K B] [FiniteDimensional K A] :
    Module.finrank K P + Module.finrank K (LinearMap.range r) +
        Module.finrank K (LinearMap.range r') = Module.finrank K B + Module.finrank K A := by
  have hex : Function.Exact δ π.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, h2]
  have : FiniteDimensional K P :=
    Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict π)
  have hπ := LinearMap.finrank_range_add_finrank_ker π
  have hδ := LinearMap.finrank_range_add_finrank_ker δ
  have hr' := LinearMap.finrank_range_add_finrank_ker r'
  rw [← h2] at hπ
  rw [← h1] at hδ
  rw [← h3] at hr'
  omega

end LinAlg

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-! ### The representations and the bridges -/

section Bridges

attribute [local instance high] TopRep.distribMulAction

/-- The `G_S`-representation `Ind_n`. -/
abbrev indRep : TopRep (ZMod 2) (GS S) := TauCeti.ofDiscreteModule (ZMod 2) (GS S) (IndE7 h2 n)

theorem discreteTopology_indRep : DiscreteTopology (indRep h2 n) :=
  inferInstanceAs (DiscreteTopology (IndE7 h2 n))

theorem continuousSMul_indRep : ContinuousSMul (GS S) (indRep h2 n) := indContSMul h2 n

attribute [local instance] discreteTopology_indRep continuousSMul_indRep

/-- The restriction of `Ind_n` to `H_ℝ = ⟨conjE7 S⟩`, along lane (c)'s inclusion. -/
abbrev resInd : TopRep (ZMod 2) (Subgroup.zpowers (conjE7 S)) :=
  TopRep.res ((subgroupInclusion (Subgroup.zpowers (conjE7 S)) :
    Subgroup.zpowers (conjE7 S) →ₜ* GS S) : Subgroup.zpowers (conjE7 S) →* GS S) (indRep h2 n)

theorem discreteTopology_resInd : DiscreteTopology (resInd h2 n) :=
  inferInstanceAs (DiscreteTopology (IndE7 h2 n))

theorem continuousSMul_resInd : ContinuousSMul (Subgroup.zpowers (conjE7 S)) (resInd h2 n) := by
  have := discreteTopology_zpowers (conjE7_sq (S := S))
  exact ⟨continuous_of_discreteTopology⟩

attribute [local instance] discreteTopology_resInd continuousSMul_resInd

/-- `Ind_n` and the carrier of its representation. -/
def eInd : IndE7 h2 n ≃+ (indRep h2 n).V := AddEquiv.refl (IndE7 h2 n)

/-- The explicit `H¹(G_S, Ind_n)` for the two (equal) actions. -/
def indC1 : H1 (GS S) (IndE7 h2 n) ≃+ H1 (GS S) (indRep h2 n) :=
  @explicitCoeff1Equiv (GS S) _ _ (IndE7 h2 n) _ _ _ _ _ (indRep h2 n) _ _ _
    (TopRep.distribMulAction (indRep h2 n)) (continuousSMul_indRep h2 n) (eInd h2 n)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- The explicit `H²(G_S, Ind_n)` for the two (equal) actions. -/
def indC2 : H2 (GS S) (IndE7 h2 n) ≃+ H2 (GS S) (indRep h2 n) :=
  @explicitCoeff2Equiv (GS S) _ _ (IndE7 h2 n) _ _ _ _ _ _ (indRep h2 n) _ _ _
    (TopRep.distribMulAction (indRep h2 n)) (continuousSMul_indRep h2 n) (eInd h2 n)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- The explicit `H¹(H_ℝ, Ind_n)` for the two (equal) actions. -/
def resC1 : H1 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+
    H1 (Subgroup.zpowers (conjE7 S)) (resInd h2 n) :=
  @explicitCoeff1Equiv (Subgroup.zpowers (conjE7 S)) _ _ (IndE7 h2 n) _ _ _ _ _ (resInd h2 n) _ _ _
    (TopRep.distribMulAction (resInd h2 n)) (continuousSMul_resInd h2 n) (eInd h2 n)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- The explicit `H²(H_ℝ, Ind_n)` for the two (equal) actions. -/
def resC2 : H2 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+
    H2 (Subgroup.zpowers (conjE7 S)) (resInd h2 n) :=
  @explicitCoeff2Equiv (Subgroup.zpowers (conjE7 S)) _ _ (IndE7 h2 n) _ _ _ _ _ _ (resInd h2 n) _
    _ _ (TopRep.distribMulAction (resInd h2 n)) (continuousSMul_resInd h2 n) (eInd h2 n)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- The degree-one bridge for `Ind_n`. -/
def indBridge1 : H1 (GS S) (IndE7 h2 n) ≃+ continuousCohomology 1 (indRep h2 n) :=
  (indC1 h2 n).trans (TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (indRep h2 n))

/-- The degree-two bridge for `Ind_n`. -/
def indBridge2 : H2 (GS S) (IndE7 h2 n) ≃+ continuousCohomology 2 (indRep h2 n) :=
  (indC2 h2 n).trans (TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (indRep h2 n))

/-- The degree-one bridge for the restriction of `Ind_n` to `H_ℝ`. -/
def resBridge1 : H1 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+
    continuousCohomology 1 (resInd h2 n) :=
  (resC1 h2 n).trans (TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (resInd h2 n))

/-- The degree-two bridge for the restriction of `Ind_n` to `H_ℝ`. -/
def resBridge2 : H2 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+
    continuousCohomology 2 (resInd h2 n) :=
  have := locallyCompactSpace_zpowers_conj (S := S)
  (resC2 h2 n).trans (TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (resInd h2 n))

set_option maxHeartbeats 800000 in
/-- Restriction to `H_ℝ` commutes with the degree-one bridges. -/
theorem map_indBridge1 (x : H1 (GS S) (IndE7 h2 n)) :
    ContinuousCohomology.map (subgroupInclusion (Subgroup.zpowers (conjE7 S)))
        (𝟙 (resInd h2 n)) 1 (indBridge1 h2 n x) =
      resBridge1 h2 n (explicitRes1 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) x) := by
  rw [indBridge1, resBridge1, AddEquiv.trans_apply, AddEquiv.trans_apply,
    TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map (indRep h2 n) (resInd h2 n)
      (subgroupInclusion (Subgroup.zpowers (conjE7 S))) (𝟙 (resInd h2 n))
      (AddMonoidHom.id (IndE7 h2 n)) (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

set_option maxHeartbeats 800000 in
/-- Restriction to `H_ℝ` commutes with the degree-two bridges. -/
theorem map_indBridge2 (x : H2 (GS S) (IndE7 h2 n)) :
    ContinuousCohomology.map (subgroupInclusion (Subgroup.zpowers (conjE7 S)))
        (𝟙 (resInd h2 n)) 2 (indBridge2 h2 n x) =
      resBridge2 h2 n (explicitRes2 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) x) := by
  have := locallyCompactSpace_zpowers_conj (S := S)
  rw [indBridge2, resBridge2, AddEquiv.trans_apply, AddEquiv.trans_apply,
    TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map (indRep h2 n) (resInd h2 n)
      (subgroupInclusion (Subgroup.zpowers (conjE7 S))) (𝟙 (resInd h2 n))
      (AddMonoidHom.id (IndE7 h2 n)) (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

end Bridges

/-! ### Shapiro, Mackey and real surjectivity on `continuousCohomology` -/

section Transport

attribute [local instance high] TopRep.distribMulAction
attribute [local instance] discreteTopology_indRep continuousSMul_indRep discreteTopology_resInd
  continuousSMul_resInd continuousSMul_F2E7

/-- **Shapiro, degree one**: `H¹(G_S, Ind_n) ≃ H¹(H_n, 𝔽₂)`. -/
def shapiroE7_one : continuousCohomology 1 (TauCeti.ofDiscreteModule (ZMod 2) (GS S) (IndE7 h2 n)) ≃+
    continuousCohomology 1 (F2E7 (HE7 h2 n)) :=
  (indBridge1 h2 n).symm.trans ((shapiroE7_1 h2 n).trans (h1Bridge (HE7 h2 n)))

/-- **Shapiro, degree two**: `H²(G_S, Ind_n) ≃ H²(H_n, 𝔽₂)`. -/
def shapiroE7_two : continuousCohomology 2 (TauCeti.ofDiscreteModule (ZMod 2) (GS S) (IndE7 h2 n)) ≃+
    continuousCohomology 2 (F2E7 (HE7 h2 n)) :=
  have := locallyCompactSpace_HE7 h2 n
  (indBridge2 h2 n).symm.trans ((shapiroE7_2 h2 n).trans (h2Bridge (HE7 h2 n)))

/-- **Mackey at `H_ℝ`, degree one**: `H¹(H_ℝ, Ind_n) ≃ Ind_n`. -/
def mackeyRealE7_one : continuousCohomology 1 (resInd h2 n) ≃+ IndE7 h2 n :=
  (resBridge1 h2 n).symm.trans (h1Real h2 n)

/-- **Mackey at `H_ℝ`, degree two**: `H²(H_ℝ, Ind_n) ≃ Ind_n`. -/
def mackeyRealE7_two : continuousCohomology 2 (resInd h2 n) ≃+ IndE7 h2 n :=
  (resBridge2 h2 n).symm.trans (h2Real h2 n)

theorem shapiroE7_one_symm_h1Bridge (w : H1 (HE7 h2 n) (ZMod 2)) :
    (shapiroE7_one h2 n).symm (h1Bridge (HE7 h2 n) w) = indBridge1 h2 n (ind1bar h2 n w) := by
  simp only [shapiroE7_one, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.symm_apply_apply, shapiroE7_1_symm_apply]

theorem shapiroE7_two_symm_h2Bridge [LocallyCompactSpace (HE7 h2 n)] (w : H2 (HE7 h2 n) (ZMod 2)) :
    (shapiroE7_two h2 n).symm (h2Bridge (HE7 h2 n) w) = indBridge2 h2 n (ind2bar h2 n w) := by
  simp only [shapiroE7_two, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.symm_apply_apply, shapiroE7_2_symm_apply]

set_option maxHeartbeats 800000 in
/-- **The Mackey square, degree one**: for `z ∈ H¹(H_n, 𝔽₂)`, the coordinate `x` of the restriction
to `H_ℝ` of `shapiro⁻¹ z` is the invariant of E7's restriction `resE7 h2 n x⁻¹ 1 z`. -/
theorem mackeyE7_one_res (z : continuousCohomology 1 (F2E7 (HE7 h2 n)))
    (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (mackeyRealE7_one h2 n
        (ContinuousCohomology.map (subgroupInclusion (Subgroup.zpowers (conjE7 S)))
          (𝟙 (resInd h2 n)) 1 ((shapiroE7_one h2 n).symm z))) x =
      h1C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        ((h1Bridge (Subgroup.zpowers (cE7 h2 n x⁻¹))).symm (resE7 h2 n x⁻¹ 1 z)) := by
  obtain ⟨w, rfl⟩ := (h1Bridge (HE7 h2 n)).surjective z
  rw [resE7_h1Bridge, AddEquiv.symm_apply_apply, shapiroE7_one_symm_h1Bridge, map_indBridge1,
    mackeyRealE7_one, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  have h := mackeyE7_1 h2 n (ind1bar h2 n w) x
  rwa [show shapiroE7_1 h2 n (ind1bar h2 n w) = w from shap1_ind1bar h2 n w] at h

set_option maxHeartbeats 800000 in
/-- **The Mackey square, degree two.** -/
theorem mackeyE7_two_res (z : continuousCohomology 2 (F2E7 (HE7 h2 n)))
    (x : GS S ⧸ HE7 h2 n) [LocallyCompactSpace (Subgroup.zpowers (cE7 h2 n x⁻¹))] :
    indEv h2 n (mackeyRealE7_two h2 n
        (ContinuousCohomology.map (subgroupInclusion (Subgroup.zpowers (conjE7 S)))
          (𝟙 (resInd h2 n)) 2 ((shapiroE7_two h2 n).symm z))) x =
      h2C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        ((h2Bridge (Subgroup.zpowers (cE7 h2 n x⁻¹))).symm (resE7 h2 n x⁻¹ 2 z)) := by
  have := locallyCompactSpace_HE7 h2 n
  obtain ⟨w, rfl⟩ := (h2Bridge (HE7 h2 n)).surjective z
  rw [resE7_h2Bridge, AddEquiv.symm_apply_apply, shapiroE7_two_symm_h2Bridge, map_indBridge2,
    mackeyRealE7_two, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  have h := mackeyE7_2 h2 n (ind2bar h2 n w) x
  rwa [show shapiroE7_2 h2 n (ind2bar h2 n w) = w from shap2_ind2bar h2 n w] at h

/-- Restriction `H¹(G_S, Ind_n) → H¹(⟨conjE7 S⟩, Ind_n)` is onto. -/
theorem surj_resInd1 (hL1 : NSW834 S) :
    Function.Surjective (ContinuousCohomology.map
      (subgroupInclusion (Subgroup.zpowers (conjE7 S))) (𝟙 (resInd h2 n)) 1) := by
  intro z
  obtain ⟨y, hy⟩ := exists_res1_eq h2 n hL1 (h1Real h2 n ((resBridge1 h2 n).symm z))
  refine ⟨indBridge1 h2 n y, ?_⟩
  rw [map_indBridge1, (h1Real h2 n).injective hy, AddEquiv.apply_symm_apply]

/-- Restriction `H²(G_S, Ind_n) → H²(⟨conjE7 S⟩, Ind_n)` is onto. -/
theorem surj_resInd2 (hL1 : NSW834 S) :
    Function.Surjective (ContinuousCohomology.map
      (subgroupInclusion (Subgroup.zpowers (conjE7 S))) (𝟙 (resInd h2 n)) 2) := by
  intro z
  obtain ⟨y, hy⟩ := exists_res2_eq h2 n hL1 (h2Real h2 n ((resBridge2 h2 n).symm z))
  refine ⟨indBridge2 h2 n y, ?_⟩
  rw [map_indBridge2, (h2Real h2 n).injective hy, AddEquiv.apply_symm_apply]

/-- **Restriction to the real place is onto on `H¹(Ind_n)`.** -/
theorem E7G_surj_one (hL1 : NSW834 S) :
    Function.Surjective (resCohomology (TauCeti.ofDiscreteModule (ZMod 2) (GS S) (IndE7 h2 n))
      (HrealS S) 1).hom := by
  rw [hrealS_eq_zpowers]
  have h := surj_resInd1 h2 n hL1
  exact h

/-- **Restriction to the real place is onto on `H²(Ind_n)`.** -/
theorem E7G_surj_two (hL1 : NSW834 S) :
    Function.Surjective (resCohomology (TauCeti.ofDiscreteModule (ZMod 2) (GS S) (IndE7 h2 n))
      (HrealS S) 2).hom := by
  rw [hrealS_eq_zpowers]
  have h := surj_resInd2 h2 n hL1
  exact h

end Transport

/-! ### Degree zero, finiteness, and the dimensions of `H^q(posC)` -/

section Dims

attribute [local instance high] TopRep.distribMulAction
attribute [local instance] discreteTopology_indRep continuousSMul_indRep discreteTopology_resInd
  continuousSMul_resInd continuousSMul_F2E7

/-- `H⁰(G_S, Ind_n)`: the invariants of `Ind_n` are the constants. -/
def invIndG : (indRep h2 n).ρ.invariants ≃+ ZMod 2 where
  toFun v := indEv h2 n (v.1 : IndE7 h2 n) 1
  invFun r := ⟨indMk h2 n fun _ => r, (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv v := by
    apply Subtype.ext
    refine ind_ext h2 n fun x => ?_
    have h := congrArg (fun f : IndE7 h2 n => indEv h2 n f 1)
      ((Representation.mem_invariants _ _).1 v.2 (x⁻¹ : GS S ⧸ HE7 h2 n).out)
    change indEv h2 n (v.1 : IndE7 h2 n) ((x⁻¹ : GS S ⧸ HE7 h2 n).out⁻¹ • 1) =
      indEv h2 n (v.1 : IndE7 h2 n) 1 at h
    rw [smul_quotE7, mul_one, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_inv] at h
    rw [indEv_indMk]
    exact h.symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `H⁰(H_ℝ, Ind_n)`: `H_ℝ` acts trivially, so the invariants are all of `Ind_n`. -/
def invIndR : (resInd h2 n).ρ.invariants ≃+ IndE7 h2 n where
  toFun v := (v.1 : IndE7 h2 n)
  invFun v := ⟨v, fun g => htrivInd h2 n g v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem finrank_H0_indRep :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 0 (indRep h2 n))) = 1 := by
  rw [LinearEquiv.finrank_eq ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).mapIso
    (ContinuousCohomology.zeroIso (indRep h2 n))).toLinearEquiv]
  exact (finrank_eq_of_addEquiv (invIndG h2 n)).trans (Module.finrank_self (ZMod 2))

theorem finrank_H0_resInd :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 0 (resInd h2 n))) = 2 ^ n := by
  rw [LinearEquiv.finrank_eq ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).mapIso
    (ContinuousCohomology.zeroIso (resInd h2 n))).toLinearEquiv]
  exact (finrank_eq_of_addEquiv (invIndR h2 n)).trans (finrank_indE7 h2 n)

theorem finite_H0_resInd :
    Finite ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 0 (resInd h2 n))) :=
  Finite.of_equiv _ ((invIndR h2 n).symm.trans
    ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).mapIso
      (ContinuousCohomology.zeroIso (resInd h2 n))).toLinearEquiv.symm.toAddEquiv).toEquiv

theorem finite_H1_resInd :
    Finite ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 1 (resInd h2 n))) :=
  Finite.of_equiv _ (mackeyRealE7_one h2 n).symm.toEquiv

theorem finrank_H1_resInd :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 1 (resInd h2 n))) = 2 ^ n :=
  (finrank_eq_of_addEquiv (mackeyRealE7_one h2 n)).trans (finrank_indE7 h2 n)

theorem finrank_H2_resInd :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 2 (resInd h2 n))) = 2 ^ n :=
  (finrank_eq_of_addEquiv (mackeyRealE7_two h2 n)).trans (finrank_indE7 h2 n)

theorem finrank_H1_indRep (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 1 (indRep h2 n))) = 2 ^ n + sE7 h2 n :=
  (finrank_eq_of_addEquiv (shapiroE7_one h2 n)).trans (E7_1 h2 n hL1 hL2 hW).1

theorem finrank_H2_indRep (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n)
    (hW : WeberE7 h2) :
    Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 2 (indRep h2 n))) = 2 ^ n + sE7 h2 n - 1 :=
  (finrank_eq_of_addEquiv (shapiroE7_two h2 n)).trans (E7_2 h2 n hL1 hL2 hL3 hW).1

attribute [local instance] numberField_KE7 in
/-- `H²(H_n, 𝔽₂)` is finite (it is the kernel of `Σ` on a finite `𝔽₂`-space). -/
theorem finite_H2Z2 (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n)
    (hW : WeberE7 h2) : Finite (H2 (HE7 h2 n) (ZMod 2)) := by
  classical
  obtain ⟨e3⟩ := hL3
  have hfS : Finite (SnE7 h2 n) := (SnE7_finite h2 n).to_subtype
  have := Fintype.ofFinite (SnE7 h2 n)
  have e : H2 (HE7 h2 n) (ZMod 2) ≃+ torsTwo (sigmaGen (SnE7 h2 n) (RealPlE7 h2 n)).ker :=
    ((h2Equiv h2 n hL1 hL2 hW).trans (torsTwoPrimary _)).trans (torsTwoCongr e3)
  exact Finite.of_equiv _ (e.trans (torsTwoKerSigmaEquiv _ _).symm).symm.toEquiv

theorem finite_H1_indRep (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    Module.Finite (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 1 (indRep h2 n))) :=
  Module.finite_of_finrank_pos (by rw [finrank_H1_indRep h2 n hL1 hL2 hW]; positivity)

theorem finite_H2_indRep (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n)
    (hW : WeberE7 h2) :
    Finite ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology 2 (indRep h2 n))) := by
  have := locallyCompactSpace_HE7 h2 n
  have := finite_H2Z2 h2 n hL1 hL2 hL3 hW
  exact Finite.of_equiv _ (((shapiroE7_two h2 n).trans (h2Bridge (HE7 h2 n)).symm).symm).toEquiv

/-- Restriction to `H_ℝ` is injective in degree zero. -/
theorem injective_resInd0 :
    Function.Injective (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 0).hom := by
  have h := TauCeti.ContinuousCohomology.mono_res_zero (Subgroup.zpowers (conjE7 S)) (indRep h2 n)
  have hm : Mono (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 0) := by
    have h2' : Mono ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map
        (TauCeti.ContinuousCohomology.res (Subgroup.zpowers (conjE7 S)) (indRep h2 n) 0)) :=
      inferInstance
    exact h2'
  exact (ModuleCat.mono_iff_injective _).1 hm

/-- The long exact sequence count at `H^{q+1}` of the positive complex. -/
theorem finrank_posComplex_succ (X : TopRep (ZMod 2) (GS S)) (H : Subgroup (GS S)) (q : ℕ)
    [FiniteDimensional (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* GS S) X)))]
    [FiniteDimensional (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
      (continuousCohomology (q + 1) X))] :
    Module.finrank (ZMod 2) ((posComplex X H).homology ((q + 1 : ℕ) : ℤ)) +
        Module.finrank (ZMod 2) (LinearMap.range (resCohomology X H q).hom) +
        Module.finrank (ZMod 2) (LinearMap.range (resCohomology X H (q + 1)).hom) =
      Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
        (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* GS S) X))) +
      Module.finrank (ZMod 2) ((forget₂ (TopModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).obj
        (continuousCohomology (q + 1) X)) :=
  finrank_mid_of_exact (resCohomology X H q).hom (cohomologyToPos X H q).hom
    (posToCohomology X H (q + 1)).hom (resCohomology X H (q + 1)).hom
    (exact_resCohomology_cohomologyToPos X H q).moduleCat_range_eq_ker
    (exact_cohomologyToPos_posToCohomology X H q).moduleCat_range_eq_ker
    (exact_posToCohomology_resCohomology X H (q + 1)).moduleCat_range_eq_ker

/-- The positive complex of `Ind_n` is the one at `⟨conjE7 S⟩`. -/
theorem posC_indE7_eq : posC S (ZMod 2) (IndE7 h2 n) =
    posComplex (indRep h2 n) (Subgroup.zpowers (conjE7 S)) :=
  congrArg (posComplex (indRep h2 n)) (hrealS_eq_zpowers S)

/-- **`dim H¹(posC S 𝔽₂ Ind_n) = 2^n + s_n - 1` and `dim H²(posC S 𝔽₂ Ind_n) = s_n - 1`**
(tex 7472–7479). -/
theorem E7G_dims (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n)
    (hW : WeberE7 h2) :
    Module.finrank (ZMod 2) ((posC S (ZMod 2) (IndE7 h2 n)).homology 1) =
        2 ^ n + sE7 h2 n - 1 ∧
      Module.finrank (ZMod 2) ((posC S (ZMod 2) (IndE7 h2 n)).homology 2) = sE7 h2 n - 1 := by
  rw [posC_indE7_eq]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hs1 : Function.Surjective
      (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 1).hom := surj_resInd1 h2 n hL1
  have hs2 : Function.Surjective
      (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 2).hom := surj_resInd2 h2 n hL1
  have hr0 : Module.finrank (ZMod 2) (LinearMap.range
      (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 0).hom) = 1 := by
    rw [LinearMap.finrank_range_of_inj (injective_resInd0 h2 n), finrank_H0_indRep]
  have hr1 : Module.finrank (ZMod 2) (LinearMap.range
      (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 1).hom) = 2 ^ n := by
    rw [LinearMap.range_eq_top.2 hs1, finrank_top, finrank_H1_resInd]
  have hr2 : Module.finrank (ZMod 2) (LinearMap.range
      (resCohomology (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 2).hom) = 2 ^ n := by
    rw [LinearMap.range_eq_top.2 hs2, finrank_top, finrank_H2_resInd]
  constructor
  · have := finite_H0_resInd h2 n
    have := finite_H1_indRep h2 n hL1 hL2 hW
    have h := finrank_posComplex_succ (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 0
    rw [hr0, hr1, finrank_H0_resInd, finrank_H1_indRep h2 n hL1 hL2 hW] at h
    change Module.finrank (ZMod 2) ((posComplex (indRep h2 n)
      (Subgroup.zpowers (conjE7 S))).homology ((0 + 1 : ℕ) : ℤ)) = _
    omega
  · have := finite_H1_resInd h2 n
    have := finite_H2_indRep h2 n hL1 hL2 hL3 hW
    have h := finrank_posComplex_succ (indRep h2 n) (Subgroup.zpowers (conjE7 S)) 1
    rw [hr1, hr2, finrank_H1_resInd, finrank_H2_indRep h2 n hL1 hL2 hL3 hW] at h
    change Module.finrank (ZMod 2) ((posComplex (indRep h2 n)
      (Subgroup.zpowers (conjE7 S))).homology ((1 + 1 : ℕ) : ℤ)) = _
    omega

end Dims

end ZInQ.Manuscript.RC.Even.E7
