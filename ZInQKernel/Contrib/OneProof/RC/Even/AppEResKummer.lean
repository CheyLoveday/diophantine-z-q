import ZInQKernel.Contrib.OneProof.RC.Even.AppEResClassS
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResSigma

/-!
# E7, the Kummer count: `dim H¹(H_n, 𝔽₂) = 2^n + s_n` and `dim H²(H_n, 𝔽₂) = 2^n + s_n - 1`

From the Kummer sequence `0 → 𝔽₂ → 𝒪_S^× —2→ 𝒪_S^× → 0` of discrete `H_n`-modules
(`kummerSES`, from NSW (8.3.4)) and the explicit long exact sequence of the world
(`TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_*`):

* `H¹(H_n, 𝒪_S^×) ≅ Cl_S(K_n)` (NSW (8.3.11)(ii)) has odd order (Weber, `not_two_dvd_card_ClS`),
  so it has no `2`-torsion and is `2`-divisible (`H1MS_eq_zero_of_two_nsmul`, `H1MS_two_dvd`);
* hence `δ⁰ : H⁰(H_n, 𝒪_S^×) → H¹(H_n, 𝔽₂)` is onto with kernel `2 H⁰`, and
  `H¹(H_n, 𝔽₂) ≅ H⁰(H_n, 𝒪_S^×)/2 ≅ O_{K_n,S_n}^×/2` (`h1Equiv`, with NSW (8.3.11)(i) proved),
  of dimension `r_n + s_n = 2^n + s_n` by the S-unit count (`finrank_H1Z2`);
* and `δ¹ = 0`, so `H²(H_n, 𝔽₂) ≅ H²(H_n, 𝒪_S^×)[2]` (`h2Equiv`), which by NSW (8.3.11)(iii) is
  `ker(Σ)[2]`, of dimension `s_n + r_n - 1 = 2^n + s_n - 1` (`finrank_H2Z2`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain TauCeti.ContCohomology

attribute [local instance] numberField_KE7 algZS msAction msTop discreteTopology_MS trivZ2
  continuousSMul_MS

/-- The trivial action on the discrete `𝔽₂` is continuous. -/
theorem continuousSMul_trivZ2 (G : Type*) [Monoid G] [TopologicalSpace G] :
    ContinuousSMul G (ZMod 2) := ⟨continuous_snd⟩

attribute [local instance] continuousSMul_trivZ2

set_option synthInstance.maxHeartbeats 400000

theorem zmod_two_nsmul (t : ZMod 2) : 2 • t = 0 := by
  have h : ∀ s : ZMod 2, 2 • s = 0 := by decide
  exact h t

section Generic

variable (G : Type) [Group G] [TopologicalSpace G]

/-- `H¹(G, 𝔽₂)` is killed by `2`. -/
theorem two_nsmul_H1Z2 (x : H1 G (ZMod 2)) : 2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hc : 2 • c = 0 := Subtype.ext (funext fun g => by
      rw [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_zero, Pi.zero_apply]
      exact zmod_two_nsmul _)
    rw [hc, QuotientAddGroup.mk_zero]

variable [ContinuousMul G]

/-- `H²(G, 𝔽₂)` is killed by `2`. -/
theorem two_nsmul_H2Z2 (x : H2 G (ZMod 2)) : 2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hc : 2 • c = 0 := Subtype.ext (funext fun g => by
      rw [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_zero, Pi.zero_apply]
      exact zmod_two_nsmul _)
    rw [hc, QuotientAddGroup.mk_zero]

/-- The `𝔽₂`-vector space structure of `H¹(G, 𝔽₂)`. -/
abbrev modH1Z2 : Module (ZMod 2) (H1 G (ZMod 2)) := AddCommGroup.zmodModule (two_nsmul_H1Z2 G)

/-- The `𝔽₂`-vector space structure of `H²(G, 𝔽₂)`. -/
abbrev modH2Z2 : Module (ZMod 2) (H2 G (ZMod 2)) := AddCommGroup.zmodModule (two_nsmul_H2Z2 G)

end Generic

section Count

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ) (hL1 : NSW834 S)

theorem coeff0_proj (x : H0 (HE7 h2 n) (MS S)) :
    explicitCoeff0 (HE7 h2 n) (MS S) (kummerSES h2 n hL1).projDistribMulActionHom x = 2 • x :=
  Subtype.ext (by rw [coe_explicitCoeff0, AddSubgroup.coe_nsmul]; rfl)

theorem coeff1_proj (x : H1 (HE7 h2 n) (MS S)) :
    explicitCoeff1 (HE7 h2 n) (MS S) (kummerSES h2 n hL1).projDistribMulActionHom
      continuous_of_discreteTopology x = 2 • x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff1_mk, ← QuotientAddGroup.mk_nsmul]
    congr 1

theorem coeff2_proj (x : H2 (HE7 h2 n) (MS S)) :
    explicitCoeff2 (HE7 h2 n) (MS S) (kummerSES h2 n hL1).projDistribMulActionHom
      continuous_of_discreteTopology x = 2 • x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, ← QuotientAddGroup.mk_nsmul]
    congr 1

variable {h2 n} in
/-- `H¹(H_n, 𝒪_S^×)` has no `2`-torsion (NSW (8.3.11)(ii) and Weber). -/
theorem H1MS_eq_zero_of_two_nsmul (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2)
    {y : H1 (HE7 h2 n) (MS S)} (hy : 2 • y = 0) : y = 0 := by
  obtain ⟨e⟩ := hL2
  obtain ⟨hfin, hodd⟩ := not_two_dvd_card_ClS h2 n hW
  have h1 : (Additive.toMul (e y)) ^ 2 = 1 := by
    rw [← toMul_nsmul, ← map_nsmul, hy, map_zero]
    rfl
  have h2' := eq_one_of_sq_eq_one_of_odd hodd h1
  apply e.injective
  rw [map_zero]
  exact h2'

variable {h2 n} in
/-- `H¹(H_n, 𝒪_S^×)` is `2`-divisible (NSW (8.3.11)(ii) and Weber). -/
theorem H1MS_two_dvd (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) (y : H1 (HE7 h2 n) (MS S)) :
    ∃ z, 2 • z = y := by
  obtain ⟨e⟩ := hL2
  obtain ⟨hfin, hodd⟩ := not_two_dvd_card_ClS h2 n hW
  obtain ⟨w, hw⟩ := exists_sq_eq_of_odd hodd (Additive.toMul (e y))
  refine ⟨e.symm (Additive.ofMul w), e.injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_ofMul, hw]

/-- **`δ⁰` is onto `H¹(H_n, 𝔽₂)`.** -/
theorem delta0_surjective (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    Function.Surjective (kummerSES h2 n hL1).explicitDelta0 := by
  intro x
  have hx : x ∈ (kummerSES h2 n hL1).explicitDelta0.range := by
    rw [DiscreteShortExact.explicitLongExact_H1A, AddMonoidHom.mem_ker]
    apply H1MS_eq_zero_of_two_nsmul hL2 hW
    rw [← map_nsmul, two_nsmul_H1Z2, map_zero]
  exact hx

theorem ker_delta0 :
    (kummerSES h2 n hL1).explicitDelta0.ker = twoA (H0 (HE7 h2 n) (MS S)) := by
  rw [← DiscreteShortExact.explicitLongExact_H0C]
  ext x
  rw [AddMonoidHom.mem_range, mem_twoA]
  simp only [coeff0_proj]

/-- **`H¹(H_n, 𝔽₂) ≅ H⁰(H_n, 𝒪_S^×)/2`.** -/
def h1Equiv (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    ModTwo (H0 (HE7 h2 n) (MS S)) ≃+ H1 (HE7 h2 n) (ZMod 2) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_delta0 h2 n hL1).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (delta0_surjective h2 n hL1 hL2 hW))

/-- The number of infinite places of `K_n` is `2^n`. -/
theorem card_infinitePlace_KE7 : Fintype.card (InfinitePlace (KE7 h2 n)) = 2 ^ n := by
  have := isTotallyReal_KE7 h2 n
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank, finrank_KE7]

include hL1 in
/-- **`dim_{𝔽₂} H¹(H_n, 𝔽₂) = 2^n + s_n`** (explicit model). -/
theorem finrank_H1Z2 (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    @Module.finrank (ZMod 2) (H1 (HE7 h2 n) (ZMod 2)) _ _ (modH1Z2 _) = 2 ^ n + sE7 h2 n := by
  let _ := modTwoModule (H0 (HE7 h2 n) (MS S))
  let _ := modH1Z2 (HE7 h2 n)
  rw [← finrank_eq_of_addEquiv (h1Equiv h2 n hL1 hL2 hW)]
  change d2 (H0 (HE7 h2 n) (MS S)) = _
  rw [d2_eq_of_addEquiv (H0Equiv h2 n),
    d2_sUnit (KE7 h2 n) (SnE7 h2 n) (rhoE7 h2 n) (SnE7_finite h2 n), card_infinitePlace_KE7]
  rfl

/-- **`δ¹ = 0`**: `H¹(H_n, 𝒪_S^×)` is `2`-divisible. -/
theorem delta1_eq_zero (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) (y : H1 (HE7 h2 n) (MS S)) :
    (kummerSES h2 n hL1).explicitDelta1 y = 0 := by
  rw [← AddMonoidHom.mem_ker, ← DiscreteShortExact.explicitLongExact_H1C]
  obtain ⟨z, rfl⟩ := H1MS_two_dvd hL2 hW y
  exact ⟨z, coeff1_proj h2 n hL1 z⟩

theorem coeff2_incl_injective (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    Function.Injective (explicitCoeff2 (HE7 h2 n) (ZMod 2)
      (kummerSES h2 n hL1).inclDistribMulActionHom continuous_of_discreteTopology) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ (kummerSES h2 n hL1).explicitDelta1.range := by
    rw [DiscreteShortExact.explicitLongExact_H2A]
    exact hx
  obtain ⟨y, rfl⟩ := hmem
  exact delta1_eq_zero h2 n hL1 hL2 hW y

theorem range_coeff2_incl :
    (explicitCoeff2 (HE7 h2 n) (ZMod 2) (kummerSES h2 n hL1).inclDistribMulActionHom
      continuous_of_discreteTopology).range = torsTwo (H2 (HE7 h2 n) (MS S)) := by
  rw [DiscreteShortExact.explicitLongExact_H2B]
  ext y
  rw [AddMonoidHom.mem_ker, mem_torsTwo, coeff2_proj]

/-- **`H²(H_n, 𝔽₂) ≅ H²(H_n, 𝒪_S^×)[2]`.** -/
def h2Equiv (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    H2 (HE7 h2 n) (ZMod 2) ≃+ torsTwo (H2 (HE7 h2 n) (MS S)) :=
  (AddMonoidHom.ofInjective (coeff2_incl_injective h2 n hL1 hL2 hW)).trans
    (AddEquiv.addSubgroupCongr (range_coeff2_incl h2 n hL1))

/-- An additive isomorphism restricts to the `2`-torsion. -/
def torsTwoCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    torsTwo A ≃+ torsTwo B where
  toFun x := ⟨e x, mem_torsTwo.2 (by rw [← map_nsmul, mem_torsTwo.1 x.2, map_zero])⟩
  invFun y := ⟨e.symm y, mem_torsTwo.2 (by rw [← map_nsmul, mem_torsTwo.1 y.2, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e _ _)

/-- The `2`-torsion lies in the `2`-primary part. -/
def torsTwoPrimary (A : Type*) [AddCommGroup A] : torsTwo A ≃+ torsTwo (twoPrimary A) where
  toFun x := ⟨⟨x, 1, by rw [pow_one]; exact mem_torsTwo.1 x.2⟩,
    mem_torsTwo.2 (Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact mem_torsTwo.1 x.2))⟩
  invFun y := ⟨y.1, mem_torsTwo.2 (by
    have := congrArg Subtype.val (mem_torsTwo.1 y.2)
    rwa [AddSubgroup.coe_nsmul] at this)⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' x y := rfl

/-- The real places of `K_n` are all its infinite places: `2^n` of them. -/
theorem card_realPl : Nat.card (RealPlE7 h2 n) = 2 ^ n := by
  have := isTotallyReal_KE7 h2 n
  rw [← card_infinitePlace_KE7 h2 n, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun w => IsTotallyReal.isReal w)

include hL1 in
/-- **`dim_{𝔽₂} H²(H_n, 𝔽₂) = 2^n + s_n - 1`** (explicit model). -/
theorem finrank_H2Z2 (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n) (hW : WeberE7 h2) :
    @Module.finrank (ZMod 2) (H2 (HE7 h2 n) (ZMod 2)) _ _ (modH2Z2 _) = 2 ^ n + sE7 h2 n - 1 := by
  classical
  obtain ⟨e3⟩ := hL3
  have hfS : Finite (SnE7 h2 n) := (SnE7_finite h2 n).to_subtype
  have := Fintype.ofFinite (SnE7 h2 n)
  let _ := modH2Z2 (HE7 h2 n)
  let _ : Module (ZMod 2) (torsTwo (sigmaGen (SnE7 h2 n) (RealPlE7 h2 n)).ker) :=
    AddCommGroup.zmodModule two_nsmul_torsTwo
  have e : H2 (HE7 h2 n) (ZMod 2) ≃+ torsTwo (sigmaGen (SnE7 h2 n) (RealPlE7 h2 n)).ker :=
    ((h2Equiv h2 n hL1 hL2 hW).trans (torsTwoPrimary _)).trans (torsTwoCongr e3)
  rw [finrank_eq_of_addEquiv e, finrank_torsTwo_ker_sigma]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_realPl, sE7]
    omega
  · rw [← Nat.card_eq_fintype_card (α := RealPlE7 h2 n), card_realPl]
    have := pow_pos (two_pos (α := ℕ)) n
    omega

end Count

end ZInQ.Manuscript.RC.Even.E7
