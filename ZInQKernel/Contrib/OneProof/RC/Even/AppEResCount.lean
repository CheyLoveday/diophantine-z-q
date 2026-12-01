import ZInQKernel.Contrib.OneProof.RC.Even.AppEResRealK
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResSBound
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

/-!
# E7, the residual dimension count on Mathlib's `continuousCohomology`

The coefficient object is `F2E7 H := TauCeti.ofDiscreteModule (ZMod 2) H (ZMod 2)`, the trivial
`H`-module `𝔽₂`, and `resE7 h2 n q i` is the restriction from `H_n` to `⟨c_q⟩`
(`ContinuousCohomology.map` along the inclusion, identity on `𝔽₂`). The explicit computations of
the earlier files are transported along the world's comparison
`TopRep.explicitH{1,2}AddEquivContinuousCohomologyOfDiscrete` (`h1Bridge`, `h2Bridge`), which is
natural for restriction (`resE7_h1Bridge`, `resE7_h2Bridge`).

* **E7.1** `E7_1`: `dim H¹(H_n, 𝔽₂) = 2^n + s_n`, and every pattern `ε : G_S ⧸ H_n → 𝔽₂` is
  realized by restrictions to the real conjugations `⟨c_q⟩`.
* **E7.2** `E7_2`: `dim H²(H_n, 𝔽₂) = 2^n + s_n - 1`, and the same surjectivity in degree `2`
  (by the cup square).
* **E7.r** `E7_r`: `dim H^i(⟨c_q⟩, 𝔽₂) = 1` for `i = 1, 2`.
* **E7.3** `E7_3`: `s_n` is bounded uniformly in `n`.

All statements hold for every `n ≥ 0`. The cited inputs (`NSW834`, `NSW8311ii`, `NSW8311iii`,
`WeberE7`) are hypotheses; see their docstrings for the verbatim quotations.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT TauCeti.ContCohomology CategoryTheory

attribute [local instance] trivZ2 continuousSMul_trivZ2

/-- The trivial action of `H` on `𝔽₂` commutes with the scalars. -/
theorem smulCommClass_trivZ2 (H : Type*) [Monoid H] : SMulCommClass H (ZMod 2) (ZMod 2) :=
  ⟨fun _ _ _ => rfl⟩

attribute [local instance] smulCommClass_trivZ2

set_option synthInstance.maxHeartbeats 400000

/-- **The trivial `H`-module `𝔽₂`**, as a discrete object of `TopRep (ZMod 2) H`. -/
def F2E7 (H : Type) [Group H] : TopRep (ZMod 2) H :=
  TauCeti.ofDiscreteModule (ZMod 2) H (ZMod 2)

/-- The carrier of `F2E7 H` is discrete. A local instance here; a consumer adds
`attribute [local instance] ZInQ.Manuscript.RC.Even.E7.discreteTopology_F2E7`. -/
theorem discreteTopology_F2E7 (H : Type) [Group H] : DiscreteTopology (F2E7 H) :=
  inferInstanceAs (DiscreteTopology (ZMod 2))

attribute [local instance] discreteTopology_F2E7

/-- The identity of `𝔽₂`, as a morphism from the restriction of `F2E7 H_n` to `F2E7 ⟨c_q⟩`. -/
def resHomE7 {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ) (q : GS S ⧸ HE7 h2 n) :
    TopRep.res ((TauCeti.ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers (cE7 h2 n q))) :
      Subgroup.zpowers (cE7 h2 n q) →* HE7 h2 n) (F2E7 (HE7 h2 n)) ⟶
      F2E7 (Subgroup.zpowers (cE7 h2 n q)) :=
  TauCeti.ofDiscreteModulePair _ LinearMap.id fun _ _ => rfl

/-- **Restriction from `H_n` to `⟨c_q⟩`.** -/
def resE7 {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ) (q : GS S ⧸ HE7 h2 n) (i : ℕ) :
    continuousCohomology i (F2E7 (HE7 h2 n)) ⟶
      continuousCohomology i (F2E7 (Subgroup.zpowers (cE7 h2 n q))) :=
  ContinuousCohomology.map (TauCeti.ContinuousMonoidHom.subgroupSubtype _) (resHomE7 h2 n q) i

section Bridge

attribute [local instance high] TopRep.distribMulAction

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

omit [IsTopologicalGroup Γ] in
theorem continuousSMul_F2E7 : ContinuousSMul Γ (F2E7 Γ) := ⟨continuous_snd⟩

attribute [local instance] continuousSMul_F2E7

/-- `𝔽₂` and the carrier of `F2E7 Γ`. -/
def eF2 : ZMod 2 ≃+ (F2E7 Γ).V := AddEquiv.refl (ZMod 2)

/-- The explicit `H¹(Γ, 𝔽₂)` for the two (equal) trivial actions. -/
def cf1 : H1 Γ (ZMod 2) ≃+ H1 Γ (F2E7 Γ) :=
  @explicitCoeff1Equiv Γ _ _ (ZMod 2) _ _ _ _ _ (F2E7 Γ) _ _ _ (TopRep.distribMulAction (F2E7 Γ))
    (continuousSMul_F2E7 Γ) (eF2 Γ) continuous_of_discreteTopology
    continuous_of_discreteTopology fun _ _ => rfl

/-- The explicit `H²(Γ, 𝔽₂)` for the two (equal) trivial actions. -/
def cf2 : H2 Γ (ZMod 2) ≃+ H2 Γ (F2E7 Γ) :=
  @explicitCoeff2Equiv Γ _ _ (ZMod 2) _ _ _ _ _ _ (F2E7 Γ) _ _ _
    (TopRep.distribMulAction (F2E7 Γ)) (continuousSMul_F2E7 Γ) (eF2 Γ)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ => rfl

/-- **The degree-one bridge** from the explicit `H¹(Γ, 𝔽₂)` to `continuousCohomology 1`. -/
def h1Bridge : H1 Γ (ZMod 2) ≃+ continuousCohomology 1 (F2E7 Γ) :=
  (cf1 Γ).trans (TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (F2E7 Γ))

theorem h1Bridge_apply (y : H1 Γ (ZMod 2)) :
    h1Bridge Γ y = TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete (F2E7 Γ) (cf1 Γ y) :=
  rfl

/-- **The degree-two bridge** (`Γ` locally compact). -/
def h2Bridge [LocallyCompactSpace Γ] : H2 Γ (ZMod 2) ≃+ continuousCohomology 2 (F2E7 Γ) :=
  (cf2 Γ).trans (TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (F2E7 Γ))

theorem h2Bridge_apply [LocallyCompactSpace Γ] (y : H2 Γ (ZMod 2)) :
    h2Bridge Γ y = TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete (F2E7 Γ) (cf2 Γ y) :=
  rfl

end Bridge

section Naturality

attribute [local instance high] TopRep.distribMulAction
attribute [local instance] continuousSMul_F2E7

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

set_option maxHeartbeats 800000 in
/-- **Restriction commutes with the degree-one bridge.** -/
theorem resE7_h1Bridge (q : GS S ⧸ HE7 h2 n) (x : H1 (HE7 h2 n) (ZMod 2)) :
    resE7 h2 n q 1 (h1Bridge (HE7 h2 n) x) =
      h1Bridge (Subgroup.zpowers (cE7 h2 n q))
        (explicitRes1 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n q)) x) := by
  rw [resE7, h1Bridge_apply, h1Bridge_apply,
    TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map (F2E7 (HE7 h2 n))
      (F2E7 (Subgroup.zpowers (cE7 h2 n q)))
      (TauCeti.ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers (cE7 h2 n q)))
      (resHomE7 h2 n q) (AddMonoidHom.id (ZMod 2))
      (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

set_option maxHeartbeats 800000 in
/-- **Restriction commutes with the degree-two bridge.** -/
theorem resE7_h2Bridge (q : GS S ⧸ HE7 h2 n) [LocallyCompactSpace (HE7 h2 n)]
    [LocallyCompactSpace (Subgroup.zpowers (cE7 h2 n q))] (x : H2 (HE7 h2 n) (ZMod 2)) :
    resE7 h2 n q 2 (h2Bridge (HE7 h2 n) x) =
      h2Bridge (Subgroup.zpowers (cE7 h2 n q))
        (explicitRes2 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n q)) x) := by
  rw [resE7, h2Bridge_apply, h2Bridge_apply,
    TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map (F2E7 (HE7 h2 n))
      (F2E7 (Subgroup.zpowers (cE7 h2 n q)))
      (TauCeti.ContinuousMonoidHom.subgroupSubtype (Subgroup.zpowers (cE7 h2 n q)))
      (resHomE7 h2 n q) (AddMonoidHom.id (ZMod 2))
      (fun _ => rfl) (fun _ _ => rfl)]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H c => rfl

end Naturality

section Statements

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

theorem compactSpace_HE7 : CompactSpace (HE7 h2 n) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (HE7_isOpen h2 n)).isCompact

theorem locallyCompactSpace_HE7 : LocallyCompactSpace (HE7 h2 n) := by
  have := compactSpace_HE7 h2 n
  infer_instance

theorem locallyCompactSpace_zpowers (q : GS S ⧸ HE7 h2 n) :
    LocallyCompactSpace (Subgroup.zpowers (cE7 h2 n q)) := by
  have := discreteTopology_zpowers (cE7_sq h2 n q)
  infer_instance

/-- **E7.r**: `dim_{𝔽₂} H^i(⟨c_q⟩, 𝔽₂) = 1` for `i = 1, 2`. -/
theorem E7_r (q : GS S ⧸ HE7 h2 n) :
    Module.finrank (ZMod 2) (continuousCohomology 1 (F2E7 (Subgroup.zpowers (cE7 h2 n q)))) = 1 ∧
    Module.finrank (ZMod 2) (continuousCohomology 2 (F2E7 (Subgroup.zpowers (cE7 h2 n q)))) = 1 := by
  have := locallyCompactSpace_zpowers h2 n q
  constructor
  · rw [← finrank_eq_of_addEquiv (((h1Bridge _).symm.trans
      (h1C (cE7_sq h2 n q) (cE7_ne_one h2 n q))).symm), Module.finrank_self]
  · rw [← finrank_eq_of_addEquiv (((h2Bridge _).symm.trans
      (h2C (cE7_sq h2 n q) (cE7_ne_one h2 n q))).symm), Module.finrank_self]

/-- **E7.1**: `dim_{𝔽₂} H¹(H_n, 𝔽₂) = 2^n + s_n`, and every sign pattern on the real places is
realized: for every `ε : G_S ⧸ H_n → 𝔽₂` there is a class whose restriction to `⟨c_q⟩` vanishes
exactly when `ε q = 0`. -/
theorem E7_1 (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hW : WeberE7 h2) :
    Module.finrank (ZMod 2) (continuousCohomology 1 (F2E7 (HE7 h2 n))) = 2 ^ n + sE7 h2 n ∧
    ∀ ε : GS S ⧸ HE7 h2 n → ZMod 2, ∃ x : continuousCohomology 1 (F2E7 (HE7 h2 n)),
      ∀ q : GS S ⧸ HE7 h2 n, (resE7 h2 n q 1 x = 0 ↔ ε q = 0) := by
  constructor
  · let _ := modH1Z2 (HE7 h2 n)
    rw [← finrank_eq_of_addEquiv (h1Bridge (HE7 h2 n))]
    exact finrank_H1Z2 h2 n hL1 hL2 hW
  · intro ε
    obtain ⟨χ, hχ⟩ := real_surj_H1 h2 n hL1 ε
    refine ⟨h1Bridge (HE7 h2 n) (χ : H1 (HE7 h2 n) (ZMod 2)), fun q => ?_⟩
    rw [resE7_h1Bridge, ← hχ q, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

/-- **E7.2**: `dim_{𝔽₂} H²(H_n, 𝔽₂) = 2^n + s_n - 1`, and every sign pattern on the real places is
realized in degree `2` (by the cup square of a degree-one class realizing it). -/
theorem E7_2 (hL1 : NSW834 S) (hL2 : NSW8311ii h2 n) (hL3 : NSW8311iii h2 n) (hW : WeberE7 h2) :
    Module.finrank (ZMod 2) (continuousCohomology 2 (F2E7 (HE7 h2 n))) = 2 ^ n + sE7 h2 n - 1 ∧
    ∀ ε : GS S ⧸ HE7 h2 n → ZMod 2, ∃ x : continuousCohomology 2 (F2E7 (HE7 h2 n)),
      ∀ q : GS S ⧸ HE7 h2 n, (resE7 h2 n q 2 x = 0 ↔ ε q = 0) := by
  have := locallyCompactSpace_HE7 h2 n
  constructor
  · let _ := modH2Z2 (HE7 h2 n)
    rw [← finrank_eq_of_addEquiv (h2Bridge (HE7 h2 n))]
    exact finrank_H2Z2 h2 n hL1 hL2 hL3 hW
  · intro ε
    obtain ⟨y, hy⟩ := real_surj_H2 h2 n hL1 ε
    refine ⟨h2Bridge (HE7 h2 n) y, fun q => ?_⟩
    have := locallyCompactSpace_zpowers h2 n q
    rw [resE7_h2Bridge, ← hy q, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

/-- **E7.3**: `s_n` is bounded uniformly in `n`. -/
theorem E7_3 : ∃ s : ℕ, ∀ m : ℕ, sE7 h2 m ≤ s := sE7_bounded h2

end Statements

end ZInQ.Manuscript.RC.Even.E7
