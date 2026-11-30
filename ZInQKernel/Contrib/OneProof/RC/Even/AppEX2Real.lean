import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Tower
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE7Bridge

/-!
# E9 X2a: the real degree-zero cohomology of the specialized tower

Fix lane (c)'s tower data `D`, a character `x`, and `X_{x,k} = towMx D x k`, with coefficient object
`towRep D x k = ofDiscreteModule (cycLevel (k+1)) G_S X_{x,k}` (what `posC` takes). Complex conjugation
`c = conjE7 S` generates `H_ℝ = HrealS S` (lane (c)'s `hrealS_eq_zpowers`).

`RealSplit D` (to be discharged at instantiation) records:
* `ψ(c) = 1` and `κ_k(c) = 1`;
* a basis `e⁺_k, e⁻_k` of `T_k` with `c e^±_k = ±χ₀(c) e^±_k`, compatible with the reductions `τ`.

Then `c` acts on `X_{x,k} = T_k ⊗ A_k` (`A_k = cycLevel (k+1)`) by `e^± ⊗ a ↦ ±e^± ⊗ a`, so:
* `realGen = e⁺ ⊗ 1` is `H_ℝ`-invariant. Its class is `realH0Gen ∈ H⁰(H_ℝ, X_{x,k})` (via `zeroIso`).
* `realIota : A_k → H⁰(H_ℝ, X_{x,k})`, `a ↦ a • realH0Gen`, is injective (`realIota_injective`).
* Every invariant is `a • realGen + b • (e⁻ ⊗ 1)` with `2b = 0` (`realInv_decomp`), so the cokernel of
  `realIota` is killed by `2` (`two_smul_sub_realIota`).
* The transitions send `realGen` to `realGen` (`towMxMu_realGen`) and kill the `2`-torsion part. So
  compatible families of invariants are exactly `(a_k • realGen_k)` with `(a_k)` compatible in
  `cycLevel` (`real_family_iff`): the real `H⁰` is free of rank one at the Iwasawa level.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.RealX2

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.E7
  TensorProduct

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2)

/-- The coefficient object of `posC` at level `k`. -/
abbrev towRep (k : ℕ) : TopRep (IwasawaLimit.cycLevel (k + 1)) (GS S) :=
  TauCeti.ofDiscreteModule (IwasawaLimit.cycLevel (k + 1)) (GS S) (towMx D x k)

/-- Its restriction to the real decomposition group, along lane (c)'s inclusion. -/
abbrev towRepR (k : ℕ) : TopRep (IwasawaLimit.cycLevel (k + 1)) (HrealS S) :=
  TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S) (towRep D x k)

/-- **The real data of the tower.** -/
structure RealSplit where
  hψ : D.ψ (conjE7 S) = 1
  hκ : ∀ k, D.κ k (conjE7 S) = 1
  /-- `basis k 0 = e⁺_k`, `basis k 1 = e⁻_k`. -/
  basis : ∀ k, Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (D.T k)
  eig_pos : ∀ k, conjE7 S • basis k 0 = ((D.χ₀ (conjE7 S) : ℤˣ) : ℤ) • basis k 0
  eig_neg : ∀ k, conjE7 S • basis k 1 = -(((D.χ₀ (conjE7 S) : ℤˣ) : ℤ) • basis k 1)
  compat_pos : ∀ k, D.τ k (basis (k + 1) 0) = basis k 0
  compat_neg : ∀ k, D.τ k (basis (k + 1) 1) = basis k 1

variable {D} (hR : RealSplit D)

/-- **The fixed real generator** `e⁺_k ⊗ 1`. -/
def realGen (k : ℕ) : towMx D x k :=
  TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 0) 1

/-- The companion `e⁻_k ⊗ 1`. -/
def realGenNeg (k : ℕ) : towMx D x k :=
  TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 1) 1

/-- The `cycLevel`-basis `e^± ⊗ 1` of `X_{x,k}`. -/
def xBasis (k : ℕ) : Module.Basis (Fin 2) (IwasawaLimit.cycLevel (k + 1)) (towMx D x k) :=
  TwTensor.basis _ (D.wtx x k) (hR.basis k)

theorem xBasis_zero (k : ℕ) : xBasis x hR k 0 = realGen x hR k := TwTensor.basis_apply _ _ _ _

theorem xBasis_one (k : ℕ) : xBasis x hR k 1 = realGenNeg x hR k := TwTensor.basis_apply _ _ _ _

theorem eq_repr (k : ℕ) (v : towMx D x k) :
    v = (xBasis x hR k).repr v 0 • realGen x hR k + (xBasis x hR k).repr v 1 • realGenNeg x hR k := by
  conv_lhs => rw [← (xBasis x hR k).sum_repr v]
  rw [Fin.sum_univ_two, xBasis_zero, xBasis_one]

theorem repr_smul_realGen (k : ℕ) (a b : IwasawaLimit.cycLevel (k + 1)) :
    (xBasis x hR k).repr (a • realGen x hR k + b • realGenNeg x hR k) 0 = a ∧
      (xBasis x hR k).repr (a • realGen x hR k + b • realGenNeg x hR k) 1 = b := by
  rw [← xBasis_zero, ← xBasis_one]
  simp

/-! ### The action of complex conjugation -/

include hR in
theorem wtx_conj (k : ℕ) :
    D.wtx x k (conjE7 S) = (((D.χ₀ (conjE7 S) : ℤˣ) : ℤ) : IwasawaLimit.cycLevel (k + 1)) := by
  rw [PosTowerData.wtx_apply, hR.hψ, hR.hκ k, map_one, Units.val_one, Int.cast_one, mul_one,
    inv_one, map_one, mul_one]

theorem tmul_neg_neg (k : ℕ) (t : D.T k) (a : IwasawaLimit.cycLevel (k + 1)) :
    TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (-t) (-a) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a := by
  change (-t) ⊗ₜ[ZMod (2 ^ (k + 1))] (-a) = t ⊗ₜ[ZMod (2 ^ (k + 1))] a
  rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

theorem tmul_neg_left (k : ℕ) (t : D.T k) (a : IwasawaLimit.cycLevel (k + 1)) :
    TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (-t) a =
      -TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a := TensorProduct.neg_tmul _ _

theorem conj_smul_pos (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    conjE7 S • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 0) a =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 0) a := by
  rw [TwTensor.gsmul_tmul, wtx_conj x hR, hR.eig_pos]
  rcases Int.units_eq_one_or (D.χ₀ (conjE7 S)) with h | h
  · rw [h, Units.val_one, one_smul, Int.cast_one, one_mul]
  · rw [h, Units.val_neg, Units.val_one, neg_one_smul, Int.cast_neg, Int.cast_one, neg_one_mul,
      tmul_neg_neg]

theorem conj_smul_neg (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    conjE7 S • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 1) a =
      -TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (hR.basis k 1) a := by
  rw [TwTensor.gsmul_tmul, wtx_conj x hR, hR.eig_neg, tmul_neg_left]
  rcases Int.units_eq_one_or (D.χ₀ (conjE7 S)) with h | h
  · rw [h, Units.val_one, one_smul, Int.cast_one, one_mul]
  · rw [h, Units.val_neg, Units.val_one, neg_one_smul, Int.cast_neg, Int.cast_one, neg_one_mul,
      tmul_neg_neg]

theorem conj_smul_decomp (k : ℕ) (a b : IwasawaLimit.cycLevel (k + 1)) :
    conjE7 S • (a • realGen x hR k + b • realGenNeg x hR k) =
      a • realGen x hR k - b • realGenNeg x hR k := by
  rw [smul_add, smul_comm (conjE7 S) a, smul_comm (conjE7 S) b, realGen, realGenNeg, conj_smul_pos,
    conj_smul_neg, smul_neg, sub_eq_add_neg]

/-! ### Invariants -/

/-- Invariance under `c` is invariance under `H_ℝ = ⟨c⟩`. -/
theorem fix_hrealS_of_conj {k : ℕ} {v : towMx D x k} (hv : conjE7 S • v = v) (g : HrealS S) :
    (g : GS S) • v = v := by
  have hg : (g : GS S) ∈ Subgroup.zpowers (conjE7 S) := by
    rw [← hrealS_eq_zpowers S]
    exact g.2
  have hle : Subgroup.zpowers (conjE7 S) ≤ MulAction.stabilizer (GS S) v :=
    Subgroup.zpowers_le.2 hv
  exact hle hg

theorem realGen_conj (k : ℕ) : conjE7 S • realGen x hR k = realGen x hR k :=
  conj_smul_pos x hR k 1

/-- **The fixed real generator is `H_ℝ`-invariant.** -/
theorem realGen_mem (k : ℕ) : realGen x hR k ∈ (towRepR D x k).ρ.invariants :=
  fun g => fix_hrealS_of_conj x (realGen_conj x hR k) g

/-- **Every `H_ℝ`-invariant is `a • e⁺ ⊗ 1 + b • e⁻ ⊗ 1` with `2b = 0`.** -/
theorem realInv_decomp {k : ℕ} {v : towMx D x k} (hv : v ∈ (towRepR D x k).ρ.invariants) :
    v = (xBasis x hR k).repr v 0 • realGen x hR k + (xBasis x hR k).repr v 1 • realGenNeg x hR k ∧
      2 • (xBasis x hR k).repr v 1 = 0 := by
  refine ⟨eq_repr x hR k v, ?_⟩
  have hc : conjE7 S • v = v := hv ⟨conjE7 S, by rw [hrealS_eq_zpowers]; exact Subgroup.mem_zpowers _⟩
  set a := (xBasis x hR k).repr v 0
  set b := (xBasis x hR k).repr v 1
  have h1 : a • realGen x hR k - b • realGenNeg x hR k =
      a • realGen x hR k + b • realGenNeg x hR k := by
    rw [← conj_smul_decomp, ← eq_repr x hR k v]
    exact hc
  have h2 : (b + b) • realGenNeg x hR k = 0 := by
    rw [add_smul]
    have h3 := congrArg (fun w => w - (a • realGen x hR k - b • realGenNeg x hR k)) h1
    simp only [sub_self] at h3
    rw [h3]
    abel
  have h4 := (repr_smul_realGen x hR k 0 (b + b)).2
  rw [zero_smul, zero_add, h2, map_zero, Finsupp.zero_apply] at h4
  rw [two_nsmul]
  exact h4.symm

/-- `a • realGen` is invariant. -/
theorem smul_realGen_mem (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    a • realGen x hR k ∈ (towRepR D x k).ρ.invariants := by
  refine fun g => fix_hrealS_of_conj x ?_ g
  rw [smul_comm, realGen_conj]

/-! ### Transitions -/

theorem towMxMu_realGen (k : ℕ) : towMxMu D x k (realGen x hR (k + 1)) = realGen x hR k := by
  rw [realGen, towMxMu_tmul, hR.compat_pos, map_one (IwasawaLimit.cycTransition (k + 1))]
  rfl

theorem towMxMu_realGenNeg (k : ℕ) :
    towMxMu D x k (realGenNeg x hR (k + 1)) = realGenNeg x hR k := by
  rw [realGenNeg, towMxMu_tmul, hR.compat_neg, map_one (IwasawaLimit.cycTransition (k + 1))]
  rfl

theorem cycLevel_two_pow_smul (n : ℕ) (a : IwasawaLimit.cycLevel n) : (2 ^ n : ℕ) • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ n)), ZMod.natCast_self, zero_smul]

theorem free_cycLevel (n : ℕ) : Module.Free (ZMod (2 ^ n)) (IwasawaLimit.cycLevel n) :=
  Module.Free.of_basis (MonoidAlgebra.basis (IwasawaLimit.CycGroup n) (ZMod (2 ^ n)))

/-- `cycTransition` kills the `2`-torsion. -/
theorem cycTransition_eq_zero_of_two_smul (k : ℕ) (b : IwasawaLimit.cycLevel (k + 1 + 1))
    (hb : 2 • b = 0) : IwasawaLimit.cycTransition (k + 1) b = 0 := by
  have := free_cycLevel (k + 1 + 1)
  obtain ⟨w, rfl⟩ := exists_eq_two_pow_smul (N := k + 1 + 1) (j := 1) (by omega) b
    (by rw [pow_one]; exact hb)
  rw [show k + 1 + 1 - 1 = k + 1 by omega, map_nsmul, cycLevel_two_pow_smul]

/-- **Transitions of invariants**: the `2`-torsion part dies. -/
theorem towMxMu_of_mem {k : ℕ} {v : towMx D x (k + 1)}
    (hv : v ∈ (towRepR D x (k + 1)).ρ.invariants) :
    towMxMu D x k v =
      IwasawaLimit.cycTransition (k + 1) ((xBasis x hR (k + 1)).repr v 0) • realGen x hR k := by
  obtain ⟨hdec, htwo⟩ := realInv_decomp x hR hv
  conv_lhs => rw [hdec]
  rw [map_add, towMxMu_smul, towMxMu_smul, towMxMu_realGen, towMxMu_realGenNeg,
    cycTransition_eq_zero_of_two_smul k _ htwo, zero_smul, add_zero]

/-- **Compatible families of `H_ℝ`-invariants are `(a_k • realGen_k)` with `(a_k)` compatible**:
the real `H⁰` is free of rank one on the fixed generator at the Iwasawa level. -/
theorem real_family_iff (v : ∀ k, towMx D x k) :
    ((∀ k, v k ∈ (towRepR D x k).ρ.invariants) ∧ ∀ k, towMxMu D x k (v (k + 1)) = v k) ↔
      ∃ a : ∀ k, IwasawaLimit.cycLevel (k + 1),
        (∀ k, IwasawaLimit.cycTransition (k + 1) (a (k + 1)) = a k) ∧
          ∀ k, v k = a k • realGen x hR k := by
  constructor
  · rintro ⟨hinv, hcomp⟩
    have hv : ∀ k, v k = IwasawaLimit.cycTransition (k + 1) ((xBasis x hR (k + 1)).repr (v (k + 1)) 0) •
        realGen x hR k := fun k => by rw [← hcomp k, towMxMu_of_mem x hR (hinv (k + 1))]
    refine ⟨fun k => (xBasis x hR k).repr (v k) 0, fun k => ?_, fun k => ?_⟩
    · have h := (repr_smul_realGen x hR k
        (IwasawaLimit.cycTransition (k + 1) ((xBasis x hR (k + 1)).repr (v (k + 1)) 0)) 0).1
      rw [zero_smul, add_zero, ← hv k] at h
      exact h.symm
    · change v k = (xBasis x hR k).repr (v k) 0 • realGen x hR k
      have h := (repr_smul_realGen x hR k
        (IwasawaLimit.cycTransition (k + 1) ((xBasis x hR (k + 1)).repr (v (k + 1)) 0)) 0).1
      rw [zero_smul, add_zero, ← hv k] at h
      rw [h]
      exact hv k
  · rintro ⟨a, ha, hv⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [hv k]
      exact smul_realGen_mem x hR k (a k)
    · rw [hv (k + 1), hv k, towMxMu_smul, towMxMu_realGen, ha k]

/-- The coefficient family of a compatible family of invariants is unique. -/
theorem real_family_unique (a a' : ∀ k, IwasawaLimit.cycLevel (k + 1))
    (h : ∀ k, a k • realGen x hR k = a' k • realGen x hR k) : a = a' := by
  funext k
  have h1 := (repr_smul_realGen x hR k (a k) 0).1
  have h2 := (repr_smul_realGen x hR k (a' k) 0).1
  rw [zero_smul, add_zero] at h1 h2
  rw [← h1, ← h2, h k]

/-! ### On `continuousCohomology 0` -/

/-- `H⁰(H_ℝ, X_{x,k}) ≃ X_{x,k}^{H_ℝ}` on underlying modules (`zeroIso`). -/
def h0EquivR (k : ℕ) :
    (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k)) ≃ₗ[
        IwasawaLimit.cycLevel (k + 1)]
      (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
        (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (↧↥(towRepR D x k).ρ.invariants) :=
  ((forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
    (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).mapIso
      (ContinuousCohomology.zeroIso (towRepR D x k))).toLinearEquiv

/-- The value in `X_{x,k}` of a class of `H⁰(H_ℝ, X_{x,k})`. -/
def h0Val (k : ℕ) : (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k)) →ₗ[
        IwasawaLimit.cycLevel (k + 1)] towMx D x k :=
  ((towRepR D x k).ρ.invariants.subtype).comp (h0EquivR x k).toLinearMap

theorem h0Val_injective (k : ℕ) : Function.Injective (h0Val (D := D) x k) :=
  Subtype.val_injective.comp (h0EquivR x k).injective

theorem h0Val_mem (k : ℕ) (z : (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k))) :
    h0Val x k z ∈ (towRepR D x k).ρ.invariants :=
  ((h0EquivR x k) z).2

/-- **The class of the fixed real generator** in `H⁰(H_ℝ, X_{x,k})`. -/
def realH0Gen (k : ℕ) : (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k)) :=
  (h0EquivR x k).symm ⟨realGen x hR k, realGen_mem x hR k⟩

theorem h0Val_realH0Gen (k : ℕ) : h0Val x k (realH0Gen x hR k) = realGen x hR k := by
  change ((h0EquivR x k) ((h0EquivR x k).symm ⟨realGen x hR k, realGen_mem x hR k⟩)).1 = _
  rw [LinearEquiv.apply_symm_apply]

/-- **`a ↦ a • realH0Gen`**, `cycLevel (k+1)`-linear. -/
def realIota (k : ℕ) : IwasawaLimit.cycLevel (k + 1) →ₗ[IwasawaLimit.cycLevel (k + 1)]
    (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k)) :=
  LinearMap.toSpanSingleton _ _ (realH0Gen x hR k)

theorem realIota_apply (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    realIota x hR k a = a • realH0Gen x hR k := rfl

theorem h0Val_realIota (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    h0Val x k (realIota x hR k a) = a • realGen x hR k := by
  rw [realIota_apply, LinearMap.map_smul, h0Val_realH0Gen]

/-- **`realIota` is injective.** -/
theorem realIota_injective (k : ℕ) : Function.Injective (realIota x hR k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a • realGen x hR k = 0 := by
    rw [← h0Val_realIota, ha, LinearMap.map_zero]
  have h2 := (repr_smul_realGen x hR k a 0).1
  rw [zero_smul, add_zero, h1, LinearEquiv.map_zero, Finsupp.zero_apply] at h2
  exact h2.symm

/-- **The cokernel of `realIota` is killed by `2`.** -/
theorem two_smul_sub_realIota (k : ℕ) (z : (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k))) :
    ∃ a, 2 • (z - realIota x hR k a) = 0 := by
  obtain ⟨hdec, htwo⟩ := realInv_decomp x hR (h0Val_mem x k z)
  refine ⟨(xBasis x hR k).repr (h0Val x k z) 0, h0Val_injective x k ?_⟩
  rw [LinearMap.map_smul_of_tower, LinearMap.map_sub, h0Val_realIota, LinearMap.map_zero]
  generalize (xBasis x hR k).repr (h0Val x k z) 0 = a at hdec
  generalize (xBasis x hR k).repr (h0Val x k z) 1 = b at hdec htwo
  rw [hdec, add_sub_cancel_left, ← smul_assoc, htwo, zero_smul]

/-- **The family form on `continuousCohomology 0`**: classes of `H⁰(H_ℝ, X_{x,k})` with compatible
values are exactly `realIota (a_k)` with `(a_k)` compatible in `cycLevel`. -/
theorem real_h0_family_iff (z : ∀ k, (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRepR D x k))) :
    (∀ k, towMxMu D x k (h0Val x (k + 1) (z (k + 1))) = h0Val x k (z k)) ↔
      ∃ a : ∀ k, IwasawaLimit.cycLevel (k + 1),
        (∀ k, IwasawaLimit.cycTransition (k + 1) (a (k + 1)) = a k) ∧
          ∀ k, z k = realIota x hR k (a k) := by
  constructor
  · intro hz
    obtain ⟨a, ha, hv⟩ := (real_family_iff x hR (fun k => h0Val x k (z k))).1
      ⟨fun k => h0Val_mem x k (z k), hz⟩
    exact ⟨a, ha, fun k => h0Val_injective x k (by rw [h0Val_realIota]; exact hv k)⟩
  · rintro ⟨a, ha, hz⟩ k
    rw [hz, hz, h0Val_realIota, h0Val_realIota, towMxMu_smul, towMxMu_realGen, ha]

end ZInQ.Manuscript.RC.Even.RealX2
