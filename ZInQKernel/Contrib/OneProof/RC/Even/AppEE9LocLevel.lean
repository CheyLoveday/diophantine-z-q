import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigma
import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Tower

/-! # E9 local model comparison: the `x`-specialization of a tower model, level by level

For a tower `D`, a character `x` and a tower model `Mo`, at each level `k`:
* `towSpecBeta D x k : Λ_{k+1} ⊗_{x} C⁺_k ⟶ C⁺(X_{x,k})`, the base change of the positive complexes along
  `charTow x k : R_k → Λ_{k+1} = ℤ/2^{k+1}[Γ_{k+1}]` through `towSpec`, an isomorphism
  (`isIso_towSpecBeta`);
* `e9LocLev Mo x k := E5.transfer (charTow x k) (towSpecBeta D x k) (Mo.Dk k) (Mo.g k)`:
  `[Λ_{k+1}^{n₁} → Λ_{k+1}^{n₂}] ⟶ C⁺(X_{x,k})`, a quasi-isomorphism (`quasiIso_e9LocLev`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT TensorProduct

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
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2) (k : ℕ)

/-- The coefficient comparison `Λ_{k+1} ⊗_{x} M_k → X_{x,k}` is bijective (PROVED). -/
theorem towSpec_baseChange_bijective :
    Function.Bijective (baseChangeCoeff (charTow x k) (towM D k) (towMx D x k)
      (towSpec D x k) (towSpec_smul D x k)) := by
  set φ := baseChangeCoeff (charTow x k) (towM D k) (towMx D x k)
    (towSpec D x k) (towSpec_smul D x k)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨m, rfl⟩ := towSpec_surjective D x k y
    refine ⟨scalarsAlongOf (charTow x k) 1 ⊗ₜ m, ?_⟩
    rw [baseChangeCoeff_tmul, one_smul]
  have hF := surjective_scalarsAlong_basis (charTow x k) (towBasis D k)
  set F := fun s : Fin 2 → IwasawaLimit.cycLevel (k + 1) =>
    ∑ i, scalarsAlongOf (charTow x k) (s i) ⊗ₜ[towR nb k] towBasis D k i
  have hcard : Nat.card (TensorProduct (towR nb k) (ScalarsAlong (charTow x k)) (towM D k)) ≤
      Nat.card (towMx D x k) := by
    calc Nat.card (TensorProduct (towR nb k) (ScalarsAlong (charTow x k)) (towM D k))
        ≤ Nat.card (Fin 2 → IwasawaLimit.cycLevel (k + 1)) := Nat.card_le_card_of_surjective F hF
      _ = Nat.card (towMx D x k) :=
        Nat.card_congr (TwTensor.basis _ (D.wtx x k) (towBasisT D k)).equivFun.symm.toEquiv
  have : Finite (TensorProduct (towR nb k) (ScalarsAlong (charTow x k)) (towM D k)) :=
    Finite.of_surjective F hF
  exact hsurj.bijective_of_nat_card_le hcard

/-- **The base change of the positive complexes along `charTow x k`.** -/
def towSpecBeta :
    baseChangeComplex (charTow x k) (posC S (towR nb k) (towM D k)) ⟶
      posC S (IwasawaLimit.cycLevel (k + 1)) (towMx D x k) :=
  posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
    (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S)

/-- It is an isomorphism of complexes (PROVED). -/
theorem isIso_towSpecBeta : IsIso (towSpecBeta D x k) :=
  isIso_posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
    (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S)
    (towSpec_baseChange_bijective D x k)

theorem quasiIso_towSpecBeta : QuasiIso (towSpecBeta D x k) := by
  have := isIso_towSpecBeta D x k
  infer_instance

/-- **The `x`-specialization of the level model**: the transfer of `g_k` along `charTow x k`. -/
def e9LocLev (Mo : TowerModel D) :
    twoTermComplex (bcMat (charTow x k) (Mo.Dk k)) ⟶
      posC S (IwasawaLimit.cycLevel (k + 1)) (towMx D x k) :=
  E5.transfer (charTow x k) (towSpecBeta D x k) (Mo.Dk k) (Mo.g k)

theorem e9LocLev_eq (Mo : TowerModel D) :
    e9LocLev D x k Mo = E5.transfer (charTow x k)
      (posComplexBaseChangeHom (charTow x k) (towM D k) (towMx D x k) (towSpec D x k)
        (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S) (isClosed_hrealS S)) (Mo.Dk k) (Mo.g k) :=
  rfl

/-- **It is a quasi-isomorphism** (PROVED). -/
theorem quasiIso_e9LocLev (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) :
    QuasiIso (e9LocLev D x k Mo) := by
  have := quasiIso_towSpecBeta D x k
  have := Mo.quasiIso k
  have := isNoetherianRing_towR nb k
  have hflat : ∀ n, Module.Flat (towR nb k) ((posC S (towR nb k) (towM D k)).X n) := fun n => by
    have := free_towM D k
    exact flat_posComplex_X (HrealS S) (isClosed_hrealS S) (towM D k) n
  exact E5.transfer_quasiIso (charTow x k) (charTow_surjective x k) (towSpecBeta D x k) hflat 3
    (fun M' hM' i hi => posC_tcx_bound hN hS ⟨k + 1, towM_two_pow_smul D k⟩ M' i hi) (Mo.Dk k)
    (Mo.g k)

section Lam

variable {nb : ℕ}

/-- **The `x`-specialization to the Iwasawa algebra**: `Λ[G] → ℤ₂[[T]] ≅ Λ = cycIwasawaRing`. -/
def towLamX (x : Fin nb → ZMod 2) : Outer.LamGroupRing nb →+* IwasawaLimit.cycIwasawaRing :=
  K16Shapiro.iwasawaEquiv.toRingHom.comp (Outer.charEvalB (PowerSeries ℤ_[2]) x).toRingHom

/-- **`charTow x k ∘ π_k = pr_{k+1} ∘ towLamX x`** (PROVED). -/
theorem charTow_comp_towLam (x : Fin nb → ZMod 2) (k : ℕ) :
    (charTow x k).comp (towLam nb k) =
      (IwasawaLimit.seqRingLimProj IwasawaLimit.cycTransition (k + 1)).comp (towLamX x) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro f
    have h1 : towLam nb k (AddMonoidAlgebra.single 0 f) =
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k) (K16Shapiro.iwasawaLevelMap (k + 1) f) := by
      rw [towLam, AddMonoidAlgebra.mapRingHom_single]
      rfl
    rw [RingHom.comp_apply, h1, charTow_algebraMap, RingHom.comp_apply, towLamX, RingHom.comp_apply]
    change _ = K16Shapiro.iwasawaLevelMap (k + 1) _
    simp [Outer.charEvalB_single, chi]
  · intro g
    have h1 : (AddMonoidAlgebra.single g (1 : PowerSeries ℤ_[2]) : Outer.LamGroupRing nb) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := rfl
    have h2 : towLam nb k (AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g)) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := by
      rw [towLam, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl
    rw [h1, RingHom.comp_apply, h2, charTow_of, sgnChar_val_eq_chi, RingHom.comp_apply, towLamX,
      RingHom.comp_apply]
    change _ = K16Shapiro.iwasawaLevelMap (k + 1) _
    rw [← h1]
    simp [Outer.charEvalB_single]

/-- The level matrices are the reductions of the `x`-specialized matrix over `Λ` (PROVED). -/
theorem bcMat_charTow_level {S : Finset ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)
    (x : Fin nb → ZMod 2) (k : ℕ) :
    bcMat (charTow x k) (Mo.Dk k) =
      bcMat (IwasawaLimit.seqRingLimProj IwasawaLimit.cycTransition (k + 1)) (bcMat (towLamX x) Mo.DA) := by
  rw [← Mo.map k]
  refine Matrix.ext fun i j => ?_
  change charTow x k (towLam nb k (Mo.DA i j)) =
    IwasawaLimit.seqRingLimProj IwasawaLimit.cycTransition (k + 1) (towLamX x (Mo.DA i j))
  exact RingHom.congr_fun (charTow_comp_towLam x k) (Mo.DA i j)

end Lam

end ZInQ.Manuscript.RC.Even.AppE
