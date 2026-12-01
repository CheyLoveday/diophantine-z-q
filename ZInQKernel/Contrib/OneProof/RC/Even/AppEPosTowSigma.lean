import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTw
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowLim

/-!
# Appendix E: the `σ_x`-specialization of a tower model, level by level

For a tower `D`, a character `x` and a tower model `Mo`:
* `towSigmaCoeff D x k : M_k → T_k(χ_x)`, `m ↦ σ_x(m ⊗ 1)` (the T-side `towSigmaEquiv`), semilinear
  along `σ_{x,k} = towSigma x k : R_k → ℤ/2^{k+1}` and equivariant for the twisted action;
* `towSigmaBeta D x k : ℤ/2^{k+1} ⊗_{σ} C⁺_k ⟶ C⁺(T_k(χ_x))`, the base change of the positive
  complexes along `σ_{x,k}`, an isomorphism (`isIso_towSigmaBeta`);
* `towSigmaLevel Mo x k`, the transfer of `Mo.g k`: a quasi-isomorphism
  `[(ℤ/2^{k+1})^{n₁} → (ℤ/2^{k+1})^{n₂}] → C⁺(T_k(χ_x))` (`quasiIso_towSigmaLevel`);
* `towCentral x = constantCoeff ∘ charEval_x : Λ[G] → ℤ₂` and its compatibility with the levels,
  `towSigma x k ∘ π_k = (mod 2^{k+1}) ∘ towCentral x` (`towSigma_comp_towLam`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT TensorProduct

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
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
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction

section Central

variable {nb : ℕ}

/-- The augmentation of `ℤ/2^{k+1}[Γ_{k+1}]` on the level map: the constant coefficient (PROVED). -/
theorem cycAugTow_iwasawaLevelMap (k : ℕ) (f : PowerSeries ℤ_[2]) :
    cycAugTow k (K16Shapiro.iwasawaLevelMap (k + 1) f) =
      PadicInt.toZModPow (k + 1) (PowerSeries.constantCoeff f) := by
  have hT : cycAugTow k (K16Shapiro.iwasawaT (k + 1)) = 0 := by
    rw [K16Shapiro.iwasawaT, map_sub, map_one, MonoidAlgebra.of_apply, cycAugTow,
      MonoidAlgebra.liftNCRingHom_single, map_one, MonoidHom.one_apply, one_mul, sub_self]
  have hc : ∀ a, cycAugTow k (K16Shapiro.iwasawaCoeffMap (k + 1) a) =
      PadicInt.toZModPow (k + 1) a := by
    intro a
    rw [K16Shapiro.iwasawaCoeffMap, RingHom.comp_apply, MonoidAlgebra.coe_algebraMap,
      Function.comp_apply, cycAugTow, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
    rfl
  have hpos : 0 < (k + 1) * 2 ^ (k + 1) := by positivity
  rw [K16Shapiro.iwasawaLevelMap_eq_truncEval (k + 1) le_rfl, K16Shapiro.iwasawaTruncEval,
    Polynomial.hom_eval₂, hT, Polynomial.eval₂_at_zero, RingHom.comp_apply, hc]
  simp only [PowerSeries.coeff_trunc, hpos, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **The central specialization** `σ_x = constantCoeff ∘ charEval_x : Λ[G] → ℤ₂`. -/
def towCentral (x : Fin nb → ZMod 2) : Outer.LamGroupRing nb →+* ℤ_[2] :=
  (PowerSeries.constantCoeff (R := ℤ_[2])).comp (Outer.charEvalB (PowerSeries ℤ_[2]) x).toRingHom

theorem sgnChar_val_eq_chi (x g : Fin nb → ZMod 2) :
    ((sgnChar x (Multiplicative.ofAdd g) : ℤˣ) : ℤ) = chi x g := by
  change (((-1 : ℤˣ) ^ (x ⬝ᵥ Multiplicative.toAdd (Multiplicative.ofAdd g)).val : ℤˣ) : ℤ) = chi x g
  rw [toAdd_ofAdd, chi]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x ⬝ᵥ g) with h | h
  · simp [h]
  · simp only [h, one_ne_zero, ↓reduceIte]
    rfl

/-- **`σ_{x,k} ∘ π_k = (mod 2^{k+1}) ∘ σ_x`** (PROVED). -/
theorem towSigma_comp_towLam (x : Fin nb → ZMod 2) (k : ℕ) :
    (towSigma x k).comp (towLam nb k) = (PadicInt.toZModPow (k + 1)).comp (towCentral x) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro f
    have h1 : towLam nb k (AddMonoidAlgebra.single 0 f) =
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k) (K16Shapiro.iwasawaLevelMap (k + 1) f) := by
      rw [towLam, AddMonoidAlgebra.mapRingHom_single]
      rfl
    rw [RingHom.comp_apply, h1, towSigma, RingHom.comp_apply, charTow_algebraMap,
      cycAugTow_iwasawaLevelMap, RingHom.comp_apply, towCentral, RingHom.comp_apply]
    simp [Outer.charEvalB_single, chi]
  · intro g
    have h1 : (AddMonoidAlgebra.single g (1 : PowerSeries ℤ_[2]) : Outer.LamGroupRing nb) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := rfl
    have h2 : towLam nb k (AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g)) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := by
      rw [towLam, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl
    rw [h1, RingHom.comp_apply, h2, towSigma, RingHom.comp_apply, charTow_of, map_intCast,
      sgnChar_val_eq_chi, RingHom.comp_apply, towCentral, RingHom.comp_apply]
    rw [← h1]
    simp [Outer.charEvalB_single]

/-- The level matrices are the reductions of the central specialization (PROVED). -/
theorem bcMat_towSigma_level {S : Finset ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)
    (x : Fin nb → ZMod 2) (k : ℕ) :
    bcMat (towSigma x k) (Mo.Dk k) =
      bcMat (PadicInt.toZModPow (k + 1)) (bcMat (towCentral x) Mo.DA) := by
  rw [← Mo.map k]
  ext i j
  change towSigma x k (towLam nb k (Mo.DA i j)) = PadicInt.toZModPow (k + 1) (towCentral x (Mo.DA i j))
  exact RingHom.congr_fun (towSigma_comp_towLam x k) (Mo.DA i j)

end Central

section Level

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2) (k : ℕ)

theorem towTw_discrete : DiscreteTopology (TowTw D (towChiX D x) k) :=
  TowTw.instDiscreteTopology D _ k

theorem towTw_finite : Finite (TowTw D (towChiX D x) k) := TowTw.instFinite D _ k

theorem towTw_smulComm : SMulCommClass (GS S) (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k) :=
  TowTw.instSMulCommClass D _ k

theorem towTw_contSMul : ContinuousSMul (GS S) (TowTw D (towChiX D x) k) :=
  TowTw.instContinuousSMul D _ k (continuous_towChiX D x)

attribute [local instance] towTw_discrete towTw_finite towTw_smulComm towTw_contSMul

theorem towTw_contSMulR : ContinuousSMul (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k) :=
  ⟨continuous_of_discreteTopology⟩

attribute [local instance] towTw_contSMulR

/-- `σ_{x,k}` is `ℤ/2^{k+1}`-linear (PROVED). -/
theorem towSigma_zsmul (c : ZMod (2 ^ (k + 1))) (r : towR nb k) :
    towSigma x k (c • r) = c * towSigma x k r := by
  rw [Algebra.smul_def, map_mul, towSigma_algebraMap]

/-- The bilinear map `(t, r) ↦ σ_{x,k}(r) • t`. -/
def towSigmaBil : D.T k →ₗ[ZMod (2 ^ (k + 1))] towR nb k →ₗ[ZMod (2 ^ (k + 1))] D.T k :=
  LinearMap.mk₂ (ZMod (2 ^ (k + 1))) (fun t r => towSigma x k r • t)
    (fun t t' r => smul_add _ t t')
    (fun c t r => smul_comm (towSigma x k r) c t)
    (fun t r r' => by rw [map_add, add_smul])
    (fun c t r => by rw [towSigma_zsmul, mul_smul])

/-- **The coefficient map** `t ⊗ r ↦ σ_{x,k}(r) • t : M_k → T_k(χ_x)`. -/
def towSigmaCoeff : towM D k →+ TowTw D (towChiX D x) k :=
  (TensorProduct.lift (towSigmaBil D x k)).toAddMonoidHom

theorem towSigmaCoeff_tmul (t : D.T k) (r : towR nb k) :
    towSigmaCoeff D x k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r) =
      TowTw.mk D _ k (towSigma x k r • t) :=
  TensorProduct.lift.tmul (f' := towSigmaBil D x k) t r

theorem towSigmaCoeff_smul (r : towR nb k) (m : towM D k) :
    towSigmaCoeff D x k (r • m) = towSigma x k r • towSigmaCoeff D x k m := by
  induction m using TwTensor.induction with
  | tmul t r' =>
    rw [TwTensor.smul_tmul, towSigmaCoeff_tmul, towSigmaCoeff_tmul, map_mul, mul_smul]
    rfl
  | add m₁ m₂ h₁ h₂ =>
    rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

theorem towSigmaCoeff_gsmul (σ : GS S) (m : towM D k) :
    towSigmaCoeff D x k (σ • m) = σ • towSigmaCoeff D x k m := by
  induction m using TwTensor.induction with
  | tmul t r =>
    rw [towM_gsmul_tmul, towSigmaCoeff_tmul, towSigmaCoeff_tmul, map_mul, towSigma_wt, mul_smul,
      TowTw.smul_def]
    change TowTw.mk D _ k ((((towChiX D x σ : ℤˣ) : ℤ) : ZMod (2 ^ (k + 1))) •
        (towSigma x k r • σ • t)) =
      TowTw.mk D _ k (((towChiX D x σ : ℤˣ) : ℤ) • (σ • (towSigma x k r • t)))
    rw [smul_comm σ (towSigma x k r) t, Int.cast_smul_eq_zsmul]
  | add m₁ m₂ h₁ h₂ =>
    rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

/-- `σ_x(t ⊗ 1) = t`: the coefficient map is onto (PROVED). -/
theorem towSigmaCoeff_surjective : Function.Surjective (towSigmaCoeff D x k) := fun y =>
  ⟨TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (TowTw.pt D _ k y) 1, by
    rw [towSigmaCoeff_tmul, map_one, one_smul]
    rfl⟩

/-- The coefficient comparison `ℤ/2^{k+1} ⊗_{σ} M_k → T_k(χ_x)` is bijective (PROVED). -/
theorem towSigmaCoeff_baseChange_bijective :
    Function.Bijective (baseChangeCoeff (towSigma x k) (towM D k) (TowTw D (towChiX D x) k)
      (towSigmaCoeff D x k) (towSigmaCoeff_smul D x k)) := by
  set φ := baseChangeCoeff (towSigma x k) (towM D k) (TowTw D (towChiX D x) k)
    (towSigmaCoeff D x k) (towSigmaCoeff_smul D x k)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨m, rfl⟩ := towSigmaCoeff_surjective D x k y
    refine ⟨scalarsAlongOf (towSigma x k) 1 ⊗ₜ m, ?_⟩
    rw [baseChangeCoeff_tmul, one_smul]
  have hF := surjective_scalarsAlong_basis (towSigma x k) (towBasis D k)
  set F := fun s : Fin 2 → ZMod (2 ^ (k + 1)) => ∑ i, scalarsAlongOf (towSigma x k) (s i) ⊗ₜ[towR nb k]
    towBasis D k i
  have hfinS : Finite (TensorProduct (towR nb k) (ScalarsAlong (towSigma x k)) (towM D k)) :=
    Finite.of_surjective F hF
  have hcard : Nat.card (TensorProduct (towR nb k) (ScalarsAlong (towSigma x k)) (towM D k)) ≤
      Nat.card (TowTw D (towChiX D x) k) := by
    calc Nat.card (TensorProduct (towR nb k) (ScalarsAlong (towSigma x k)) (towM D k))
        ≤ Nat.card (Fin 2 → ZMod (2 ^ (k + 1))) := Nat.card_le_card_of_surjective F hF
      _ = Nat.card (D.T k) := Nat.card_congr (towBasisT D k).equivFun.symm.toEquiv
      _ = Nat.card (TowTw D (towChiX D x) k) := rfl
  exact hsurj.bijective_of_nat_card_le hcard

/-- **The base change of the positive complexes along `σ_{x,k}`.** -/
def towSigmaBeta :
    baseChangeComplex (towSigma x k) (posC S (towR nb k) (towM D k)) ⟶
      posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k) :=
  posComplexBaseChangeHom (towSigma x k) (towM D k) (TowTw D (towChiX D x) k) (towSigmaCoeff D x k)
    (towSigmaCoeff_smul D x k) (towSigmaCoeff_gsmul D x k) (HrealS S) (isClosed_hrealS S)

/-- It is an isomorphism of complexes (PROVED). -/
theorem isIso_towSigmaBeta : IsIso (towSigmaBeta D x k) :=
  isIso_posComplexBaseChangeHom (towSigma x k) (towM D k) (TowTw D (towChiX D x) k)
    (towSigmaCoeff D x k) (towSigmaCoeff_smul D x k) (towSigmaCoeff_gsmul D x k) (HrealS S)
    (isClosed_hrealS S) (towSigmaCoeff_baseChange_bijective D x k)

theorem quasiIso_towSigmaBeta : QuasiIso (towSigmaBeta D x k) := by
  have := isIso_towSigmaBeta D x k
  infer_instance

/-- `σ_{x,k}` is onto (PROVED). -/
theorem towSigma_surjective : Function.Surjective (towSigma x k) := fun c =>
  ⟨algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) c, towSigma_algebraMap x k c⟩

/-- **The `σ_x`-specialization of the level model**: the transfer of `g_k` along `σ_{x,k}`. -/
def towSigmaLevel (Mo : TowerModel D) :
    twoTermComplex (bcMat (towSigma x k) (Mo.Dk k)) ⟶
      posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k) :=
  E5.transfer (towSigma x k) (towSigmaBeta D x k) (Mo.Dk k) (Mo.g k)

/-- **It is a quasi-isomorphism** (PROVED). -/
theorem quasiIso_towSigmaLevel (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) :
    QuasiIso (towSigmaLevel D x k Mo) := by
  have := quasiIso_towSigmaBeta D x k
  have := Mo.quasiIso k
  have := isNoetherianRing_towR nb k
  have hflat : ∀ n, Module.Flat (towR nb k) ((posC S (towR nb k) (towM D k)).X n) := fun n => by
    have := free_towM D k
    exact flat_posComplex_X (HrealS S) (isClosed_hrealS S) (towM D k) n
  exact E5.transfer_quasiIso (towSigma x k) (towSigma_surjective x k) (towSigmaBeta D x k) hflat 3
    (fun M' hM' i hi => posC_tcx_bound hN hS ⟨k + 1, towM_two_pow_smul D k⟩ M' i hi) (Mo.Dk k)
    (Mo.g k)

end Level

end ZInQ.Manuscript.RC.Even.AppE

end
