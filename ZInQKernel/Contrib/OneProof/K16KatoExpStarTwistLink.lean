import ZInQKernel.Contrib.OneProof.K16KatoExpStarNativeEq
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteAWire

/-!
# Kato's twist link through `cod`: the `hx` input of `katoExpStarF_chi`

For the native node `Z₀.withExpStar (katoExpStarFNative Pd Z₀)` (the node of every App E constituent: `Kx.Zl`), the
twist-link field `hT : katoTwistLinkOf (Zl.toZetaDataWith zl) m z ι χK (1 ⊗ s) (κ)` (values in `ℚ̄₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`)
descends to `ℚ₂` coefficients:

* **`katoExpStarFNative_twistLink`** (PROVED): `Σ_a χK(a) • σ_a (exp*_f(z)) = κ • (1 ⊗ (f₀ ⊗ s))` in
  `ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`, by injectivity of `pushF` (`ℚ₂ → ℚ̄₂` base change over `ℚ`).
* `katoNativeBridge`, `katoExpStarFNative_apply_bridge` (PROVED): under the leaves `TateSenH1`, `V2DeRhamLeaf E′`,
  `exp*_f(z) = B.cod (exp*_{V_m} (B.dom z))` with the bridge's own projections (`B.cod m` is `katoCod …` by `rfl`).
* **`katoCod_hx_of_twistLink`** (PROVED): the twist link at `x = exp*_{V_m}(dom z)`, `v = κ` — the `hx` of
  `katoExpStarF_chi`; `katoCod_hx_of_twistLink_int` with integer coefficients `c a = χK a`.
* `katoNativeBridge_Vm` / `_dom` / `_cod` (`rfl`): the bridge's projections are `katoH1locNatV Z₀.L _`,
  `katoH1locNatLCont Z₀.L _`, `katoCod Pd _ m (katoArtinBasisDatum m)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.AppE
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

theorem katoPushF_injective (X : Type) [AddCommGroup X] [Module ℚ X] : Function.Injective (ZD.pushF X) :=
  Module.Flat.rTensor_preserves_injective_linearMap _
    (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective

theorem katoPushF_tmul (X : Type) [AddCommGroup X] [Module ℚ X] (q : ℚ_[2]) (x : X) :
    ZD.pushF X (q ⊗ₜ x) = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) q ⊗ₜ x :=
  rfl

theorem katoPushF_lTensorQ (X : Type) [AddCommGroup X] [Module ℚ X] (f : X →ₗ[ℚ] X) (y : TensorProduct ℚ ℚ_[2] X) :
    ZD.pushF X (LinearMap.lTensor ℚ_[2] f y) = LinearMap.lTensor (AlgebraicClosure ℚ_[2]) f (ZD.pushF X y) := by
  induction y using TensorProduct.inductionOn with
  | tmul q x => rfl
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]

theorem katoCycSigma_eq_cycSigma (m : ℕ) [NeZero m] (b : (ZMod m)ˣ) : katoCycSigma m b = cycSigma m b :=
  rfl

/-- **The twist link in `ℚ₂` coefficients** (PROVED). -/
theorem katoExpStarFNative_twistLink (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (zl : (Z₀.withExpStar (katoExpStarFNative Pd Z₀)).ZlocCoord) (m : ℕ) [NeZero m]
    (z : katoH1locNatL Z₀.L (Nat.toPNat' m)) (χK : (ZMod m)ˣ →* ℚˣ) (s : CyclotomicField m ℚ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf ((Z₀.withExpStar (katoExpStarFNative Pd Z₀)).toZetaDataWith zl) m z
      (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s)
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)) :
    ∑ a, algebraMap ℚ ℚ_[2] ((χK a : ℚˣ) : ℚ) • katoCycAct Pd.Sf m a (katoExpStarFNative Pd Z₀ m z) =
      κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Pd.f₀ ⊗ₜ[ℚ] s)) := by
  apply katoPushF_injective
  have hL : ZD.pushF (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) (κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Pd.f₀ ⊗ₜ[ℚ] s))) =
      algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ •
        LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (TensorProduct.mk ℚ Pd.Sf (CyclotomicField m ℚ) Pd.f₀)
          ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, katoPushF_tmul, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hR : ZD.pushF (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ))
      (∑ a, algebraMap ℚ ℚ_[2] ((χK a : ℚˣ) : ℚ) • katoCycAct Pd.Sf m a (katoExpStarFNative Pd Z₀ m z)) =
      ∑ b, (algebraMap ℚ (AlgebraicClosure ℚ_[2]) ((χK b : ℚˣ) : ℚ)) •
        LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (LinearMap.lTensor Pd.Sf (cycSigma m b).toLinearMap)
          (ZD.pushF (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) (katoExpStarFNative Pd Z₀ m z)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [algebraMap_smul, algebraMap_smul, LinearMap.map_smul_of_tower]
    congr 1
    exact katoPushF_lTensorQ _ _ _
  rw [hL, hR]
  exact hT.symm

/-- **The native bridge** (the `B` of `katoExpStarFNative_eq_bridge`), named. -/
noncomputable abbrev katoNativeBridge (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') :
    KatoExpStarBridge (Z₀.withExpStar fun _ => 0) (logChi 2 ⊥) :=
  katoExpStarBridgeOfCod (Z₀.withExpStar fun _ => 0) (logChi 2 ⊥)
    (fun m => katoH1locNatV_katoFormulaInput hTS Z₀.L m (katoVf1_isDeRham_of_leaf Z₀.L hLC))
    (fun m => katoCod Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m))
    (fun m _ g y => katoCod_act Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m) g y)

/-- **The value of `katoExpStarFNative` under the leaves, bridge form** (PROVED): `cod (exp*_{V_m} (dom z))`, stated with
the bridge's own projections (`cod` is `katoCod …`, `Vm` is `katoH1locNatV Z₀.L _`, `dom` is `katoH1locNatLCont Z₀.L _`, each
by `rfl`). -/
theorem katoExpStarFNative_apply_bridge (Pd : KatoPeriodDatumDR W)
    (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum) (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') (m : ℕ)
    (z : katoH1locNatL Z₀.L (Nat.toPNat' m)) :
    katoExpStarFNative Pd Z₀ m z = (katoNativeBridge Pd Z₀ hTS hLC).cod m
      (expStar ((katoNativeBridge Pd Z₀ hTS hLC).Vm m) ((katoNativeBridge Pd Z₀ hTS hLC).hK m)
        ((katoNativeBridge Pd Z₀ hTS hLC).dom m z)) :=
  (LinearMap.congr_fun (katoExpStarFNative_eq_bridge Pd Z₀ hTS hLC m) z).trans
    ((katoNativeBridge Pd Z₀ hTS hLC).expStarF_apply m z)

/-- **The `hx` of `katoExpStarF_chi`, bridge form** (PROVED): the twist link at `x = exp*_{V_m}(dom z)`, under the
leaves. -/
theorem katoCod_hx_of_twistLink (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E')
    (zl : (Z₀.withExpStar (katoExpStarFNative Pd Z₀)).ZlocCoord) (m : ℕ) [NeZero m]
    (z : katoH1locNatL Z₀.L (Nat.toPNat' m)) (χK : (ZMod m)ˣ →* ℚˣ) (s : CyclotomicField m ℚ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf ((Z₀.withExpStar (katoExpStarFNative Pd Z₀)).toZetaDataWith zl) m z
      (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s)
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)) :
    ∑ a, algebraMap ℚ ℚ_[2] ((χK a : ℚˣ) : ℚ) • katoCycAct Pd.Sf m a
      ((katoNativeBridge Pd Z₀ hTS hLC).cod m
        (expStar ((katoNativeBridge Pd Z₀ hTS hLC).Vm m) ((katoNativeBridge Pd Z₀ hTS hLC).hK m)
          ((katoNativeBridge Pd Z₀ hTS hLC).dom m z))) =
      κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Pd.f₀ ⊗ₜ[ℚ] s)) :=
  (katoExpStarFNative_apply_bridge Pd Z₀ hTS hLC m z) ▸ katoExpStarFNative_twistLink Pd Z₀ zl m z χK s κ hT

theorem katoNativeBridge_Vm (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') (m : ℕ) :
    (katoNativeBridge Pd Z₀ hTS hLC).Vm m = katoH1locNatV Z₀.L (Nat.toPNat' m) :=
  rfl

theorem katoNativeBridge_dom (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') (m : ℕ) :
    (katoNativeBridge Pd Z₀ hTS hLC).dom m = katoH1locNatLCont Z₀.L (Nat.toPNat' m) :=
  rfl

theorem katoNativeBridge_cod (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') (m : ℕ) :
    (katoNativeBridge Pd Z₀ hTS hLC).cod m = katoCod Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m) :=
  rfl

/-- **`hx` with integer coefficients** (PROVED): `katoCod_hx_of_twistLink` after a pointwise identification
`χK a = c a` of the `ℚˣ`-valued character with integers (e.g. `c a := χ (katoUnitsCast m a)` for `katoExpStarF_chi`). -/
theorem katoCod_hx_of_twistLink_int (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E')
    (zl : (Z₀.withExpStar (katoExpStarFNative Pd Z₀)).ZlocCoord) (m : ℕ) [NeZero m]
    (z : katoH1locNatL Z₀.L (Nat.toPNat' m)) (χK : (ZMod m)ˣ →* ℚˣ) (s : CyclotomicField m ℚ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf ((Z₀.withExpStar (katoExpStarFNative Pd Z₀)).toZetaDataWith zl) m z
      (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s)
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (c : (ZMod m)ˣ → ℤ) (hc : ∀ a, ((χK a : ℚˣ) : ℚ) = (c a : ℚ)) :
    ∑ a, ((c a : ℤ) : ℚ_[2]) • katoCycAct Pd.Sf m a
      ((katoNativeBridge Pd Z₀ hTS hLC).cod m
        (expStar ((katoNativeBridge Pd Z₀ hTS hLC).Vm m) ((katoNativeBridge Pd Z₀ hTS hLC).hK m)
          ((katoNativeBridge Pd Z₀ hTS hLC).dom m z))) =
      κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Pd.f₀ ⊗ₜ[ℚ] s)) :=
  (Finset.sum_congr rfl fun a _ => congrArg (· • _)
    ((map_intCast (algebraMap ℚ ℚ_[2]) (c a)).symm.trans (congrArg (algebraMap ℚ ℚ_[2]) (hc a).symm))).trans
    (katoCod_hx_of_twistLink Pd Z₀ hTS hLC zl m z χK s κ hT)

end ZInQ.Manuscript.RC.KatoSupport
