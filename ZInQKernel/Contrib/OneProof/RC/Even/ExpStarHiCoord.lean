import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiRational

/-! # The coordinate data of the native identification

The coordinate pin `pinU : V₂(E¹) → ℚ₂ ⊗ T₂E′(χ)` is the base change of `(tateBridge E′)⁻¹ ∘ (twist by 1)⁻¹`. It is a
map of representations onto the untwisted meeting object `katoRVV (katoRTTwistRep E′ 1)` (`V2PinBase_equivariant`).
So an element `Y` of `Fil⁰` of the untwisted meeting object gives

* `fil0OfMeeting Y ∈ Fil⁰ D_dR(V₂(E¹))` (`DdR.mapFil0` along `V2PinBase⁻¹`), with
  `lTensor pinU (fil0OfMeeting Y) = Y` (`lTensor_pinU_fil0OfMeeting`), for every `h`;
* when `Y ≠ 0` and `dim Fil⁰ D_dR(V₂(E¹)) = 1` (L-C and L-D for `E¹`), the coordinate `coordOfFil0` with value `1` at
  `fil0OfMeeting Y` and zero kernel.

The coordinate depends on `Y` only, not on `h`: it is the canonical `coord₁` of the T7(i) normalization once `Y` is
Kato's period in the meeting carrier. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  WeierstrassCurve ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct

attribute [local instance] decEqQ2bar FinSys.md

attribute [local instance] v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup katoRVTop
  katoRV_isModuleTopology katoRV_isTopologicalAddGroup

section Coord

attribute [local instance] free_ellTate finite_ellTate

variable {ℓ : ℕ}

/-- The character of the trivial root is trivial. -/
theorem quadChar_one_apply (hs : (1 : katoGTOmega) ^ 2 = (((1 : ℤ) : ℚ) : katoGTOmega)) (hs0 : (1 : katoGTOmega) ≠ 0)
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) : quadChar (1 : katoGTOmega) hs hs0 σ = 1 := by
  have h := quadChar_smul (1 : katoGTOmega) hs hs0 σ
  rw [map_one] at h
  rcases Int.units_eq_one_or (quadChar (1 : katoGTOmega) hs hs0 σ) with h1 | h1
  · exact h1
  · rw [h1, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    exact absurd h (by norm_num)

/-- **`V2PinBase` is a map of representations** onto the untwisted meeting object `ℚ₂ ⊗ T₂E′`. -/
theorem V2PinBase_equivariant [(ellE ℓ 1).IsElliptic] (g : GK 2 ⊥) (v : V2E (ellE ℓ 1)) :
    V2PinBase (ℓ := ℓ) ((V2E (ellE ℓ 1)).ρ g v) =
      (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)).ρ g (V2PinBase (ℓ := ℓ) v) := by
  have hs : (1 : katoGTOmega) ^ 2 = (((1 : ℤ) : ℚ) : katoGTOmega) := by simp
  have hs0 : (1 : katoGTOmega) ≠ 0 := one_ne_zero
  have e := V2TauPrime_equivariant (ℓ := ℓ) odd_one one_sq_rootQ hs hs0 (map_one katoQbarEquiv).symm g v
  change V2PinBase (ℓ := ℓ) (v2Rho (ellE ℓ 1) g v) =
    LinearMap.baseChange ℚ_[2] (katoRTTwistRep (Ecurve ℓ) 1 (katoLCIota (g : GQp 2))) (V2PinBase (ℓ := ℓ) v)
  change V2PinBase (ℓ := ℓ) (v2Rho (ellE ℓ 1) g v) = _ at e
  have hrep : katoRTTwistRep (Ecurve ℓ) 1 (katoLCIota (g : GQp 2)) =
      ((ellTateRep (Ecurve ℓ) katoGTOmega (katoLCIota (g : GQp 2)) :
        ellTate (Ecurve ℓ) katoGTOmega →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega)) :=
    LinearMap.ext fun t => by
      rw [katoRTTwistRep_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]
      rfl
  rw [e, quadChar_one_apply hs hs0, Units.val_one, Int.cast_one, one_smul, hrep]
  rfl

/-- `V2PinBase⁻¹` is a map of representations from the untwisted meeting object to `V₂(E¹)`. -/
theorem V2PinBase_symm_equivariant [(ellE ℓ 1).IsElliptic] (g : GK 2 ⊥)
    (y : katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) :
    (V2PinBase (ℓ := ℓ)).symm ((katoRVV (katoRTTwistRep (Ecurve ℓ) 1)).ρ g y) =
      (V2E (ellE ℓ 1)).ρ g ((V2PinBase (ℓ := ℓ)).symm y) := by
  have h := V2PinBase_equivariant (ℓ := ℓ) g ((V2PinBase (ℓ := ℓ)).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (LinearEquiv.symm_apply_eq _).2 h.symm

/-- `V2PinBase⁻¹` as a map of representation carriers, untwisted meeting object `→ V₂(E¹)`. -/
def pinUinv : katoRVV (katoRTTwistRep (Ecurve ℓ) 1) →ₗ[ℚ_[2]] V2E (ellE ℓ 1) :=
  (V2PinBase (ℓ := ℓ)).symm.toLinearMap

/-- **`f₀′`**: an element of `Fil⁰` of the untwisted meeting object, transported to `Fil⁰ D_dR(V₂(E¹))`. -/
def fil0OfMeeting [(ellE ℓ 1).IsElliptic] (Y : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) :
    Fil (V2E (ellE ℓ 1)) 0 :=
  DdR.mapFil0 (V := katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) (W := V2E (ellE ℓ 1)) (pinUinv (ℓ := ℓ))
    (V2PinBase_symm_equivariant (ℓ := ℓ)) Y

theorem coe_fil0OfMeeting [(ellE ℓ 1).IsElliptic] (Y : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) :
    ((fil0OfMeeting (ℓ := ℓ) Y : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)) =
      LinearMap.lTensor (BdR 2) (pinUinv (ℓ := ℓ))
        ((Y : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) : BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) :=
  rfl

/-- **`lTensor pinU (f₀′) = Y`**: the pin of the native identification sends `fil0OfMeeting Y` back to `Y`, for every
`h` (the meeting carriers of all `h` are the same `ℚ₂ ⊗ T₂E′`). -/
theorem lTensor_pinU_fil0OfMeeting [(ellE ℓ 1).IsElliptic] {s : katoGTOmega} {h : ℤ}
    (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (Y : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0) :
    LinearMap.lTensor (BdR 2) (pinU (ℓ := ℓ) hs hs0)
        ((fil0OfMeeting (ℓ := ℓ) Y : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)) =
      ((Y : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
        BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) := by
  rw [coe_fil0OfMeeting]
  generalize ((Y : DdR (katoRVV (katoRTTwistRep (Ecurve ℓ) 1))) :
    BdR 2 ⊗[ℚ_[2]] katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) = y
  induction y using TensorProduct.inductionOn with
  | tmul b v =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact congrArg (b ⊗ₜ[ℚ_[2]] ·) ((V2PinBase (ℓ := ℓ)).apply_symm_apply v)
  | add y z hy hz => rw [map_add, map_add, hy, hz]

theorem fil0OfMeeting_ne_zero [(ellE ℓ 1).IsElliptic] (Y : Fil (katoRVV (katoRTTwistRep (Ecurve ℓ) 1)) 0)
    (hY : Y ≠ 0) : fil0OfMeeting (ℓ := ℓ) Y ≠ 0 := by
  intro h0
  apply hY
  have hs : (1 : katoGTOmega) ^ 2 = (((1 : ℤ) : ℚ) : katoGTOmega) := by simp
  have e := lTensor_pinU_fil0OfMeeting (ℓ := ℓ) hs one_ne_zero Y
  rw [h0] at e
  apply Subtype.ext
  apply Subtype.ext
  exact e.symm.trans (map_zero _)

/-- The line `ℚ₂ ≃ Fil⁰ D_dR(V₂(E¹))`, `a ↦ a • f`, for `f ≠ 0` when `dim Fil⁰ = 1`. -/
def lineOfFil0 (f : Fil (V2E (ellE ℓ 1)) 0) (hf : f ≠ 0) (h1 : Module.finrank ℚ_[2] (Fil (V2E (ellE ℓ 1)) 0) = 1) :
    ℚ_[2] ≃ₗ[ℚ_[2]] Fil (V2E (ellE ℓ 1)) 0 :=
  letI : AddCommGroup (Fil (V2E (ellE ℓ 1)) 0) := Module.addCommMonoidToAddCommGroup ℚ_[2]
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ_[2] (Fil (V2E (ellE ℓ 1)) 0) f)
    ⟨fun _ _ hab => smul_left_injective ℚ_[2] hf hab, fun w => (finrank_eq_one_iff_of_nonzero' f hf).1 h1 w⟩

/-- **The canonical coordinate on `Fil⁰ D_dR(V₂(E¹))`**: on a line (`dim = 1`), the linear form with value `1` at a
given nonzero vector. -/
def coordOfFil0 (f : Fil (V2E (ellE ℓ 1)) 0) (hf : f ≠ 0) (h1 : Module.finrank ℚ_[2] (Fil (V2E (ellE ℓ 1)) 0) = 1) :
    Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  (lineOfFil0 (ℓ := ℓ) f hf h1).symm.toLinearMap

theorem coordOfFil0_self (f : Fil (V2E (ellE ℓ 1)) 0) (hf : f ≠ 0)
    (h1 : Module.finrank ℚ_[2] (Fil (V2E (ellE ℓ 1)) 0) = 1) : coordOfFil0 (ℓ := ℓ) f hf h1 f = 1 := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change f = (1 : ℚ_[2]) • f
  rw [one_smul]

theorem ker_coordOfFil0 (f : Fil (V2E (ellE ℓ 1)) 0) (hf : f ≠ 0)
    (h1 : Module.finrank ℚ_[2] (Fil (V2E (ellE ℓ 1)) 0) = 1) : LinearMap.ker (coordOfFil0 (ℓ := ℓ) f hf h1) = ⊥ :=
  LinearEquiv.ker _

end Coord

end ZInQ.Manuscript.RC.Even.ExpStar
