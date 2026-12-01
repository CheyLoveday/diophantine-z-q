import ZInQKernel.Contrib.OneProof.RC.Even.KatoTateBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaHTwist
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarRootIndep

/-! # S3, points: the twist scaling, the closure bridge and base change on points

For `T7(i)`'s layer identity (S3) on the meeting object `T₂E′(χ)`:

* `ellPointsEquiv_appEBdScale`: transporting points along a `ℚ`-isomorphism `ι` of fields carries the twist scaling
  by `s` to the twist scaling by `ι s`;
* `pointMap_qbarEmb`: on points, the local embedding `qbarEmb (Ωp 2) : katoGTOmega → ℚ̄₂` is the transport along
  `katoQbarEquiv` followed by base change along `ℚ̄ ⊂ ℚ̄₂` (`katoBHj`);
* `appEBdScale_symm_appEBdScale`: the inverse twist scaling undoes the scaling (on points). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

section Points

variable {Q₁ Q₂ : Type} [Field Q₁] [CharZero Q₁] [DecidableEq Q₁] [Field Q₂] [CharZero Q₂] [DecidableEq Q₂]
  (ι : Q₁ ≃ₐ[ℚ] Q₂) (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}

/-- **Transport of the twist scaling along `ι`.** -/
theorem ellPointsEquiv_appEBdScale (s : Q₁) (hs : s ^ 2 = (h : Q₁)) (hs0 : s ≠ 0)
    (hs' : ι s ^ 2 = (h : Q₂)) (hs0' : ι s ≠ 0) (P : ellPoints E Q₁) :
    ellPointsEquiv (qtwist E h) ι (appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) P) =
      appEBdScale (qtwistScaleData E ha₁ ha₃ (ι s) hs' hs0') (ellPointsEquiv E ι P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    have hι : ∀ z : Q₁, (ι.toAlgHom : Q₁ →ₐ[ℚ] Q₂) z = ι z := fun _ => rfl
    simp only [hι, map_mul, map_pow, and_self]

omit [DecidableEq Q₁] [DecidableEq Q₂] in
/-- The image of a root under `ι` is a root. -/
theorem algEquiv_root_sq (s : Q₁) (hs : s ^ 2 = (h : Q₁)) : ι s ^ 2 = (h : Q₂) := by
  rw [← map_pow, hs, map_ratCast]

omit [DecidableEq Q₁] [DecidableEq Q₂] in
theorem algEquiv_ne_zero {s : Q₁} (hs0 : s ≠ 0) : ι s ≠ 0 :=
  (map_ne_zero ι).mpr hs0

/-- **The inverse twist scaling undoes the scaling.** -/
theorem appEBdScale_symm_appEBdScale (s : Q₁) (hs : s ^ 2 = (h : Q₁)) (hs0 : s ≠ 0) (P : ellPoints E Q₁) :
    appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0).symm (appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) P) = P :=
  appEBdScale_symm_comp _ P

end Points

section Local

/-- **`qbarEmb (Ωp 2)` on points** is the transport along `katoQbarEquiv` followed by base change along
`ℚ̄ ⊂ ℚ̄₂`. -/
theorem pointMap_qbarEmb (E : WeierstrassCurve ℚ) [DecidableEq katoGTOmega]
    [DecidableEq ↥(algebraicClosure ℚ (PadicAlgCl 2))] [DecidableEq (Ωp 2)] (P : ellPoints E katoGTOmega) :
    Affine.Point.map (W' := E) (qbarEmb (Ωp 2)) P =
      ptBaseChange E katoBHj (ellPointsEquiv E katoQbarEquiv P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨rfl, rfl⟩

end Local

/-! ## `τ′ = (tateBridge)⁻¹ ∘ (twist by r)⁻¹ : T₂(E^h) → T₂E′`, and its relation to `φ_r` -/

section TauPrime

attribute [local instance] decEqQ2bar hasExt_gp2 FinSys.md

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ))

theorem rootQ_sq_cast (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) ((h : ℤ) : ℚ)) :
    r ^ 2 = ((((h : ℤ) : ℚ)) : algebraicClosure ℚ (PadicAlgCl 2)) :=
  hr.trans (eq_ratCast _ _)

/-- **The twist isomorphism at the root `r`**: `T₂E′ ≃ T₂(E^h)` over `ℚ̄`, the scaling by `r`. -/
def tateTwistR : T2Carrier (Ecurve ℓ) ≃ₗ[ℤ_[2]] T2Carrier (ellE ℓ h) :=
  ellTateQtwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) r (rootQ_sq_cast hr) (rootQ_ne_zero hh hr)

theorem one_sq_rootQ : (1 : algebraicClosure ℚ (PadicAlgCl 2)) ^ 2 =
    algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (((1 : ℤ) : ℤ) : ℚ) := by
  rw [one_pow, Int.cast_one, map_one]

/-- **`(twist by 1)⁻¹ ∘ T₂(φ_r) = (twist by r)⁻¹`** on `T₂(E^h)`: both are the scaling by `r⁻¹`. -/
theorem tateTwistR_one_symm_T2Phi (t : T2Carrier (ellE ℓ h)) :
    (tateTwistR (ℓ := ℓ) odd_one one_sq_rootQ).symm (T2Phi hh hr t) = (tateTwistR hh hr).symm t := by
  refine TauCeti.TateModule.ext fun n => Subtype.ext ?_
  change (TauCeti.TateModule.proj n (TauCeti.TateModule.map
      (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) 1 (rootQ_sq_cast one_sq_rootQ)
        (rootQ_ne_zero odd_one one_sq_rootQ)).symm)
      (TauCeti.TateModule.map (phiScaleQ hh hr).ptHom t)) :
        ellPoints (Ecurve ℓ) ↥(algebraicClosure ℚ (PadicAlgCl 2))) =
    (TauCeti.TateModule.proj n (TauCeti.TateModule.map
      (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) r (rootQ_sq_cast hr)
        (rootQ_ne_zero hh hr)).symm) t) : ellPoints (Ecurve ℓ) ↥(algebraicClosure ℚ (PadicAlgCl 2)))
  rw [TauCeti.TateModule.proj_map, TauCeti.TateModule.proj_map, TauCeti.TateModule.proj_map,
    TauCeti.TateModule.levelMap_apply, TauCeti.TateModule.levelMap_apply, TauCeti.TateModule.levelMap_apply]
  generalize (TauCeti.TateModule.proj n t : ellPoints (ellE ℓ h) ↥(algebraicClosure ℚ (PadicAlgCl 2))) = P
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · show WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> simp only [inv_one, one_pow, one_mul]

/-- **The quadratic character is transported along `katoQbarEquiv`**: for `σ ∈ G_{ℚ₂}`, the character of the root
`katoQbarEquiv s` at the restriction of `σ` is the character of `s` at `katoLCIota σ`. -/
theorem quadChar_katoQbarEquiv {s : katoGTOmega} {q : ℚ} (hs : s ^ 2 = (q : katoGTOmega)) (hs0 : s ≠ 0)
    (hs' : katoQbarEquiv s ^ 2 = (q : algebraicClosure ℚ (PadicAlgCl 2))) (hs0' : katoQbarEquiv s ≠ 0)
    (σ : GQp 2) :
    quadChar (katoQbarEquiv s) hs' hs0' (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ) =
      quadChar s hs hs0 (katoLCIota σ) := by
  have h1 := quadChar_smul (katoQbarEquiv s) hs' hs0' (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ)
  have h2 := quadChar_smul s hs hs0 (katoLCIota σ)
  rw [galRestrictQbar_katoQbarEquiv, h2, map_zsmul] at h1
  have h3 : ((quadChar s hs hs0 (katoLCIota σ) : ℤ) : algebraicClosure ℚ (PadicAlgCl 2)) * katoQbarEquiv s =
      ((quadChar (katoQbarEquiv s) hs' hs0' (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ) : ℤ) :
        algebraicClosure ℚ (PadicAlgCl 2)) * katoQbarEquiv s := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact h1
  exact Units.ext (Int.cast_injective (mul_right_cancel₀ hs0' h3)).symm

/-- **The integral meeting map** `τ′ := (tateBridge)⁻¹ ∘ (twist by r)⁻¹ : T₂(E^h) → T₂E′`. -/
def tauPrime : T2Carrier (ellE ℓ h) →ₗ[ℤ_[2]] ellTate (Ecurve ℓ) katoGTOmega :=
  (tateBridge (Ecurve ℓ)).symm.toLinearMap ∘ₗ (tateTwistR hh hr).symm.toLinearMap

theorem tauPrime_apply (t : T2Carrier (ellE ℓ h)) :
    tauPrime hh hr t = (tateBridge (Ecurve ℓ)).symm ((tateTwistR hh hr).symm t) := rfl

/-- The inverse twist carries `ρ_{E^h}(σ)` to `χ_r(σ)·ρ_{E′}(σ)`. -/
theorem tateTwistR_symm_rep (σ : Gal(algebraicClosure ℚ (PadicAlgCl 2)/ℚ)) (t : T2Carrier (ellE ℓ h)) :
    (tateTwistR hh hr).symm (ellTateRep (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)) σ t) =
      (((quadChar r (rootQ_sq_cast hr) (rootQ_ne_zero hh hr) σ : ℤˣ) : ℤ) : ℤ_[2]) •
        ellTateRep (Ecurve ℓ) (algebraicClosure ℚ (PadicAlgCl 2)) σ ((tateTwistR hh hr).symm t) := by
  apply (tateTwistR hh hr).injective
  rw [LinearEquiv.apply_symm_apply]
  have := ellTateQtwistEquiv_rep_padic (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) r (rootQ_sq_cast hr)
    (rootQ_ne_zero hh hr) σ ((tateTwistR hh hr).symm t)
  calc ellTateRep (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)) σ t =
        ellTateRep (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)) σ
          ((tateTwistR hh hr) ((tateTwistR hh hr).symm t)) := by
        rw [LinearEquiv.apply_symm_apply]
    _ = _ := this.symm

/-- **`τ′` is equivariant for the twisted action** `χ ⊗ ρ_{E′}` (with `χ = quadChar s`), when
`r = katoQbarEquiv s`. -/
theorem tauPrime_equivariant {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega)) (hs0 : s ≠ 0)
    (hrs : r = katoQbarEquiv s) (g : GK 2 ⊥) (t : T2Carrier (ellE ℓ h)) :
    tauPrime hh hr (tateRho (ellE ℓ h) g t) =
      (((quadChar s hs hs0 (katoLCIota (g : GQp 2)) : ℤˣ) : ℤ) : ℤ_[2]) •
        ellTateRep (Ecurve ℓ) katoGTOmega (katoLCIota (g : GQp 2)) (tauPrime hh hr t) := by
  subst hrs
  rw [tauPrime_apply, tauPrime_apply, tateRho_apply, ellTateRepRestrict_apply, tateTwistR_symm_rep,
    quadChar_katoQbarEquiv hs hs0 (rootQ_sq_cast hr) (rootQ_ne_zero hh hr) (g : GQp 2), map_smul]
  congr 1
  apply (tateBridge (Ecurve ℓ)).injective
  rw [LinearEquiv.apply_symm_apply, tateBridge_equivariant, LinearEquiv.apply_symm_apply, tateRho_apply,
    ellTateRepRestrict_apply]

/-- **Levels of `τ′`**: the level-`n` point of `τ′ t` is the transport back along `katoQbarEquiv` of the inverse twist
scaling of the level-`n` point of `t`. -/
theorem coe_ellTateProj_tauPrime (n : ℕ) (t : T2Carrier (ellE ℓ h)) :
    (ellTateProj (Ecurve ℓ) katoGTOmega n (tauPrime hh hr t) : ellPoints (Ecurve ℓ) katoGTOmega) =
      (ellPointsEquiv (Ecurve ℓ) katoQbarEquiv).symm
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) r (rootQ_sq_cast hr)
          (rootQ_ne_zero hh hr)).symm
          (ellTateProj (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)) n t :
            ellPoints (ellE ℓ h) ↥(algebraicClosure ℚ (PadicAlgCl 2)))) := by
  have hb := tateBridge_proj (Ecurve ℓ) n ((tateBridge (Ecurve ℓ)).symm ((tateTwistR hh hr).symm t))
  rw [LinearEquiv.apply_symm_apply] at hb
  have hc : ellTateProj (Ecurve ℓ) katoGTOmega n (tauPrime hh hr t) =
      (ellTorsionEquiv (Ecurve ℓ) katoQbarEquiv n).symm
        (ellTateProj (Ecurve ℓ) (algebraicClosure ℚ (PadicAlgCl 2)) n ((tateTwistR hh hr).symm t)) := by
    rw [hb, AddEquiv.symm_apply_apply]
    rfl
  rw [hc]
  change (ellPointsEquiv (Ecurve ℓ) katoQbarEquiv).symm
      (ellTateProj (Ecurve ℓ) (algebraicClosure ℚ (PadicAlgCl 2)) n ((tateTwistR hh hr).symm t) :
        ellPoints (Ecurve ℓ) ↥(algebraicClosure ℚ (PadicAlgCl 2))) = _
  congr 1

/-- **S3 at level `n`** (the points identity): if the level-`n` reduction `πₙ t ∈ E^h[2ⁿ](ℚ̄₂)` of `t ∈ T₂(E^h)` is
the local coefficient image `qbarEmb (scale_s P)` of `P ∈ E′(katoGTOmega)`, and `r = katoQbarEquiv s`, then the
level-`n` point of `τ′ t` is `P`. -/
theorem ellTateProj_tauPrime_of_katoBHπ {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega))
    (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s) (n : ℕ) (t : T2Carrier (ellE ℓ h))
    (P : ellPoints (Ecurve ℓ) katoGTOmega)
    (hP : ((show ellTorsion (ellE ℓ h) (Ωp 2) n from katoBHπ (ellE ℓ h) n t) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0) P)) :
    (ellTateProj (Ecurve ℓ) katoGTOmega n (tauPrime hh hr t) : ellPoints (Ecurve ℓ) katoGTOmega) = P := by
  subst hrs
  rw [coe_ellTateProj_tauPrime]
  rw [katoBHπ_apply, katoBHπFun_coe, pointMap_qbarEmb,
    ellPointsEquiv_appEBdScale katoQbarEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0
      (rootQ_sq_cast hr) (rootQ_ne_zero hh hr)] at hP
  rw [ptBaseChange_injective (ellE ℓ h) katoBHj hP,
    appEBdScale_symm_appEBdScale (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) (katoQbarEquiv s) (rootQ_sq_cast hr)
      (rootQ_ne_zero hh hr),
    AddEquiv.symm_apply_apply]

/-- **S3 at level `n`, on `T₂E′`**: under the hypothesis of `ellTateProj_tauPrime_of_katoBHπ` for the level-`n` point
of `u`, `τ′ t` and `u` have the same level-`n` component. -/
theorem ellTateProj_tauPrime_eq_of_katoBHπ {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega))
    (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s) (n : ℕ) (t : T2Carrier (ellE ℓ h)) (u : ellTate (Ecurve ℓ) katoGTOmega)
    (hP : ((show ellTorsion (ellE ℓ h) (Ωp 2) n from katoBHπ (ellE ℓ h) n t) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega n u : ellPoints (Ecurve ℓ) katoGTOmega))) :
    ellTateProj (Ecurve ℓ) katoGTOmega n (tauPrime hh hr t) = ellTateProj (Ecurve ℓ) katoGTOmega n u :=
  Subtype.ext (ellTateProj_tauPrime_of_katoBHπ hh hr hs hs0 hrs n t _ hP)

/-- The same, as a congruence modulo `2ⁿ`. -/
theorem tauPrime_sub_mem_of_katoBHπ {s : katoGTOmega} (hs : s ^ 2 = (((h : ℤ) : ℚ) : katoGTOmega))
    (hs0 : s ≠ 0) (hrs : r = katoQbarEquiv s) (n : ℕ) (t : T2Carrier (ellE ℓ h)) (u : ellTate (Ecurve ℓ) katoGTOmega)
    (hP : ((show ellTorsion (ellE ℓ h) (Ωp 2) n from katoBHπ (ellE ℓ h) n t) : ellPoints (ellE ℓ h) (Ωp 2)) =
      Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          (ellTateProj (Ecurve ℓ) katoGTOmega n u : ellPoints (Ecurve ℓ) katoGTOmega))) :
    tauPrime hh hr t - u ∈ (ellTateProj (Ecurve ℓ) katoGTOmega n).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, ellTateProj_tauPrime_eq_of_katoBHπ hh hr hs hs0 hrs n t u hP, sub_self]

/-- **`τ′` respects the level-`n` reductions**: if `πₙ t = πₙ t′` then `τ′ t ≡ τ′ t′` modulo `2ⁿ`. -/
theorem tauPrime_sub_mem_of_katoBHπ_eq (n : ℕ) (t t' : T2Carrier (ellE ℓ h))
    (htt : katoBHπ (ellE ℓ h) n t = katoBHπ (ellE ℓ h) n t') :
    tauPrime hh hr t - tauPrime hh hr t' ∈ (ellTateProj (Ecurve ℓ) katoGTOmega n).ker := by
  have h0 : katoBHπ (ellE ℓ h) n (t - t') = 0 := by rw [map_sub, htt, sub_self]
  rw [katoBHπ_ker, ZInQ.Contrib.Tate22.tate22_mem_smul_top_iff_two_pow] at h0
  obtain ⟨y, hy⟩ := h0
  rw [← map_sub, ← hy, map_smul, ker_ellTateProj_eq_two_pow_smul_top, Submodule.mem_toAddSubgroup]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end TauPrime

end ZInQ.Manuscript.RC.Even.ExpStar
