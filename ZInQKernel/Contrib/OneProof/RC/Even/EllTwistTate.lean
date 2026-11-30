import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsScale
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.CloudB3RC53.Basic

/-!
# Theorem 5.3, Lane RC11-even: `T₂(E^{(h)}) ≅ T₂E ⊗ χ_h`

For a model `E/ℚ` with `a₁ = a₃ = 0` and `s ∈ ℚ̄` with `s² = h`, the scaling `(x, y) ↦ (s²x, s³y)`
identifies `E(ℚ̄)` with the twist `E^{(h)}(ℚ̄)` (`qtwist E h`). For `σ ∈ Gal(ℚ̄/ℚ)` we have
`σ s = χ(σ) s`, with `χ = quadChar s`, so the scaling intertwines `χ(σ)·σ` on `E` with `σ` on
`E^{(h)}`. On Tate modules:

* `qtwistScaleData`: the scaling data over `ℚ̄`;
* `qtwistScale_smul`: `σ • φ(P) = φ(χ(σ) • σ • P)` on points (PROVED);
* `ellTateQtwistEquiv`: the `ℤ₂`-linear isomorphism `T₂E ≃ T₂(E^{(h)})` (PROVED);
* `ellTateQtwistEquiv_rep`, `ellTateQtwistEquiv_rep_padic`: it carries `χ(σ)·ρ_E(σ)` to
  `ρ_{E^{(h)}}(σ)`, with `χ(σ)` acting as an integer or as an element of `ℤ₂` (PROVED).

The twisted Galois module `T₂E ⊗ χ` of the (K16) cones is therefore `T₂` of the twisted curve.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve ZInQ.Contrib.CloudB3RC53

variable {Qbar : Type*} [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

omit [DecidableEq Qbar] in
/-- **The scaling data from `E` to `E^{(h)}` over `ℚ̄`** (PROVED), for `a₁ = a₃ = 0` and `s² = h`. -/
theorem qtwistScaleData (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    AppEBdScaleData (Affine.baseChange E Qbar) (Affine.baseChange (qtwist E h) Qbar) s where
  hc := hs0
  a₁ := by simp [Affine.baseChange, ha₁]
  a₃ := by simp [Affine.baseChange, ha₃]
  a₁' := by simp [Affine.baseChange, qtwist]
  a₃' := by simp [Affine.baseChange, qtwist]
  a₂ := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂, qtwist,
      WeierstrassCurve.b₂, ha₁]
    rw [show s ^ 2 = (h : Qbar) from hs]
    simp only [map_div₀, map_mul, map_add, map_pow, map_zero, map_ofNat, eq_ratCast]
    ring
  a₄ := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄, qtwist,
      WeierstrassCurve.b₄, ha₁, ha₃]
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
    simp only [map_div₀, map_mul, map_pow, map_ofNat, eq_ratCast, mul_zero, add_zero]
    ring
  a₆ := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆, qtwist,
      WeierstrassCurve.b₆, ha₃]
    rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]
    simp only [map_div₀, map_mul, map_add, map_pow, map_zero, map_ofNat, eq_ratCast]
    ring

/-- A unit of `ℤ` is `1` or `-1`. -/
private theorem units_int_val (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- **The scaling intertwines the twisted action** (PROVED): `σ • φ(P) = φ(χ(σ) • σ • P)`. -/
theorem qtwistScale_smul (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (σ : Gal(Qbar/ℚ))
    (P : ellPoints E Qbar) :
    σ • appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) P =
      appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0)
        (((quadChar s hs hs0 σ : ℤˣ) : ℤ) • (σ • P)) := by
  have hσs := quadChar_smul s hs hs0 σ
  rcases units_int_val (quadChar s hs hs0 σ) with hχ | hχ
  · rw [hχ, one_smul] at hσs ⊢
    rcases P with _ | ⟨x, y, hxy⟩
    · rfl
    · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      refine appEBd_some_congr ?_ ?_ _ _
      · change σ (s ^ 2 * x) = s ^ 2 * σ x
        rw [map_mul, map_pow, hσs]
      · change σ (s ^ 3 * y) = s ^ 3 * σ y
        rw [map_mul, map_pow, hσs]
  · rw [hχ] at hσs ⊢
    rcases P with _ | ⟨x, y, hxy⟩
    · rfl
    · rw [neg_one_zsmul]
      change Affine.Point.some _ _ _ = appEBdScale _ (-(Affine.Point.some _ _ _))
      rw [Affine.Point.neg_some]
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      refine appEBd_some_congr ?_ ?_ _ _
      · change σ (s ^ 2 * x) = s ^ 2 * σ x
        rw [map_mul, map_pow, hσs]
        ring
      · have hnegY : (Affine.baseChange E Qbar).negY (σ x) (σ y) = -σ y := by
          simp [Affine.negY, Affine.baseChange, ha₁, ha₃]
        change σ (s ^ 3 * y) = s ^ 3 * (Affine.baseChange E Qbar).negY (σ x) (σ y)
        rw [hnegY, map_mul, map_pow, hσs]
        ring

/-- **`T₂E ≃ T₂(E^{(h)})`** (PROVED): the scaling on every torsion level. -/
def ellTateQtwistEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    ellTate E Qbar ≃ₗ[ℤ_[2]] ellTate (qtwist E h) Qbar :=
  LinearEquiv.ofLinearMap
    (TauCeti.TateModule.mapLinearMap (appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0)))
    (TauCeti.TateModule.mapLinearMap (appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0).symm))
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
      exact (appEBdScaleEquiv (qtwistScaleData E ha₁ ha₃ s hs hs0)).right_inv _)
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
      exact (appEBdScaleEquiv (qtwistScaleData E ha₁ ha₃ s hs hs0)).left_inv _)

theorem coe_proj_ellTateQtwistEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0)
    {h : ℚ} (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (t : ellTate E Qbar) (n : ℕ) :
    (TauCeti.TateModule.proj n (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t) :
        ellPoints (qtwist E h) Qbar) =
      appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) (TauCeti.TateModule.proj n t : ellPoints E Qbar) :=
  rfl

/-- **The isomorphism carries `χ(σ)·ρ_E(σ)` to `ρ_{E^{(h)}}(σ)`** (PROVED), with `χ(σ) ∈ ℤˣ`
acting as an integer. -/
theorem ellTateQtwistEquiv_rep (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0)
    {h : ℚ} (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (σ : Gal(Qbar/ℚ))
    (t : ellTate E Qbar) :
    ellTateQtwistEquiv E ha₁ ha₃ s hs hs0
        (((quadChar s hs hs0 σ : ℤˣ) : ℤ) • ellTateRep E Qbar σ t) =
      ellTateRep (qtwist E h) Qbar σ (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t) := by
  refine TauCeti.TateModule.ext fun n => Subtype.ext ?_
  rw [coe_proj_ellTateQtwistEquiv]
  change _ = (TauCeti.TateModule.proj n (ellTateAut (qtwist E h) Qbar σ _) :
    ellPoints (qtwist E h) Qbar)
  rw [coe_proj_ellTateAut, coe_proj_ellTateQtwistEquiv, qtwistScale_smul E ha₁ ha₃ s hs hs0 σ,
    map_zsmul, AddSubgroup.coe_zsmul]
  congr 2

/-- The same with `χ(σ)` acting through `ℤ → ℤ₂` (PROVED). -/
theorem ellTateQtwistEquiv_rep_padic (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0)
    (ha₃ : E.a₃ = 0) {h : ℚ} (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0)
    (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateQtwistEquiv E ha₁ ha₃ s hs hs0
        ((((quadChar s hs hs0 σ : ℤˣ) : ℤ) : ℤ_[2]) • ellTateRep E Qbar σ t) =
      ellTateRep (qtwist E h) Qbar σ (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t) := by
  rw [Int.cast_smul_eq_zsmul]
  exact ellTateQtwistEquiv_rep E ha₁ ha₃ s hs hs0 σ t

end ZInQ.Manuscript.RC.Even
