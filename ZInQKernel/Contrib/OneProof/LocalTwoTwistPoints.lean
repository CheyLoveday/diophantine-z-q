import ZInQKernel.Contrib.OneProof.LocalTwoCoeff
import ZInQKernel.Contrib.OneProof.WeierstrassScale
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsFinite

/-! # Invariants of `E[2ⁿ](χ)` over `ℚ₂` inside the quadratic twist

Let `E : WeierstrassCurve ℚ` with `a₁ = a₃ = 0`, `h : ℤ` nonzero, `s ∈ Qb₂` with `s² = h`,
`s ≠ 0`, and `χ = quadChar s` (`τ s = χ(τ) s`). A point `P = (x, y)` of `E[2ⁿ]` fixed by the
`χ`-twisted action of `G₂ = Gal(ℚ̄₂/ℚ₂)` has `x` and `s y` fixed by `G₂`, so the scaling
`(x, y) ↦ (s² x, s³ y) = (h x, h s y)` lands in the `ℚ₂`-points of the quadratic twist
`E^{(h)} = appEBdTwist E h` (`Y² = X³ + h a₂ X² + h² a₄ X + h³ a₆`). This gives

* **`twistInvHom E h s … n : (invariantsTop G₂).obj (coeffA E χ hχ n) →+
  AddCommGroup.primaryComponent (E^{(h)}(ℚ₂)) 2`**, injective (`twistInvHom_injective`);
* `twistPrimary_finite`: the target is finite (from `appEBd_localPrimary_finite_twist`, i.e.
  Milne ADT I Lemma 3.3 as `MilneADT_I_3_3 2`).

The underlying map is `scalePoint ∘ Point.map (Qb₂ ↪ Ω₂)`, descended along the injective
`E^{(h)}(ℚ₂) → E^{(h)}(Ω₂)`.
-/

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.LocalTwoDescent

/-- Decidable equality on `Ω₂` (classical, named). -/
instance omega2DecEq : DecidableEq Ω₂ := Classical.decEq _

variable (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) (h : ℤ) (s : Qb₂)
  (hs : s ^ 2 = ((h : ℚ) : Qb₂)) (hs0 : s ≠ 0)

/-- The twist `E^{(h)}` with the coefficients of `appEBdTwist`. -/
abbrev twistCurve : WeierstrassCurve ℚ := appEBdTwist E h

include ha₁ ha₃ hs in
/-- **The scaling by `s` carries `E` to `E^{(h)}` over `Ω₂`.** -/
theorem isScaling_twist :
    IsScaling (E.baseChange Ω₂) ((twistCurve E h).baseChange Ω₂) (ιQ s) := by
  have hu2 : ιQ s ^ 2 = ((h : ℚ) : Ω₂) := by
    rw [← map_pow, hs, map_ratCast]
  have e : ∀ q : ℚ, algebraMap ℚ Ω₂ q = (q : Ω₂) := fun q => eq_ratCast _ q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, twistCurve,
      appEBdTwist, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, ha₁, ha₃]
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · rw [hu2, e, e]; push_cast; ring
  · rw [show ιQ s ^ 4 = (ιQ s ^ 2) ^ 2 by ring, hu2, e, e]; push_cast; ring
  · rw [show ιQ s ^ 6 = (ιQ s ^ 2) ^ 3 by ring, hu2, e, e]; push_cast; ring

lemma ιQ_ne_zero : ιQ s ≠ 0 ↔ s ≠ 0 := map_ne_zero_iff _ ιQ.injective

/-- `ℚ_[2] → Ω₂` as a `ℚ`-algebra map. -/
def ι₂ : ℚ_[2] →ₐ[ℚ] Ω₂ :=
  { toRingHom := algebraMap ℚ_[2] Ω₂
    commutes' := fun q => by
      change algebraMap ℚ_[2] Ω₂ (algebraMap ℚ ℚ_[2] q) = algebraMap ℚ Ω₂ q
      rw [eq_ratCast (algebraMap ℚ ℚ_[2]), map_ratCast, eq_ratCast] }

lemma ι₂_apply (c : ℚ_[2]) : ι₂ c = algebraMap ℚ_[2] Ω₂ c := rfl

lemma ι₂_injective : Function.Injective ι₂ := (algebraMap ℚ_[2] Ω₂).injective

open Classical in
/-- The map on points `E^{(h)}(ℚ₂) → E^{(h)}(Ω₂)`. -/
abbrev twistBC : ((twistCurve E h).baseChange ℚ_[2]).toAffine.Point →+
    ((twistCurve E h).baseChange Ω₂).toAffine.Point :=
  Point.map (W' := twistCurve E h) ι₂

open Classical in
lemma twistBC_injective : Function.Injective (twistBC E h) := Point.map_injective _

variable (n : ℕ)

/-- The composite `A_n^{G₂} → E[2ⁿ](Qb₂) → E(Ω₂) → E^{(h)}(Ω₂)`. -/
def invToTwist (χ : Gal(Qb₂/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb₂/ℚ))) :
    (invariantsTop G₂).obj (coeffA E χ hχ n) →+ ((twistCurve E h).baseChange Ω₂).toAffine.Point :=
  (scalePoint (isScaling_twist E ha₁ ha₃ h s hs) ((ιQ_ne_zero s).mpr hs0)).comp
    ((Point.map (W' := E) ιQ).comp
      (((ellTorsion E Qb₂ n).subtype.toAddMonoidHom).comp
        (invariants (coeffA E χ hχ n).obj ⊤).subtype))

lemma invToTwist_injective (χ : Gal(Qb₂/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb₂/ℚ))) :
    Function.Injective (invToTwist E ha₁ ha₃ h s hs hs0 n χ hχ) :=
  (scalePoint_injective (isScaling_twist E ha₁ ha₃ h s hs) ((ιQ_ne_zero s).mpr hs0)).comp
    ((Point.map_injective _).comp
    (Subtype.val_injective.comp Subtype.val_injective))

open Classical in
/-- **The image is defined over `ℚ₂`.** -/
theorem invToTwist_mem_range (hχs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((quadChar s hs hs0 τ : ℤˣ) : ℤ) • s)
    (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ)))
    (P : (invariantsTop G₂).obj (coeffA E (quadChar s hs hs0) hχ n)) :
    invToTwist E ha₁ ha₃ h s hs hs0 n (quadChar s hs hs0) hχ P ∈ (twistBC E h).range := by
  obtain ⟨⟨Q, hQ⟩, hP⟩ := P
  rcases Q with _ | ⟨x, y, hxy⟩
  · have h0 : (⟨⟨Point.zero, hQ⟩, hP⟩ : (invariantsTop G₂).obj (coeffA E (quadChar s hs hs0) hχ n)) =
        0 := rfl
    rw [h0, map_zero]
    exact ⟨0, map_zero _⟩
  · have hfix : ∀ σ : G₂, twistAct E (quadChar s hs hs0) n σ ⟨_, hQ⟩ = ⟨_, hQ⟩ :=
      fun σ => hP σ (Subgroup.mem_top σ)
    have hc := fixed_coords E ha₁ ha₃ (quadChar s hs hs0) s hχs n hxy hQ hfix
    have hu2 : ιQ s ^ 2 = ((h : ℤ) : Ω₂) := by
      rw [← map_pow, hs, map_ratCast]; push_cast; rfl
    have hX : ∀ σ : G₂, σ (ιQ s ^ 2 * ιQ x) = ιQ s ^ 2 * ιQ x := fun σ => by
      rw [map_mul, hu2, map_intCast, (hc σ).1]
    have hY : ∀ σ : G₂, σ (ιQ s ^ 3 * ιQ y) = ιQ s ^ 3 * ιQ y := fun σ => by
      rw [show ιQ s ^ 3 * ιQ y = ιQ s ^ 2 * (ιQ s * ιQ y) by ring, map_mul, hu2, map_intCast,
        (hc σ).2]
    obtain ⟨cX, hcX⟩ := exists_of_fixed hX
    rw [← ι₂_apply] at hcX
    obtain ⟨cY, hcY⟩ := exists_of_fixed hY
    rw [← ι₂_apply] at hcY
    have hns := (isScaling_twist E ha₁ ha₃ h s hs).nonsingular ((ιQ_ne_zero s).mpr hs0)
      ((E.toAffine.baseChange_nonsingular (f := ιQ) ιQ.injective x y).mpr hxy)
    rw [← hcX, ← hcY] at hns
    have hns' := ((twistCurve E h).toAffine.baseChange_nonsingular (f := ι₂) ι₂_injective cX cY).mp hns
    refine ⟨Point.some cX cY hns', ?_⟩
    change Point.map (W' := twistCurve E h) ι₂ (Point.some cX cY hns') =
      scalePoint (isScaling_twist E ha₁ ha₃ h s hs) ((ιQ_ne_zero s).mpr hs0)
        (Point.map (W' := E) ιQ (Point.some x y hxy))
    rw [Point.map_some, Point.map_some, scalePoint_some]
    simp only [Point.some.injEq]
    exact ⟨hcX, hcY⟩

open Classical in
/-- **`A_n^{G₂} ↪ E^{(h)}(ℚ₂)`** as an injective additive map. -/
def invToTwistQ2 (hχs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((quadChar s hs hs0 τ : ℤˣ) : ℤ) • s)
    (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ))) :
    (invariantsTop G₂).obj (coeffA E (quadChar s hs hs0) hχ n) →+
      ((twistCurve E h).baseChange ℚ_[2]).toAffine.Point :=
  (AddMonoidHom.ofInjective (twistBC_injective E h)).symm.toAddMonoidHom.comp
    ((invToTwist E ha₁ ha₃ h s hs hs0 n (quadChar s hs hs0) hχ).codRestrict _
      (invToTwist_mem_range E ha₁ ha₃ h s hs hs0 n hχs hχ))

open Classical in
lemma invToTwistQ2_injective (hχs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((quadChar s hs hs0 τ : ℤˣ) : ℤ) • s)
    (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ))) :
    Function.Injective (invToTwistQ2 E ha₁ ha₃ h s hs hs0 n hχs hχ) := by
  intro P Q hPQ
  apply invToTwist_injective E ha₁ ha₃ h s hs hs0 n (quadChar s hs hs0) hχ
  have := congrArg (fun z => (AddMonoidHom.ofInjective (twistBC_injective E h) z :
    ((twistCurve E h).baseChange Ω₂).toAffine.Point)) hPQ
  simpa [invToTwistQ2] using this

lemma two_pow_smul_inv (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ)))
    (P : (invariantsTop G₂).obj (coeffA E (quadChar s hs hs0) hχ n)) : (2 ^ n : ℕ) • P = 0 := by
  obtain ⟨⟨Q, hQ⟩, hP⟩ := P
  apply Subtype.ext
  apply Subtype.ext
  change (2 ^ n : ℕ) • Q = 0
  rw [← natCast_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).mp hQ

open Classical in
/-- **The injection into the `2`-primary part of `E^{(h)}(ℚ₂)`.** -/
def twistInvHom (hχs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((quadChar s hs hs0 τ : ℤˣ) : ℤ) • s)
    (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ))) :
    (invariantsTop G₂).obj (coeffA E (quadChar s hs hs0) hχ n) →+
      AddCommGroup.primaryComponent
        (WeierstrassCurve.Affine.baseChange (twistCurve E h) ℚ_[2]).Point 2 :=
  (invToTwistQ2 E ha₁ ha₃ h s hs hs0 n hχs hχ).codRestrict _ (fun P => ⟨n, by
    rw [← map_nsmul, two_pow_smul_inv E h s hs hs0 n hχ P, map_zero]⟩)

open Classical in
lemma twistInvHom_injective (hχs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((quadChar s hs hs0 τ : ℤˣ) : ℤ) • s)
    (hχ : IsOpen ((quadChar s hs hs0).ker : Set Gal(Qb₂/ℚ))) :
    Function.Injective (twistInvHom E ha₁ ha₃ h s hs hs0 n hχs hχ) := fun _ _ hPQ =>
  invToTwistQ2_injective E ha₁ ha₃ h s hs hs0 n hχs hχ (congrArg Subtype.val hPQ)

open Classical in
/-- **Finiteness of the target** (Milne ADT I Lemma 3.3 via the bounds lane). -/
theorem twistPrimary_finite (hΔ : E.Δ ≠ 0) (hh : h ≠ 0) (hM : MilneADT_I_3_3 2) :
    Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (twistCurve E h) ℚ_[2]).Point 2) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  appEBd_localPrimary_finite_twist E hΔ h hh 2 hM

end ZInQ.Contrib.LocalTwoDescent
