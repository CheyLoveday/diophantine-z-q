import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarSquareClass

/-! # The twist maps `φ_h : E^h → E^1` and the decomposition `Ψ_c = [ε] ∘ φ_{h'}⁻¹ ∘ φ_h`

For odd `h` and a root `r` of `h` in `ℚ̄₂`, the map `φ_h : E^h → E^1`, `(x, y) ↦ (x/h, y/(h r))`, is the
scaling `(x, y) ↦ (u²x, u³y)` with `u = r⁻¹` (`phiScale`). It is defined over `ℚ₂(r)`, not over `ℚ₂`:
every `σ ∈ Gal(ℚ̄₂/ℚ₂)` has `σ r = ± r` (`galois_root`), and `σ ∘ φ_h = -(φ_h ∘ σ)` on points when
`σ r = -r` (`phi_galPt_neg`), `σ ∘ φ_h = φ_h ∘ σ` when `σ r = r` (`phi_galPt_fix`). For `c ∈ ℤ₂ˣ` with
`c² = h'/h`, the curve isomorphism `Ψ_c : E^h → E^{h'}`, `(x, y) ↦ (c²x, c³y)`, satisfies
`φ_{h'}⁻¹ ∘ φ_h = [ε] ∘ Ψ_c` with `ε = r'/(c r) ∈ {±1}` (`phiInv_phi_eq_twist`).

These are point-level inputs for transporting the `Fil⁰`-bases along the twist (not done in this file).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve

/-! ## Composition and the scaling by `-1` -/

section PointScale

variable {K : Type} [Field K] [DecidableEq K] {W W' W'' : WeierstrassCurve.Affine K} {u u' : K}

omit [DecidableEq K] in
/-- Scalings compose: `(u, u') ↦ u u'`. -/
theorem ScaleData.comp (hs : ScaleData W W' u) (hs' : ScaleData W' W'' u') :
    ScaleData W W'' (u * u') :=
  ⟨mul_ne_zero hs.hu hs'.hu, hs.a₁, hs.a₃, hs'.a₁', hs'.a₃', by rw [hs'.a₂', hs.a₂']; ring,
    by rw [hs'.a₄', hs.a₄']; ring, by rw [hs'.a₆', hs.a₆']; ring⟩

omit [DecidableEq K] in
/-- The scaling maps compose. -/
theorem ScaleData.ptFun_comp (hs : ScaleData W W' u) (hs' : ScaleData W' W'' u') (P : W.Point) :
    hs'.ptFun (hs.ptFun P) = (hs.comp hs').ptFun P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    constructor <;> ring

omit [DecidableEq K] in
/-- The scaling map depends only on `u`. -/
theorem ScaleData.ptFun_congr (hs : ScaleData W W' u) (hs' : ScaleData W W' u') (huu : u = u')
    (P : W.Point) : hs.ptFun P = hs'.ptFun P := by
  subst huu
  rfl

omit [DecidableEq K] in
/-- The scaling by `-1` of a curve with `a₁ = a₃ = 0`. -/
theorem ScaleData.neg_one (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) : ScaleData W W (-1) :=
  ⟨by norm_num, ha₁, ha₃, ha₁, ha₃, by ring, by ring, by ring⟩

omit [DecidableEq K] in
/-- The scaling by `-1` is the negation. -/
theorem ScaleData.ptFun_neg_one (hs : ScaleData W W (-1)) (P : W.Point) : hs.ptFun P = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show Affine.Point.some _ _ _ = -Affine.Point.some x y h
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    simp only [Affine.negY, hs.a₁, hs.a₃]
    constructor <;> ring

omit [DecidableEq K] in
/-- The scaling by `-u` from the scaling by `u`. -/
theorem ScaleData.neg_scale (hs : ScaleData W W' u) : ScaleData W W' (-u) := by
  have h := hs.comp (ScaleData.neg_one (W := W') hs.a₁' hs.a₃')
  rwa [mul_neg_one] at h

omit [DecidableEq K] in
/-- The scaling by `-u` is the negation of the scaling by `u`. -/
theorem ScaleData.ptFun_neg (hs : ScaleData W W' u) (hs' : ScaleData W W' (-u)) (P : W.Point) :
    hs'.ptFun P = -hs.ptFun P := by
  have hneg := ScaleData.neg_one (W := W') hs.a₁' hs.a₃'
  rw [hs'.ptFun_congr (hs.comp hneg) (by ring), ← hs.ptFun_comp hneg P, ScaleData.ptFun_neg_one]

end PointScale

/-! ## The scaling maps and the Galois action -/

section Galois

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT

attribute [local instance] omegaDecEq

variable {E E' : WeierstrassCurve ℚ} {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
  {u : Ω} (hs : ScaleData (Affine.baseChange E Ω) (Affine.baseChange E' Ω) u)

/-- **The Galois conjugate of a scaling map** is the scaling by the conjugate factor. -/
theorem ScaleData.galPt_ptHom (σ : Ω ≃ₐ[F] Ω)
    (hsσ : ScaleData (Affine.baseChange E Ω) (Affine.baseChange E' Ω) (σ u)) (P : ellPoints E Ω) :
    galPt E' σ (hs.ptHom P) = hsσ.ptHom (galPt E σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    have hσ : ∀ z : Ω, (σ.toRingEquiv.toRingHom.toRatAlgHom : Ω →ₐ[ℚ] Ω) z = σ z := fun _ => rfl
    simp only [hσ, map_mul, map_pow, and_self]

/-- **If `σ u = -u`, then `σ ∘ φ = -(φ ∘ σ)`** on points. -/
theorem ScaleData.galPt_ptHom_of_neg (σ : Ω ≃ₐ[F] Ω) (hσu : σ u = -u) (P : ellPoints E Ω) :
    galPt E' σ (hs.ptHom P) = -hs.ptHom (galPt E σ P) := by
  have hsσ : ScaleData (Affine.baseChange E Ω) (Affine.baseChange E' Ω) (σ u) := by
    rw [hσu]
    exact hs.neg_scale
  rw [hs.galPt_ptHom σ hsσ P]
  show hsσ.ptFun _ = -hs.ptFun _
  rw [hsσ.ptFun_congr hs.neg_scale hσu, hs.ptFun_neg hs.neg_scale]

/-- **If `σ u = u`, then `σ ∘ φ = φ ∘ σ`** on points. -/
theorem ScaleData.galPt_ptHom_of_fix (σ : Ω ≃ₐ[F] Ω) (hσu : σ u = u) (P : ellPoints E Ω) :
    galPt E' σ (hs.ptHom P) = hs.ptHom (galPt E σ P) := by
  have hsσ : ScaleData (Affine.baseChange E Ω) (Affine.baseChange E' Ω) (σ u) := by
    rw [hσu]
    exact hs
  rw [hs.galPt_ptHom σ hsσ P]
  exact hsσ.ptFun_congr hs hσu _

end Galois

/-! ## `φ_h`, its inverse, and the decomposition of `Ψ_c` -/

section Phi

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53

attribute [local instance] omegaDecEq

variable {ℓ : ℕ}

theorem root_ne_zero {h : ℤ} (hh : Odd h) {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ)) :
    r ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hr
  exact odd_ne_zero_rat hh hr

/-- **`φ_h : E^h → E^1`**, `(x, y) ↦ (x/h, y/(h r))`: the scaling by `r⁻¹`, for `r² = h`. -/
theorem phiScale {h : ℤ} (hh : Odd h) {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ)) :
    ScaleData (Affine.baseChange (ellE ℓ h) (Ωp 2)) (Affine.baseChange (ellE ℓ 1) (Ωp 2)) r⁻¹ :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat hh) (odd_ne_zero_rat odd_one)
    (by rw [inv_pow, hr, Int.cast_one, map_one, one_div])

/-- **`φ_h⁻¹ : E^1 → E^h`**: the scaling by `r`. -/
theorem phiInvScale {h : ℤ} (hh : Odd h) {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ)) :
    ScaleData (Affine.baseChange (ellE ℓ 1) (Ωp 2)) (Affine.baseChange (ellE ℓ h) (Ωp 2)) r :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat odd_one) (odd_ne_zero_rat hh)
    (by rw [hr, Int.cast_one, map_one, div_one])

/-- **`φ_h` twists the Galois action**: for `σ` with `σ r = -r`, `σ ∘ φ_h = -(φ_h ∘ σ)`. -/
theorem phi_galPt_neg {h : ℤ} (hh : Odd h) {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ))
    (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) (hσ : σ r = -r) (P : ellPoints (ellE ℓ h) (Ωp 2)) :
    galPt (ellE ℓ 1) σ ((phiScale hh hr).ptHom P) = -(phiScale hh hr).ptHom (galPt (ellE ℓ h) σ P) :=
  (phiScale hh hr).galPt_ptHom_of_neg σ (by rw [map_inv₀, hσ, inv_neg]) P

/-- **`φ_h` commutes with the Galois action fixing `r`.** -/
theorem phi_galPt_fix {h : ℤ} (hh : Odd h) {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ))
    (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) (hσ : σ r = r) (P : ellPoints (ellE ℓ h) (Ωp 2)) :
    galPt (ellE ℓ 1) σ ((phiScale hh hr).ptHom P) = (phiScale hh hr).ptHom (galPt (ellE ℓ h) σ P) :=
  (phiScale hh hr).galPt_ptHom_of_fix σ (by rw [map_inv₀, hσ]) P

/-- `σ r = ± r` for a root `r` of the rational `h` (`σ r` is again a root). -/
theorem galois_root {h : ℤ} {r : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ))
    (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) : σ r = r ∨ σ r = -r := by
  have h1 : (σ r) ^ 2 = r ^ 2 := by
    rw [← map_pow, hr]
    have : algebraMap ℚ (Ωp 2) (h : ℚ) = algebraMap ℚ_[2] (Ωp 2) (h : ℚ_[2]) := by
      rw [map_intCast, map_intCast]
    rw [this, σ.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h1

variable {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))
  {r r' : Ωp 2} (hr : r ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ)) (hr' : r' ^ 2 = algebraMap ℚ (Ωp 2) (h' : ℚ))

include hh hc hr hr' in
/-- `r' = ± c r` (both are roots of `h' = c² h`). -/
theorem root_twist : r' = twistU c * r ∨ r' = -(twistU c * r) := by
  have h1 : r' ^ 2 = (twistU c * r) ^ 2 := by
    rw [mul_pow, twistU_sq c hc, hr, hr', div_mul_cancel₀]
    exact (map_ne_zero _).mpr (odd_ne_zero_rat hh)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h1

include hh hh' hc hr hr' in
/-- **`φ_{h'}⁻¹ ∘ φ_h = ε · Ψ_c`** on points, `ε = 1` if `r' = c r` and `ε = -1` if `r' = -c r`. -/
theorem phiInv_phi_eq_twist (P : ellPoints (ellE ℓ h) (Ωp 2)) :
    ((phiInvScale hh' hr').ptFun ((phiScale hh hr).ptFun P) = (twistScale hh hh' c hc).ptFun P ∧
        r' = twistU c * r) ∨
      ((phiInvScale hh' hr').ptFun ((phiScale hh hr).ptFun P) = -(twistScale hh hh' c hc).ptFun P ∧
        r' = -(twistU c * r)) := by
  have hr0 := root_ne_zero hh hr
  rw [ScaleData.ptFun_comp]
  rcases root_twist hh c hc hr hr' with h1 | h1
  · refine Or.inl ⟨ScaleData.ptFun_congr _ _ ?_ P, h1⟩
    rw [h1]
    field_simp
  · refine Or.inr ⟨?_, h1⟩
    have hneg := ScaleData.neg_scale (twistScale (ℓ := ℓ) hh hh' c hc)
    have hu : r⁻¹ * r' = -twistU c := by
      rw [h1]
      field_simp
    rw [((phiScale hh hr).comp (phiInvScale hh' hr')).ptFun_congr hneg hu,
      (twistScale (ℓ := ℓ) hh hh' c hc).ptFun_neg hneg]

end Phi

end ZInQ.Manuscript.RC.Even.ExpStar
