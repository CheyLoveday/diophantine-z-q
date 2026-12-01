import ZInQKernel.Contrib.CloudB3RC53.UniformSwitch.Regularity

/-!
# Proposition 9.6: the determinant comparison of the switch (Lemma 9.5, last paragraph)

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch`: "The determinant comparison
is exact even if `v` is divisible. In the fraction field choose `x` with `v ∧ x` of unit volume,
and similarly `y` with `Jv ∧ y` of unit volume. The finite and singular determinant exact sequences
have the same strict factor, so their class-functional coordinates have equal valuations. All
strict torsion remains in that common factor. Requiring `x` integral would be wrong when `v` is
divisible" (tex 4900–4907), and tex 5148–5153 ("fractional complements to `f(P_I)` and `Jf(P_I)`
have unit exterior volume. Consequently a divisible localization creates no extra valuation").

Reused (not reproved): the finite and singular determinant sequences, their class-functional
coordinates `coordF`, `coordS`, complement independence, existence of unit-volume complements,
the relation `u_S = −σ (μ_S/μ_F) u_F`, equal valuations, and the failure of integral complements
for divisible `v` (`switch_coord_indep_F/S`, `switch_exists_admissible_F/S`,
`switch_coord_relation`, `switch_equal_valuation`, `switch_integral_complement_not_unit` of the
uniform switch file); `SwitchCoordData`, `CoordStep`, `CoordStep.relation`.

New here (PROVED): the builder of `CoordStep` the repository did not have.

* `exists_coordStep`: over a domain `A` with an injective map `ι : A → F` to a field, from the
  switch-plane data over `F` (`(4.2)`: `f A = v`, `s A = 0`, `f B = 0`, `s B = J v`, `v ≠ 0` with no
  primitivity), a nonzero alternating strict volume form, integral unit volume normalizations
  `μ_F = ι m_F`, `μ_S = ι m_S`, and the identification of the old and new stage coordinates with
  the finite and singular class-functional coordinates at SOME admissible complements, there is a
  `CoordStep ι u u'` whose complements have unit volume (`vol(v, x) = vol(Jv, y) = 1`; these `x, y`
  are fractional in general). The sign `σ₀` is produced from `σ² = 1`; it is not assumed.
* `coordStep_relation_isUnit`: `u = ι(c) u'` with `c` a unit of `A`.
* `coordStep_valuation_eq`: equal valuations `ν u = ν u'` for every additive valuation `ν` of `F`
  nonnegative on `ι(A)`.

What is assumed (and is not derived here): the identification of the stage coordinates `u`, `u'`
of the two-term models with `coordF`, `coordS` (`hu`, `hu'`), the modelling
`H²(C_str) = H¹(C_rel)^∨ = Dual(F²)` of the uniform switch file (its `bdry` GLUE), and the unit
normalizations `m_F`, `m_S` of the integral volume forms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open Module ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53.UniformSwitch
open scoped Matrix

variable {A F : Type*} [CommRing A] [Field F]

/-- **The `CoordStep` builder** (tex 4900–4907, 5137–5153): see the file header. PROVED. -/
theorem exists_coordStep (ι : A →+* F) {u u' : F} {ε σ : F} (hε : ε ≠ 0) (hσ : σ * σ = 1)
    {J : Matrix (Fin 2) (Fin 2) F} (hJ2 : J * J = 1) (hJdet : J.det = -1)
    {f s : (Fin 2 → F) →ₗ[F] (Fin 2 → F)} {v : Fin 2 → F} (hv : v ≠ 0)
    (hfA : f (Pi.basisFun F (Fin 2) 0) = v) (hsA : s (Pi.basisFun F (Fin 2) 0) = 0)
    (hfB : f (Pi.basisFun F (Fin 2) 1) = 0) (hsB : s (Pi.basisFun F (Fin 2) 1) = J *ᵥ v)
    {ω : LinearMap.BilinForm F (Module.Dual F (Fin 2 → F))} (hω : LinearMap.IsAlt ω)
    (hω0 : ω ≠ 0) {mF mS : A} (hmF : IsUnit mF) (hmS : IsUnit mS)
    (hu : ∃ x w, ω (bdryF ε σ J f s x) w ≠ 0 ∧
      u = coordF ε σ J f s ω (ι mF) (Pi.basisFun F (Fin 2) 0) x w)
    (hu' : ∃ y w', ω (bdryS ε σ J f s y) w' ≠ 0 ∧
      u' = coordS ε σ J f s ω (ι mS) (Pi.basisFun F (Fin 2) 1) y w') :
    ∃ C : CoordStep ι u u', C.X.v = v ∧ vol C.X.μF v C.X.x = 1 ∧
      vol C.X.μS (J *ᵥ v) C.X.y = 1 := by
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  have hμF : ι mF ≠ 0 := (hmF.map ι).ne_zero
  have hμS : ι mS ≠ 0 := (hmS.map ι).ne_zero
  obtain ⟨x, w, hxv, hxw⟩ := switch_exists_admissible_F (Pi.basisFun F (Fin 2)) hε hJ2 hv hfA hsA
    hsB hω hω0 hμF
  obtain ⟨y, w', hyv, hyw⟩ := switch_exists_admissible_S (Pi.basisFun F (Fin 2)) hε hσ0 hJ2 hJdet
    hv hfA hfB hsB hω hω0 hμS
  obtain ⟨x₀, w₀, hxw₀, hu₀⟩ := hu
  obtain ⟨y₀, w₀', hyw₀, hu₀'⟩ := hu'
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : A, σ = ι σ₀ := by
    rcases mul_self_eq_one_iff.1 hσ with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨-1, by rw [h, map_neg, map_one]⟩
  let X : SwitchCoordData F :=
    { ε := ε, σ := σ, J := J, f := f, s := s, v := v, ω := ω, μF := ι mF, μS := ι mS, x := x,
      y := y, w := w, w' := w', hσ := hσ, hJ2 := hJ2, hJdet := hJdet, hfA := hfA, hsA := hsA,
      hfB := hfB, hsB := hsB, hω := hω, hxw := hxw, hyw := hyw }
  refine ⟨⟨X, mF, mS, σ₀, hmF, hmS, rfl, rfl, hσ₀, ?_, ?_⟩, rfl, ?_, ?_⟩
  · rw [hu₀]
    exact switch_coord_indep_F (Pi.basisFun F (Fin 2)) hJ2 hfA hsA hsB hω (ι mF) hxw₀ hxw
  · rw [hu₀']
    exact switch_coord_indep_S (Pi.basisFun F (Fin 2)) hJ2 hJdet hfA hfB hsB hω (ι mS) hyw₀ hyw
  · rw [hfA] at hxv; exact hxv
  · rw [hsB] at hyv; exact hyv

/-- **The switch multiplier is a unit** (tex 4903–4905, 5148–5153): for a `CoordStep` over an
injective `ι`, `u = ι(c) u'` with `c = −σ₀ m_F m_S⁻¹` a unit of `A`. PROVED. -/
theorem coordStep_relation_isUnit [Nontrivial A] {ι : A →+* F} (hι : Function.Injective ι)
    {u u' : F} (C : CoordStep ι u u') : ∃ c : A, IsUnit c ∧ u = ι c * u' := by
  obtain ⟨X, mF, mS, σ₀, hmF, hmS, hμF', hμS', hσ₀, hu, hu'⟩ := C
  subst hu hu'
  obtain ⟨mS', hmS'⟩ := hmS
  have hσu : IsUnit σ₀ := by
    have h1 : ι (σ₀ * σ₀) = ι 1 := by rw [map_mul, ← hσ₀, X.hσ, map_one]
    have h2 : σ₀ * σ₀ = 1 := hι h1
    exact ⟨⟨σ₀, σ₀, h2, h2⟩, rfl⟩
  have hμF : X.μF ≠ 0 := by rw [hμF']; exact (hmF.map ι).ne_zero
  have hμS : X.μS ≠ 0 := by rw [hμS', ← hmS']; exact (mS'.isUnit.map ι).ne_zero
  refine ⟨-σ₀ * mF * ↑mS'⁻¹, ((hσu.neg).mul hmF).mul (Units.isUnit _), ?_⟩
  rw [X.uF_eq hμF hμS, hσ₀, hμF', hμS']
  congr 1
  have hinv : ι ↑mS'⁻¹ * ι mS = 1 := by rw [← hmS', ← map_mul, Units.inv_mul, map_one]
  have hmS0 : ι mS ≠ 0 := by rw [← hμS']; exact hμS
  rw [map_mul, map_mul, map_neg]
  field_simp
  linear_combination (ι σ₀ * ι mF) * hinv

/-- **Equal valuations of the two class-functional coordinates** (tex 4849–4851, 4903–4905): for
every additive valuation `ν` of `F` that is nonnegative on `ι(A)` (e.g. the valuation of a DVR
`A` with fraction field `F`), `ν u = ν u'`. No primitivity of `v` enters. PROVED. -/
theorem coordStep_valuation_eq [Nontrivial A] {ι : A →+* F} (hι : Function.Injective ι)
    {u u' : F} (C : CoordStep ι u u') (ν : AddValuation F (WithTop ℤ))
    (hν : ∀ a : A, 0 ≤ ν (ι a)) : ν u = ν u' := by
  obtain ⟨c, ⟨c', rfl⟩, hc⟩ := coordStep_relation_isUnit hι C
  have h0 : ν (ι ↑c') = 0 := by
    have h1 : ν (ι ↑c') + ν (ι ↑c'⁻¹) = 0 := by
      rw [← ν.map_mul, ← map_mul, Units.mul_inv, map_one, ν.map_one]
    have ha := hν ↑c'
    have hb := hν ↑c'⁻¹
    have hle : ν (ι ↑c') ≤ 0 := by
      calc ν (ι ↑c') = ν (ι ↑c') + 0 := (add_zero _).symm
        _ ≤ ν (ι ↑c') + ν (ι ↑c'⁻¹) := add_le_add_right hb _
        _ = 0 := h1
    exact le_antisymm hle ha
  rw [hc, ν.map_mul, h0, zero_add]

end ZInQ.Contrib.OneProof.MsProp96
