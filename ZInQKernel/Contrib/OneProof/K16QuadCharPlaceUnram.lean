import ZInQKernel.Contrib.OneProof.K16QuadCharPlaceRat

/-!
# K16 lane L4, edition 8, quadratic-character sub-lane: triviality on inertia where `h` is a unit

Setting and global data of `K16QuadCharPlace`: `v` a deleted odd place of the number field `K`,
`R = katoOddPlaceLocalRing K v`, `R' = katoOddPlaceStrict K v Ω`, `D = katoOddPlaceD K v Ω Ω'`,
`I = katoOddPlaceI K v Ω Ω'`; `ρ : D →* Gal(Qbar/ℚ)`, `ε₀ : Qbar →+* Ω'` with
`ε₀ (ρ δ y) = δ (ε₀ y)`; `h ∈ ℚ`, `s ∈ Qbar` with `s ^ 2 = h`, `s ≠ 0`, and
`εv = k16QuadPlaceChar ρ s hs hs0 = quadChar s hs hs0 ∘ ρ`.

Unit hypothesis (`K16QuadPlaceUnitVal`): in `Frac R`, `h` is the image of a unit of `R`.

Results (all PROVED):

* `k16QuadPlace_unit_decomp`: then `h = e ^ 2` in `Frac R'` with `e ≠ 0` (units of `R'` are
  squares);
* `k16QuadPlace_unit_fix`: every `σ ∈ I` fixes every `t ∈ Ω'` with `t ^ 2 = h`;
* `k16QuadPlaceChar_unram`: `∀ σ ∈ I, εv σ = 1` (the `hχI` shape, values in `ℤˣ`);
* `k16QuadPlaceChar_unram_padic`: the same for
  `(Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp εv : D →* ℤ_[2]ˣ`;
* over `ℚ`: `k16QuadPlace_unitVal_rat` (`q ∈ v`, `h ≠ 0`, `padicValRat q h = 0` give the unit
  hypothesis), `k16QuadPlaceChar_unram_rat`, `k16QuadPlaceChar_unram_padic_rat`.
-/

noncomputable section

open NumberField IsLocalRing StrictHenselizationGalois ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.Even

namespace ZInQ.Contrib.K16LocalCone

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **The unit hypothesis**: in `Frac R`, `h` is the image of a unit of `R` (`h` is a `v`-adic
unit). -/
def K16QuadPlaceUnitVal (h : ℚ) : Prop :=
  ∃ u : (katoOddPlaceLocalRing K v)ˣ,
    ((h : ℚ) : FractionRing (katoOddPlaceLocalRing K v)) =
      algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v))
        (u : katoOddPlaceLocalRing K v)

/-- **`h = e ^ 2` in `Frac R'`**, `e ≠ 0`, when `h` is a `v`-adic unit. -/
theorem k16QuadPlace_unit_decomp {h : ℚ} (hv : K16QuadPlaceUnitVal K v h) :
    ∃ e : FractionRing (katoOddPlaceStrict K v Ω), e ≠ 0 ∧
      ((h : ℚ) : FractionRing (katoOddPlaceStrict K v Ω)) = e ^ 2 := by
  obtain ⟨u, hu⟩ := hv
  have hU : IsUnit (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω)
      (u : katoOddPlaceLocalRing K v)) := u.isUnit.map _
  obtain ⟨r, hr⟩ := k16QuadPlace_exists_sq_unit K v Ω hU
  refine ⟨algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) r,
    ?_, ?_⟩
  · rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    rintro rfl
    exact hU.ne_zero (by rw [← hr]; ring)
  · have hmap := congrArg (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω))) hu
    rw [map_ratCast, k16QuadPlace_algebraMap_comp] at hmap
    rw [hmap, ← map_pow, hr]

/-- **Inertia fixes `√h`** when `h` is a `v`-adic unit. -/
theorem k16QuadPlace_unit_fix {h : ℚ} (hv : K16QuadPlaceUnitVal K v h) {t : Ω'}
    (ht : t ^ 2 = ((h : ℚ) : Ω')) (σ : katoOddPlaceD K v Ω Ω')
    (hσ : σ ∈ katoOddPlaceI K v Ω Ω') :
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) t = t := by
  obtain ⟨e, he0, he⟩ := k16QuadPlace_unit_decomp K v Ω hv
  have hiff := k16QuadPlace_fix_iff_of_sq (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
    (t := t) (α := 1) (c := algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' e)
    (fun h0 => he0 ((map_eq_zero_iff _
      (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').injective).1 h0))
    (k16QuadPlace_inertia_fix K v Ω Ω' σ hσ e)
    (by rw [ht, one_pow, one_mul, ← map_pow, ← he, map_ratCast])
  exact hiff.2 (map_one _)

variable {Qbar : Type} [Field Qbar] [CharZero Qbar]

variable {K v Ω Ω'}

/-- **`hχI` at a place where `h` is a unit**: `k16QuadPlaceChar` is trivial on inertia. -/
theorem k16QuadPlaceChar_unram (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (hv : K16QuadPlaceUnitVal K v h) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω', k16QuadPlaceChar ρ s hs hs0 σ = 1 := fun σ hσ =>
  (k16QuadPlaceChar_eq_one_iff ρ ε₀ hρε s hs hs0 σ).2
    (k16QuadPlace_unit_fix K v Ω Ω' hv (k16QuadPlace_eps_sq ε₀ s hs) σ hσ)

/-- **`hχI`, `ℤ_[2]ˣ`-valued form**, for `(Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp εv`. -/
theorem k16QuadPlaceChar_unram_padic (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (hv : K16QuadPlaceUnitVal K v h) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω',
      (Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp (k16QuadPlaceChar ρ s hs hs0) σ = 1 :=
  fun σ hσ => by
    rw [MonoidHom.comp_apply, k16QuadPlaceChar_unram ρ ε₀ hρε s hs hs0 hv σ hσ, map_one]

end Place

section Rat

variable {M : ℕ} (v : oddClosedSupport ℚ M)

/-- **The unit hypothesis over `ℚ`**: if `q ∈ v`, `h ≠ 0` and `padicValRat q h = 0`, then
`K16QuadPlaceUnitVal ℚ v h`. -/
theorem k16QuadPlace_unitVal_rat [NeZero M] {q : ℕ} (hq : q.Prime)
    (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) {h : ℚ} (h0 : h ≠ 0) (hval : padicValRat q h = 0) :
    K16QuadPlaceUnitVal ℚ v h := by
  have hnum0 : h.num ≠ 0 := Rat.num_ne_zero.2 h0
  have hden0 : (h.den : ℤ) ≠ 0 := by exact_mod_cast h.den_nz
  obtain ⟨a, ha, hqa⟩ := k16QuadPlace_int_decomp hq hnum0
  obtain ⟨b, hb, hqb⟩ := k16QuadPlace_int_decomp hq hden0
  rw [padicValInt.of_nat] at hb
  have hk : padicValInt q h.num = padicValNat q h.den := by
    rw [padicValRat_def, sub_eq_zero] at hval
    exact_mod_cast hval
  set kn := padicValInt q h.num with hkn
  set kd := padicValNat q h.den with hkd
  have hua := k16QuadPlace_isUnit_rat v hq hqv hqa
  have hub := k16QuadPlace_isUnit_rat v hq hqv hqb
  refine ⟨hua.unit * hub.unit⁻¹, ?_⟩
  set F := FractionRing (katoOddPlaceLocalRing ℚ v)
  set ι := algebraMap (katoOddPlaceLocalRing ℚ v) F
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hq0 : (q : F) ≠ 0 := by
    rw [← map_natCast ι, ne_eq, map_eq_zero_iff _ hinj]
    exact (k16QuadPlace_irreducible_rat v hq hqv).ne_zero
  have hb0 : (b : F) ≠ 0 := by
    rw [← map_intCast ι, ne_eq, map_eq_zero_iff _ hinj]
    exact hub.ne_zero
  have hu : ι ((hua.unit * hub.unit⁻¹ : (katoOddPlaceLocalRing ℚ v)ˣ) :
      katoOddPlaceLocalRing ℚ v) = (a : F) / (b : F) := by
    rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, map_intCast,
      map_intCast, div_eq_mul_inv]
  rw [hu]
  have hnum : (h.num : F) = (q : F) ^ kn * (a : F) := by
    rw [ha, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hden' : (h.den : F) = (q : F) ^ kd * (b : F) := by
    rw [← Int.cast_natCast (R := F), hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [Rat.cast_def, hnum, hden', hk]
  have hqk : (q : F) ^ kd ≠ 0 := pow_ne_zero _ hq0
  field_simp

end Rat

section RatCurve

variable {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}

variable {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']

variable {Qbar : Type} [Field Qbar] [CharZero Qbar]

omit [CharZero Qbar] in
/-- `s ^ 2 = h` with `s ≠ 0` forces `h ≠ 0`. -/
theorem k16QuadPlace_ne_zero_of_sq (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    h ≠ 0 := by
  rintro rfl
  apply hs0
  have h2 : s ^ 2 = 0 := by rw [hs, Rat.cast_zero]
  exact (pow_eq_zero_iff two_ne_zero).1 h2

/-- **`hχI` over `ℚ`**: at a place `v` containing the prime `q` with `padicValRat q h = 0`,
`k16QuadPlaceChar` is trivial on inertia. -/
theorem k16QuadPlaceChar_unram_rat (ρ : katoOddPlaceD ℚ v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD ℚ v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing ℚ v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) {q : ℕ} (hq : q.Prime)
    (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) (hval : padicValRat q h = 0) :
    ∀ σ ∈ katoOddPlaceI ℚ v Ω Ω', k16QuadPlaceChar ρ s hs hs0 σ = 1 :=
  k16QuadPlaceChar_unram ρ ε₀ hρε s hs hs0
    (k16QuadPlace_unitVal_rat v hq hqv (k16QuadPlace_ne_zero_of_sq s hs hs0) hval)

/-- **`hχI` over `ℚ`, `ℤ_[2]ˣ`-valued form.** -/
theorem k16QuadPlaceChar_unram_padic_rat (ρ : katoOddPlaceD ℚ v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD ℚ v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing ℚ v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) {q : ℕ} (hq : q.Prime)
    (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) (hval : padicValRat q h = 0) :
    ∀ σ ∈ katoOddPlaceI ℚ v Ω Ω',
      (Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp (k16QuadPlaceChar ρ s hs hs0) σ = 1 :=
  k16QuadPlaceChar_unram_padic ρ ε₀ hρε s hs hs0
    (k16QuadPlace_unitVal_rat v hq hqv (k16QuadPlace_ne_zero_of_sq s hs hs0) hval)

end RatCurve

end ZInQ.Contrib.K16LocalCone
