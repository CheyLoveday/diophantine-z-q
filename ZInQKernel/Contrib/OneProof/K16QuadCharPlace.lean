import ZInQKernel.Contrib.OneProof.K16CurveInputs
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.K16QuadCharPlaceAlg

/-!
# K16 lane L4, edition 8, quadratic-character sub-lane: `quad_open`, `quad_fix`, `quad_neg`

Setting of `K16CurveInputs`: `v` a deleted odd place of the number field `K`,
`R = katoOddPlaceLocalRing K v` with fraction field `K₀ = Frac R`, `R' = katoOddPlaceStrict K v Ω`
(the strict henselization) with fraction field `Kˢʰ`, `Ω'` a separable closure of `Kˢʰ`,
`D = katoOddPlaceD ⊆ Gal(Ω'/K₀)` (subspace of the Krull topology), `I = katoOddPlaceI ⊆ D`,
`ϖ = strictUniformizer` the chosen uniformizer of `R'` and `α = katoOddPlaceSqrtUniformizer`,
`α ^ 2 = ϖ`.

Global data, kept abstract: `Qbar` a field of characteristic `0`, integral over `ℚ` (only the
openness statement uses integrality; e.g. `AlgebraicClosure ℚ`); a continuous `ρ : D →* Gal(Qbar/ℚ)`; an embedding
`ε₀ : Qbar →+* Ω'` with `ε₀ (ρ δ y) = δ (ε₀ y)`; `h ∈ ℚ`, `s ∈ Qbar` with `s ^ 2 = h`, `s ≠ 0`.
The character is `k16QuadPlaceChar ρ s hs hs0 = quadChar s hs hs0 ∘ ρ : D →* ℤˣ`.

Valuation hypothesis (`K16QuadPlaceOddVal`): in `K₀`, `h = π ^ n * u` with `π` irreducible in `R`,
`n : ℤ` odd and `u ∈ Rˣ` (that is, `v(h)` is odd).

Results (all PROVED):

* `k16QuadPlace_inertia_fix`: every `σ ∈ I` fixes `Kˢʰ` pointwise in `Ω'`;
* `k16QuadPlace_exists_sq_unit`: every unit of `R'` is a square (`R'` henselian, residue field
  separably closed, `2 ∈ R'ˣ`);
* `k16QuadPlace_decomp`: under `K16QuadPlaceOddVal`, `h = ϖ * e ^ 2` in `Kˢʰ` with `e ≠ 0`
  (the image of `π` in `R'` is a uniformizer, hence `ϖ` times a unit);
* `k16QuadPlace_fix_iff`: for `t ∈ Ω'` with `t ^ 2 = h` and `σ ∈ I`, `σ t = t ↔ σ α = α`;
* `k16QuadPlaceChar_quad_open`, `k16QuadPlaceChar_quad_fix`, `k16QuadPlaceChar_quad_neg`: the
  three fields of `K16CurveInputs` for `ε = k16QuadPlaceChar ρ s hs hs0`;
* `k16CurveInputs_ofQuadChar`: `K16CurveInputs` with `ε = k16QuadPlaceChar ρ s hs hs0`, from the
  other five fields.
-/

noncomputable section

open NumberField IsLocalRing StrictHenselizationGalois ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.Even ZInQ.Contrib.TwoAdicInertia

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

/-- **Inertia fixes `Kˢʰ`**: every `σ ∈ I` fixes the image of `Frac R'` in `Ω'`. -/
theorem k16QuadPlace_inertia_fix (σ : katoOddPlaceD K v Ω Ω') (hσ : σ ∈ katoOddPlaceI K v Ω Ω')
    (c : FractionRing (katoOddPlaceStrict K v Ω)) :
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' c) =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' c := by
  set τ := (katoOddPlaceInertiaEquivI K v Ω Ω').symm ⟨σ, hσ⟩ with hτ
  have h1 := katoOddPlaceInertiaEquivI_apply K v Ω Ω' τ
    (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' c)
  rw [hτ, ContinuousMulEquiv.apply_symm_apply] at h1
  rw [h1]
  exact τ.commutes c

omit [NumberField K] [NeZero M] [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `2` is a unit of `R'`. -/
theorem k16QuadPlace_two_isUnit_strict : IsUnit (2 : katoOddPlaceStrict K v Ω) := by
  have h := (katoOddPlace_two_isUnit' K v).map
    (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω))
  rwa [map_ofNat] at h

omit [NumberField K] [NeZero M] in
/-- **Every unit of `R'` is a square.** -/
theorem k16QuadPlace_exists_sq_unit {a : katoOddPlaceStrict K v Ω} (ha : IsUnit a) :
    ∃ w : katoOddPlaceStrict K v Ω, w ^ 2 = a :=
  k16QuadPlace_exists_sq_of_isUnit (k16QuadPlace_two_isUnit_strict K v Ω) ha

/-- **The valuation hypothesis**: in `Frac R`, `h = π ^ n * u` with `π` irreducible in `R`,
`n` odd and `u` a unit of `R`; that is, `h` has odd valuation at `v`. -/
def K16QuadPlaceOddVal (h : ℚ) : Prop :=
  ∃ (π : katoOddPlaceLocalRing K v) (n : ℤ) (u : (katoOddPlaceLocalRing K v)ˣ),
    Irreducible π ∧ Odd n ∧
      ((h : ℚ) : FractionRing (katoOddPlaceLocalRing K v)) =
        algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) π ^ n *
          algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v))
            (u : katoOddPlaceLocalRing K v)

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- The map `R → Frac R → Frac R'` is `R → R' → Frac R'`. -/
theorem k16QuadPlace_algebraMap_comp (x : katoOddPlaceLocalRing K v) :
    algebraMap (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω))
        (algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) x) =
      algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))
        (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) x) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- **`h = ϖ * e ^ 2` in `Kˢʰ`**, `e ≠ 0`, when `h` has odd valuation at `v`. -/
theorem k16QuadPlace_decomp {h : ℚ} (hv : K16QuadPlaceOddVal K v h) :
    ∃ e : FractionRing (katoOddPlaceStrict K v Ω), e ≠ 0 ∧
      ((h : ℚ) : FractionRing (katoOddPlaceStrict K v Ω)) =
        strictUniformizer (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) *
          e ^ 2 := by
  obtain ⟨π, n, u, hπ, ⟨m, rfl⟩, hh⟩ := hv
  set π' := algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) π with hπ'
  have hirr : Irreducible π' := StrictHenselization.irreducible_algebraMap hπ
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible _
    (strictUniformizerRing_irreducible (katoOddPlaceLocalRing K v) Ω) hirr
  set u' := algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω)
    (u : katoOddPlaceLocalRing K v) with hu'
  have hU : IsUnit ((w : katoOddPlaceStrict K v Ω) * u') :=
    w.isUnit.mul (u.isUnit.map _)
  obtain ⟨r, hr⟩ := k16QuadPlace_exists_sq_unit K v Ω hU
  set ι := algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))
    with hι
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hP0 : ι π' ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact hirr.ne_zero
  refine ⟨ι π' ^ m * ι r, ?_, ?_⟩
  · refine mul_ne_zero (zpow_ne_zero _ hP0) ?_
    rw [ne_eq, map_eq_zero_iff _ hinj]
    rintro rfl
    have h0 : (w : katoOddPlaceStrict K v Ω) * u' = 0 := by rw [← hr]; ring
    exact hU.ne_zero h0
  · have hmap := congrArg (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω))) hh
    rw [map_ratCast, map_mul, map_zpow₀, k16QuadPlace_algebraMap_comp,
      k16QuadPlace_algebraMap_comp] at hmap
    rw [hmap, ← hπ', ← hu']
    have hϖ : strictUniformizer (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) * ι (w : katoOddPlaceStrict K v Ω) = ι π' := by
      rw [strictUniformizer, ← hι, ← map_mul, hw]
    have hr' : ι r ^ 2 = ι (w : katoOddPlaceStrict K v Ω) * ι u' := by
      rw [← map_pow, hr, map_mul]
    rw [zpow_add₀ hP0, zpow_one, mul_comm 2 m, zpow_mul, mul_pow, hr', ← hϖ]
    rw [zpow_two]
    ring

/-- **`σ t = t ↔ σ α = α`** on inertia, for `t ∈ Ω'` with `t ^ 2 = h` and `h` of odd valuation. -/
theorem k16QuadPlace_fix_iff {h : ℚ} (hv : K16QuadPlaceOddVal K v h) {t : Ω'}
    (ht : t ^ 2 = ((h : ℚ) : Ω')) (σ : katoOddPlaceD K v Ω Ω')
    (hσ : σ ∈ katoOddPlaceI K v Ω Ω') :
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) t = t ↔
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (katoOddPlaceSqrtUniformizer K v Ω Ω') = katoOddPlaceSqrtUniformizer K v Ω Ω' := by
  obtain ⟨e, he0, he⟩ := k16QuadPlace_decomp K v Ω hv
  refine k16QuadPlace_fix_iff_of_sq (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
    (c := algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' e) ?_
    (k16QuadPlace_inertia_fix K v Ω Ω' σ hσ e) ?_
  · exact fun h0 => he0 ((map_eq_zero_iff _
      (algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').injective).1 h0)
  · rw [ht, katoOddPlaceSqrtUniformizer_sq, ← map_pow, ← map_mul, ← he, map_ratCast]

/-! ### The quadratic character at the place -/

variable {Qbar : Type} [Field Qbar] [CharZero Qbar]

variable {K v Ω Ω'}

/-- **The quadratic character of `ℚ(s)` at the place**: `quadChar s hs hs0 ∘ ρ : D →* ℤˣ`. -/
def k16QuadPlaceChar (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ)) (s : Qbar) {h : ℚ}
    (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) : katoOddPlaceD K v Ω Ω' →* ℤˣ :=
  (quadChar s hs hs0).comp ρ

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- **`quad_open`**: the kernel of `k16QuadPlaceChar` is open (preimage of the open kernel of
`quadChar` under the continuous `ρ`). -/
theorem k16QuadPlaceChar_quad_open [Algebra.IsIntegral ℚ Qbar] (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (hρ : Continuous ρ) (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) :
    IsOpen ((k16QuadPlaceChar ρ s hs hs0).ker : Set (katoOddPlaceD K v Ω Ω')) := by
  rw [k16QuadPlaceChar, ← MonoidHom.comap_ker, Subgroup.coe_comap]
  exact (isOpen_ker_quadChar s hs hs0).preimage hρ

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `k16QuadPlaceChar σ = 1 ↔ σ (ε₀ s) = ε₀ s`. -/
theorem k16QuadPlaceChar_eq_one_iff (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (σ : katoOddPlaceD K v Ω Ω') :
    k16QuadPlaceChar ρ s hs hs0 σ = 1 ↔
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ s) = ε₀ s := by
  rw [← hρε, ε₀.injective.eq_iff]
  have hsm := quadChar_smul s hs hs0 (ρ σ)
  have hne : -s ≠ s := by
    intro h'
    have h2 : (2 : Qbar) * s = 0 := by linear_combination -h'
    exact hs0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  change quadChar s hs hs0 (ρ σ) = 1 ↔ _
  rcases Int.units_eq_one_or (quadChar s hs hs0 (ρ σ)) with h1 | h1
  · rw [h1] at hsm
    simp only [Units.val_one, one_smul] at hsm
    exact ⟨fun _ => hsm, fun _ => h1⟩
  · rw [h1] at hsm
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hsm
    rw [hsm, h1]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' hne⟩

omit [CharZero Qbar] in
/-- `(ε₀ s) ^ 2 = h` in `Ω'`. -/
theorem k16QuadPlace_eps_sq (ε₀ : Qbar →+* Ω') (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) :
    ε₀ s ^ 2 = ((h : ℚ) : Ω') := by
  rw [← map_pow, hs, map_ratCast]

/-- **`quad_fix`**: on `σ ∈ I` fixing `α`, `k16QuadPlaceChar σ = 1`. -/
theorem k16QuadPlaceChar_quad_fix (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (hv : K16QuadPlaceOddVal K v h) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω',
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (katoOddPlaceSqrtUniformizer K v Ω Ω') = katoOddPlaceSqrtUniformizer K v Ω Ω' →
        k16QuadPlaceChar ρ s hs hs0 σ = 1 := fun σ hσ hα =>
  (k16QuadPlaceChar_eq_one_iff ρ ε₀ hρε s hs hs0 σ).2
    ((k16QuadPlace_fix_iff K v Ω Ω' hv (k16QuadPlace_eps_sq ε₀ s hs) σ hσ).2 hα)

/-- **`quad_neg`**: on `σ ∈ I` moving `α`, `k16QuadPlaceChar σ = -1`. -/
theorem k16QuadPlaceChar_quad_neg (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ))
    (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (hv : K16QuadPlaceOddVal K v h) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω',
      (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω' →
        k16QuadPlaceChar ρ s hs hs0 σ = -1 := fun σ hσ hα => by
  have hne : k16QuadPlaceChar ρ s hs hs0 σ ≠ 1 := fun h1 =>
    hα ((k16QuadPlace_fix_iff K v Ω Ω' hv (k16QuadPlace_eps_sq ε₀ s hs) σ hσ).1
      ((k16QuadPlaceChar_eq_one_iff ρ ε₀ hρε s hs hs0 σ).1 h1))
  exact (Int.units_eq_one_or _).resolve_left hne

/-- **`K16CurveInputs` with the concrete quadratic character** `ε = quadChar s hs hs0 ∘ ρ`:
the fields `quad_open`, `quad_fix`, `quad_neg` are discharged, the other five are inputs. -/
theorem k16CurveInputs_ofQuadChar [Algebra.IsIntegral ℚ Qbar] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
    {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop}
    (ρ : katoOddPlaceD K v Ω Ω' →* Gal(Qbar/ℚ)) (hρ : Continuous ρ) (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD K v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0)
    (hv : active → K16QuadPlaceOddVal K v h)
    (hrank : Module.finrank ℤ_[2] T = 2) (hcont : IsTwoAdicContinuous ρT)
    (hcharpoly : good → Fr₀.charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((a : ℤ) : ℤ_[2]) * Polynomial.X +
        Polynomial.C ((q : ℕ) : ℤ_[2]))
    (hnos : good → ∀ n : ℕ, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ x : T,
      ρT σ x - x ∈ twoPowSub T n)
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x) :
    K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active (k16QuadPlaceChar ρ s hs hs0) where
  rank := hrank
  cont := hcont
  charpoly := hcharpoly
  nos := hnos
  frob := hfrob
  quad_open := fun _ => k16QuadPlaceChar_quad_open ρ hρ s hs hs0
  quad_fix := fun ha => k16QuadPlaceChar_quad_fix ρ ε₀ hρε s hs hs0 (hv ha)
  quad_neg := fun ha => k16QuadPlaceChar_quad_neg ρ ε₀ hρε s hs hs0 (hv ha)

end Place

end ZInQ.Contrib.K16LocalCone
