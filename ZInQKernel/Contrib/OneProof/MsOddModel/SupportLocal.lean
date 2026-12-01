import ZInQKernel.Contrib.OneProof.RC.O7Assemble.Stage

/-!
# Integral support of the actual stage at the exceptional places

Tex 8495–8560 (the finite Schwartz function), 9086–9093 and 9474–9477: the coefficients of the
odd source vanish at every index not prime to the support; at `2, N, h_*, ℓ₀` this is forced by
the local Schwartz support. On the norm sphere `Nrd x = m n` with `p ∣ n` and `p ∣ 2 m N ℓ₀`:

* at `ℓ₀` the division factor needs `x ∈ R_{ℓ₀}^0` with nonzero reduction, so `Nrd x` is a
  unit (`divisionFactor_eq_zero`);
* at `p ∣ N` the split support has `x² = r²` with `r` a unit (`not_dvd_of_splitSupport`);
* at two with `2 ∤ N` the affine coordinate `x = 2e - 1` has odd norm (`two_not_dvd_of_affine`);
* at `p ∣ m`, `p ∤ 2N`, the norm has valuation exactly one, while `p² ∣ m n`
  (`not_nilSupport_of_sq_dvd`).

Results (all PROVED):
* `localFactor_eq_zero`, `schwartz_eq_zero`: the actual local factor, hence the actual global
  Schwartz product, vanishes there;
* `thetaCoeff_eq_zero_of_sphere`: a theta coefficient of a stage vanishes when its local function
  vanishes on the norm sphere;
* `actualStage_mem_support`: the support of the actual local data is the set of primes of
  `2 · |h_*| · N · ℓ₀`;
* `actualStage_supportVanish`: integral support at the actual stage `O7Assemble.actualStage`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript.RC
open Adelic Eichler LocalWeights ThetaJoin Matrix
open scoped Quaternion

section Affine

/-- The determinant of `2A - 1` for a trace-one `2 × 2` matrix (PROVED). -/
theorem affine_det_two {K : Type*} [Field K] (A : Mat K) (ht : A.trace = 1) :
    ((2 : K) • A - 1).det = 4 * A.det - 1 := by
  rw [Matrix.trace_fin_two] at ht
  simp [Matrix.det_fin_two, Matrix.smul_apply, Matrix.sub_apply]
  linear_combination -2 * ht

variable (q : ℕ) [Fact q.Prime]

/-- The norm of the affine coordinate `x = 2y - 1` is `4 det y - 1` (PROVED). -/
theorem affineZero_det {e : ℕ} (y : AffineOrder q e) :
    (affineZero q y).val.det = 4 * (y.val.val.det : ℚ_[q]) - 1 := by
  change ((2 : ℚ_[q]) • integralMat q y.val.val - 1).det = _
  have ht : (integralMat q y.val.val).trace = 1 := by
    rw [integralMat_trace, y.prop, PadicInt.coe_one]
  rw [affine_det_two _ ht]
  congr 2

/-- The same identity in `ℤ_p` at an integral norm (PROVED). -/
theorem affineZero_det_int {e : ℕ} (y : AffineOrder q e) {k : ℕ}
    (hk : (affineZero q y).val.det = (k : ℚ_[q])) :
    4 * y.val.val.det - 1 = (k : ℤ_[q]) := by
  rw [affineZero_det] at hk
  apply Subtype.val_injective
  push_cast
  exact hk

/-- At two, the affine coordinate `x = 2y - 1` has odd norm (PROVED). -/
theorem two_not_dvd_of_affine {e : ℕ} (y : AffineOrder 2 e) {k : ℕ}
    (hk : (affineZero 2 y).val.det = (k : ℚ_[2])) : ¬ 2 ∣ k := by
  intro hd
  have hz := congrArg (PadicInt.toZModPow 1 : ℤ_[2] →+* ZMod (2 ^ 1))
    (affineZero_det_int 2 y hk)
  obtain ⟨c, rfl⟩ := hd
  rw [map_sub, map_mul, map_one, map_natCast, map_ofNat] at hz
  rw [show (4 : ZMod (2 ^ 1)) = 0 by decide, zero_mul, zero_sub, Nat.cast_mul,
    show ((2 : ℕ) : ZMod (2 ^ 1)) = 0 by decide, zero_mul] at hz
  exact absurd hz (by decide)

/-- On the split support the norm of `x = 2y - 1` is a unit (PROVED): `x² = r²` with `r` a
unit (tex 8499–8504, 8517–8531). -/
theorem not_dvd_of_splitSupport {e : ℕ} (y : AffineOrder q e) (hs : SplitSupport y.val)
    {k : ℕ} (hk : (affineZero q y).val.det = (k : ℚ_[q])) : ¬ q ∣ k := by
  obtain ⟨a, ha, hu⟩ := hs
  have hz := affineZero_det_int q y hk
  have hsq : (2 * a - 1) ^ 2 = -(k : ℤ_[q]) := by
    rw [← hz]
    linear_combination 4 * ha
  have hku : IsUnit (k : ℤ_[q]) := by
    have h2 := hu.pow 2
    rw [hsq] at h2
    simpa using h2.neg
  intro hd
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff] at hku
  exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hku) hd

/-- On the nilpotent support the norm has valuation exactly one (PROVED, tex 8536). -/
theorem not_nilSupport_of_sq_dvd (A : TraceZero ℤ_[q]) {k : ℕ}
    (hk : (integralZero q A).val.det = (k : ℚ_[q])) (hd : q ^ 2 ∣ k) : ¬ NilSupport q A := by
  have hA : A.val.det = (k : ℤ_[q]) := by
    apply Subtype.val_injective
    have hmap : (A.val.det : ℚ_[q]) = (integralMat q A.val).det :=
      RingHom.map_det (PadicInt.Coe.ringHom (p := q)) A.val
    change (A.val.det : ℚ_[q]) = ((k : ℤ_[q]) : ℚ_[q])
    rw [hmap, PadicInt.coe_natCast]
    exact hk
  rintro ⟨-, hn⟩
  apply hn
  rw [hA]
  have h := Nat.cast_dvd_cast (α := ℤ_[q]) hd
  simpa using h

end Affine

section Local

variable {O : Type} [CommRing O]

/-- A nonzero value of an extension by zero comes from its domain (PROVED). -/
theorem extend_ne_zero {X A : Type*} (i : A → X) (hi : Function.Injective i)
    (f : A → O) (x : X) (h : extendWeight i f x ≠ 0) : ∃ y, i y = x ∧ f y ≠ 0 := by
  have hx : x ∈ Set.range i := by
    by_contra hn
    exact h ((extendWeight_spec _ _ hi).2 x hn)
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, rfl, by simpa only [(extendWeight_spec _ _ hi).1] using h⟩

variable {ell N m : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
variable {R : Order (-1) (-(ell : ℚ))}

/-- At `ℓ₀` the support of the division factor has unit reduced norm (PROVED; tex 8556–8560:
`x ∈ R_{ℓ₀}^0` with nonzero reduction). -/
theorem divisionFactor_eq_zero (y : Bp ell (-1) (-(ell : ℚ))) {k : ℕ}
    (hk : LocalDivision.nrd (DivisionJoin.ambientEquiv ell y) = (k : ℚ_[ell])) (hd : ell ∣ k) :
    (divisionFactor h y : O) = 0 := by
  nontriviality O
  let : Fact (ell % 4 = 3) := ⟨h⟩
  unfold divisionFactor
  split_ifs with hy
  · by_contra hne
    unfold DivisionCoordinates.divisionSchwartz at hne
    obtain ⟨w, hw, hwt⟩ := extend_ne_zero _
      (LocalDivision.coordinates ell).zeroInclusion_openEmbedding.injective _ _ hne
    have hr := (LocalDivision.divisionWeight_nonzero_iff w.val w.prop).mp hwt
    have hu : IsUnit w.val := by
      by_contra hn
      exact hr ((LocalDivision.red_nonunit w.val).mpr hn)
    have hn := (LocalDivision.orderUnit_iff_norm w.val).mp hu
    have hv : w.val.val = DivisionJoin.ambientEquiv ell y := congrArg Subtype.val hw
    rw [hv, hk, Padic.norm_natCast_eq_one_iff] at hn
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hn) hd
  · rfl

/-- The local factor at a support prime vanishes on the norm sphere of an index not prime to
it (PROVED; tex 8495–8560): at `ℓ₀` the support has unit norm, at `p ∣ N` the split support has
`x² = r²` a unit, at two (`2 ∤ N`) the affine coordinate has odd norm, and at `p ∣ m` (`p ∤ 2N`)
the norm has valuation exactly one. -/
theorem localFactor_eq_zero (hN : 0 < N) (C : LevelRoots O N) (z : FiniteUnits R) (x : B (-1) (-(ell : ℚ)))
    (hx : x.re = 0) {k : ℕ} (hn : Visibility.nrd x = (k : ℚ)) (q : Prime)
    (hq : q.val ∣ 2 * m * N * ell) (hqk : q.val ∣ k) (hqm2 : q.val ∣ m → q.val ^ 2 ∣ k) :
    localFactor h C m q (atRep z q x) = 0 := by
  nontriviality O
  have hnorm : reducedNorm _ _ (atRep z q x) = ((k : ℚ) : ℚ_[q.val]) := by
    calc
      _ = (Visibility.nrd x : ℚ_[_]) := norm_atRep z _ x
      _ = _ := by rw [hn]
  by_cases he : q.val = ell
  · have he' : q = ⟨ell, Fact.out⟩ := Subtype.ext he
    subst he'
    simp only [localFactor, dite_true]
    refine divisionFactor_eq_zero h _ ?_ hqk
    rw [DivisionJoin.ambient_norm]
    change reducedNorm _ _ (atRep z _ x) = _
    rw [hnorm, Rat.cast_natCast]
  · have htr : (atRep z q x).re = 0 := by rw [atRep_re, hx, Rat.cast_zero]
    simp only [localFactor, dite_eq_right he, splitFactor, dite_eq_left htr]
    have hdet : (splitChart ell h q he (atRep z q x)).det = (k : ℚ_[q.val]) := by
      rw [(split_invariants _ _ (splitChart ell h q he) _).2]
      change reducedNorm _ _ (atRep z q x) = _
      rw [hnorm, Rat.cast_natCast]
    by_cases hqN : q.val ∣ N
    · rw [dite_eq_left hqN]
      by_contra hne
      obtain ⟨y, hy, hw⟩ := extend_ne_zero _ (affineZero_openEmbedding q.val _).injective _ _ hne
      have he0 : 0 < N.factorization q.val := q.prop.factorization_pos_of_dvd hN.ne' hqN
      have hs := (levelWeight_nonzero_iff he0 _ y.val y.prop).mp hw
      have hk : (affineZero q.val y).val.det = (k : ℚ_[q.val]) := by rw [hy]; exact hdet
      exact not_dvd_of_splitSupport q.val y hs hk hqk
    · rw [dite_eq_right hqN]
      by_cases h₂ : q.val = 2
      · have he' : q = ⟨2, Nat.prime_two⟩ := Subtype.ext h₂
        subst he'
        simp only [dite_true]
        unfold dyadicSchwartz
        by_contra hne
        obtain ⟨y, hy, -⟩ := extend_ne_zero _ (affineZero_openEmbedding 2 0).injective _ _ hne
        have hk : (affineZero 2 y).val.det = (k : ℚ_[2]) := by rw [hy]; exact hdet
        exact two_not_dvd_of_affine y hk hqk
      · simp only [dite_eq_right h₂]
        by_cases hqm : q.val ∣ m
        · rw [ite_eq_left hqm]
          unfold nilSchwartz
          by_contra hne
          obtain ⟨A, hA, hw⟩ := extend_ne_zero _ (integralZero_openEmbedding q.val).injective _ _ hne
          have hs := (nilWeight_nonzero_iff A).mp hw
          have hk : (integralZero q.val A).val.det = (k : ℚ_[q.val]) := by rw [hA]; exact hdet
          exact not_nilSupport_of_sq_dvd q.val A hk (hqm2 hqm) hs
        · exfalso
          rcases q.prop.dvd_mul.mp hq with h1 | h1
          · rcases q.prop.dvd_mul.mp h1 with h3 | h3
            · rcases q.prop.dvd_mul.mp h3 with h4 | h4
              · exact h₂ ((Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).mp h4)
              · exact hqm h4
            · exact hqN h3
          · exact he ((Nat.prime_dvd_prime_iff_eq q.prop Fact.out).mp h1)


/-- **The actual Schwartz function vanishes on the sphere of `m n` when `n` is not prime to the
exceptional places** (PROVED; tex 9474–9477: forced at `2, N, h_*, ℓ₀` by the local Schwartz
support): one local factor at `p ∣ 2 m N ℓ₀`, `p ∣ n`, is zero. -/
theorem schwartz_eq_zero (hN : 0 < N) (C : LevelRoots O N) (hne : 2 * m * N * ell ≠ 0)
    (i : ClassSet (levelOrder ell h N hN)) (x : B (-1) (-(ell : ℚ))) (hx : x.re = 0) {n : ℕ}
    (hn : Visibility.nrd x = ((m * n : ℕ) : ℚ)) (p : ℕ) (hp : p.Prime)
    (hpS : p ∣ 2 * m * N * ell) (hpn : p ∣ n) :
    schwartz h C m hN hne i x = 0 := by
  classical
  unfold schwartz ThetaJoin.weight weightAt
  split_ifs
  · apply Finset.prod_eq_zero ((mem_exceptionalPlaces m N ell hne ⟨p, hp⟩).mpr hpS)
    refine localFactor_eq_zero h hN C _ x hx hn ⟨p, hp⟩ hpS (dvd_mul_of_dvd_right hpn m) ?_
    intro hm
    rw [pow_two]
    exact mul_dvd_mul hm hpn
  · rfl

end Local

section Stage

variable {O : Type} [CommRing O] {N M : ℕ} {hN : 0 < N} {m : ℤ}

/-- A theta coefficient of an actual stage vanishes when the local function vanishes on the
whole trace-zero norm sphere (PROVED). -/
theorem thetaCoeff_eq_zero_of_sphere (st : O7Actual.StageAt O N M hN m) (k : ℕ)
    (h : ∀ z x, x.re = 0 → Visibility.nrd x = (k : ℚ) → st.weights.f z x = 0) :
    Visibility.thetaCoeff st.visibility (k : ℚ) = 0 := by
  simp only [Visibility.thetaCoeff]
  apply Finset.sum_eq_zero
  intro z _
  apply mul_eq_zero_of_right
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  classical
  rw [finsum_eq_if]
  split_ifs with hx
  · exact h z x hx.1 hx.2
  · rfl

end Stage

section Actual

open scoped NumberField WeierstrassCurve Classical
open NumberField
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open O7Actual O7Orbits PicardFibers ThetaClose PMGeometry

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (i : ℕ) [Fact (s.q.stage i).p.Prime]
  [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic]
variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : PMAdelic.CoarseFibre}
  (J : PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN hcop X)
  (O : PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN hcop X J)
  (G : PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap X)

/-- The support of the local data of the actual stage is the set of primes of
`2 · |h_*| · N · ℓ₀` (PROVED). -/
theorem actualStage_mem_support (p : ℕ) (hp : p.Prime) :
    p ∈ (O7Assemble.actualStage s i hN hcop H w hm J O G).weights.support ↔
      p ∣ 2 * m * StageKummer.level ℓ * (s.q.stage i).p := by
  change p ∈ (phaseFor (levelRoots hN H w) (exceptionalProduct_ne_zero hN H)).support ↔ _
  rw [show p = (⟨p, hp⟩ : Adelic.Prime).val from rfl, PhaseData.mem_support]
  exact mem_exceptionalPlaces _ _ _ (exceptionalProduct_ne_zero hN H) _

/-- **Integral support at the actual stage** (PROVED; tex 9474–9477): the theta coefficient of
`actualStage …` at `m n` vanishes whenever `n` is divisible by a prime of the support of its
local data, forced at `2, N, h_*, ℓ₀` by the local Schwartz support. -/
theorem actualStage_supportVanish :
    ∀ p : ℕ, p.Prime → p ∈ (O7Assemble.actualStage s i hN hcop H w hm J O G).weights.support →
      ∀ n : ℕ, p ∣ n →
        Visibility.thetaCoeff (O7Assemble.actualStage s i hN hcop H w hm J O G).visibility
          (((O7Assemble.actualStage s i hN hcop H w hm J O G).weights.m * n : ℕ) : ℚ) = 0 := by
  intro p hp hs n hpn
  apply thetaCoeff_eq_zero_of_sphere
  intro z x hx hn
  exact schwartz_eq_zero (StageKummer.stage_mod_four s i) hN (levelRoots hN H w)
    (exceptionalProduct_ne_zero hN H) z x hx hn p hp
    ((actualStage_mem_support s i hN hcop H w hm J O G p hp).mp hs) hpn

end Actual

end ZInQ.Manuscript.RC.MsOddModel
