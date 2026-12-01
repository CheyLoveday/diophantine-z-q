import ZInQKernel.Contrib.OneProof.Ms2OddSide.ApBridge

/-!
# The odd stage with the prepared-filter factor, and its stage cores (O.6)

Manuscript `diophantine_zq.tex`, the finite Schwartz function (tex 8563–8566: "Additional fixed
unit-squareclass conditions multiply them by locally constant characteristic functions. They are
preserved by `x ↦ ux`, which multiplies the norm by `u²`"), the recurrence (O.6) (tex 9094–9098:
"An added finite coprimality or unit-squareclass sieve is realized by the corresponding local
characteristic function for `Q_B'`; the same modularity proof applies. At primes outside the
enlarged support the three indices `p²n, n, n/p²` have the same retain-or-zero status. Hence these
sieves preserve the displayed recurrence"), and the support statement (tex 9471–9481).

The repository's actual local weights carry no prepared-filter factor, so the vanishing of the
actual coefficient at a squarefree parameter outside the prepared filter (`PreparedSieve`) is
not a property of the actual stage. This file builds the stage with that factor.

## The factor

The prepared filter of the data is `preparedSeparated Sunit S`: positive, squarefree, a unit
square at every prime of `Sunit`, and prime to `S`. Its local part, without squarefreeness,
is `PrepSieve Sunit S n`: a unit square at every prime of `Sunit` and prime to every prime of `S`.
It is a product of local characteristic functions of the norm `Q_B(x) = m n`, so the theta
coefficient of the Schwartz function multiplied by it is the theta coefficient of the stage
times the indicator of `PrepSieve` (`thetaCoeff_mul_indicator`, PROVED, at the level of the
theta sums). The sieved coefficient function is

  `sievedCoeff Φ Sunit S θ n = 1_{PrepSieve Sunit S}(n) · a_M(n)`,

and its coefficient support is the enlarged support `S ∪ (primes of 2 m N ℓ₀)`.

## Results (all PROVED)

* `prepSieve_sq_mul_iff`: at a prime `p` outside the enlarged support, `p² n` and `n` have the same
  retain-or-zero status (the manuscript's sentence, tex 9096–9097).
* `recAt_sieve`: the sieve preserves (O.6) at every such prime.
* `sievedCore`: `Odd.OddStageCore` for the sieved stage, with the stage-indexed character
  `o6Eta`, the enlarged support and the admissible rows, from `ApBridge` (proved in
  `Ms2OddSide.ApBridge` at the refined leaves) and the proved division-prime support.
* `sieved_phase`: on the admissible rows the sieved and the actual coefficients agree, so the
  phase relation (O.7) passes to the sieved stage.
* `preparedSieve_sieved`: the analogue of `PreparedSieve` for the sieved stage.
-/

noncomputable section

open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.Ms2OddSide

/-! ## The local factor -/

/-- **The local part of the prepared filter** (definition): a unit square at every prime of
`Sunit`, and prime to every prime of `S`. -/
def PrepSieve (Sunit S : Finset ℕ) (n : ℕ) : Prop :=
  (∀ p ∈ Sunit, ¬ (p : ℤ) ∣ n ∧ Nonvanishing.IsSquareAt p (n : ℚ)) ∧ ∀ p ∈ S, ¬ (p : ℤ) ∣ n

/-- Multiplying by a nonzero square does not change being a square in a field (PROVED). -/
theorem isSquare_sq_mul_iff {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (x : K) :
    IsSquare (c ^ 2 * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / c, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, rfl⟩
    exact ⟨c * r, by ring⟩

/-- A prime `q ≠ p` divides `p² n` exactly when it divides `n` (PROVED). -/
theorem dvd_sq_mul_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (n : ℕ) :
    (q : ℤ) ∣ ((p ^ 2 * n : ℕ) : ℤ) ↔ (q : ℤ) ∣ (n : ℤ) := by
  simp only [Int.natCast_dvd_natCast]
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)) hne
    · exact h1
  · exact fun h => dvd_mul_of_dvd_right h _

/-- **At a prime outside the enlarged support, `p² n` and `n` have the same retain-or-zero
status** (PROVED; tex 9096–9097). -/
theorem prepSieve_sq_mul_iff {Sunit S : Finset ℕ} (hU : ∀ q ∈ Sunit, q.Prime)
    (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (hpU : p ∉ Sunit) (hpS : p ∉ S) (n : ℕ) :
    PrepSieve Sunit S (p ^ 2 * n) ↔ PrepSieve Sunit S n := by
  unfold PrepSieve
  have hloc : ∀ q ∈ Sunit, Nonvanishing.IsSquareAt q (((p ^ 2 * n : ℕ) : ℤ) : ℚ) ↔
      Nonvanishing.IsSquareAt q ((n : ℤ) : ℚ) := by
    intro q hq
    unfold Nonvanishing.IsSquareAt
    refine forall_congr' fun hf => ?_
    have hp0 : ((p : ℚ) : ℚ_[q]) ≠ 0 := by
      rw [Rat.cast_natCast]
      exact_mod_cast hp.ne_zero
    have e : (((((p ^ 2 * n : ℕ) : ℤ) : ℚ)) : ℚ_[q]) =
        ((p : ℚ) : ℚ_[q]) ^ 2 * (((n : ℤ) : ℚ) : ℚ_[q]) := by
      push_cast
      ring
    rw [e]
    exact isSquare_sq_mul_iff hp0 _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ⟨fun hd => (h1 q hq).1 ?_, (hloc q hq).mp (h1 q hq).2⟩,
      fun q hq hd => h2 q hq ?_⟩
    · exact (dvd_sq_mul_iff hp (hU q hq) (fun e => hpU (e ▸ hq)) n).mpr hd
    · exact (dvd_sq_mul_iff hp (hS q hq) (fun e => hpS (e ▸ hq)) n).mpr hd
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ⟨fun hd => (h1 q hq).1 ?_, (hloc q hq).mpr (h1 q hq).2⟩,
      fun q hq hd => h2 q hq ?_⟩
    · exact (dvd_sq_mul_iff hp (hU q hq) (fun e => hpU (e ▸ hq)) n).mp hd
    · exact (dvd_sq_mul_iff hp (hS q hq) (fun e => hpS (e ▸ hq)) n).mp hd

/-- The sieve applied to a coefficient function (definition): `1_{PrepSieve}(n) · a(n)`. -/
def sieve {R : Type*} [CommRing R] (Sunit S : Finset ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if PrepSieve Sunit S n then a n else 0

/-- **The sieve preserves (O.6) at every prime outside the enlarged support** (PROVED;
tex 9094–9098). -/
theorem recAt_sieve {R : Type*} [CommRing R] {Sunit S : Finset ℕ} (hU : ∀ q ∈ Sunit, q.Prime)
    (hS : ∀ q ∈ S, q.Prime) {p : ℕ} [hp : Fact p.Prime] (hpU : p ∉ Sunit) (hpS : p ∉ S)
    {η : R} {ε ap : ℤ} {a : ℕ → R} (h : Odd.RecAt p η ε ap a) :
    Odd.RecAt p η ε ap (sieve Sunit S a) := by
  intro n
  have hsq := prepSieve_sq_mul_iff hU hS hp.out hpU hpS
  have hp2 : 0 < p ^ 2 := pow_pos hp.out.pos 2
  have hr := h n
  simp only [Odd.divCoeff] at hr ⊢
  simp only [sieve]
  by_cases hn : PrepSieve Sunit S n
  · have h1 : PrepSieve Sunit S (p ^ 2 * n) := (hsq n).mpr hn
    simp only [h1, hn, ↓reduceIte]
    rw [hr]
    by_cases hd : p ^ 2 ∣ n
    · obtain ⟨c, rfl⟩ := hd
      have h2 : PrepSieve Sunit S c := (hsq c).mp hn
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp2, h2]
    · simp only [hd, ↓reduceIte]
  · have h1 : ¬ PrepSieve Sunit S (p ^ 2 * n) := fun h' => hn ((hsq n).mp h')
    simp only [h1, hn, ↓reduceIte]
    by_cases hd : p ^ 2 ∣ n
    · obtain ⟨c, rfl⟩ := hd
      have h2 : ¬ PrepSieve Sunit S c := fun h' => hn ((hsq c).mpr h')
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp2, h2]
      ring
    · simp only [hd, ↓reduceIte]
      ring

/-- **The theta coefficient of the Schwartz function multiplied by a characteristic function of
the norm** (PROVED): for a predicate `g` on norms, the theta sum of `f · 1_{g ∘ Nrd}` is
`1_g(n)` times the theta coefficient. -/
theorem thetaCoeff_mul_indicator {O : Type*} [CommRing O] {a b : ℚ} (St : ThetaStage O a b)
    (g : ℚ → Prop) (n : ℚ) :
    (∑ z, ((Odd.c0 / Nat.card (St.G z) : ℕ) : O) * (St.P z : O) * St.χN z *
      ∑ᶠ (x : QuaternionAlgebra ℚ a 0 b) (_ : x ∈ {x | x.re = 0 ∧ nrd x = n}),
        (if g (nrd x) then St.f z x else 0)) =
      if g n then thetaCoeff St n else 0 := by
  have hin : ∀ z, (∑ᶠ (x : QuaternionAlgebra ℚ a 0 b) (_ : x ∈ {x | x.re = 0 ∧ nrd x = n}),
      (if g (nrd x) then St.f z x else 0)) =
      if g n then ∑ᶠ (x : QuaternionAlgebra ℚ a 0 b) (_ : x ∈ {x | x.re = 0 ∧ nrd x = n}),
        St.f z x else 0 := by
    intro z
    by_cases hg : g n
    · simp only [hg, ↓reduceIte]
      refine finsum_mem_congr rfl fun x hx => ?_
      have hx2 : nrd x = n := hx.2
      simp only [hx2, hg, ↓reduceIte]
    · simp only [hg, ↓reduceIte]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hx2 : nrd x = n := hx.2
      simp only [hx2, hg, ↓reduceIte]
  simp only [hin]
  by_cases hg : g n
  · simp only [hg, ↓reduceIte]
    rfl
  · simp only [hg, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-! ## The sieved actual stage -/

open ThetaBound

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- **The sieved coefficient function of the actual stage** (definition): the coefficients of
the actual stage with the prepared-filter factor at `Sunit` and the support `W.S`. -/
def sievedCoeff (Sunit : Finset ℕ) (θ : ℕ) : ℕ → Odd.StageRing Φ.Coeff (W.Mθ θ) :=
  sieve Sunit W.S (Φ.stageCoeff θ)

/-- **The enlarged coefficient support** (definition): the support of the actual local data and
the support `W.S` of the data. -/
def sievedSupp (θ : ℕ) : Finset ℕ := Φ.o6Supp θ ∪ W.S

/-- The coefficients of the actual stage vanish when the Legendre test at the stage prime fails
(PROVED; tex 2531–2532, from the proved division-prime local support). -/
theorem stageCoeff_eq_zero_of_legendre (θ D : ℕ)
    (hleg : legendreSym (Φ.stage θ).ell (D : ℤ) ≠ 1) : Φ.stageCoeff θ D = 0 := by
  rw [Φ.stageCoeff_eq_aθ θ D]
  unfold ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H thetaCoeff
  rw [Finset.sum_eq_zero, map_zero]
  intro z _
  rw [finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
  rintro x ⟨-, hx⟩
  show ThetaJoin.schwartz _ _ _ _ _ z x = 0
  refine MsO6.schwartz_eq_zero_of_legendre _ _ _ _ _ (Φ.stageDivisionSupport θ) z x D hx ?_
  intro h1
  apply hleg
  have hmD : ((Φ.m * D : ℕ) : ℤ) = (Φ.m : ℤ) * (D : ℤ) := by push_cast; rfl
  rw [hmD, legendreSym.mul, Φ.legendre_m θ, one_mul] at h1
  exact h1

variable {Φ}

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- A squarefree prepared parameter passes the sieve (PROVED). -/
theorem prepSieve_of_prepared {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) {D : ℕ} (hD : W.prepared (D : ℤ)) :
    PrepSieve Sunit W.S D := by
  rw [hprepV] at hD
  obtain ⟨⟨-, -, hloc⟩, hS⟩ := hD
  exact ⟨fun p hp => hloc p hp, hS⟩

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- A positive squarefree index passing the sieve is prepared (PROVED). -/
theorem prepared_of_prepSieve {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) {D : ℕ} (hsf : Squarefree D)
    (h : PrepSieve Sunit W.S D) : W.prepared (D : ℤ) := by
  rw [hprepV]
  refine ⟨⟨?_, ?_, h.1⟩, h.2⟩
  · exact_mod_cast Nat.pos_of_ne_zero (Squarefree.ne_zero hsf)
  · exact Int.squarefree_natCast.mpr hsf

variable (Φ)

/-- **On the admissible rows the sieved and the actual coefficients agree** (PROVED). -/
theorem sievedCoeff_of_admissible {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (θ D : ℕ)
    (hD : W.admissible θ (D : ℤ)) : sievedCoeff Φ Sunit θ D = Φ.stageCoeff θ D := by
  rw [s.hstages.admissible_eq] at hD
  have h1 := prepSieve_of_prepared hprepV hD.1
  simp only [sievedCoeff, sieve, h1, ↓reduceIte]

/-- **The phase relation (O.7) for the sieved stage** (PROVED, from `stage_phase`). -/
theorem sieved_phase {Sunit : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit W.S)
    (θ Dn : ℕ) (hsf : Squarefree Dn)
    (hD : (boundData s (StageKummer.level ℓ)).admissible θ (Dn : ℤ)) :
    sievedCoeff Φ Sunit θ Dn = Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
      (Φ.stagePhase θ Dn * ((boundData s (StageKummer.level ℓ)).aθ θ (Dn : ℤ) : Φ.Coeff)) := by
  rw [sievedCoeff_of_admissible Φ hprepV θ Dn hD]
  exact Φ.stage_phase θ Dn hsf hD

/-- **The analogue of `PreparedSieve` for the sieved stage** (PROVED): at a squarefree parameter
outside the prepared filter the sieved coefficient vanishes. -/
theorem preparedSieve_sieved {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (θ D : ℕ) (hsf : Squarefree D)
    (hp : ¬ W.prepared (D : ℤ)) : sievedCoeff Φ Sunit θ D = 0 := by
  have h1 : ¬ PrepSieve Sunit W.S D := fun h => hp (prepared_of_prepSieve hprepV hsf h)
  simp only [sievedCoeff, sieve, h1, ↓reduceIte]

/-- **The stage core (O.6) of the sieved actual stage** (PROVED from `ApBridge`): the
stage-indexed character `o6Eta`, the good primes outside the enlarged support, and the
admissible rows. -/
theorem sievedCore (B : Φ.ApBridge) {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (hunit : Sunit ⊆ W.S)
    (hSp : ∀ p ∈ W.S, p.Prime) (θ : ℕ) :
    Odd.OddStageCore Φ.Coeff (W.Mθ θ) (Φ.etaAt (Φ.o6Eta θ) θ)
      (ThetaSideFaithful.Good (sievedSupp Φ) θ) (fun n => W.admissible θ n) Φ.ap
      (sievedCoeff Φ Sunit θ) := by
  have hU : ∀ q ∈ Sunit, q.Prime := fun q hq => hSp q (hunit hq)
  have hgood : ∀ q, ThetaSideFaithful.Good (sievedSupp Φ) θ q →
      ThetaSideFaithful.Good Φ.o6Supp θ q := fun q hq =>
    ⟨hq.1, fun h => hq.2 (Finset.mem_union_left _ h)⟩
  have hnS : ∀ q, ThetaSideFaithful.Good (sievedSupp Φ) θ q → q ∉ W.S := fun q hq h =>
    hq.2 (Finset.mem_union_right _ h)
  unfold Odd.OddStageCore
  exact
    { prime := fun q hq => hq.1
      odd := fun q hq => by
        rcases hq.1.eq_two_or_odd' with h | h
        · exact absurd (h ▸ Φ.two_mem_o6Supp θ) (hgood q hq).2
        · exact (Int.odd_coe_nat q).mpr h
      ap_mod := fun q hq => Φ.ap_mod_of_bridge B θ q (hgood q hq)
      recur := fun q hq => by
        have : Fact q.Prime := ⟨hq.1⟩
        obtain ⟨ε, hε, hr⟩ := Φ.o6_recur θ q (hgood q hq)
        exact ⟨ε, hε, recAt_sieve hU hSp (fun h => hnS q hq (hunit h)) (hnS q hq) hr⟩
      zero := by
        unfold sievedCoeff sieve
        split_ifs
        · exact Φ.o6_zero θ
        · rfl
      support := fun n ⟨q, hqn, hng⟩ => by
        unfold sievedCoeff sieve
        split_ifs with hsv
        · by_cases hq : q ∈ Φ.o6Supp θ
          · exact Φ.o6_support' θ n q hqn hq
          · exfalso
            have hqS : q ∈ W.S := by
              by_contra hqS
              exact hng ⟨Nat.prime_of_mem_primeFactors hqn, fun h =>
                (Finset.mem_union.mp h).elim hq hqS⟩
            exact hsv.2 q hqS (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hqn))
        · rfl
      support_adm := fun D hD hadm => by
        rw [s.hstages.admissible_eq] at hadm
        simp only [stageTest, not_and] at hadm
        unfold sievedCoeff sieve
        split_ifs with hsv
        · exact stageCoeff_eq_zero_of_legendre Φ θ D
            (hadm (prepared_of_prepSieve hprepV hD hsv))
        · rfl
      mul := fun x y => by simp only [ThetaSideFaithful.etaAt, map_mul]
      one := by simp only [ThetaSideFaithful.etaAt, map_one] }

end ZInQ.Manuscript.RC.Ms2OddSide
