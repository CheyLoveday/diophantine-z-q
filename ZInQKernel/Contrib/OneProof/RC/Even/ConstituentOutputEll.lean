import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputConcrete
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsFinite
import ZInQKernel.Contrib.OneProof.RC.Even.EcurveElliptic
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces
import ZInQKernel.Contrib.OneProof.K16AppEActive
import ZInQKernel.Contrib.OneProof.K16AppEUnusedCore

/-!
# Theorem 5.3, Lane RC11-even: the local terms of (E.8) at `E_ℓ`, with `N` pinned

`ConstituentOutputConcrete.toAbstract` asks for three local theorems about
`g_v = ℓ_{ℤ₂} E^h(ℚ_v)[2^∞]` for the twists `E^h` of `E_ℓ`. This file proves them at the places of
`EvenFamilyOutput.const` (tex 7755–7775), with `N` pinned as tex 6835 intends (there `N` is the
conductor of `E_ℓ`): `3 ∣ N`, and every prime of `ℓ` divides `N` (`EllPinnedN`). Then every bad
prime of `E^h` is an active or fixed place.

* `ellLocalTorsLen_active`: `g_q = 2` at an active prime (the calibration core
  `active_core_twistZ`: over `ℚ_q` the `2`-primary torsion is `E[2]`).
* `ellLocalTorsLen_unused`: `g_q = v₂ #E^h(𝔽_q)` at an unused prime, from Milne, *Elliptic Curves*,
  2nd ed., Corollary 4.2(b) at `q ∤ 6` (`MilneEC2Cor42bAll`, through `unused_core_twistZ`).
* `ellFixBound`: one bound at the fixed places `prime(2N)` for every constituent of every family
  (the square-class bound `appEBd_localTorsLen_bounded_finset`).
* `ellLocalPrimary_finite`, `ellLocalPrimaryFinite_qtwist`, `ellLocalTorsLen_card`: every local
  `2`-primary part is finite, from Milne, *Arithmetic Duality Theorems*, I Lemma 3.3
  (`MilneADT_I_3_3`), and has order `2 ^ g_v`. So each `g_v` is the length of a finite group, not a
  junk value of `Nat.card`. `ellLocalPrimaryFinite_all` gives the `fin` field of
  `ConstituentOutputConcrete`.
* `qtwist_ecurve_isElliptic`, `qtwist_ecurve_Δ_padicValRat_eq_zero`, `two_mem_fix`: `E^h` is
  elliptic, its discriminant is a unit outside `act ∪ unused ∪ fix`, and `2` is a fixed place. These
  are the side conditions of the constrained form of Milne's Proposition 8.1 at `S = act ∪ unused ∪ fix`.
* `ConstituentOutputConcrete.toAbstractEll` (PROVED: assembly): the abstract `ConstituentOutput` at a
  constituent, from the concrete one, Milne's Corollary 4.2(b) and the fixed-place bound.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16LocalCone

/-- **The conductor pin** (tex 6835: `N` is the conductor of `E_ℓ`): `N ≠ 0`, `3 ∣ N`, and every
prime of `ℓ` divides `N`. -/
structure EllPinnedN (ℓ N : ℕ) : Prop where
  ne_zero : N ≠ 0
  three_dvd : 3 ∣ N
  primeFactors_subset : ℓ.primeFactors ⊆ N.primeFactors

/-- `2` is a fixed place (PROVED). -/
theorem two_mem_fix {N : ℕ} (hN : N ≠ 0) : 2 ∈ (2 * N).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N, mul_ne_zero two_ne_zero hN⟩

/-- Under the pin, a prime not dividing `2N` does not divide `6ℓ` (PROVED). -/
theorem ellPlaceGood_of_not_dvd {ℓ N p : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) (hp : p.Prime)
    (hp2N : ¬ p ∣ 2 * N) : ellPlaceGood ℓ p := by
  intro h6
  have h6' : p ∣ 2 * (3 * ℓ) := by rw [show 2 * (3 * ℓ) = 6 * ℓ by ring]; exact h6
  rcases (Nat.Prime.dvd_mul hp).mp h6' with h2 | h3ℓ
  · exact hp2N (dvd_mul_of_dvd_left h2 N)
  · rcases (Nat.Prime.dvd_mul hp).mp h3ℓ with h3 | hpℓ
    · have h3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      rw [h3'] at hp2N
      exact hp2N (dvd_mul_of_dvd_right hN.three_dvd 2)
    · have hmem : p ∈ ℓ.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpℓ, hℓ⟩
      have hpN : p ∣ N := (Nat.mem_primeFactors.mp (hN.primeFactors_subset hmem)).2.1
      exact hp2N (dvd_mul_of_dvd_right hpN 2)

/-! ## The twist `E_ℓ^{(h)}` -/

/-- **The discriminant of `E_ℓ^{(h)}`** (PROVED): `Δ = h⁶ · 2304 ℓ⁶`. -/
theorem qtwist_ecurve_Δ (ℓ : ℕ) (h : ℤ) :
    (qtwist (Ecurve ℓ) h).Δ = (h : ℚ) ^ 6 * (2304 * (ℓ : ℚ) ^ 6) := by
  rw [show qtwist (Ecurve ℓ) h = appEBdTwist (Ecurve ℓ) h from rfl, appEBdTwist_Δ, ecurve_Δ]

/-- **`E_ℓ^{(h)}` is an elliptic curve** for `ℓ ≠ 0` and `h ≠ 0` (PROVED). -/
theorem qtwist_ecurve_isElliptic {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : h ≠ 0) :
    (qtwist (Ecurve ℓ) h).IsElliptic where
  isUnit := by
    rw [qtwist_ecurve_Δ]
    refine isUnit_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ ?_) (mul_ne_zero (by norm_num) (pow_ne_zero _ ?_)))
    · exact_mod_cast hh
    · exact_mod_cast hℓ

/-- **The discriminant of `E_ℓ^{(h)}` is a unit outside `act ∪ U ∪ fix`** (PROVED). Here `act` and
`fix` are the active and fixed places of `h`; `U` is arbitrary. -/
theorem qtwist_ecurve_Δ_padicValRat_eq_zero {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hpS : p ∉ activePrimes h N ∪ U ∪ (2 * N).primeFactors) :
    padicValRat p (qtwist (Ecurve ℓ) h).Δ = 0 := by
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN.ne_zero
  have hp2N : ¬ p ∣ 2 * N := fun hd =>
    hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.out, hd, h2N⟩))
  have hpN : ¬ p ∣ N := fun hd => hp2N (dvd_mul_of_dvd_right hd 2)
  have hph : ¬ (p : ℤ) ∣ h := by
    intro hd
    apply hpS
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [activePrimes, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp.out, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hh⟩, hpN⟩
  have hgood := ellPlaceGood_of_not_dvd hℓ hN hp.out hp2N
  rw [qtwist_ecurve_Δ, ← ecurve_Δ]
  have hΔ0 : (Ecurve ℓ).Δ ≠ 0 := (ecurve_isElliptic_of_ne_zero hℓ).isUnit.ne_zero
  have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hph6 : ¬ (p : ℤ) ∣ h ^ 6 := fun hd =>
    hph ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hd)
  have e1 : (h : ℚ) ^ 6 = ((h ^ 6 : ℤ) : ℚ) := by push_cast; ring
  rw [padicValRat.mul (pow_ne_zero _ hh0) hΔ0, e1, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hph6, ecurve_Δ_padicValRat_eq_zero hℓ hgood]
  simp

/-! ## The literature node -/

/-- **Milne, *Elliptic Curves*, Corollary 4.2(b), for every prime `q ∤ 6` and every curve.** The
printed corollary is universal in the curve. Its proof assumes `p ≠ 2, 3` (Remark 4.3), and the node
is stated only there. `MilneEC2Cor42bLocal` carries the quotes. -/
def MilneEC2Cor42bAll : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], ¬ q ∣ 6 → ∀ E : WeierstrassCurve ℚ_[q], MilneEC2Cor42bLocal q E

/-- The node gives the node at an integral model and a prime `q ∤ 6` (PROVED). -/
theorem MilneEC2Cor42bAll.apply (hM : MilneEC2Cor42bAll) (W : WeierstrassCurve ℤ) (q : ℕ)
    (hq6 : ¬ q ∣ 6) : MilneEC2Cor42b W q := by
  intro _
  exact hM q hq6 _

/-! ## The local terms -/

/-- **`g_q = 2` at an active prime** (PROVED from the calibration core): `h` odd squarefree, `q ∣ h`,
`q ∤ N`. -/
theorem ellLocalTorsLen_active {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) {h : ℤ}
    (hodd : Odd h) (hsf : Squarefree h) {q : ℕ} (hq : q ∈ activePrimes h N) :
    ellLocalTorsLen (qtwist (Ecurve ℓ) h) q = 2 := by
  simp only [activePrimes, Finset.mem_filter, Nat.mem_primeFactors] at hq
  obtain ⟨⟨hqp, hqh, -⟩, hqN⟩ := hq
  have : Fact q.Prime := ⟨hqp⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : (2 : ℤ) ∣ h := by exact_mod_cast Int.natCast_dvd.mpr hqh
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  have hp2N : ¬ q ∣ 2 * N := by
    intro hdvd
    have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).mpr hq2
    exact hqN (hcop.dvd_of_dvd_mul_left hdvd)
  have hgood : ¬ q ∣ 6 * ℓ := ellPlaceGood_of_not_dvd hℓ hN hqp hp2N
  have hcore := active_core_twistZ ℓ h q hgood (Int.natCast_dvd.mpr hqh) hsf
  rw [← ecurveTwistZ_map]
  simp only [ellLocalTorsLen, hqp, dite_true]
  exact hcore

/-- **`g_q = v₂ #E^h(𝔽_q)` at an unused prime** (PROVED from Milne's Corollary 4.2(b) with
Remark 4.3, `MilneEC2Cor42bAll`). -/
theorem ellLocalTorsLen_unused {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {q : ℕ}
    (hq : q ∈ unusedPrimes fam.support (fam.h x)) (hM : MilneEC2Cor42bAll) :
    ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) q =
      padicValNat 2 (ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) := by
  have hfix : q ∉ (2 * N).primeFactors :=
    Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
  have hq' := hq
  simp only [unusedPrimes, BinaryFamily.support, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Nat.mem_primeFactors] at hq'
  obtain ⟨⟨y, hqp, -, -⟩, hqh⟩ := hq'
  have : Fact q.Prime := ⟨hqp⟩
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN.ne_zero
  have hp2N : ¬ q ∣ 2 * N := fun hd => hfix (Nat.mem_primeFactors.mpr ⟨hqp, hd, h2N⟩)
  have hgood : ellPlaceGood ℓ q := ellPlaceGood_of_not_dvd hℓ hN hqp hp2N
  have hq6 : ¬ q ∣ 6 := fun hd => hgood (dvd_mul_of_dvd_left hd ℓ)
  have hqℓ : ¬ q ∣ ℓ := fun hd => hgood (dvd_mul_of_dvd_right hd 6)
  have hc : ¬ (q : ℤ) ∣ ℓ * fam.h x := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hqp).dvd_mul.mp hd with h1 | h2
    · exact hqℓ (Int.natCast_dvd_natCast.mp h1)
    · exact hqh h2
  have hcore := unused_core_twistZ ℓ (fam.h x) q hq6 hc (hM.apply _ q hq6)
  rw [← ecurveTwistZ_map]
  simp only [ellLocalTorsLen, hqp, dite_true]
  exact hcore

/-- **One bound at the fixed places for every nonzero twist** (PROVED from the square-class bound). -/
theorem ellLocalTorsLen_fixed_bounded (ℓ N : ℕ) :
    ∃ C : ℕ, ∀ h : ℤ, h ≠ 0 → ∀ v ∈ (2 * N).primeFactors,
      ellLocalTorsLen (qtwist (Ecurve ℓ) h) v ≤ C := by
  obtain ⟨C, hC⟩ := appEBd_localTorsLen_bounded_finset (Ecurve ℓ) (2 * N).primeFactors
    (fun v hv => (Nat.mem_primeFactors.mp hv).1)
  exact ⟨C, fun h hh v hv => hC h hh v hv⟩

/-- **A fixed-place constant for every constituent of every family** (PROVED). -/
theorem ellFixBound (ℓ N : ℕ) : ∃ Cfix : ℤ, 0 ≤ Cfix ∧ ∀ (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2), ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix := by
  obtain ⟨C, hC⟩ := ellLocalTorsLen_fixed_bounded ℓ N
  refine ⟨C, Nat.cast_nonneg _, fun fam x v hv => ?_⟩
  exact_mod_cast hC (fam.h x) (fam.sqfree x).ne_zero v hv

open Classical in
/-- **Every local `2`-primary part of `E_ℓ^{(h)}` is finite** (PROVED from Milne, *Arithmetic Duality
Theorems*, I Lemma 3.3). -/
theorem ellLocalPrimary_finite {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : h ≠ 0) (v : ℕ) [Fact v.Prime]
    (hM : MilneADT_I_3_3 v) :
    Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (qtwist (Ecurve ℓ) h) ℚ_[v]).Point 2) :=
  appEBd_localPrimary_finite_twist (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ).isUnit.ne_zero h hh
    v hM

/-- **Every `g_v` of `E_ℓ^{(h)}` is a genuine length** (PROVED from Milne, *Arithmetic Duality
Theorems*, I Lemma 3.3): the local `2`-primary parts are finite. -/
theorem ellLocalPrimaryFinite_qtwist {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : h ≠ 0)
    (hM : ∀ (v : ℕ) [Fact v.Prime], MilneADT_I_3_3 v) (v : ℕ) :
    ellLocalPrimaryFinite (qtwist (Ecurve ℓ) h) v := by
  unfold ellLocalPrimaryFinite
  split_ifs with hv
  · have : Fact v.Prime := ⟨hv⟩
    exact ellLocalPrimary_finite hℓ hh v (hM v)

open Classical in
/-- **The order of a finite local `2`-primary part is `2 ^ g_v`** (PROVED). -/
theorem ellLocalTorsLen_card (W : WeierstrassCurve ℚ) (v : ℕ) [hv : Fact v.Prime]
    (hfin : ellLocalPrimaryFinite W v) :
    Nat.card (AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2) =
      2 ^ ellLocalTorsLen W v := by
  have hfin' : Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2) := by
    simpa only [ellLocalPrimaryFinite, hv.out, dite_true] using hfin
  exact (appEBd_card_pow_localTorsLen W v).symm

/-- The `fin` field of `ConstituentOutputConcrete` at `E_ℓ^{(h)}`, at every place (PROVED). -/
theorem ellLocalPrimaryFinite_all {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : h ≠ 0)
    (hM : ∀ (v : ℕ) [Fact v.Prime], MilneADT_I_3_3 v) (S : Finset ℕ) :
    ∀ v ∈ S, ellLocalPrimaryFinite (qtwist (Ecurve ℓ) h) v :=
  fun v _ => ellLocalPrimaryFinite_qtwist hℓ hh hM v

/-! ## The assembly -/



/-- **The abstract central-calibration output at a constituent of a family for `E_ℓ`** (PROVED:
assembly): `unusedEq` from Milne's Corollary 4.2(b), `actEq` from the calibration core, `fixBd` from
the given fixed-place bound (`ellFixBound`). -/
def ConstituentOutputConcrete.toAbstractEll {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (hM : MilneEC2Cor42bAll) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    {CE Cfix Cg Cr Ce : ℤ}
    (O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors CE Cg Cr Ce)
    (hF : ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix) :
    ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce :=
  O.toAbstract (fun _ hq => ellLocalTorsLen_unused hℓ hN fam x hq hM)
    (fun _ hq => ellLocalTorsLen_active hℓ hN (fam.odd x) (fam.sqfree x) hq) hF

end ZInQ.Manuscript.RC.Even
