import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrull

/-!
# Lane RC11-even: `KrullIntersection` for `A = Λ[1/2]`, proved natively

`LamHalfKrull.lean` reduces `KrullIntersection` (`CharEvalHeightOne.lean`) to the general statement
`KrullNoetherianNormal`. This file proves `KrullIntersection` directly, with no literature input,
from the unique factorization of `Λ = ℤ₂[[t]]` (Mathlib: power series over a principal ideal
domain) and the identification `A = Λ[1/2]` (`lamHalf_isLocalization`).

The route:

* `DvdOfLocal b` (general domains): `b` divides every `a` such that, for every prime element `p`,
  some `s` with `p ∤ s` has `b ∣ s a`. It holds for units, is invariant under associates, and
  passes from `b` to `p b` for a prime `p` (`DvdOfLocal.prime_mul`).
* `dvdOfLocal_map`: if `φ : S → R` is a ring map out of a unique factorization domain sending each
  prime to a unit or a prime, then `DvdOfLocal (φ v)` for every `v ≠ 0` (induction on the prime
  factorization of `v`).
* `prime_or_isUnit_lamToLamHalf`: a prime `q` of `Λ` maps to a unit of `A` (when `q ∣ 2`) or to a
  prime of `A` (the prime ideal `(q)` is disjoint from the powers of `2`).
* `height_span_prime`: a prime element `p` of `A` spans a height-one prime (Krull's principal
  ideal theorem in the Noetherian domain `A`).
* `krullIntersection`: for `u` as in `KrullIntersection`, the prime `(t)` gives `s₀ ≠ 0` with
  `a₀ = s₀ u ∈ A`; each height-one prime `(p)` gives `s ∉ (p)` with `s u ∈ A`, so `s₀ ∣ s a₀`. As
  `s₀` is associated to the image of some `v₀ ≠ 0` of `Λ`, `s₀ ∣ a₀`, and `u = a₀ / s₀ ∈ A`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries

attribute [local instance] Nat.fact_prime_two lamHalfAlgebra

/-! ## Local divisibility in a domain -/

section General

variable {R : Type*} [CommRing R]

/-- `b` divides every `a` such that, for every prime `p`, some `s` with `p ∤ s` has `b ∣ s a`. -/
def DvdOfLocal (b : R) : Prop :=
  ∀ a : R, (∀ p : R, Prime p → ∃ s : R, ¬ p ∣ s ∧ b ∣ s * a) → b ∣ a

theorem dvdOfLocal_one : DvdOfLocal (1 : R) := fun a _ => one_dvd a

theorem DvdOfLocal.of_associated {b c : R} (hb : DvdOfLocal b) (h : Associated b c) :
    DvdOfLocal c := by
  intro a ha
  have hbc : b ∣ c := h.dvd
  have hcb : c ∣ b := h.symm.dvd
  refine hcb.trans (hb a fun p hp => ?_)
  obtain ⟨s, hs, hd⟩ := ha p hp
  exact ⟨s, hs, hbc.trans hd⟩

theorem dvdOfLocal_of_isUnit {u : R} (hu : IsUnit u) : DvdOfLocal u :=
  dvdOfLocal_one.of_associated (associated_one_iff_isUnit.mpr hu).symm

variable [IsDomain R]

theorem DvdOfLocal.prime_mul {p b : R} (hp : Prime p) (hb : DvdOfLocal b) :
    DvdOfLocal (p * b) := by
  intro a ha
  obtain ⟨s, hs, hd⟩ := ha p hp
  have hpa : p ∣ a := (hp.dvd_or_dvd ((dvd_mul_right p b).trans hd)).resolve_left hs
  obtain ⟨a', rfl⟩ := hpa
  refine mul_dvd_mul_left p (hb a' fun q hq => ?_)
  obtain ⟨t, ht, htd⟩ := ha q hq
  refine ⟨t, ht, ?_⟩
  have e : t * (p * a') = p * (t * a') := mul_left_comm t p a'
  rw [e] at htd
  exact (mul_dvd_mul_iff_left hp.ne_zero).mp htd

/-- Images of nonzero elements of a unique factorization domain under a map sending primes to units
or primes satisfy `DvdOfLocal`. -/
theorem dvdOfLocal_map {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    (φ : S →+* R) (hφ : ∀ q : S, Prime q → IsUnit (φ q) ∨ Prime (φ q))
    {v : S} (hv : v ≠ 0) : DvdOfLocal (φ v) := by
  induction v using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hv
  | h₂ x hx => exact dvdOfLocal_of_isUnit (hx.map φ)
  | h₃ a q ha hq ih =>
    rw [map_mul]
    rcases hφ q hq with hu | hp
    · exact (ih ha).of_associated (associated_unit_mul_left (φ a) (φ q) hu).symm
    · exact (ih ha).prime_mul hp

end General

/-! ## Primes of `Λ` and of `A` -/

theorem lamToLamHalf_injective : Function.Injective lamToLamHalf := fun _ _ h =>
  lamToQ_injective (congrArg Subtype.val h)

/-- A prime of `Λ` maps to a unit or to a prime of `A`. -/
theorem prime_or_isUnit_lamToLamHalf {q : PowerSeries ℤ_[2]} (hq : Prime q) :
    IsUnit (lamToLamHalf q) ∨ Prime (lamToLamHalf q) := by
  by_cases hu : IsUnit (lamToLamHalf q)
  · exact Or.inl hu
  right
  have hL : IsLocalization.Away (2 : PowerSeries ℤ_[2]) lamHalf := lamHalf_isLocalization
  have hd : Disjoint ((Submonoid.powers (2 : PowerSeries ℤ_[2]) : Set (PowerSeries ℤ_[2])))
      ↑(Ideal.span {q}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    apply hu
    have h1 : q ∣ 2 ^ n := Ideal.mem_span_singleton.mp hmem
    have h2 : lamToLamHalf q ∣ lamToLamHalf (2 ^ n) := map_dvd _ h1
    have h3 : IsUnit (lamToLamHalf (2 ^ n)) := by
      rw [map_pow, map_ofNat]
      exact isUnit_two_lamHalf.pow n
    exact isUnit_of_dvd_unit h2 h3
  have hP := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (2 : PowerSeries ℤ_[2])) lamHalf (Ideal.span {q})
    ((Ideal.span_singleton_prime hq.ne_zero).mpr hq) hd
  rw [Ideal.map_span, Set.image_singleton] at hP
  have hne : lamToLamHalf q ≠ 0 := fun h0 =>
    hq.ne_zero (lamToLamHalf_injective (h0.trans (map_zero lamToLamHalf).symm))
  exact (Ideal.span_singleton_prime hne).mp hP

/-- A prime element of `A` spans a height-one prime. -/
theorem height_span_prime {p : lamHalf} (hp : Prime p) : (Ideal.span {p}).height = 1 := by
  have hN : IsNoetherianRing lamHalf := isNoetherianRing_lamHalf
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit

/-! ## Krull's intersection for `A` -/

/-- **Krull's intersection for `A = Λ[1/2]`** (PROVED, natively). -/
theorem krullIntersection : KrullIntersection := by
  intro u hu
  obtain ⟨s₀, hs₀, ha₀⟩ := hu tIdeal tIdeal_height
  have hs₀0 : s₀ ≠ 0 := fun h0 => hs₀ (h0 ▸ tIdeal.zero_mem)
  have hloc : ∀ p : lamHalf, Prime p →
      ∃ s : lamHalf, ¬ p ∣ s ∧ s₀ ∣ s * (⟨(s₀ : PowerSeries ℚ_[2]) * u, ha₀⟩ : lamHalf) := by
    intro p hp
    have hpI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    obtain ⟨s, hs, hsu⟩ := hu (Ideal.span {p}) (height_span_prime hp)
    refine ⟨s, fun h => hs (Ideal.mem_span_singleton.mpr h),
      ⟨⟨(s : PowerSeries ℚ_[2]) * u, hsu⟩, ?_⟩⟩
    apply Subtype.ext
    change (s : PowerSeries ℚ_[2]) * ((s₀ : PowerSeries ℚ_[2]) * u) = s₀ * (s * u)
    ring
  have hL : IsLocalization.Away (2 : PowerSeries ℤ_[2]) lamHalf := lamHalf_isLocalization
  obtain ⟨⟨v₀, m⟩, hv⟩ := IsLocalization.surj (Submonoid.powers (2 : PowerSeries ℤ_[2])) s₀
  have hmu : IsUnit (lamToLamHalf (m : PowerSeries ℤ_[2])) :=
    IsLocalization.map_units lamHalf m
  have hv' : s₀ * lamToLamHalf (m : PowerSeries ℤ_[2]) = lamToLamHalf v₀ := hv
  have hv0 : v₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv'
    exact hs₀0 ((mul_eq_zero.mp hv').resolve_right hmu.ne_zero)
  have hassoc : Associated s₀ (lamToLamHalf v₀) :=
    ⟨hmu.unit, by rw [IsUnit.unit_spec]; exact hv'⟩
  have hD : DvdOfLocal s₀ :=
    (dvdOfLocal_map lamToLamHalf (fun q hq => prime_or_isUnit_lamToLamHalf hq) hv0).of_associated
      hassoc.symm
  obtain ⟨r, hr⟩ := hD _ hloc
  have hps : (s₀ : PowerSeries ℚ_[2]) * u = s₀ * r := congrArg Subtype.val hr
  have hs₀ps : (s₀ : PowerSeries ℚ_[2]) ≠ 0 := fun h0 => hs₀0 (Subtype.ext h0)
  rw [mul_left_cancel₀ hs₀ps hps]
  exact r.2

end ZInQ.Manuscript.RC.Even
