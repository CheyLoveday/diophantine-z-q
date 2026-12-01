module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Algebra.Polynomial.GroupRingAction

/-!
# Invariant extensions of a henselian local ring are local

Let `A` be a henselian local ring, `B` a domain with an action of a finite group `G` such that
`B ^ G = A` (`Algebra.IsInvariant A B G`).  Then `G` fixes every maximal ideal of `B`, and since
`G` acts transitively on the primes of `B` over a given prime of `A`, `B` is a local ring.

This is the special case needed for the Galois theory of henselian fields of the fact that a
finite (here: integral) algebra over a henselian local ring is a product of local rings
(Stacks, Lemma 10.153.3, tag 04GG, condition (9)); in Galois terms the decomposition group of a
prime of `B` is all of `G`.  Transitivity of `G` on the primes over a given prime is Stacks,
Lemma 15.112.8, tag 0BRI (`Algebra.IsInvariant.exists_smul_of_under_eq` in Mathlib).

The proof only uses the simple-root lifting property defining `HenselianLocalRing`.  Fix a
maximal ideal `P` with stabilizer `D`.  By prime avoidance pick `y₀ ∈ P` outside every `τ • P ≠ P`
and put `y = ∏_{δ ∈ D} δ • y₀`.  Then `y` is `D`-invariant, lies in `P` and in no other conjugate
of `P`, so the polynomial `∏ (X - σ • y)` over the distinct conjugates of `y` (which descends to a
monic polynomial over `A`) has `0` as a simple root modulo the maximal ideal.  A henselian root
in `A` forces `y` to be `G`-invariant, hence `D = G`.
-/

public section

noncomputable section

namespace HenselianInvariant

open Polynomial IsLocalRing MulAction
open scoped Pointwise

variable {A B G : Type*} [CommRing A] [HenselianLocalRing A] [CommRing B] [IsDomain B]
  [Algebra A B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G]

variable (A G) in
include G in
omit [IsDomain B] [SMulCommClass G A B] in
/-- Maximal ideals of `B` lie over the maximal ideal of `A` (`B` is integral over `A`). -/
theorem under_eq_maximalIdeal (P : Ideal B) [P.IsMaximal] : P.under A = maximalIdeal A := by
  have := Algebra.IsInvariant.isIntegral A B G
  exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A P)

omit [HenselianLocalRing A] [IsDomain B] [SMulCommClass G A B] [Algebra.IsInvariant A B G] in
/-- Prime avoidance: an element of `P` outside all the other conjugates of `P`. -/
theorem exists_mem_notMem_smul (P : Ideal B) [hP : P.IsMaximal] :
    ∃ y ∈ P, ∀ τ : G, τ • P ≠ P → y ∉ τ • P := by
  classical
  cases nonempty_fintype G
  by_contra! h
  have hsub : (P : Set B) ⊆
      ⋃ τ ∈ (↑(Finset.univ.filter fun τ : G => τ • P ≠ P) : Set G), ((τ • P : Ideal B) : Set B) := by
    intro y hy
    obtain ⟨τ, hτ, hy'⟩ := h y hy
    exact Set.mem_biUnion (by simpa using hτ) hy'
  obtain ⟨τ, hτ, hle⟩ :=
    (Ideal.subset_union_prime 1 1 (fun τ _ _ _ => hP.isPrime.smul τ)).mp hsub
  simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hτ
  exact hτ (hP.eq_of_le (hP.isPrime.smul τ).ne_top hle).symm

omit [HenselianLocalRing A] [IsDomain B] [SMulCommClass G A B] [Algebra.IsInvariant A B G] in
/-- The norm to the decomposition field of an element avoiding the other conjugates. -/
theorem exists_invariant_mem (P : Ideal B) [hP : P.IsMaximal] :
    ∃ y ∈ P, (∀ τ : G, y ∈ τ • P → τ • P = P) ∧ ∀ δ : G, δ • P = P → δ • y = y := by
  classical
  cases nonempty_fintype G
  obtain ⟨y₀, hy₀, hav⟩ := exists_mem_notMem_smul (G := G) P
  let D := stabilizer G P
  refine ⟨∏ δ : D, (δ : G) • y₀, ?_, ?_, ?_⟩
  · rw [hP.isPrime.prod_mem_iff]
    exact ⟨1, Finset.mem_univ _, by simpa using hy₀⟩
  · intro τ hτ
    rw [(hP.isPrime.smul τ).prod_mem_iff] at hτ
    obtain ⟨δ, -, hδ⟩ := hτ
    have h1 : y₀ ∈ ((δ : G)⁻¹ * τ) • P := by
      rw [mul_smul, Ideal.mem_inv_pointwise_smul_iff]
      exact hδ
    have h2 : ((δ : G)⁻¹ * τ) • P = P := by
      by_contra hne
      exact hav _ hne h1
    have hδP : (δ : G) • P = P := δ.2
    calc τ • P = (δ : G) • (((δ : G)⁻¹ * τ) • P) := by rw [← mul_smul, mul_inv_cancel_left]
      _ = P := by rw [h2, hδP]
  · intro δ hδ
    rw [Finset.smul_prod']
    simp_rw [← mul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨δ, hδ⟩ : D)) _ _ (fun _ => rfl)

include A in
/-- **Main lemma.** Over a henselian local ring, `G` fixes every maximal ideal of `B`. -/
theorem smul_eq_self (P : Ideal B) [hP : P.IsMaximal] (σ : G) : σ • P = P := by
  classical
  cases nonempty_fintype G
  obtain ⟨y, hyP, hyav, hyinv⟩ := exists_invariant_mem (G := G) P
  have hunder := under_eq_maximalIdeal A G P
  have hmem : ∀ a : A, algebraMap A B a ∈ P ↔ a ∈ maximalIdeal A := by
    intro a
    rw [← hunder]
    rfl
  -- the polynomial over the distinct conjugates of `y`
  set p := prodXSubSMul G B y with hp
  have hlifts : p ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts p).mpr fun n =>
      Algebra.IsInvariant.isInvariant _ (fun g => prodXSubSMul.coeff G B y g n)
  obtain ⟨q, hqp, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlifts (prodXSubSMul.monic G B y)
  -- evaluation at `0` versus evaluation at `y`
  have heval0 : ∀ r : A[X], (r.map (algebraMap A B)).eval 0 = algebraMap A B (r.eval 0) := by
    intro r
    rw [eval_map, ← map_zero (algebraMap A B), eval₂_at_apply]
  have hdiff : ∀ r : B[X], r.eval y - r.eval 0 ∈ P := by
    intro r
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub y 0 r
    rw [hc, sub_zero]
    exact P.mul_mem_right c hyP
  -- the conjugates other than `y` are outside `P`
  have hconj : ∀ c : G ⧸ stabilizer G y, c ≠ QuotientGroup.mk 1 →
      ofQuotientStabilizer G y c ∉ P := by
    intro c hc hcP
    induction c using QuotientGroup.induction_on with
    | H σ =>
    rw [ofQuotientStabilizer_mk] at hcP
    have h1 : y ∈ σ⁻¹ • P := Ideal.mem_inv_pointwise_smul_iff.mpr hcP
    have h2 : σ • P = P := by
      have := hyav _ h1
      calc σ • P = σ • (σ⁻¹ • P) := by rw [this]
        _ = P := smul_inv_smul σ P
    apply hc
    apply injective_ofQuotientStabilizer G y
    rw [ofQuotientStabilizer_mk, ofQuotientStabilizer_mk, hyinv σ h2, one_smul]
  have hsplit : p = (X - C y) *
      ∏ c ∈ Finset.univ.erase (QuotientGroup.mk 1 : G ⧸ stabilizer G y),
        (X - C (ofQuotientStabilizer G y c)) := by
    rw [hp, prodXSubSMul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (QuotientGroup.mk 1)),
      ofQuotientStabilizer_mk, one_smul]
  have hderiv : p.derivative.eval y ∉ P := by
    rw [hsplit, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    rw [hP.isPrime.prod_mem_iff]
    rintro ⟨c, hc, hcP⟩
    apply hconj c (Finset.ne_of_mem_erase hc)
    have := P.sub_mem hyP hcP
    simpa using this
  -- henselian lifting of the simple root `0`
  have hq0 : q.eval 0 ∈ maximalIdeal A := by
    rw [← hmem, ← heval0, hqp]
    have := hdiff p
    rw [hp, prodXSubSMul.eval, zero_sub, ← hp] at this
    simpa using P.neg_mem this
  have hq1 : IsUnit (q.derivative.eval 0) := by
    by_contra hnu
    have h1 : q.derivative.eval 0 ∈ maximalIdeal A := hnu
    rw [← hmem, ← heval0, ← derivative_map, hqp] at h1
    exact hderiv (by simpa using P.add_mem (hdiff p.derivative) h1)
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian q hqm 0 hq0 hq1
  -- the root is a conjugate of `y`, so `y` is invariant
  have hpa : p.eval (algebraMap A B a) = 0 := by
    rw [← hqp, eval_map, eval₂_at_apply, ha.eq_zero, map_zero]
  rw [hp, prodXSubSMul, eval_prod, Finset.prod_eq_zero_iff] at hpa
  obtain ⟨c, -, hc⟩ := hpa
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hc
  have hyfix : ∀ τ : G, τ • y = y := by
    induction c using QuotientGroup.induction_on with
    | H g =>
    rw [ofQuotientStabilizer_mk] at hc
    have hy : y = algebraMap A B a := by
      calc y = g⁻¹ • (g • y) := (inv_smul_smul g y).symm
        _ = g⁻¹ • algebraMap A B a := by rw [hc]
        _ = algebraMap A B a := smul_algebraMap _ _
    intro τ
    rw [hy, smul_algebraMap]
  apply hyav
  rw [← hyfix σ]
  exact Ideal.smul_mem_pointwise_smul σ y P hyP

variable (A G) in
include A G in
/-- An integral domain `B` with `B ^ G = A` for a finite group `G` over a henselian local ring
`A` is local. -/
theorem isLocalRing : IsLocalRing B := by
  refine IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨P, hP⟩ := Ideal.exists_maximal B
  refine ⟨P, hP, fun Q hQ => ?_⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G P Q
    ((under_eq_maximalIdeal A G P).trans (under_eq_maximalIdeal A G Q).symm)
  rw [hg]
  exact smul_eq_self (A := A) P g

end HenselianInvariant
