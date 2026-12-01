import ZInQKernel.Contrib.OneProof.RC.Even.AppEResH0
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.FieldTheory.Finite.Basic

/-!
# E7.3: the number `s_n` of places of `K_n` above `S` is bounded in `n`

For an odd prime `p` and `k ≥ 1`, lifting the exponent (`padicValNat.pow_two_sub_pow`) gives
`2^k ≤ 2^{t_p} · ord(p mod 2^k)` with `t_p = v₂(p + 1) + v₂(p - 1)` (`two_pow_le_mul_orderOf`).
In `ℚ(ζ_{2^k})` the prime `p` is unramified with inertia degree `ord(p mod 2^k)` (Mathlib's
`IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd`), so by the fundamental identity it has at
most `2^{t_p}` primes above it (`ncard_primesOver_le_of_odd`); `2` has exactly one
(`ncard_primesOver_of_prime_pow`). Every place of `K_n ⊆ ℚ(ζ_{2^{n+2}})` above `p` has a place of
`ℚ(ζ_{2^{n+2}})` above it (`card_over_le`), so `s_n ≤ Σ_{p ∈ S} b_p` for all `n` (`sE7_le`,
`sE7_bounded`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain Ideal

/-- **Lifting the exponent**: for an odd prime `p` and `k ≥ 1`,
`2^k ≤ 2^{v₂(p+1) + v₂(p-1)} · ord(p mod 2^k)`. -/
theorem two_pow_le_mul_orderOf {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    2 ^ k ≤ 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) *
      orderOf (p : ZMod (2 ^ k)) := by
  have h2f : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  have hpmod : p % 2 = 1 := Nat.two_dvd_ne_zero.1 hodd
  have hcop : p.Coprime (2 ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  have hu : ((ZMod.unitOfCoprime p hcop : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = (p : ZMod (2 ^ k)) :=
    ZMod.coe_unitOfCoprime p hcop
  have ho : orderOf (p : ZMod (2 ^ k)) = orderOf (ZMod.unitOfCoprime p hcop) := by
    rw [← hu, orderOf_units]
  have hdvd : orderOf (ZMod.unitOfCoprime p hcop) ∣ 2 ^ (k - 1) := by
    have := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient (ZMod.unitOfCoprime p hcop))
    rwa [Nat.totient_prime_pow Nat.prime_two (by omega), show (2 : ℕ) - 1 = 1 from rfl,
      mul_one] at this
  obtain ⟨j, -, hoj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hpo : (p : ZMod (2 ^ k)) ^ 2 ^ j = 1 := by
    rw [← hoj, ← ho]
    exact pow_orderOf_eq_one _
  rw [ho, hoj]
  have hpow1 : 1 ≤ p ^ 2 ^ j := Nat.one_le_pow _ _ hp.pos
  have hdiv : 2 ^ k ∣ p ^ 2 ^ j - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one, hpo, sub_self]
  rcases j with _ | j
  · rw [pow_zero, pow_one] at hdiv
    have hle : k ≤ padicValNat 2 (p - 1) :=
      (padicValNat_dvd_iff_le (by have := hp.two_le; omega)).1 hdiv
    calc 2 ^ k ≤ 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) :=
          Nat.pow_le_pow_right two_pos (by omega)
      _ = 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) * 2 ^ 0 := by rw [pow_zero, mul_one]
  · have hgt : 1 < p ^ 2 ^ (j + 1) :=
      Nat.one_lt_pow (pow_ne_zero _ two_ne_zero) hp.one_lt
    have hle : k ≤ padicValNat 2 (p ^ 2 ^ (j + 1) - 1) :=
      (padicValNat_dvd_iff_le (by omega)).1 hdiv
    have hlte := padicValNat.pow_two_sub_pow (x := p) (y := 1) hp.one_lt
      (Nat.dvd_of_mod_eq_zero (by omega)) hodd (n := 2 ^ (j + 1)) (pow_ne_zero _ two_ne_zero)
      ((Nat.even_pow' (Nat.succ_ne_zero j)).2 even_two)
    rw [one_pow, padicValNat.prime_pow] at hlte
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)

/-- **An odd prime has at most `2^{t_p}` primes above it in `ℚ(ζ_{2^k})`.** -/
theorem ncard_primesOver_le_of_odd (L : Type*) [Field L] [NumberField L] {k : ℕ} (hk : 1 ≤ k)
    [IsCyclotomicExtension {2 ^ k} ℚ L] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (primesOver (span {(p : ℤ)}) (𝓞 L)).ncard ≤
      2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {2 ^ k} ℚ L
  have hm : ¬ p ∣ 2 ^ k := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  have h_main := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 L)
    (L ≃ₐ[ℚ] L)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p L hm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p L hm,
    IsGaloisGroup.card_eq_finrank (L ≃ₐ[ℚ] L) ℚ L, IsCyclotomicExtension.Rat.finrank (2 ^ k) L,
    Nat.totient_prime_pow Nat.prime_two (by omega), one_mul, show (2 : ℕ) - 1 = 1 from rfl,
    mul_one] at h_main
  have hlte := two_pow_le_mul_orderOf hp hp2 hk
  have ho : 0 < orderOf (p : ZMod (2 ^ k)) := by
    rcases Nat.eq_zero_or_pos (orderOf (p : ZMod (2 ^ k))) with h | h
    · rw [h, mul_zero] at h_main
      exact absurd h_main.symm (pow_ne_zero _ two_ne_zero)
    · exact h
  have hmul : (primesOver (span {(p : ℤ)}) (𝓞 L)).ncard * orderOf (p : ZMod (2 ^ k)) ≤
      2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) * orderOf (p : ZMod (2 ^ k)) :=
    calc (primesOver (span {(p : ℤ)}) (𝓞 L)).ncard * orderOf (p : ZMod (2 ^ k)) = 2 ^ (k - 1) :=
          h_main
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (Nat.sub_le k 1)
      _ ≤ _ := hlte
  exact Nat.le_of_mul_le_mul_right hmul ho

section Compare

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

attribute [local instance] numberField_KE7 numberField_LE7 isCyclotomic_LE7

/-- `K_n ⊆ L_{n+2}` as an algebra. -/
abbrev algKL : Algebra (KE7 h2 n) (LE7 h2 (n + 2)) :=
  (IntermediateField.inclusion (KE7_le_LE7 h2 n)).toAlgebra

attribute [local instance] algKL

/-- **Each place of `K_n` above `p` has a place of `L_{n+2}` above it.** -/
theorem card_over_le (p : ℕ) (hp : p.Prime) :
    Nat.card {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) // ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal} ≤
      (primesOver (span {(p : ℤ)}) (𝓞 (LE7 h2 (n + 2)))).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin := IsDedekindDomain.primesOver_finite (span {(p : ℤ)}) (𝓞 (LE7 h2 (n + 2)))
  have hex : ∀ v : {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) //
      ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal}, ∃ Q : Ideal (𝓞 (LE7 h2 (n + 2))),
        Q.IsPrime ∧ Q.under (𝓞 (KE7 h2 n)) = v.1.asIdeal := by
    intro v
    obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.1.asIdeal
      (⊥ : Ideal (𝓞 (LE7 h2 (n + 2)))) (by
        intro x hx
        rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
        have hx0 : x = 0 := by
          have hinj : Function.Injective
              (algebraMap (𝓞 (KE7 h2 n)) (𝓞 (LE7 h2 (n + 2)))) :=
            FaithfulSMul.algebraMap_injective _ _
          exact hinj (by rw [hx, map_zero])
        rw [hx0]
        exact zero_mem _)
    exact ⟨Q, hQ, hQv⟩
  choose Q hQ hQv using hex
  have hmem : ∀ v, Q v ∈ primesOver (span {(p : ℤ)}) (𝓞 (LE7 h2 (n + 2))) := by
    intro v
    refine ⟨hQ v, ⟨?_⟩⟩
    rw [← Ideal.under_under (B := 𝓞 (KE7 h2 n)) (Q v), hQv v]
    refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le
      (Ideal.IsPrime.under ℤ v.1.asIdeal).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using v.2
  have := hfin.to_subtype
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun v => ⟨Q v, hmem v⟩) fun v w h => ?_
  have hvw : Q v = Q w := congrArg Subtype.val h
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  rw [← hQv v, ← hQv w, hvw]

/-- The bound for the number of places above one prime `p`. -/
def bdE7 (p : ℕ) : ℕ := if p = 2 then 1 else 2 ^ (padicValNat 2 (p + 1) + padicValNat 2 (p - 1))

theorem card_over_le_bd (p : ℕ) (hp : p.Prime) :
    Nat.card {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) // ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal} ≤
      bdE7 p := by
  refine (card_over_le h2 n p hp).trans ?_
  unfold bdE7
  split_ifs with hp2
  · subst hp2
    have : IsCyclotomicExtension {2 ^ (n + 1 + 1)} ℚ (LE7 h2 (n + 2)) := isCyclotomic_LE7 h2 (n + 2)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 2 (n + 1)
      (LE7 h2 (n + 2))).le
  · exact ncard_primesOver_le_of_odd (LE7 h2 (n + 2)) (k := n + 2) (by omega) hp hp2

/-- **`s_n ≤ Σ_{p ∈ S} b_p`.** -/
theorem sE7_le : sE7 h2 n ≤ ∑ p ∈ S.filter Nat.Prime, bdE7 p := by
  classical
  have hv : ∀ v : SnE7 h2 n, ∃ p : S.filter Nat.Prime,
      ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.1.asIdeal := by
    rintro ⟨v, p, hpS, hp, hpv⟩
    exact ⟨⟨p, Finset.mem_filter.2 ⟨hpS, hp⟩⟩, hpv⟩
  choose pv hpv using hv
  have hfinS := (SnE7_finite h2 n).to_subtype
  have hfin : ∀ p : S.filter Nat.Prime, Finite {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) //
      ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal} := fun p =>
    Finite.of_injective (fun v => (⟨v.1, p, (Finset.mem_filter.1 p.2).1,
      (Finset.mem_filter.1 p.2).2, v.2⟩ : SnE7 h2 n)) fun v w h =>
      Subtype.ext (congrArg (fun x : SnE7 h2 n => (x : HeightOneSpectrum (𝓞 (KE7 h2 n)))) h)
  let f : SnE7 h2 n → Σ p : S.filter Nat.Prime, {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) //
      ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal} := fun v => ⟨pv v, v.1, hpv v⟩
  have hf : Function.Injective f := by
    refine Function.Injective.of_comp (f := fun x => x.2.1) ?_
    intro v w h
    exact Subtype.ext h
  calc sE7 h2 n = Nat.card (SnE7 h2 n) := rfl
    _ ≤ Nat.card (Σ p : S.filter Nat.Prime, {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) //
          ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal}) := Nat.card_le_card_of_injective f hf
    _ = ∑ p : S.filter Nat.Prime, Nat.card {v : HeightOneSpectrum (𝓞 (KE7 h2 n)) //
          ((p : ℕ) : 𝓞 (KE7 h2 n)) ∈ v.asIdeal} := Nat.card_sigma
    _ ≤ ∑ p : S.filter Nat.Prime, bdE7 p :=
          Finset.sum_le_sum fun p _ => card_over_le_bd h2 n p (Finset.mem_filter.1 p.2).2
    _ = ∑ p ∈ S.filter Nat.Prime, bdE7 p := Finset.sum_coe_sort _ _

end Compare

/-- **E7.3: `s_n` is bounded uniformly in `n`.** -/
theorem sE7_bounded {S : Finset ℕ} (h2 : 2 ∈ S) : ∃ s : ℕ, ∀ n : ℕ, sE7 h2 n ≤ s :=
  ⟨∑ p ∈ S.filter Nat.Prime, bdE7 p, fun n => sE7_le h2 n⟩

end ZInQ.Manuscript.RC.Even.E7
