import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Arith

/-!
# The stable rational `2`-power torsion from Mordell–Weil

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4008, 4085–4090).

From `MordellWeilRankOne G` (`E^{(h)}(K) ≅ ℤ × T`, `T` finite), with `tA = |E^{(h)}(K)_tors|`
(the genuine torsion subgroup, `AddCommGroup.torsion`), the input `TorsionStable G tA` holds
(`torsionStable_of_rankOne`): `|E^{(h)}(K)[2^i]| = 2^{v₂ tA}` for `i ≥ |T|`. Hence
`diskArith_of_rankOne`: `DiskArith G |E^{(h)}(K)_tors| shaA` from `SelH0Invariants`,
`SelDualityPrint`, `SelH1Selmer` and `MordellWeilRankOne` alone. PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain
open ZInQ.Contrib.RC53Assist.Calibration
open scoped Classical

section FiniteAbelian

variable {T : Type*} [AddCommGroup T] [Finite T]

/-- In a finite abelian group, `T[2^i] = T[2^N]` for `i ≥ N = |T|`. PROVED. -/
theorem torsionBy_two_pow_stable {i : ℕ} (hi : Nat.card T ≤ i) :
    AddSubgroup.torsionBy T ((2 : ℤ) ^ i) = AddSubgroup.torsionBy T ((2 : ℤ) ^ Nat.card T) := by
  ext x
  rw [mem_torsionBy', mem_torsionBy']
  have key : ∀ j : ℕ, ((2 : ℤ) ^ j) • x = 0 ↔ addOrderOf x ∣ 2 ^ j := by
    intro j
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero]
    exact_mod_cast Int.natCast_dvd_natCast
  rw [key, key]
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
    have hle : addOrderOf x ≤ Nat.card T := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)
    have : k < Nat.card T := by
      have := Nat.lt_two_pow_self (n := k)
      rw [hk'] at hle
      omega
    rw [hk']; exact pow_dvd_pow 2 this.le
  · intro h; exact h.trans (pow_dvd_pow 2 hi)

/-- A finite abelian group in which every element has `2`-power order has `2`-power order.
PROVED (Cauchy). -/
theorem card_eq_two_pow_of_forall {H : Type*} [AddCommGroup H] [Finite H]
    (h : ∀ x : H, ∃ k : ℕ, addOrderOf x = 2 ^ k) :
    Nat.card H = 2 ^ padicValNat 2 (Nat.card H) := by
  have hpos : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hpow : Nat.card H = 2 ^ (Nat.card H).primeFactorsList.length by
    rw [hpow, padicValNat.prime_pow]
  apply Nat.eq_prime_pow_of_unique_prime_dvd hpos
  intro d hd hdvd
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := H) d hdvd
  obtain ⟨k, hk⟩ := h x
  rw [hx] at hk
  exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1
    (hd.dvd_of_dvd_pow (show d ∣ 2 ^ k from ⟨1, by rw [mul_one, hk]⟩))

/-- `|T[2^N]|` (`N = |T|`) is `2^{v₂ |T|}`. PROVED. -/
theorem card_torsionBy_two_pow_card :
    Nat.card (AddSubgroup.torsionBy T ((2 : ℤ) ^ Nat.card T)) =
      2 ^ padicValNat 2 (Nat.card T) := by
  set N := Nat.card T
  set H := AddSubgroup.torsionBy T ((2 : ℤ) ^ N)
  -- `H` is a `2`-group
  have hH : Nat.card H = 2 ^ padicValNat 2 (Nat.card H) := by
    apply card_eq_two_pow_of_forall
    intro x
    have hx : ((2 : ℤ) ^ N) • (x : T) = 0 := x.2
    have : addOrderOf (x : T) ∣ 2 ^ N := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero] at hx
      exact_mod_cast hx
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    exact ⟨k, by rw [AddSubgroup.addOrderOf_coe] at hk; exact hk⟩
  -- `T/H` has odd order
  have hodd : ¬ 2 ∣ Nat.card (T ⧸ H) := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := T ⧸ H) 2 h2
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h2x : (2 : ℕ) • (x : T ⧸ H) = 0 := by rw [← hy]; exact addOrderOf_nsmul_eq_zero _
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h2x
    have hx1 : x ∈ AddSubgroup.torsionBy T ((2 : ℤ) ^ (N + 1)) := by
      rw [mem_torsionBy']
      have h' := (mem_torsionBy' _ _).1 h2x
      rw [pow_succ, mul_smul, two_zsmul]
      rw [two_nsmul] at h'
      exact h'
    rw [torsionBy_two_pow_stable (by omega : N ≤ N + 1)] at hx1
    have : (x : T ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff x).2 hx1
    rw [this, addOrderOf_zero] at hy
    exact absurd hy (by norm_num)
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  have hq0 : Nat.card (T ⧸ H) ≠ 0 := Nat.card_pos.ne'
  have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hv : padicValNat 2 N = padicValNat 2 (Nat.card H) := by
    show padicValNat 2 (Nat.card T) = _
    rw [hcard, padicValNat.mul hq0 hH0, padicValNat.eq_zero_of_not_dvd hodd, zero_add]
  rw [hv]; exact hH

end FiniteAbelian

section Transfer

variable {P : Type*} [AddCommGroup P] {T : Type} [AddCommGroup T]

/-- `P ≅ ℤ × T` gives `P[n] ≅ T[n]` for `n ≠ 0`. PROVED. -/
theorem card_torsionBy_of_equiv (e : P ≃+ ℤ × T) {n : ℤ} (hn0 : n ≠ 0) :
    Nat.card (AddSubgroup.torsionBy P n) = Nat.card (AddSubgroup.torsionBy T n) := by
  refine Nat.card_congr ⟨fun x => ⟨(e x.1).2, ?_⟩, fun y => ⟨e.symm (0, y.1), ?_⟩, ?_, ?_⟩
  · have hx := x.2
    rw [mem_torsionBy'] at hx ⊢
    have := congrArg (fun z => (e z).2) hx
    simp only [map_zsmul, map_zero, Prod.smul_snd, Prod.snd_zero] at this
    exact this
  · have hy := y.2
    rw [mem_torsionBy'] at hy ⊢
    apply e.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, map_zero]
    ext <;> simp [hy]
  · intro x
    apply Subtype.ext
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    have hx := x.2
    rw [mem_torsionBy'] at hx
    have h1 := congrArg (fun z => (e z).1) hx
    simp only [map_zsmul, Prod.smul_fst, map_zero, Prod.fst_zero, smul_eq_mul] at h1
    have h0 : (e x.1).1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hn0
      · exact h
    ext
    · simp [h0]
    · rfl
  · intro y; apply Subtype.ext; simp

/-- `P ≅ ℤ × T` gives `P_tors ≅ T`. PROVED. -/
theorem card_torsion_of_equiv [Finite T] (e : P ≃+ ℤ × T) :
    Nat.card (AddCommGroup.torsion P) = Nat.card T := by
  refine Nat.card_congr ⟨fun x => (e x.1).2, fun y => ⟨e.symm (0, y), ?_⟩, ?_, ?_⟩
  · obtain ⟨n, hn, hny⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (isOfFinAddOrder_of_finite y)
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, hn, ?_⟩
    apply e.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    ext <;> simp [hny]
  · intro x
    apply Subtype.ext
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 x.2
    have h1 := congrArg (fun z => (e z).1) hnx
    simp only [map_nsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at h1
    have h0 : (e x.1).1 = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact absurd h hn.ne'
      · exact h
    ext
    · simp [h0]
    · rfl
  · intro y; simp

end Transfer

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- **The stable `2`-power torsion from Mordell–Weil**: with `tA = |E^{(h)}(K)_tors|`,
`|E^{(h)}(K)[2^i]| = 2^{v₂ tA}` for all large `i`. PROVED. -/
theorem torsionStable_of_rankOne {G : GenuineKummerData K E₀ hZ} (hMW : MordellWeilRankOne G) :
    TorsionStable G (Nat.card (AddCommGroup.torsion (twistPts G))) := by
  obtain ⟨T, _, _, ⟨e⟩⟩ := hMW
  refine ⟨Nat.card T, fun i hi => ?_⟩
  rw [card_torsionBy_of_equiv e (pow_ne_zero _ two_ne_zero), torsionBy_two_pow_stable hi,
    card_torsionBy_two_pow_card, card_torsion_of_equiv e]

/-- **`DiskArith` with `tA = |E^{(h)}(K)_tors|`** from `SelH0Invariants`, `SelDualityPrint`,
`SelH1Selmer` and `MordellWeilRankOne` (K totally imaginary). PROVED from the stated inputs. -/
theorem diskArith_of_rankOne {G : GenuineKummerData K E₀ hZ} {shaA : ℕ}
    (hK : ∀ w : InfinitePlace K, w.IsComplex)
    (h0 : SelH0Invariants G) (hD : SelDualityPrint G) (hS : SelH1Selmer G shaA)
    (hMW : MordellWeilRankOne G) :
    DiskArith G (Nat.card (AddCommGroup.torsion (twistPts G))) shaA :=
  diskArith_of_inputs hK h0 hD hS hMW (torsionStable_of_rankOne hMW)

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
