import ZInQKernel.Contrib.OneProof.AddressLeaf.Labels

/-!
# The address leaf: the odd and prepared filters of the coordinated label data

For the label data of `CoordInputs`:

* `CoordInputs.oddFilter` (PROVED): an index of the intrinsic odd filter `positivePrepared Sunit
  d ∧ stageTest q θ d` is positive, a square modulo `m₁ = modOf Sunit` (local squares at the primes
  of `Sunit` give squares modulo `m₁`: `splitsIn_of_isSquareAt` and `isSquare_zmod_of_local`), a
  square modulo the stage prime `ℓ₀ θ` (the Legendre test), and prime to `m₁ ℓ₀ θ`.
* `CoordInputs.preparedFilter` (PROVED): a positive squarefree index prime to `W.S` which is a
  square modulo `m = modOf T` lies in the prepared filter: a square modulo `m` is a square modulo
  every odd prime of `Sunit` and modulo eight, hence a local square (Hensel, and the mod-8
  criterion at two: `isSquareAt_of_splitsIn`). This is the converse direction of
  `isSquare_zmod_of_local`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AddressLeaf

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine

/-! ## Squares modulo `m` and local squares -/

/-- A square modulo `m` is a square modulo every divisor of `m` (PROVED). -/
theorem isSquare_zmod_of_dvd {m n : ℕ} (h : n ∣ m) {d : ℤ} (hsq : IsSquare (d : ZMod m)) :
    IsSquare (d : ZMod n) := by
  obtain ⟨r, hr⟩ := hsq
  refine ⟨ZMod.castHom h (ZMod n) r, ?_⟩
  rw [← map_mul, ← hr, map_intCast]

/-- An odd square modulo eight is `≡ 1 (mod 8)` (PROVED). -/
theorem emod_eight_of_isSquare {d : ℤ} (hodd : ¬ (2 : ℤ) ∣ d) (hsq : IsSquare (d : ZMod 8)) :
    d % 8 = 1 := by
  obtain ⟨r, hr⟩ := hsq
  have hc : (d : ZMod 8) = ((d % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod d 8).symm
  rw [hc] at hr
  have h8 : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · exact h
  all_goals
    exfalso
    rw [h] at hr
    push_cast at hr
    revert hr
    generalize r = x
    revert x
    decide

/-- **A square modulo `m` is a local square at the primes of `m`** (PROVED): at an odd prime
`p ∣ m` with `p ∤ d`, and at `p = 2` when `8 ∣ m` and `d` is odd. -/
theorem isSquareAt_of_isSquare_zmod {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (h8 : 8 ∣ m)
    {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) (hsq : IsSquare (d : ZMod m)) :
    Nonvanishing.IsSquareAt p (d : ℚ) := by
  refine Nonvanishing.isSquareAt_of_splitsIn hp ⟨fun hp2 => ?_, fun _ => ⟨hd, ?_⟩⟩
  · subst hp2
    exact emod_eight_of_isSquare (by exact_mod_cast hd) (isSquare_zmod_of_dvd h8 hsq)
  · exact isSquare_zmod_of_dvd hpm hsq

/-- **Local squares give a square modulo `modOf S`** (PROVED from `isSquare_zmod_of_local`): a
positive index prime to the primes of `S` (with `2 ∈ S`) and a square in every `ℚ_p`, `p ∈ S`. -/
theorem isSquare_modOf_of_local {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) {d : ℤ}
    (hpos : 0 < d) (hloc : ∀ p ∈ S, ¬ (p : ℤ) ∣ d ∧ Nonvanishing.IsSquareAt p (d : ℚ)) :
    IsSquare (d : ZMod (modOf S)) := by
  have hnat : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg hpos.le
  have hcast : (d : ZMod (modOf S)) = ((d.natAbs : ℕ) : ZMod (modOf S)) := by
    rw [← Int.cast_natCast, hnat]
  rw [hcast]
  refine AppE.isSquare_zmod_of_local d.natAbs (modOf S) (modOf_pos hS).ne'
    (coprime_modOf hS h2 fun p hp hpd => (hloc p hp).1 (Int.natCast_dvd.mpr hpd)) ?_
  intro p hp hpd
  have hpS := mem_of_prime_dvd_modOf hS h2 hp hpd
  obtain ⟨hnd, hsq⟩ := hloc p hpS
  have hsp := Nonvanishing.splitsIn_of_isSquareAt hp hnd hsq
  refine ⟨fun hp2 => ?_, fun hp2 => ?_⟩
  · have := hsp.1 hp2
    omega
  · have h := (hsp.2 hp2).2
    rwa [← hnat, Int.cast_natCast] at h

/-! ## The two filters -/

namespace CoordInputs

variable {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)

/-- The stage test gives a nonzero square modulo the stage prime (PROVED). -/
theorem stageTest_square {θ : ℕ} {d : ℤ} (h : stageTest I.q θ d) :
    ¬ ((I.q.stage θ).p : ℤ) ∣ d ∧ IsSquare (d : ZMod (I.q.stage θ).p) := by
  have : Fact (I.q.stage θ).p.Prime := ⟨(I.q.stage θ).prime⟩
  unfold stageTest at h
  have h0 : (d : ZMod (I.q.stage θ).p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff _ _).mpr h0] at h
    exact zero_ne_one h
  refine ⟨fun hd => h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd), ?_⟩
  exact (legendreSym.eq_one_iff _ h0).mp h

/-- **`OddFilter` for the coordinated label data** (PROVED from the intrinsic odd filter). -/
theorem oddFilter : OddFilter W I.labelData := by
  intro θ d hd
  obtain ⟨hpp, hst⟩ := hd
  obtain ⟨hpos, -, hloc⟩ := hpp
  obtain ⟨hnℓ, hsqℓ⟩ := I.stageTest_square hst
  refine ⟨hpos, isSquare_modOf_of_local I.Sunit_prime I.two_mem_Sunit hpos hloc, hsqℓ, ?_⟩
  refine Nat.Coprime.mul_right
    (coprime_modOf I.Sunit_prime I.two_mem_Sunit fun p hp hpd =>
      (hloc p hp).1 (Int.natCast_dvd.mpr hpd)) ?_
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (I.q.stage θ).prime).mpr
    fun hpd => hnℓ (Int.natCast_dvd.mpr hpd))

/-- **`PreparedFilter` for the coordinated label data** (PROVED: a square modulo `m` is a local
square at every prime of `Sunit`). -/
theorem preparedFilter : PreparedFilter W I.labelData := by
  intro d hpos hsf hsq hav
  rw [I.prepared_eq]
  refine ⟨⟨hpos, hsf, fun p hp => ?_⟩, fun p hp => hav p hp (I.support_prime p hp)⟩
  have hnd : ¬ (p : ℤ) ∣ d := hav p (I.unit_sub hp) (I.Sunit_prime p hp)
  exact ⟨hnd, isSquareAt_of_isSquare_zmod (I.Sunit_prime p hp)
    (dvd_modOf_of_mem (I.Sunit_sub_T hp)) (eight_dvd_modOf _) hnd hsq⟩

end CoordInputs

end ZInQ.Manuscript.RC.AddressLeaf
