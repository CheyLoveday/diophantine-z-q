import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Integral

/-!
# Lane N4-KSPLIT: cyclotomic characters on inertia at the fresh prime

The lemmas of this file follow lane N4-EVEN (its files on inertia and local data), restated in
this lane's namespace (all PROVED): compatibility of the finite cyclotomic characters
(`cycChar_cast`); the character of a form with quadratic `p`-part on inertia at `p`
(`char_cycChar_inertia`); inertia at `p` moves `√p*` exactly when the Legendre symbol of its
mod-`p` cyclotomic value is `−1` (`bitChar_iff_jacobi`); a unit congruent to one away from `p`
with Legendre symbol `−1` (`exists_unit_jacobi_neg`); the swapped basis (`swapGL`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open Matrix

/-- The finite cyclotomic character is trivial on inertia away from its modulus (PROVED). -/
theorem cycChar_of_mem_inertia (m : ℕ) [NeZero m] {Q : Ideal Zbar} (hQ : Q.IsMaximal) {p : ℕ}
    (hp : p.Prime) (hcop : p.Coprime m) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {τ : GalQ}
    (hτ : τ ∈ Q.inertia GalQ) : cycChar m τ = 1 :=
  ZInQ.Manuscript.RC.O12Eisenstein.cycChar_eq_one_of_mem_inertia hp hcop hQ hpQ hτ

/-- **Compatibility of the cyclotomic characters** (PROVED). -/
theorem cycChar_cast {m M : ℕ} [NeZero m] [NeZero M] (hm : m ∣ M) (σ : GalQ) :
    ((cycChar M σ : ZMod M).cast : ZMod m) = (cycChar m σ : ZMod m) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  have hd0 : M / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hm) (NeZero.pos m)).ne'
  have hζ' : IsPrimitiveRoot (ζ ^ (M / m)) m := by
    have := hζ.pow_of_dvd hd0 (Nat.div_dvd_of_dvd hm)
    rwa [Nat.div_div_self hm (NeZero.ne M)] at this
  set a := ((cycChar M σ : (ZMod M)ˣ) : ZMod M).val
  set b := ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val
  have h1 := cycChar_spec M σ ζ hζ.pow_eq_one
  have h2 := cycChar_spec m σ (ζ ^ (M / m)) hζ'.pow_eq_one
  rw [map_pow, h1, ← pow_mul, mul_comm, pow_mul] at h2
  have hmod : a ≡ b [MOD m] := by
    let u := (hζ'.isUnit (NeZero.ne m)).unit
    have hu : u ^ a = u ^ b := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      exact h2
    have h := (pow_eq_pow_iff_modEq (x := u)).mp hu
    rwa [← orderOf_units, IsUnit.unit_spec, ← hζ'.eq_orderOf] at h
  rw [ZMod.cast_eq_val, ← ZMod.natCast_zmod_val ((cycChar m σ : (ZMod m)ˣ) : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

theorem unitsMap_cycChar {m M : ℕ} [NeZero m] [NeZero M] (hm : m ∣ M) (σ : GalQ) :
    ZMod.unitsMap hm (cycChar M σ) = cycChar m σ := by
  apply Units.ext
  rw [ZMod.unitsMap_def]
  exact cycChar_cast hm σ

theorem coprime_div_of_exact {p L : ℕ} (hp : p.Prime) (hpL : p ∣ L) (hp2 : ¬ p ^ 2 ∣ L) :
    p.Coprime (L / p) := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hp2 ?_
  obtain ⟨c, hc⟩ := h
  rw [pow_two]
  exact ⟨c, by rw [← Nat.mul_div_cancel' hpL, hc, mul_assoc]⟩

/-- **The character on inertia at an added prime** (PROVED). -/
theorem char_cycChar_inertia {L : ℕ} [NeZero L] (ψ : DirichletCharacter ℂ L) {p : ℕ}
    (hp : p.Prime) (hpL : p ∣ L) (hp2 : ¬ p ^ 2 ∣ L)
    (hquad : ∀ u : (ZMod L)ˣ, ((u : ZMod L).cast : ZMod (L / p)) = 1 →
      ψ u = (jacobiSym ((u : ZMod L).val : ℤ) p : ℂ))
    {Q : Ideal Zbar} (hQ : Q.IsMaximal) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {τ : GalQ}
    (hτ : τ ∈ Q.inertia GalQ) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ψ (cycChar L τ : ZMod L) = (jacobiSym ((cycChar p τ : ZMod p).val : ℤ) p : ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (L / p) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) hpL) hp.pos).ne'⟩
  have hcop := coprime_div_of_exact hp hpL hp2
  have h1 : ((cycChar L τ : ZMod L).cast : ZMod (L / p)) = 1 := by
    rw [cycChar_cast (Nat.div_dvd_of_dvd hpL),
      cycChar_of_mem_inertia (L / p) hQ hp hcop hpQ hτ, Units.val_one]
  have h2 := cycChar_cast hpL τ
  rw [ZMod.cast_eq_val] at h2
  have h3 : ((cycChar p τ : (ZMod p)ˣ) : ZMod p).val =
      ((cycChar L τ : (ZMod L)ˣ) : ZMod L).val % p := by
    rw [← h2, ZMod.val_natCast]
  have hj : jacobiSym (((cycChar L τ : (ZMod L)ˣ) : ZMod L).val : ℤ) p =
      jacobiSym (((cycChar p τ : (ZMod p)ˣ) : ZMod p).val : ℤ) p := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (((cycChar p τ : (ZMod p)ˣ) : ZMod p).val : ℤ), h3]
    push_cast
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  rw [hquad _ h1, hj]

theorem cast_cast_of_dvd {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    (((x.cast : ZMod b)).cast : ZMod a) = (x.cast : ZMod a) := by
  have := congrArg (fun φ : ZMod c →+* ZMod a => φ x)
    (Subsingleton.elim ((ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)))
      (ZMod.castHom (dvd_trans hab hbc) (ZMod a)))
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
  exact this

theorem natAbs_sstar {p : ℕ} : (sstar p).natAbs = p := by
  simp [sstar, Int.natAbs_mul, Int.natAbs_pow]

/-- **Inertia at an odd prime and `√p*`** (PROVED from `sqrtChar_eq_kChar`, the cyclotomic
compatibility and quadratic reciprocity): an inertia element at `p` moves `√p*` exactly when the
Legendre symbol of its mod-`p` cyclotomic value is `−1`. -/
theorem bitChar_iff_jacobi {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {Q : Ideal Zbar}
    (hQ : Q.IsMaximal) (hpQ : ((p : ℤ) : Zbar) ∈ Q) {τ : GalQ} (hτ : τ ∈ Q.inertia GalQ) :
    bitChar p τ = Multiplicative.ofAdd 1 ↔
      jacobiSym ((cycChar p τ : ZMod p).val : ℤ) p = -1 := by
  have hk : 4 * (sstar p).natAbs ∣ 4 * p := by rw [natAbs_sstar]
  have : NeZero (4 * p) := ⟨mul_ne_zero four_ne_zero hp.ne_zero⟩
  have : NeZero (4 * (sstar p).natAbs) := ⟨by rw [natAbs_sstar]; exact mul_ne_zero four_ne_zero hp.ne_zero⟩
  rw [bitChar_apply, ZInQ.Manuscript.RC.TraceLimits.sqrtChar_eq_kChar (4 * p) hk τ]
  change Multiplicative.ofAdd (kBit (sstar p) (ZMod.unitsMap hk (cycChar (4 * p) τ))) = _ ↔ _
  set w := ((cycChar (4 * p) τ : (ZMod (4 * p))ˣ) : ZMod (4 * p)) with hw
  have ha : ((ZMod.unitsMap hk (cycChar (4 * p) τ) : (ZMod (4 * (sstar p).natAbs))ˣ) :
      ZMod (4 * (sstar p).natAbs)).val = w.val := by
    rw [ZMod.unitsMap_def]
    change ZMod.val (ZMod.castHom hk (ZMod (4 * (sstar p).natAbs)) w) = w.val
    rw [ZMod.castHom_apply]
    refine ZMod.val_cast_eq_val_of_lt ?_
    rw [natAbs_sstar]; exact ZMod.val_lt w
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hcop4 : p.Coprime 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h4 : w.val % 4 = 1 := by
    have e := cycChar_cast (show 4 ∣ 4 * p from dvd_mul_right 4 p) τ
    rw [cycChar_of_mem_inertia 4 hQ hp hcop4 hpQ hτ, Units.val_one, ZMod.cast_eq_val] at e
    have : Fact (1 < 4) := ⟨by norm_num⟩
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  have hp' : w.val % p = ((cycChar p τ : (ZMod p)ˣ) : ZMod p).val := by
    have e := cycChar_cast (show p ∣ 4 * p from dvd_mul_left p 4) τ
    rw [ZMod.cast_eq_val] at e
    rw [← e, ZMod.val_natCast]
  have hJ : jacobiSym (sstar p) w.val = jacobiSym ((cycChar p τ : ZMod p).val : ℤ) p := by
    have hneg : jacobiSym (-1) w.val = 1 := by
      rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four h4]
    rw [sstar, jacobiSym.mul_left, jacobiSym.pow_left, hneg, one_pow, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h4 hodd, jacobiSym.mod_left, ← hp']
    push_cast
    rfl
  unfold kBit
  rw [ha, hJ]
  constructor
  · intro h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · intro h1
    rw [ite_eq_left h1]

/-- **A unit congruent to one away from `p` with Legendre symbol `−1`** (PROVED: a non-residue
modulo the odd prime `p` and the Chinese remainder theorem). -/
theorem exists_unit_jacobi_neg {N p : ℕ} [NeZero N] (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ∣ N)
    (hpN2 : ¬ p ^ 2 ∣ N) : ∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧
      jacobiSym ((u : ZMod N).val : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hNp : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
  have hcop := coprime_div_of_exact hp hpN hpN2
  obtain ⟨a, ha⟩ : ∃ a : ZMod p, ¬ IsSquare a := FiniteField.exists_nonsquare (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ ⟨0, by simp⟩)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop a.val 1
  have hkp : ((k : ℕ) : ZMod p) = a := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hk1, ZMod.natCast_zmod_val]
  have hkq : ((k : ℕ) : ZMod (N / p)) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hk2, Nat.cast_one]
  have hkcop : k.Coprime N := by
    rw [hNp]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      apply ha0
      rw [← hkp, (ZMod.natCast_eq_zero_iff k p).mpr hd]
    · have := (ZMod.isUnit_iff_coprime k (N / p)).mp (by rw [hkq]; exact isUnit_one)
      exact this
  refine ⟨ZMod.unitOfCoprime k hkcop, ?_, ?_⟩
  · rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (Nat.div_dvd_of_dvd hpN), hkq]
  · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have e1 : jacobiSym ((k % N : ℕ) : ℤ) p = jacobiSym (k : ℤ) p := by
      rw [jacobiSym.mod_left, jacobiSym.mod_left (k : ℤ)]
      push_cast
      rw [Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr hpN)]
    rw [e1, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    rwa [Int.cast_natCast, hkp]

/-- The permutation matrix. -/
def swapGL (K : Type*) [Field K] : GL (Fin 2) K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem swap_conj {K : Type*} [Field K] (A : GL (Fin 2) K) (a c : K)
    (hA : (A : Matrix (Fin 2) (Fin 2) K) = diagonal ![a, c]) :
    (↑(swapGL K * A * (swapGL K)⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![c, a] := by
  rw [Units.val_mul, Units.val_mul, hA]
  change !![(0 : K), 1; 1, 0] * diagonal ![a, c] * !![(0 : K), 1; 1, 0] = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, diagonal, Matrix.vecHead, Matrix.vecTail]

theorem one_conj {K : Type*} [Field K] (A : GL (Fin 2) K) :
    (↑(1 * A * (1 : GL (Fin 2) K)⁻¹) : Matrix (Fin 2) (Fin 2) K) = A := by
  simp

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
