import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.CuspTwist
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.OneProof.RC.TwistDictionary.Uses

/-!
# The quadratic twist of a modular curve is modular

Manuscript (`diophantine_zq.tex`), tex 1779–1784 and the twist dictionary: for a modular elliptic
curve `A/ℚ` with newform `f` of level `N` and a fundamental discriminant `D` prime to `N`, the twist
`A^{(D)}` has the coefficients `χ_D(n) a_n(A)`; twisting the cusp form of `A` by `χ_D` gives a cusp
form of trivial character with these coefficients, so `A^{(D)}` is modular. Without BCDT this
supplies the modularity of the twists that the print adapters use at a modular curve.

* `kronecker_of_even`, `kroneckerTwo_eq_jacobiSym`, `jacobiSym_reciprocity_of_mod_four`,
  `kronecker_eq_jacobiSym_left` (PROVED): the tree's Kronecker symbol `kronecker D n` is the Jacobi
  character `n ↦ (D/n)` on odd `n` (zero on even `n`) when `D` is even, and `n ↦ (n/|D|)` when
  `D ≡ 1 (mod 4)`.
* `jacChar` (definition), `jacChar_natCast`, `jacChar_sq_mul` (PROVED): the Jacobi character on
  `ℤ/m`, invariant under squares of units.
* `exists_kroneckerChar` (PROVED): `χ_D` as a square-invariant function on some `ℤ/m`.
* **`isModular_qtwist_of_isNewformOf`** (PROVED): the twist `A^{(D)}` is modular.

Kinds: one definition and PROVED theorems.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Manuscript.RC.PrintsAnalytic (kronecker kroneckerTwo IsFundamentalDiscriminant
  IsNewformOf lcoeff twistCoeff)

/-- At an even discriminant the Kronecker symbol is the Jacobi symbol at odd `n` and `0` at even
`n`. Kind: PROVED. -/
theorem kronecker_of_even {D : ℤ} (hD : D % 2 = 0) {n : ℕ} (hn : 0 < n) :
    kronecker D n = if Odd n then jacobiSym D n else 0 := by
  unfold kronecker kroneckerTwo
  rw [ite_eq_left hD]
  split_ifs with ho
  · have h0 : n.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h2 => by
        rcases ho with ⟨k, rfl⟩
        omega)
    simp [h0]
  · have h2 : 2 ∣ n := by
      rcases Nat.even_or_odd n with he | he
      · exact even_iff_two_dvd.mp he
      · exact absurd he ho
    have h0 : n.factorization 2 ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' h2).ne'
    simp [zero_pow h0]

/-- For `D ≡ 1 (mod 4)` the Kronecker symbol at `2` is the Jacobi symbol `(2/|D|)`.
Kind: PROVED. -/
theorem kroneckerTwo_eq_jacobiSym {D : ℤ} (hD : D % 4 = 1) :
    kroneckerTwo D = jacobiSym 2 D.natAbs := by
  obtain ⟨a, rfl | rfl⟩ : ∃ a : ℕ, D = a ∨ D = -a := ⟨D.natAbs, Int.natAbs_eq D⟩
  · have ha : Odd a := Nat.odd_iff.mpr (by omega)
    rw [Int.natAbs_natCast, jacobiSym.at_two ha, ZMod.χ₈_nat_eq_if_mod_eight]
    unfold kroneckerTwo
    split_ifs <;> omega
  · have ha : Odd a := Nat.odd_iff.mpr (by omega)
    rw [Int.natAbs_neg, Int.natAbs_natCast, jacobiSym.at_two ha, ZMod.χ₈_nat_eq_if_mod_eight]
    unfold kroneckerTwo
    split_ifs <;> omega

/-- Reciprocity for `D ≡ 1 (mod 4)` and odd `b`: `(D/b) = (b/|D|)`. Kind: PROVED. -/
theorem jacobiSym_reciprocity_of_mod_four {D : ℤ} (hD : D % 4 = 1) {b : ℕ} (hb : Odd b) :
    jacobiSym D b = jacobiSym b D.natAbs := by
  obtain ⟨a, rfl | rfl⟩ : ∃ a : ℕ, D = a ∨ D = -a := ⟨D.natAbs, Int.natAbs_eq D⟩
  · rw [Int.natAbs_natCast]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hb
  · rw [Int.natAbs_neg, Int.natAbs_natCast, show -(a : ℤ) = -1 * a by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hb, ZMod.χ₄_nat_eq_if_mod_four]
    have ha3 : a % 4 = 3 := by omega
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
    rcases (by omega : b % 4 = 1 ∨ b % 4 = 3) with hb4 | hb4
    · rw [ite_eq_right (by omega), ite_eq_left hb4, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hb4
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        jacobiSym.quadratic_reciprocity_three_mod_four ha3 hb4]
      ring

/-- For `D ≡ 1 (mod 4)` the Kronecker symbol is `n ↦ (n/|D|)`. Kind: PROVED. -/
theorem kronecker_eq_jacobiSym_left {D : ℤ} (hD : D % 4 = 1) {n : ℕ} (hn : 0 < n) :
    kronecker D n = jacobiSym n D.natAbs := by
  have hodd : Odd (n / 2 ^ n.factorization 2) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  have hsplit : (n : ℤ) = 2 ^ n.factorization 2 * ((n / 2 ^ n.factorization 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  unfold kronecker
  rw [hsplit, jacobiSym.mul_left, jacobiSym.pow_left, ← kroneckerTwo_eq_jacobiSym hD,
    jacobiSym_reciprocity_of_mod_four hD hodd]

/-- The Jacobi character `x ↦ (x/m)` on `ℤ/m`. Kind: definition. -/
def jacChar (m : ℕ) : ZMod m → ℂ := fun x => ((jacobiSym (x.val : ℤ) m : ℤ) : ℂ)

/-- Kind: PROVED. -/
theorem jacChar_natCast (m n : ℕ) : jacChar m (n : ZMod m) = ((jacobiSym n m : ℤ) : ℂ) := by
  unfold jacChar
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

/-- The Jacobi character is invariant under squares of units. Kind: PROVED. -/
theorem jacChar_sq_mul (m : ℕ) [NeZero m] (s : (ZMod m)ˣ) (t : ZMod m) :
    jacChar m ((s : ZMod m) ^ 2 * t) = jacChar m t := by
  unfold jacChar
  have key : ((((s : ZMod m) ^ 2 * t).val : ℕ) : ℤ) % m =
      (((s : ZMod m).val : ℤ) ^ 2 * (t.val : ℤ)) % m := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    simp
  have hcop : Int.gcd (((s : ZMod m).val : ℕ) : ℤ) (m : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ZMod.val_coe_unit_coprime s
  rw [jacobiSym.mod_left, key, ← jacobiSym.mod_left, jacobiSym.mul_left, jacobiSym.sq_one' hcop,
    one_mul]

/-- **`χ_D` as a square-invariant function on some `ℤ/m`.** Kind: PROVED. -/
theorem exists_kroneckerChar {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    ∃ (m : ℕ) (_ : NeZero m) (ψ : ZMod m → ℂ),
      (∀ (s : (ZMod m)ˣ) (t : ZMod m), ψ ((s : ZMod m) ^ 2 * t) = ψ t) ∧
      ∀ n : ℕ, 0 < n → ψ (n : ZMod m) = ((kronecker D n : ℤ) : ℂ) := by
  have hD0 : D ≠ 0 := ZInQ.Manuscript.RC.PrintsAnalytic.IsFundamentalDiscriminant.ne_zero hD
  rcases hD.2 with ⟨h1, -⟩ | ⟨k, hk, -, -⟩
  · have hm : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD0⟩
    refine ⟨D.natAbs, hm, jacChar D.natAbs, jacChar_sq_mul _, fun n hn => ?_⟩
    rw [jacChar_natCast, kronecker_eq_jacobiSym_left h1 hn]
  · have hm : NeZero (4 * D.natAbs) := ⟨by
      have := Int.natAbs_ne_zero.mpr hD0
      omega⟩
    refine ⟨4 * D.natAbs, hm, ZInQ.Manuscript.PoleS12.HRankV1.RouteC.twistChar D,
      ZInQ.Manuscript.PoleS12.HRankV1.RouteC.twistChar_sq_mul D hD0, fun n hn => ?_⟩
    rw [ZInQ.Manuscript.PoleS12.HRankV1.RouteC.twistChar_natCast, kronecker_of_even (by omega) hn]
    split_ifs <;> simp

/-- **The quadratic twist of a modular curve is modular** (tex 1779–1784 with the twist
dictionary): for a modular elliptic `A/ℚ` with newform `f` of level `N` and a fundamental
discriminant `D` prime to `N`, the twist `A^{(D)}` is modular. Kind: PROVED. -/
theorem isModular_qtwist_of_isNewformOf {A : WeierstrassCurve ℚ} (hA : A.IsElliptic)
    (hMA : ZInQ.Manuscript.PoleS12.IsModular A) {N : ℕ} [NeZero N]
    {f : HeckeRing.GL2.Newform N 2} (hf : IsNewformOf A f) {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hDN : IsCoprime D (N : ℤ)) :
    ZInQ.Manuscript.PoleS12.IsModular (ZInQ.Contrib.CloudB3RC53.qtwist A (D : ℚ)) := by
  obtain ⟨N₀, hN₀, g, hg⟩ := hMA
  have : NeZero N₀ := ⟨hN₀.ne'⟩
  obtain ⟨m, hm, ψ, hψ, hψn⟩ := exists_kroneckerChar hD
  obtain ⟨h, hh⟩ := ZInQ.Manuscript.PoleS12.HRankV1.RouteC.exists_cuspForm_twist N₀ m 2 ψ hψ g
  refine ⟨N₀ * m ^ 2, Nat.mul_pos hN₀ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) 2), h,
    fun n hn => ?_⟩
  have hT := ZInQ.Manuscript.RC.TwistDictionary.twistDictionary A hA N f hf D hD hDN n hn
  simp only [lcoeff, twistCoeff] at hT
  rw [hh n, hg n hn, hψn n hn, hT]

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
