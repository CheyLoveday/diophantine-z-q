import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.ES24
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.CuspTwist
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff
import ZInQKernel.Contrib.OneProof.PoleS12.Leaves

/-!
# Route C: the quadratic twists of `E₁` are modular

* `RouteC.curve_eq_qtwist` (PROVED): `E_d = curve d` is the quadratic twist `E₁^{(d)}` of
  `E₁ = curve 1`, for every `d : ℚ`; `RouteC.qtwist_ecurve_eq` (PROVED): `E_ℓ^{(D)} = E₁^{(ℓD)}`.
* `RouteC.LFunction_qtwist_ecurve_eq` (PROVED): `a_n(E_ℓ^{(D)}) = (ℓD/n) a_n(E₁)` for every `n`,
  when `ℓD` is squarefree and odd (the twisted-coefficient identity of the twist dictionary at
  `E₁`).
* `RouteC.curve_one_LFunction_even` (PROVED): `a_n(E₁) = 0` for even `n` (`E₁` is additive at
  `2`).
* `RouteC.twistChar D`: the function `t ↦ (D/t)` on the odd residues modulo `4|D|`, `0` on the
  even ones; `twistChar_natCast` (PROVED) reads it at a natural number, and `twistChar_sq_mul`
  (PROVED) is its invariance under multiplication by squares of units.
* `isModular_qtwist_ecurve` (PROVED): from `ES24`, every quadratic twist `E_ℓ^{(D)}` with `ℓD`
  squarefree and odd is modular (`PoleS12.IsModular`: a cusp form of level `Γ₀(N)` and weight `2`
  with the coefficients of the curve at every `n > 0`). The witness is the newform of level `24`
  twisted by `twistChar (ℓD)` (`RouteC.exists_cuspForm_twist`), of level `Γ₀(24 (4|ℓD|)²)`.

Kinds: PROVED, and a definition.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

namespace RouteC

open UpperHalfPlane HeckeRing.GL2 CongruenceSubgroup Matrix.SpecialLinearGroup

/-! ### The curves `E_l` and their twists as quadratic twists of `E₁` -/

/-- **`E_d` is the quadratic twist of `E₁` by `d`**: `curve d = qtwist (curve 1) d` for every
`d : ℚ` (`E₁ = [0, 2, 0, -3, 0]` has `b₂ = 8`, `b₄ = -6`, `b₆ = 0`). PROVED. -/
theorem curve_eq_qtwist (d : ℚ) : curve d = ZInQ.Contrib.CloudB3RC53.qtwist (curve 1) d := by
  ext <;>
    simp only [ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Manuscript.curve, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    ring

/-- **`E_ℓ^{(D)} = E₁^{(ℓD)}`**: the twist of `E_ℓ` by `D` is the twist of `E₁` by `ℓD`.
PROVED. -/
theorem qtwist_ecurve_eq (ℓ : ℕ) (D : ℤ) :
    ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (D : ℚ) =
      ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve 1)
        (((ℓ : ℤ) * D : ℤ) : ℚ) := by
  ext <;>
    simp only [ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Contrib.CloudB3RC53.Ecurve,
      ZInQ.Manuscript.curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    push_cast <;>
    ring

/-- **The coefficients of `E_ℓ^{(D)}` are those of `E₁` twisted by `(ℓD/·)`**: for `ℓD` squarefree
and odd, `a_n(E_ℓ^{(D)}) = (ℓD/n) a_n(E₁)` for every `n`. PROVED, from
`TwistCoeff.LFunction_qtwist_ecurve` at `(1, ℓD)` and `qtwist_ecurve_eq`. -/
theorem LFunction_qtwist_ecurve_eq (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D))
    (hodd : Odd ((ℓ : ℤ) * D)) (n : ℕ) :
    (ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (D : ℚ)).LFunction n =
      jacobiSym ((ℓ : ℤ) * D) n * (curve (1 : ℚ)).LFunction n := by
  have hsq' : Squarefree (((1 : ℕ) : ℤ) * ((ℓ : ℤ) * D)) := by
    rw [Nat.cast_one, one_mul]
    exact hsq
  have hodd' : Odd (((1 : ℕ) : ℤ) * ((ℓ : ℤ) * D)) := by
    rw [Nat.cast_one, one_mul]
    exact hodd
  have h := ZInQ.Manuscript.RC.Even.TwistCoeff.LFunction_qtwist_ecurve 1 ((ℓ : ℤ) * D) hsq' hodd' n
  rw [qtwist_ecurve_eq ℓ D]
  simpa only [ZInQ.Contrib.CloudB3RC53.Ecurve, Nat.cast_one] using h

/-- **`a_n(E₁) = 0` for even `n`** (`E₁` is additive at `2`). PROVED, from
`TwistCoeff.LFunction_ecurve_even` at `ℓ = 1`. -/
theorem curve_one_LFunction_even {n : ℕ} (hn : Even n) : (curve (1 : ℚ)).LFunction n = 0 := by
  have h := ZInQ.Manuscript.RC.Even.TwistCoeff.LFunction_ecurve_even 1
    (by rw [Nat.cast_one]; exact squarefree_one) (by rw [Nat.cast_one]; exact odd_one) hn
  simpa only [ZInQ.Contrib.CloudB3RC53.Ecurve, Nat.cast_one] using h

/-! ### The twisting function `t ↦ (D/t)` modulo `4|D|` -/

/-- **The twisting function** of the quadratic twist by `D`: `t ↦ (D/t)` (Jacobi symbol) on the
odd residues `t` modulo `4|D|`, and `0` on the even ones. -/
def twistChar (D : ℤ) (t : ZMod (4 * D.natAbs)) : ℂ :=
  if Odd t.val then ((jacobiSym D t.val : ℤ) : ℂ) else 0

/-- **`twistChar` at a natural number**: `(D/n)` for odd `n`, `0` for even `n` (the Jacobi symbol
`(D/n)` depends only on `n` modulo `4|D|` for odd `n`). PROVED. -/
theorem twistChar_natCast (D : ℤ) (n : ℕ) :
    twistChar D (n : ZMod (4 * D.natAbs)) = if Odd n then ((jacobiSym D n : ℤ) : ℂ) else 0 := by
  have hval : (n : ZMod (4 * D.natAbs)).val = n % (4 * D.natAbs) := ZMod.val_natCast _ n
  have hpar : n % (4 * D.natAbs) % 2 = n % 2 := Nat.mod_mod_of_dvd n ⟨2 * D.natAbs, by ring⟩
  have hodd_iff : Odd (n % (4 * D.natAbs)) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff, hpar]
  unfold twistChar
  rw [hval]
  by_cases hn : Odd n
  · rw [ite_eq_left (hodd_iff.mpr hn), ite_eq_left hn, ← jacobiSym.mod_right D hn]
  · rw [ite_eq_right (fun h => hn (hodd_iff.mp h)), ite_eq_right hn]

/-- **`twistChar` is invariant under multiplication by squares of units**:
`twistChar D (s² t) = twistChar D t` for every unit `s` modulo `4|D|`. PROVED. -/
theorem twistChar_sq_mul (D : ℤ) (hD : D ≠ 0) (s : (ZMod (4 * D.natAbs))ˣ)
    (t : ZMod (4 * D.natAbs)) :
    twistChar D ((s : ZMod (4 * D.natAbs)) ^ 2 * t) = twistChar D t := by
  have hD' : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have : NeZero (4 * D.natAbs) := ⟨by omega⟩
  have hcop : (s : ZMod (4 * D.natAbs)).val.Coprime (4 * D.natAbs) := ZMod.val_coe_unit_coprime s
  set a := (s : ZMod (4 * D.natAbs)).val with ha
  set b := t.val with hb
  have hst : (s : ZMod (4 * D.natAbs)) ^ 2 * t = ((a ^ 2 * b : ℕ) : ZMod (4 * D.natAbs)) := by
    rw [ha, hb]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have htb : t = ((b : ℕ) : ZMod (4 * D.natAbs)) := by rw [hb, ZMod.natCast_zmod_val]
  have hodd_a : Odd a := by
    rw [Nat.odd_iff]
    have h2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right ⟨2 * D.natAbs, by ring⟩ hcop
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exfalso
      have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
      rw [h2] at this
      omega
    · exact h
  have hcopD : Int.gcd D (a : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_dvd_right ⟨4, by ring⟩ hcop).symm
  have ha0 : a ≠ 0 := fun h => by rw [h] at hodd_a; exact (Nat.not_odd_zero) hodd_a
  rw [hst, twistChar_natCast D, htb, twistChar_natCast D]
  by_cases hbo : Odd b
  · have hab : Odd (a ^ 2 * b) := (hodd_a.pow).mul hbo
    rw [ite_eq_left hab, ite_eq_left hbo]
    have hb0 : b ≠ 0 := fun h => by rw [h] at hbo; exact (Nat.not_odd_zero) hbo
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have : NeZero (a ^ 2) := ⟨pow_ne_zero 2 ha0⟩
    rw [jacobiSym.mul_right, pow_two, jacobiSym.mul_right, ← pow_two, jacobiSym.sq_one hcopD,
      one_mul]
  · have hab : ¬ Odd (a ^ 2 * b) := fun h => hbo (Nat.odd_mul.mp h).2
    rw [ite_eq_right hab, ite_eq_right hbo]

end RouteC

open UpperHalfPlane HeckeRing.GL2 CongruenceSubgroup Matrix.SpecialLinearGroup RouteC

/-- **The quadratic twists of `E₁` are modular, from the newform of level `24`** (`ES24`). For
`ℓD` squarefree and odd, `E_ℓ^{(D)} = qtwist (Ecurve ℓ) D` has a cusp form of level `Γ₀(N)` and
weight `2` with its coefficients at every `n > 0`: the newform `f` of `ES24` is a cusp form of
level `Γ₀(24)`, and its twist by `twistChar (ℓD)` (`exists_cuspForm_twist`) is a cusp form of
level `Γ₀(24 (4|ℓD|)²)` whose `n`-th coefficient is `(ℓD/n) a_n(E₁) = a_n(E_ℓ^{(D)})` for odd
`n` and `0 = a_n(E_ℓ^{(D)})` for even `n`. PROVED. -/
theorem isModular_qtwist_ecurve (hES : ES24) (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D))
    (hodd : Odd ((ℓ : ℤ) * D)) :
    ZInQ.Manuscript.PoleS12.IsModular
      (ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (D : ℚ)) := by
  obtain ⟨f, hχ, hf⟩ := hES
  have he0 : (ℓ : ℤ) * D ≠ 0 := fun h => by
    rw [h] at hodd
    have h01 := Int.odd_iff.mp hodd
    omega
  have hmem : f.toCuspForm ∈ cuspFormCharSpace 2 1 := hχ ▸ f.mem_charSpace
  set g₀ := TauCeti.cuspFormCharSpaceOneEquiv 24 2 ⟨f.toCuspForm, hmem⟩ with hg₀def
  have hg₀ : ⇑g₀ = ⇑f.toCuspForm := TauCeti.coe_cuspFormCharSpaceOneEquiv_apply _
  have hm0 : 4 * ((ℓ : ℤ) * D).natAbs ≠ 0 := by
    have := Int.natAbs_ne_zero.mpr he0
    omega
  have : NeZero (4 * ((ℓ : ℤ) * D).natAbs) := ⟨hm0⟩
  obtain ⟨h, hh⟩ := exists_cuspForm_twist 24 (4 * ((ℓ : ℤ) * D).natAbs) 2
    (twistChar ((ℓ : ℤ) * D)) (twistChar_sq_mul ((ℓ : ℤ) * D) he0) g₀
  refine ⟨24 * (4 * ((ℓ : ℤ) * D).natAbs) ^ 2,
    Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)), h, fun n hn => ?_⟩
  rw [hh n, show qExpansion 1 g₀ = qExpansion 1 f.toCuspForm from congrArg (qExpansion 1) hg₀,
    twistChar_natCast, LFunction_qtwist_ecurve_eq ℓ D hsq hodd n]
  have hfn : (qExpansion 1 f.toCuspForm).coeff n = (((curve (1 : ℚ)).LFunction n : ℤ) : ℂ) :=
    hf n hn
  rw [hfn]
  by_cases hn' : Odd n
  · rw [ite_eq_left hn']
    push_cast
    ring
  · rw [ite_eq_right hn', curve_one_LFunction_even (Nat.not_odd_iff_even.mp hn')]
    simp

end ZInQ.Manuscript.PoleS12.HRankV1
