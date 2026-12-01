import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters23
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.IndexArith

/-!
# Row `MilneADT_I_2_8` from Milne's printed Theorems I.2.1, I.2.8 and Corollary I.2.3

`milneADT_I_2_8_of_printed` (PROVED): from

* Theorem I.2.1 (finiteness of `H^r(G_F, M)`),
* Corollary I.2.3 (with finite biduality: `H^r(G_F, M) = 0` for `r ≥ 3`,
  `cohomology_subsingleton_of_three_le`; the printed "zero for `r ≥ 2`" on p. 31 is a misprint),
* Theorem I.2.8 (`χ(G, M) = (R : mR)^{-1}`),

and the arithmetic `(R : 2^d R) = 2^{d[F:ℚ₂]}` for `p = 2`, `1` for `p` odd
(`padicIntegers_index_two_pow`), the repository's leaf `MilneADT_I_2_8` follows, through E14's
standard-cochain form `MilneADT_I_2_8_std` and its comparison with Mathlib's
`continuousCohomology`.

All declarations are proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

/-- `#A = 2^{dim A}` for a finite `𝔽₂`-module `A`. -/
theorem natCard_eq_two_pow_finrank (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Finite A] :
    Nat.card A = 2 ^ Module.finrank (ZMod 2) A := by
  have : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- **Milne ADT I.2.8 in the standard cochains** (E14's `MilneADT_I_2_8_std`), PROVED from the
printed Theorem 2.1, Corollary 2.3 and Theorem 2.8. -/
theorem milneADT_I_2_8_std_of_printed (h21 : MilneADT_I_2_1_printed)
    (h23 : MilneADT_I_2_3_printed) (h28 : MilneADT_I_2_8_printed) :
    Ms7E14.MilneADT_I_2_8_std := by
  intro p _ F _ _ _ M _ _ _ _ _ _ _ _ hfin
  let G := Field.absoluteGaloisGroup F
  let e : ∀ n, contCohomology (ZMod 2) G M n ≃+ contCohomology ℤ G M n :=
    fun n => contCohomologyRingChange (ZMod 2) G M n
  have hfinZ : ∀ n, Finite (contCohomology ℤ G M n) := h21 p F M
  have hfin2 : ∀ n, Finite (contCohomology (ZMod 2) G M n) :=
    fun n => Finite.of_equiv _ (e n).toEquiv.symm
  refine ⟨fun n => Module.Finite.of_finite, fun n hn => ?_, ?_⟩
  · have := cohomology_subsingleton_of_three_le h23 p F M n (by omega)
    exact (e n).toEquiv.subsingleton
  · have hcard : ∀ n, Nat.card (contCohomology ℤ G M n) =
        2 ^ Module.finrank (ZMod 2) (contCohomology (ZMod 2) G M n) := fun n => by
      rw [← Nat.card_congr (e n).toEquiv, natCard_eq_two_pow_finrank]
    have h := h28 p F M
    rw [hcard 0, hcard 1, hcard 2, natCard_eq_two_pow_finrank M,
      padicIntegers_index_two_pow] at h
    set a := Module.finrank (ZMod 2) (contCohomology (ZMod 2) G M 0)
    set b := Module.finrank (ZMod 2) (contCohomology (ZMod 2) G M 1)
    set c := Module.finrank (ZMod 2) (contCohomology (ZMod 2) G M 2)
    set d := Module.finrank (ZMod 2) M
    set k : ℕ := if p = 2 then d * Module.finrank ℚ_[p] F else 0 with hk
    have hidx : (if p = 2 then 2 ^ (d * Module.finrank ℚ_[p] F) else 1) = 2 ^ k := by
      rw [hk]
      split_ifs <;> simp
    rw [hidx] at h
    have hb : ((2 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
    have hk0 : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hb, eq_inv_mul_iff_mul_eq₀ hk0] at h
    have hN : 2 ^ (k + (a + c)) = 2 ^ b := by
      rw [pow_add, pow_add]
      exact_mod_cast h
    have hexp : k + (a + c) = b := Nat.pow_right_injective le_rfl hN
    have hkZ : (k : ℤ) = if p = 2 then (Module.finrank ℚ_[p] F : ℤ) * d else 0 := by
      rw [hk]
      split_ifs
      · push_cast
        ring
      · push_cast
    have : (a : ℤ) - b + c = -(k : ℤ) := by omega
    rw [this, hkZ]

/-- **Row `MilneADT_I_2_8` from Milne ADT Theorems I.2.1, I.2.8 and Corollary I.2.3** (printed
forms), through E14's standard-cochain comparison. -/
theorem milneADT_I_2_8_of_printed (h21 : MilneADT_I_2_1_printed)
    (h23 : MilneADT_I_2_3_printed) (h28 : MilneADT_I_2_8_printed) :
    ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8 :=
  Ms7E14.milneADT_I_2_8_of_std (milneADT_I_2_8_std_of_printed h21 h23 h28)

end ZInQ.Contrib.OneProof.Ms7E17
