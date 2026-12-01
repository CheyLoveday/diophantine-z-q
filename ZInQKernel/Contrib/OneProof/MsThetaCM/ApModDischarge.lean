import ZInQKernel.Contrib.OneProof.MsThetaCM.ApMod
import ZInQKernel.Contrib.OneProof.MsO6.ApMod

/-!
# Discharging `FourDividesReduction` from the full rational two-torsion of `E_ℓ`

`FourDividesReduction ℓ Good` (in `MsThetaCM.ApMod`) asks, at every prime `q` of `Good`, that `q`
be prime, that the model `E_ℓ` be good at `q`, and that `4 ∣ #Ẽ(𝔽_q)` for the reduction `Ẽ` of the
base change of `E_ℓ` to `ℚ_q`. The last clause is discharged here from
`MsO6.four_dvd_card_EcurveZ` (the Klein four subgroup `{O, (0,0), (ℓ,0), (-3ℓ,0)}`, elementary):

* `Ecurve_Δ` (PROVED): `Δ(E_ℓ) = 2304 ℓ⁶ = 2⁸ 3² ℓ⁶`;
* `ne_two_and_not_dvd_of_goodAt` (PROVED): at a prime `q` at which `E_ℓ` is good, `q ≠ 2` and
  `q ∤ 3ℓ`;
* `reduction_Ecurve` (PROVED): the reduction of the base change of `E_ℓ = (EcurveZ ℓ)⁄ℚ` at the
  place above `q` is `EcurveZ ℓ` reduced into the residue field;
* `card_point_map_eq` (PROVED): the number of points of `W ⊗ F` for `W` over `ℤ` depends only on
  the field `F` up to isomorphism;
* **`four_dvd_reducedCard`** (PROVED): `4 ∣ #Ẽ(𝔽_q)` at every place `v` at which `E_ℓ` is good,
  through the residue field `≃ ℤ/q` and `MsO6.four_dvd_card_EcurveZ`;
* **`fourDividesReduction_of_goodAt`** (PROVED): `FourDividesReduction ℓ Good` whenever every
  prime of `Good` is prime and good for `E_ℓ`; **`aqE_mod_four_of_goodAt`** (PROVED): hence
  `a_q(E_ℓ) ≡ q + 1 (mod 4)` at those primes.

Kinds: PROVED.
-/

noncomputable section

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring

namespace ZInQ.Manuscript.RC.MsThetaCM

/-- **The discriminant of `E_ℓ`** (PROVED): `Δ = 2304 ℓ⁶`. -/
theorem Ecurve_Δ (ℓ : ℕ) : (Ecurve ℓ).Δ = 2304 * (ℓ : ℚ) ^ 6 := by
  rw [← EcurveZ_baseChange]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, EcurveZ]
  push_cast
  norm_num
  ring

/-- **A good prime of `E_ℓ` is odd and prime to `3ℓ`** (PROVED): `Δ(E_ℓ) = 2⁸ 3² ℓ⁶` is a
`q`-adic unit. -/
theorem ne_two_and_not_dvd_of_goodAt {ℓ q : ℕ} (hq : q.Prime)
    (h : Nonvanishing.GoodAt (Ecurve ℓ) q) : q ≠ 2 ∧ ¬ q ∣ 3 * ℓ := by
  obtain ⟨-, -, -, -, -, hΔ, hv⟩ := h
  rw [Ecurve_Δ] at hΔ hv
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hcast : ((2304 * ℓ ^ 6 : ℕ) : ℚ) = 2304 * (ℓ : ℚ) ^ 6 := by push_cast; ring
  rw [← hcast, padicValRat.of_nat, Nat.cast_eq_zero, padicValNat.eq_zero_iff] at hv
  have hnd : ¬ q ∣ 2304 * ℓ ^ 6 := by
    rcases hv with h1 | h0 | hnd
    · exact absurd h1 hq.one_lt.ne'
    · exact absurd h0 (by positivity)
    · exact hnd
  refine ⟨?_, fun hd => hnd (dvd_trans hd ⟨768 * ℓ ^ 5, by ring⟩)⟩
  rintro rfl
  exact hnd ⟨1152 * ℓ ^ 6, by ring⟩

/-- **The reduction of `E_ℓ` at a place** (PROVED): when the base change of `E_ℓ` to `ℚ_v` is
minimal over `ℤ_v`, its reduction is `EcurveZ ℓ` reduced into the residue field. -/
theorem reduction_Ecurve (ℓ : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    [IsMinimal (v.adicCompletionIntegers ℚ) ((Ecurve ℓ).baseChange (v.adicCompletion ℚ))] :
    reduction (v.adicCompletionIntegers ℚ) ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) =
      (EcurveZ ℓ).map
        (Int.castRingHom (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  have h : integralModel (v.adicCompletionIntegers ℚ)
      ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) =
      (EcurveZ ℓ).map (algebraMap ℤ (v.adicCompletionIntegers ℚ)) := by
    apply integralModel_eq_of_baseChange_eq
    rw [← EcurveZ_baseChange]
    simp only [WeierstrassCurve.baseChange, map_map]
    congr 1
    exact Subsingleton.elim _ _
  unfold reduction
  rw [h, map_map]
  congr 1

/-- **Point counts over isomorphic finite fields** (PROVED): for `W` over `ℤ` and a ring
isomorphism `F ≃ F'` of finite fields, `#(W ⊗ F)(F) = #(W ⊗ F')(F')`. -/
theorem card_point_map_eq {F F' : Type} [Field F] [Field F'] [Finite F] [Finite F']
    (e : F ≃+* F') (W : WeierstrassCurve ℤ) :
    Nat.card (W.map (Int.castRingHom F)).toAffine.Point =
      Nat.card (W.map (Int.castRingHom F')).toAffine.Point := by
  classical
  have := MsO6.finite_point (W.map (Int.castRingHom F)).toAffine
  have := MsO6.finite_point (W.map (Int.castRingHom F')).toAffine
  have h1 := Affine.Point.map_injective (W' := W.toAffine) (S := ℤ) e.toRingHom.toIntAlgHom
  have h2 := Affine.Point.map_injective (W' := W.toAffine) (S := ℤ) e.symm.toRingHom.toIntAlgHom
  simp only [Affine.baseChange, WeierstrassCurve.baseChange, algebraMap_int_eq] at h1 h2
  exact le_antisymm (Nat.card_le_card_of_injective _ h1) (Nat.card_le_card_of_injective _ h2)

/-- **`4 ∣ #Ẽ(𝔽_q)` at a good place** (PROVED): the reduction is `EcurveZ ℓ` over the residue
field, which is `ℤ/q`; then `MsO6.four_dvd_card_EcurveZ`. -/
theorem four_dvd_reducedCard {ℓ : ℕ} (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (natGenerator v)) : 4 ∣ reducedCard ℓ v hgood := by
  have hq : (natGenerator v).Prime := prime_natGenerator v
  have : Fact (natGenerator v).Prime := ⟨hq⟩
  obtain ⟨h2, h3ℓ⟩ := ne_two_and_not_dvd_of_goodAt hq hgood
  have := GlueSweep.Ana.hasGoodReduction_of_goodAt v hgood
  have hcard := ZInQ.Literature.natCard_residueField v
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
  let : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
  have hcard' : Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      natGenerator v := by rw [Fintype.card_eq_nat_card, hcard]
  have : CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) (natGenerator v) :=
    charP_of_card_eq_prime hcard'
  unfold reducedCard
  rw [reduction_Ecurve, ← card_point_map_eq (ZMod.ringEquiv _ hcard')]
  exact MsO6.four_dvd_card_EcurveZ h2 h3ℓ

/-- **`FourDividesReduction` discharged** (PROVED): if every prime of `Good` is prime and good for
the model `E_ℓ`, then `FourDividesReduction ℓ Good`. -/
theorem fourDividesReduction_of_goodAt (ℓ : ℕ) {Good : ℕ → Prop}
    (hG : ∀ q, Good q → q.Prime ∧ Nonvanishing.GoodAt (Ecurve ℓ) q) :
    FourDividesReduction ℓ Good :=
  fun q hq => ⟨(hG q hq).1, (hG q hq).2, fun v hgood _ => four_dvd_reducedCard v hgood⟩

/-- **`a_q(E_ℓ) ≡ q + 1 (mod 4)` at every prime and good `q`** (PROVED). -/
theorem aqE_mod_four_of_goodAt (ℓ : ℕ) {q : ℕ} (hq : q.Prime)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) q) : aqE ℓ q ≡ (q : ℤ) + 1 [ZMOD 4] :=
  aqE_mod_four ℓ (Good := (· = q))
    (fourDividesReduction_of_goodAt ℓ fun _ hr => hr ▸ ⟨hq, hgood⟩) q rfl

end ZInQ.Manuscript.RC.MsThetaCM
