import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces

/-!
# Theorem 5.3, Lane RC11-even: Milne's curve literature nodes at `E_ℓ`

This file specializes the literature nodes of `EllMilneLiterature.lean` (Milne, *Elliptic Curves*,
2nd ed., World Scientific, Propositions 8.1 and 8.3) to `E_ℓ : y² = x³ + 2ℓx² − 3ℓ²x`. All PROVED:

* `ecurveZ ℓ`, the integral model `⟨0, 2ℓ, 0, −3ℓ², 0⟩`, with `ecurveZ_map`: it is `E_ℓ` over `ℚ`;
* `ellBadSet ℓ = {2, 3} ∪ {q ∣ ℓ}`, the set `S` of the nodes. Every place where `ellPlaceGood ℓ q`
  holds lies outside it (`not_mem_ellBadSet_of_good`). That is the `S` of Milne's Propositions 8.1
  and 8.3 for `E_ℓ`. At `q ∉ S` the model is `q`-integral with unit discriminant
  (`ecurve_Δ_padicValRat_eq_zero`). It is then a minimal equation with good reduction, so the
  reduction in Milne's sense (pp. 59–60) is the reduction of this model;
* `ecurve_charpoly_of_milne`: from the node `MilneEC2Prop83 (ecurveZ ℓ) (ellBadSet ℓ)`, the
  characteristic polynomial of an arithmetic Frobenius at a good place `q` on `T₂E_ℓ` is
  `X² − a_q X + q`. This is the `charpoly` curve input.

The literature hypotheses for `E_ℓ` are therefore exactly `MilneEC2Prop81 (Ecurve ℓ) (ellBadSet ℓ)`
and `MilneEC2Prop83 (ecurveZ ℓ) (ellBadSet ℓ)`. The good places are `q ≥ 5`, so Milne's
Remark 4.3 (p. 65: the proofs of §4 implicitly assume `p ≠ 2, 3`) does not arise.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53 Polynomial

/-- The integral model of `E_ℓ`. -/
def ecurveZ (ℓ : ℕ) : WeierstrassCurve ℤ := ⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩

/-- **The integral model is `E_ℓ`** (PROVED). -/
theorem ecurveZ_map (ℓ : ℕ) : (ecurveZ ℓ).map (Int.castRingHom ℚ) = Ecurve ℓ := by
  ext <;> simp [ecurveZ, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.map]

instance ecurveZ_isElliptic {ℓ : ℕ} [NeZero ℓ] : ((ecurveZ ℓ).map (Int.castRingHom ℚ)).IsElliptic := by
  rw [ecurveZ_map]
  exact ecurve_isElliptic_of_ne_zero (NeZero.ne ℓ)

/-- `S = {2, 3} ∪ {q ∣ ℓ}`. -/
def ellBadSet (ℓ : ℕ) : Finset ℕ := {2, 3} ∪ ℓ.primeFactors

/-- **Good places lie outside `S`** (PROVED). -/
theorem not_mem_ellBadSet_of_good {ℓ q : ℕ} (hg : ellPlaceGood ℓ q) :
    q ∉ ellBadSet ℓ := by
  intro hmem
  rw [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hmem
  apply hg
  rcases hmem with (h2 | h3) | ⟨-, hqℓ, -⟩
  · rw [h2]; exact dvd_mul_of_dvd_left (by norm_num) ℓ
  · rw [h3]; exact dvd_mul_of_dvd_left (by norm_num) ℓ
  · exact dvd_mul_of_dvd_right hqℓ 6

/-- **The characteristic polynomial of Frobenius at a good place of `E_ℓ`** (PROVED from Milne's
Proposition 8.3 node). -/
theorem ecurve_charpoly_of_milne {ℓ : ℕ} [NeZero ℓ] (hM : MilneEC2Prop83 (ecurveZ ℓ) (ellBadSet ℓ))
    {q : ℕ} (hq : q.Prime) (hg : ellPlaceGood ℓ q) (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (hσ : IsGalArithFrobAt (AlgebraicClosure ℚ) σ q) :
    (ellTateRep ((ecurveZ ℓ).map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap.charpoly =
      X ^ 2 - C (((ellTraceOfFrob (ecurveZ ℓ) q : ℤ)) : ℤ_[2]) * X + C (((q : ℕ)) : ℤ_[2]) :=
  ellTateRep_charpoly_of_milne (ecurveZ ℓ) (ellBadSet ℓ) hM hq (not_mem_ellBadSet_of_good hg) σ hσ

end ZInQ.Manuscript.RC.Even
