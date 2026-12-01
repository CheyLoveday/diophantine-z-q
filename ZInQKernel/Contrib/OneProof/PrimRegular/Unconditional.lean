import ZInQKernel.Contrib.OneProof.PrimRegular.WitnessCohomology
import ZInQKernel.Contrib.OneProof.PrimRegular.UnitFibreIff
import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchHModelAssembly
import ZInQKernel.Contrib.OneProof.RC.Limits.FieldSplitting

/-!
# The one-stage fibre statement `E`, and the unconditional equivalence `HPK ↔ InLamHalf`

PROVED here:

* `witnessH_finiteDimensional`, `witnessH_finrank`: the witness Selmer complex (genuine Galois
  Selmer data over `ℚ` with `S = {v₁, v₂}`, trivial discrete coefficients `k`, conditions `0` at
  `v₁` and `k · c₂` in degree two at `v₂`) has cohomology of dimension `1` in degrees one and two
  and `0` elsewhere (over any field `k` of characteristic zero);
* `witnessUnitFibreEquiv`: at every height-one prime `𝔭 ≠ (2)` of `Λ` (so `k(𝔭)` has
  characteristic zero) the witness over `k(𝔭)` is homotopy equivalent to the one-stage fibre
  `[k --0--> k]` (the field-splitting model `fsplitModel` and `tmodStageOfModel` with the stage
  `oneStageAt 𝔭 1`);
* `unitFibreE`: the statement `UnitFibreE` (the hypothesis `hE` of
  `regularityInputsG_iff_of_unitFibre`, `regularityInputsGPK_iff_of_unitFibre`);
* `regularityInputsHPK_iff`, `primRegularityInputsHPK_iff`,
  `primRegularityInputsHPK_iff_primRegularityInputs`: the equivalences of
  `UnitFibreIff.lean` without hypotheses.

The witness for `E` is artificial: its coefficients are not the genuine fibre `V_𝔭` of the
address, and the backward directions of the equivalences go through the one-configuration
collapse family. So `PrimRegularityInputsHPK D` is, as a type, exactly the statement that every
primitive coordinate lies in `Λ[1/2]`; a proof of it that does not first prove `InLamHalf` says
nothing about the switching argument.

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Rings
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

section Witness

variable (k : Type) [Field k] [CharZero k] {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)}

/-- The cohomology of the witness is finite-dimensional in every degree. Kind: PROVED. -/
theorem witnessH_finiteDimensional (hv : v₁ ≠ v₂) (n : ℤ) :
    FiniteDimensional k (witnessH k v₁ v₂ n) := by
  obtain hn | rfl | rfl | rfl | hn : n < 0 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · have := witnessH_neg k v₁ v₂ n hn
    infer_instance
  · have := witnessH_zero k v₁ v₂
    infer_instance
  · exact (witnessH_one k v₁ v₂ hv).1
  · exact (witnessH_two k v₁ v₂).1
  · have := witnessH_ge_three k v₁ v₂ n hn
    infer_instance

/-- **The cohomology of the witness: `0, k, k, 0`.** Kind: PROVED. -/
theorem witnessH_finrank (hv : v₁ ≠ v₂) (n : ℤ) :
    Module.finrank k (witnessH k v₁ v₂ n) = if n = 1 ∨ n = 2 then 1 else 0 := by
  obtain hn | rfl | rfl | rfl | hn : n < 0 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · have := witnessH_neg k v₁ v₂ n hn
    rw [Module.finrank_zero_of_subsingleton, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
  · have := witnessH_zero k v₁ v₂
    rw [Module.finrank_zero_of_subsingleton, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
  · rw [(witnessH_one k v₁ v₂ hv).2, ite_eq_left_iff.mpr fun h => absurd (Or.inl rfl) h]
  · rw [(witnessH_two k v₁ v₂).2, ite_eq_left_iff.mpr fun h => absurd (Or.inr rfl) h]
  · have := witnessH_ge_three k v₁ v₂ n hn
    rw [Module.finrank_zero_of_subsingleton, ite_eq_right_iff.mpr fun h => absurd h (by omega)]

end Witness

section UnitFibre

variable (P : Ideal Lambda) [P.IsPrime]

/-- **The witness over `k(𝔭)` is homotopy equivalent to the one-stage fibre `[k --0--> k]`.**
Kind: definition (PROVED). -/
def witnessUnitFibreEquiv [CharZero (ResAt P)] {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)} (hv : v₁ ≠ v₂) :
    HomotopyEquiv (selCx (witnessSel (ResAt P) v₁ v₂)).toCC (unitFibre P) :=
  tmodStageOfModel (resAt P) (selCx (witnessSel (ResAt P) v₁ v₂))
    (Limits.fsplitModel _ (witnessH_finiteDimensional (ResAt P) hv)) (Limits.fsplitModel_dC _ _)
    (fun n h1 h2 => (witnessH_finrank (ResAt P) hv n).trans
      (ite_eq_right_iff.mpr fun h => absurd h (by omega)))
    (oneStageAt P 1)
    (((witnessH_finrank (ResAt P) hv 1).trans
      (ite_eq_left_iff.mpr fun h => absurd (Or.inl rfl) h)).trans
      (oneStageAt_fiberDim P 1).symm)
    (((witnessH_finrank (ResAt P) hv 2).trans
      (ite_eq_left_iff.mpr fun h => absurd (Or.inr rfl) h)).trans
      (oneStageAt_fiberDim P 1).symm)

/-- **The one-stage fibre statement `E` holds.** At every height-one prime `𝔭 ≠ (2)`, `k(𝔭)` has
characteristic zero (`charZero_residueField_of_height_one`), so `2 ≠ 0`, and the witness over
`k(𝔭)` is genuine Galois Selmer data homotopy equivalent to `[k --0--> k]`. Kind: PROVED. -/
theorem unitFibreE : UnitFibreE := by
  intro P _ hP hne
  have := charZero_residueField_of_height_one P hP hne
  obtain ⟨v₁, v₂, hv⟩ := exists_two_places
  exact ⟨two_ne_zero, witnessSel (ResAt P) v₁ v₂, witness_isGaloisSelData (ResAt P) v₁ v₂,
    ⟨witnessUnitFibreEquiv P hv⟩⟩

end UnitFibre

/-! ### The unconditional equivalences -/

/-- **`RegularityInputsHPK u ↔ u ∈ Λ[1/2]`**, unconditionally. Kind: PROVED. -/
theorem regularityInputsHPK_iff (u : FractionRing Lambda) :
    RegularityInputsHPK u ↔ u ∈ lambdaHalfToFrac.range :=
  regularityInputsHPK_iff_of_unitFibre unitFibreE u

/-- **`PrimRegularityInputsHPK D ↔` every primitive coordinate lies in `Λ[1/2]`**,
unconditionally. Kind: PROVED. -/
theorem primRegularityInputsHPK_iff {ℓ : ℕ} (D : RCData ℓ) :
    PrimRegularityInputsHPK D ↔ ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∀ x : Addr F.b, InLamHalf (D.uPrim F x) :=
  primRegularityInputsHPK_iff_of_unitFibre D unitFibreE

/-- **`PrimRegularityInputsHPK D ↔ PrimRegularityInputs D`**, unconditionally. Kind: PROVED. -/
theorem primRegularityInputsHPK_iff_primRegularityInputs {ℓ : ℕ} (D : RCData ℓ) :
    PrimRegularityInputsHPK D ↔ PrimRegularityInputs D :=
  primRegularityInputsHPK_iff_primRegularityInputs_of_unitFibre D unitFibreE

end ZInQ.Manuscript.RC.PrimRegular
