import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchHPK
import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchPKNonVacuity

/-!
# The homology-level height-one leaf under the one-stage fibre statement `E`

`PrimRegularityInputsHPK D` (the height-one regularity leaf with homology-level switching data)
is target-shaped once, at every height-one prime `𝔭 ≠ (2)` of `Λ`, some genuine Galois Selmer
datum over `k(𝔭)` is homotopy equivalent to the one-stage fibre `[k --0--> k]` (the statement
`UnitFibreE` below, the hypothesis of `regularityInputsG_iff_of_unitFibre` and
`regularityInputsGPK_iff_of_unitFibre`).

PROVED here, by composing the existing lemmas:

* `regularityInputsHPK_iff_of_unitFibre`: under `UnitFibreE`, `RegularityInputsHPK u ↔ u ∈ Λ[1/2]`
  (forward: `RegularityInputsHPK.mem_lambdaHalf`; backward: the collapse witness through
  `regularityInputsGPK_iff_of_unitFibre` and `regularity_GPK_to_HPK`);
* `primRegularityInputsHPK_iff_of_unitFibre`: under `UnitFibreE`, `PrimRegularityInputsHPK D`
  holds exactly when every primitive coordinate of every final family lies in `Λ[1/2]`
  (`InLamHalf`);
* `primRegularityInputsHPK_iff_primRegularityInputs_of_unitFibre`: the same, phrased against
  `PrimRegularityInputs D`.

The backward directions go through the one-configuration collapse family, so they say nothing
about the genuine switching argument; they record that the field type of the leaf is equivalent
to its target under `UnitFibreE`.

Kinds: one definition (the statement `UnitFibreE`) and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Rings
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (SelData selCx)

/-- **The one-stage fibre statement `E`**: at every height-one prime `𝔭 ≠ (2)` of `Λ`, `2 ≠ 0`
in `k(𝔭)` and some genuine Galois Selmer datum over `k(𝔭)` (`IsGaloisSelData`) is homotopy
equivalent to the one-stage fibre `[k --0--> k]` in degrees one and two (`unitFibre`). This is
verbatim the hypothesis `hE` of `regularityInputsG_iff_of_unitFibre`. Kind: definition. -/
def UnitFibreE : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
    (2 : ResAt P) ≠ 0 ∧ ∃ F : SelData (ResAt P), IsGaloisSelData F ∧
      Nonempty (HomotopyEquiv (selCx F).toCC (unitFibre P))

/-- **Under `E` the homology-level height-one inputs are target-shaped**:
`RegularityInputsHPK u ↔ u ∈ Λ[1/2]`. Kind: PROVED. -/
theorem regularityInputsHPK_iff_of_unitFibre (hE : UnitFibreE) (u : FractionRing Lambda) :
    RegularityInputsHPK u ↔ u ∈ lambdaHalfToFrac.range :=
  ⟨fun h => h.mem_lambdaHalf,
    fun hu => regularity_GPK_to_HPK ((regularityInputsGPK_iff_of_unitFibre hE u).mpr hu)⟩

/-- **Under `E` the homology-level primitive leaf is equivalent to its target**:
`PrimRegularityInputsHPK D` holds exactly when every primitive coordinate of every final family
lies in `Λ[1/2]`. Kind: PROVED. -/
theorem primRegularityInputsHPK_iff_of_unitFibre {ℓ : ℕ} (D : RCData ℓ) (hE : UnitFibreE) :
    PrimRegularityInputsHPK D ↔ ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∀ x : Addr F.b, InLamHalf (D.uPrim F x) := by
  refine ⟨fun h => (primRegularityInputs_iff D).mp (primRegularityInputs_of_HPK D h),
    fun h Co Ce F hF x => ?_⟩
  obtain ⟨u, hT, hu⟩ := exists_isTExpansion_of_inLamHalf (h Co Ce F hF x)
  exact ⟨u, hT, (regularityInputsHPK_iff_of_unitFibre hE u).mpr hu⟩

/-- **Under `E`, `PrimRegularityInputsHPK D ↔ PrimRegularityInputs D`.** Kind: PROVED. -/
theorem primRegularityInputsHPK_iff_primRegularityInputs_of_unitFibre {ℓ : ℕ} (D : RCData ℓ)
    (hE : UnitFibreE) : PrimRegularityInputsHPK D ↔ PrimRegularityInputs D :=
  (primRegularityInputsHPK_iff_of_unitFibre D hE).trans (primRegularityInputs_iff D).symm

end ZInQ.Manuscript.RC.PrimRegular
