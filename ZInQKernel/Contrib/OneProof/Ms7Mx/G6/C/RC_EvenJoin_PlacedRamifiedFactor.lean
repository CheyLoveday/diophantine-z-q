import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedFactor
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedLocalCharacter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_PlacedRamifiedNewvector

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedFactor` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion HeckeRing.GL2 Matrix
open IsDedekindDomain ModularForm NumberField O12 O12Local PrintsArith Symbols ThetaCoeff Wiring
open UpperHalfPlane ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option quotPrecheck false

section Placed

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (hIndependent : OldNewIndependenceWeightTwo)
variable (H : D.sourceAttachmentsNC (hS := hS) hIndependent)
variable {p : ℕ} [Fact p.Prime] {Q : LocalPair p}
local notation "Columns" => ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P)))
local notation "Sources" => ↥(cuspSources (distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))))
local notation "Y" => D.inventory (evenTypes W.S hS.1) hIndependent
local notation "K" => FixedField D.w

/-- GLUE (tex 9773–9811, 9825–9827, 9841–9861). Realize the local
action of the classical source. Compare the exact attached homomorphism
to its chosen principal-series pair, and read the Whittaker functional
on the newvector when its degree-one column is retained.

The manuscript cites Carayol, Ann. Sci. ENS 19 (1986), §§0.3–0.7,
Théorème A, pp. 409–411, and Casselman, Math. Ann. 201 (1973),
Theorem 1, pp. 302–306, the Corollary on p. 306 and Theorem 4, p. 313
(locators as the manuscript gives them, not checked against the page).
It stays GLUE rather than a printed-form leaf because `LocalPrincipalAction`
is a project interface: the tree has no genuine local representation of
a newform for those statements to be about. -/
def PlacedCuspLists.RamifiedPrincipalInputsAtNC (C : ReciprocityAt Q)
    (half : LocalCharacter p K) : Prop :=
  ∀ s : Sources, p ∣ (Y).sourceLevel s →
    ∃ J : LocalPrincipalAction half,
      SourceCentralCharacterAtNC D.κ s J.χ ∧
      Nonempty (CarayolPrincipal Q (H s).ρ C J.μ₁ J.μ₂ half) ∧
      ((∃ x : Columns, (Y).origin x = s ∧ (Y).degree x = 1) →
        s.val.LocalWhittakerDiagonal D.κ J.π J.v)

/-- The positive square root in the enlarged source field lifts to a
unit of the receiving completion with its specified complex embedding. -/
theorem PlacedCuspLists.exists_placed_local_rootNC
    (hr : (Real.sqrt (p : ℝ) : ℂ) ∈ D.E) :
    ∃ r : Kˣ, (r : K) ^ 2 = (p : K) ∧ D.κ (r : K) = (Real.sqrt (p : ℝ) : ℂ) := by
  obtain ⟨r, hr⟩ := D.in_image hr
  have hs : r ^ 2 = (p : K) := D.κ.injective (by
    rw [map_pow, hr, map_natCast]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p))
  have hn : r ≠ 0 := by
    intro h
    have := ((Nat.cast_ne_zero (R := K)).mpr (Fact.out : p.Prime).ne_zero)
    apply this
    simpa [h] using hs.symm
  exact ⟨Units.mk0 r hn, hs, hr⟩

variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacterNC P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
include hU hB hJ in
/-- Assemble the inherited factor on the very same matrices. The tests
of the individual representatives follow from the diagonal normalization. -/
theorem PlacedCuspLists.ramifiedLocalModelAt_of_principalInputsNC
    (hpU : p ∈ U) (C : ReciprocityAt Q) (hC : ReciprocityAt.ResidueCyclotomic C)
    (r : Kˣ) (hr : (r : K) ^ 2 = (p : K))
    (h : D.RamifiedPrincipalInputsAtNC hIndependent H C (halfModulusOfRoot p r)) :
    D.RamifiedLocalModelAtNC hIndependent H Q := by
  intro s hs
  obtain ⟨J, hcentral, ⟨hcompare⟩, hW⟩ := h s hs
  have hχ := sourceCentralCharacter_of_testedNC hU hpU hB hJ D.κ s hs J.χ hcentral
  have hp₂ := (hU p hpU).ne_two
  let R := ramifiedFactorOfPrincipal J.π J.χ (halfModulusOfRoot p r) J.μ₁ J.μ₂ J.central
    (charConductor_of_localUnitResidue hp₂ J.χ hχ) (halfModulusOfRoot_units p r)
    (halfModulusOfRoot_uniformizer p r hr) ⟨J.v, J.v_fixed, J.v_ne_zero⟩ J.oldspace
    J.interchange J.unramified J.ramified J.induced C
    (reciprocity_quadratic_of_residue hp₂ C hC J.χ hχ) hcompare
  exact ⟨R, fun h₁ => s.val.localWhittakerTest_of_diagonal R D.κ J.v J.v_fixed (hW h₁)⟩

include hU hB hJ in
/-- Use the geometric reciprocity coordinates at the chosen absolute prime
and the positive square root in the enlarged row's field. -/
theorem PlacedCuspLists.ramifiedLocalModelAt_of_localWeilNC
    (hpU : p ∈ U) (hr : (Real.sqrt (p : ℝ) : ℂ) ∈ D.E)
    (h : ∀ r : Kˣ, D.κ (r : K) = (Real.sqrt (p : ℝ) : ℂ) →
      D.RamifiedPrincipalInputsAtNC hIndependent H (localWeilReciprocity Q) (halfModulusOfRoot p r)) :
    D.RamifiedLocalModelAtNC hIndependent H Q := by
  obtain ⟨r, hsq, he⟩ := D.exists_placed_local_rootNC hr
  exact D.ramifiedLocalModelAt_of_principalInputsNC hIndependent H hU hB hJ hpU
    (localWeilReciprocity Q) (localWeilReciprocity_residue Q) r hsq (h r he)

end Placed

end ZInQ.Manuscript.RC.EvenJoin
