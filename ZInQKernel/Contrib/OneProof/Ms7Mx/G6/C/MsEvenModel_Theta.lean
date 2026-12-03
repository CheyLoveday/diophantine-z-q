import ZInQKernel.Contrib.OneProof.MsEvenModel.Theta
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.EvenDensity_Final

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsEvenModel.Theta` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC
open NumberField

section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable (D : LabelData W) (G : GenuineEvenSourceNC L hk S) (V : Place F)
  (H : PhaseScalarsAtNC G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
/-- **The undivided form `B_U`** of the even transported source (depth zero), in a field
receiving the coefficient ring: `B_U[n] = 2^{-|U|} (T_U a)[n]` (tex 9606–9613, 9630). -/
def BUNC {O K : Type} [CommRing O] [Field K] [Algebra O K] (ι : V.complexIntegers →+* O)
    (U : Finset ℕ) (n : ℕ) : K :=
  (2 : K) ^ (-(U.card : ℤ)) * algebraMap O K
    (TL (fun n => ι (etaLiftNC G H n)) U.toList (fun n => ι (transportedLiftNC D G H hS hlow n)) n)

/-- **The scalar character of the unaryNC series `Θ_J`** at `r` (tex 9624):
`η(r) χ₋₄(r)^i (−J/r)`, carried to the coefficient ring by `ι`. -/
def phiJNC {O : Type} [CommRing O] (ι : V.complexIntegers →+* O) (i : Fin 2) (J r : ℕ) : O :=
  ι (etaLiftNC G H r) * ((jacobiSym (-1) r : ℤ) : O) ^ (i : ℕ) * ((jacobiSym (-(J : ℤ)) r : ℤ) : O)

/-- **(O.11) in a field** (PROVED from the tree's divided form `dividedCoeff_spec`):
`2 H_U[n] = B_U[n] − ∑_{J} B_U[J] Θ_J[n]` at a good set `U`. -/
theorem two_evenHOfNC {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    (ι : V.complexIntegers →+* O) (i : Fin 2) {U : Finset ℕ} (hU : ∀ p ∈ U, D.T₂.Good p)
    (n : ℕ) :
    2 * algebraMap O K (evenHOf (mappedHypNC D G V H hS hlow ι) i U n) =
      BUNC D G V H hS hlow (K := K) ι U n - ∑ J ∈ ThetaCoeff.subscripts U,
        BUNC D G V H hS hlow (K := K) ι U J *
          algebraMap O K (EvenBudget.unaryCoeff D.T₂.Good (fun n => ι (etaLiftNC G H n)) i J n) := by
  classical
  unfold evenHOf
  rw [dif_pos hU, EvenBudget.dividedCoeff_spec]
  unfold EvenBudget.rawNumerator BUNC
  rw [Finset.toList_toFinset, Finset.length_toList, map_sub, map_sum]
  simp only [map_mul]
  have h2 : (2 : K) * (2 : K) ^ (-((0 : ℤ) + (U.card : ℤ) + 1)) = (2 : K) ^ (-(U.card : ℤ)) := by
    rw [zero_add, neg_add, zpow_add₀ (two_ne_zero), zpow_neg_one]
    field_simp
  rw [← mul_assoc, h2, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

end Source

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
