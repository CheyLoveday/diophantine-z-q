import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AuxInputs_Source

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.AuxInputs.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.AuxInputs

open ZInQ.Manuscript AddressGenuine PrintsAnalytic Symbols Wiring ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
/-- All-index coefficients of the normalized source after the original
support and total squareclass sieve (tex 7793–7801, 8148–8155, 9471–9483).
The condition is on the squareclass of the whole index, including its
square factor, and no later exclusions occur here. -/
def EvenSourceNC.sievedCoeff (P : EvenSourceNC W L τ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ n.Coprime (conductor W.S) ∧ sqClassOf (conductor W.S) (n : ℤ) = τ then
    hiwCoeff P.phaseData.g n / hiwCoeff P.phaseData.g P.D₀ else 0

/-- A choice of one fixed source at each type for which App E admits a
nonzero reference. The finite alphabet is specified independently. -/
abbrev SourceFamilyNC (W : WData ℓ) (L : CentralNormalizationNC (Ecurve ℓ)) :=
  ∀ τ : SqClass (conductor W.S), HasReference W τ → EvenSourceNC W L τ

/-- Where no nonzero negative reference exists there is no even unit to
prepare. The binary reading is identically zero on that branch. -/
def symbolFamilyNC (P : SourceFamilyNC W L) (hS : SupportSpec W) (τ : SqClass (conductor W.S)) :
    Config (SqClass (conductor W.S)) → ZMod 2 := by
  classical
  exact if h : HasReference W τ then (P τ h).symbol hS else fun _ => 0

theorem symbolFamily_offNC (P : SourceFamilyNC W L) (hS : SupportSpec W) :
    ∀ τ, VanishesOffFilter (symbolFamilyNC P hS τ) τ := by
  classical
  intro τ
  by_cases h : HasReference W τ
  · simpa only [symbolFamilyNC, dite_eq_left h] using (P τ h).symbol_off hS
  · rw [symbolFamilyNC, dite_eq_right h]
    exact fun _ he => (zero_ne_one he).elim

end ZInQ.Manuscript.RC.AuxInputs
