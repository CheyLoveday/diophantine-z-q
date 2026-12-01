import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Decomp

/-!
# The named manuscript inputs of the even model that are not printed leaves

Lane N4-EVEN. Statements only (NOT PROVED here); each is passed as an explicit hypothesis.

* `BUForm` (MANUSCRIPT, tex 9470–9548, 9606–9613, 9655–9660, 10361): for every good set `U`, the undivided
  form `B_U = 2^{-|U|} ∏_{p ∈ U}(U_p − η(p) V_p) g` of the (sieved, normalized) even transported
  source `g` is a form of weight `3/2` in Shimura's sense, of level `4 N_U` and character `ψ_U`,
  with `q`-expansion the tree's coefficients `BUc` (absolutely convergent), such that the good
  primes of the level lie in `U`, each `p ∈ U` enters the level exactly once with the added
  character `(p/·)` (tex 9506–9511, 9547–9548), and `ψ_U / η` is quadratic at the good primes
  outside `U` (tex 9658–9660: the character ratio `ψ_U / φ_J` is quadratic).
* `ThetaJForm` (MANUSCRIPT, tex 9618–9625: "Poisson summation gives this genuine unary
  weight-3/2 form. Its scalar character is `η χ₋₄^i (−J/·)` and every `p ∣ J` enters the level
  at exponent one"; tex 9549–9554): for every squarefree `J` composed of good primes, the unary
  series `Θ_J = ∑_{(m,S)=1} η(m) χ₋₄(m)^i m q^{J m²}` is a form of weight `3/2` with that
  character at the good primes prime to `J`, whose good level primes divide `J`, each exactly
  once with the added quadratic character.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F)
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

/-- The operator expansion `(T_U a)[n] = (∏_{p ∈ U}(U_p − η(p) V_p) a)[n]` of the source, in `ℂ`. -/
def TLc (U : Finset ℕ) (n : ℕ) : ℂ :=
  TL (fun n => (etaLift G H n : ℂ)) U.toList (fun n => (transportedLift D G H hS hlow n : ℂ)) n

/-- The coefficients `B_U[n] = 2^{-|U|} (T_U a)[n]` of the undivided form, in `ℂ` (tex 9606–9613). -/
def BUc (U : Finset ℕ) (n : ℕ) : ℂ := (2 : ℂ) ^ (-(U.card : ℤ)) * TLc D G V H hS hlow U n

/-- The coefficients of the unary series `Θ_J`, in `ℂ` (tex 9618–9621). -/
def unaryC (i : Fin 2) (J n : ℕ) : ℂ :=
  EvenBudget.unaryCoeff D.T₂.Good (fun n => (etaLift G H n : ℂ)) i J n

/-- **MANUSCRIPT (tex 9470–9548, 9606–9613, 9655–9660; NOT PROVED): `B_U` is a form of weight
`3/2`** (see the module docstring). -/
def BUForm : Prop :=
  ∀ U : Finset ℕ, EigenSystem.GoodSet D.T₂ U →
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N ψ),
      HasQExp f.toFun (BUc D G V H hS hlow U) ∧ LevelChar D.T₂ U N ψ ∧
      ∀ r, D.T₂.Good r → r ∉ U →
        ψ (r : ZMod (4 * N)) = (etaLift G H r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(etaLift G H r : ℂ)

/-- **MANUSCRIPT (tex 9549–9554, 9618–9625; NOT PROVED): `Θ_J` is a form of weight `3/2` with
character `η χ₋₄^i (−J/·)`** (see the module docstring). -/
def ThetaJForm (i : Fin 2) : Prop :=
  ∀ J : ℕ, Squarefree J → (∀ p ∈ J.primeFactors, D.T₂.Good p) →
    ∃ (N : ℕ) (_ : NeZero N) (φ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N φ),
      HasQExp f.toFun (unaryC D G V H i J) ∧ LevelChar D.T₂ J.primeFactors N φ ∧
      ∀ r, D.T₂.Good r → ¬ r ∣ J →
        φ (r : ZMod (4 * N)) = (etaLift G H r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (i : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

end Source

end ZInQ.Manuscript.RC.Ms2Constituents.Even
