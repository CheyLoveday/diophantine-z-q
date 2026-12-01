import ZInQKernel.Contrib.OneProof.OddDensity.Actual
import ZInQKernel.Contrib.OneProof.MsFinalGlue.Final

/-!
# The bound theta coefficient and the final datum

Manuscript `diophantine_zq.tex`, Definition 7.5 (tex 2079–2087, 2538) and (O.7) (tex
9111–9113).

The integer `a_θ(D)` is fixed only after staging: the odd density lane states its results on
`boundData s N = withTheta W (thetaRep s ω(N))`, the data `W` with `aθ` replaced by the
representative `c₀ · 2^ω · λ_θ(D)` read from the setup `s`. The two data are identified exactly
when the theta coefficient of `W` is that representative:

* `boundData_eq_iff` (PROVED): `boundData s N = W ↔ W.aθ = thetaRep s ω(N)`;
* `boundData_transport` (definition): along that equality every statement on the bound data is a
  statement on `W`;
* `postAddress_actual_on` (PROVED): `postAddress_actual` with its conclusion on `W` itself.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}

/-- **The bound data are the data exactly when the theta coefficient is the bound
representative** (PROVED). -/
theorem boundData_eq_iff (s : StageKummer.Setup I L) (N : ℕ) :
    boundData s N = W ↔ W.aθ = thetaRep s N.primeFactors.card := by
  constructor
  · intro e
    have h1 : (boundData s N).aθ = thetaRep s N.primeFactors.card := rfl
    rw [← h1, e]
  · intro e
    show withTheta W (thetaRep s N.primeFactors.card) = W
    rw [← e]
    rfl

/-- **Transport along the identification** (definition): a statement on the bound data is a
statement on `W` when `W.aθ` is the bound representative. -/
def boundData_transport (s : StageKummer.Setup I L) (N : ℕ)
    (hθ : W.aθ = thetaRep s N.primeFactors.card) (P : WData ℓ → Sort*)
    (x : P (boundData s N)) : P W :=
  (boundData_eq_iff s N).mpr hθ ▸ x

/-- **`post.address` on the bound data is `post.address` on `W`** (PROVED), when `W.aθ` is the
bound representative; applied to `postAddress_actual` at `N = StageKummer.level ℓ` it gives the
address field of the data `W` itself. -/
theorem postAddress_on (s : StageKummer.Setup I L) (N : ℕ)
    (hθ : W.aθ = thetaRep s N.primeFactors.card)
    (x : ¬ (boundData s N).OddEmptyUnit →
      ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf (boundData s N)) :
    ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W :=
  boundData_transport s N hθ
    (fun V => ¬ V.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf V) x


/-! ## The canonical data with `a_θ` bound by a stage setup of the pre data -/

section Pin

open ZInQ.Manuscript.RC.Wiring.KernelFields

/-- **A stage setup of a datum** (definition, data): a genus instance, a multiplier and the
witness/detector setup (`StageKummer.Setup`) on it. -/
structure ThetaSetup {ℓ : ℕ} (W : WData ℓ) : Type 1 where
  I : GenusOddInstance W
  L : ℕ
  s : StageKummer.Setup I L

/-- The bound representative of a stage setup at the level of the stages. -/
abbrev ThetaSetup.rep {ℓ : ℕ} {W : WData ℓ} (Θ : ThetaSetup W) : ℕ → ℤ → ℤ :=
  thetaRep Θ.s (StageKummer.level ℓ).primeFactors.card

/-- The witness/detector setup does not read `δ_o` (definition). -/
def setupWithChoices {h : ℤ} (δ : ℤ) {I : GenusOddInstance (W.withHstar h)}
    (s : StageKummer.Setup I L) :
    StageKummer.Setup (genusOddInstanceWithChoices δ I) L where
  eE := s.eE
  Dw := s.Dw
  hDw := s.hDw
  dat := s.dat
  hdat := s.hdat
  w := s.w
  eA := s.eA
  Q := s.Q
  hQw := s.hQw
  hQ := s.hQ
  d := s.d
  F₀ := s.F₀
  σ := s.σ
  hσ := s.hσ
  a := s.a
  b := s.b
  hb := s.hb
  hvalue := s.hvalue
  B := s.B
  q := s.q
  hstages := ⟨s.hstages.stages_eq, s.hstages.Mθ_eq, s.hstages.admissible_eq⟩

/-- **The canonical data with `a_θ` bound** (definition): `dataM` over the base data whose theta
coefficient at `(ℓ, h)` is the bound representative of the stage setup `Θ ℓ h` of the pre datum
of `dataM D₀ C₀ T`. -/
abbrev dataMθ (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    ∀ ℓ : ℕ, ℤ → WData ℓ :=
  dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))

/-- **The pre datum of the bound canonical data IS the bound data of the stage setup**
(PROVED, `rfl`): so the odd staged instance of the actual stages (`rowOdd`, on
`boundData s (level ℓ)`) is an odd staged instance of the pre datum, as the field `odd` of
`RCLeavesM` asks. -/
theorem dataMθ_pre (ℓ : ℕ) (h : ℤ) :
    (dataMθ D₀ C₀ T Θ ℓ h).withHstar h =
      boundData (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep) (StageKummer.level ℓ) := rfl

/-- **The final datum of the bound canonical data IS the bound data of the transported stage
setup** (PROVED, `rfl`): `postAddress_actual` and `oddDensityModels_actual`, stated on
`boundData s (level ℓ)`, are statements on the canonical final datum. -/
theorem dataMθ_final (ℓ : ℕ) (h δ : ℤ) :
    (dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ =
      boundData (setupWithChoices (W := dataMθ D₀ C₀ T Θ ℓ h) δ
        (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep)) (StageKummer.level ℓ) := rfl

/-- The `L_*` of the bound canonical data is that of `C₀ ℓ` (PROVED, `rfl`). -/
theorem dataMθ_Lstar (ℓ : ℕ) (h δ : ℤ) :
    (C₀ ℓ).Lstar = ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).Lstar := rfl


/-- **Theorem 5.3 over the canonical data with `L_*` from `C₀` and `a_θ` bound by the stage
setups `Θ`** (PROVED): `restrictedConverseGenuine_of_leavesM` at the base data with the bound
theta coefficient; by `dataMθ_pre` and `dataMθ_final` its pre and final data are the bound data
on which the odd density lane states its results. -/
theorem restrictedConverseGenuine_of_leavesMθ (P : ZInQ.Contrib.CloudB3RC53.Prints)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (h9 : ∀ ℓ : ℕ, ZInQ.Contrib.CloudB3RC53.Adm ℓ → Even.EvenLowerBound (Ecurve ℓ) (C₀ ℓ))
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T (kSpecM P C₀ T)) :
    SelmerTwoPower.RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesM P hBFH hWN hW hR _ C₀ T h9 hTa L

end Pin

end ZInQ.Contrib.OneProof.MsFinalGlue
