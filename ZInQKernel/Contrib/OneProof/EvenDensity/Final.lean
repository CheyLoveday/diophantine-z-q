import ZInQKernel.Contrib.OneProof.EvenDensity.Assembly
import ZInQKernel.Contrib.OneProof.EvenDensity.TwoFresh

/-!
# The even density models from the finest explicit inputs

The refinement of `evenDensityModels_of_packages` in which the ELLIOT fields `det_orbit`,
`two_fresh` and the good Hecke formula of the Fourier data are no longer inputs: they follow from
the Hecke laws and the determinant at Frobenius elements (`PreCore.det_orbit_of_hecke`,
`PreCore.two_fresh_of_hecke`, `PreCore.formwiseHecke_of_hecke`), the evenness of the theta
coefficients of the divided transported source at two fresh primes being PROVED
(`evenHOf_two_fresh`).

The inputs at one budget are split in two stages, because the local structure at the added primes
is stated on the constituent model built from the first stage:

* `EvenCoords`: the constituent data with finite fields (`PreCore`), the coefficient place, the
  Fourier coordinates covering the expansion, the identification of the forms with `θ H_U`, the
  Hecke laws and the determinant at Frobenius elements, and the closedness of the vanishing
  sets;
* `EvenLocal`: the local structure at the added primes on the model of the first stage.

`evenDensityModels_of_coords` gives `EvenDensityModels W D (RevGen S G.r)` from them.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]

section Coords

variable (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F)
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

/-- **The first stage of the inputs at one budget** (kinds: `pre` as in `PreCore`; `ι`, `index`,
`coeff`, `expand_coeff`, `index_surj`, `integral_inclusion`, `decode`, `read_at_one` are the data
of the construction, tex 9638–9668, 9686–9695; `forms` the definition of the forms `F_U = θ H_U`,
tex 9672; `hecke` PRINT (Carayol, Théorème A, trace of Frobenius) and GLUE (the coefficient formula
of `T_q`); `det` PRINT (Carayol, determinant of Frobenius) and ELLIOT (the unary correction,
tex 9719–9727); `closedD`, `closedT`, `closed` GLUE (continuity on the finite module, tex
9663–9668)). -/
structure EvenCoords (B : ℕ) where
  pre : PreCore D.T₂ B (typChar D.m₂)
  charZero : CharZero pre.K
  maximal : pre.m.IsMaximal
  ι : V.complexIntegers →+* pre.O
  index : PosIndex → pre.C
  index_surj : ∀ c, ∃ n, index n = c
  coeff : ℕ → pre.Λ →ₗ[pre.O] pre.O
  expand_coeff : ∀ (v : pre.Λ) (n : PosIndex), pre.expand v (index n) = coeff n v
  integral_inclusion : Function.Injective (algebraMap pre.O pre.K)
  decode : (pre.O ⧸ pre.m) →+ ZMod 2
  decode_one : decode 1 = 1
  read_at_one : ∀ U (v : pre.Λ), pre.read U (redExpOf pre.m pre.expand v) =
    decode (Ideal.Quotient.mk pre.m (coeff 1 v))
  i : Fin 2
  forms : ∀ U : Finset ℕ, (∀ p ∈ U, D.T₂.Good p) → U.card + 1 ≤ B → ∀ n, n ≠ 0 →
    coeff n (pre.F U) = ThetaCoeff.timesTheta (evenHOf (mappedHyp D G V H hS hlow ι) i U) n
  hecke : pre.HeckeAtFrobenius coeff
  det : pre.DetAtFrobenius coeff
  closedD : ∀ (U : Finset ℕ) (n : ℕ) (v : PrintsArith.GalQ),
    IsClosed {u : PrintsArith.GalQ | coeff n (pre.tL v (pre.dL u (pre.F U) - pre.F U)) ∈ pre.m}
  closedT : ∀ (U : Finset ℕ) (n : ℕ) (g : PrintsArith.GalQ),
    IsClosed {v : PrintsArith.GalQ | coeff n (pre.tL v (pre.dL g (pre.F U) - pre.F U)) ∈ pre.m}
  closed : ∀ (U : Finset ℕ) (n : ℕ),
    IsClosed {x : PrintsArith.GalQ × PrintsArith.GalQ |
      coeff n (pre.tL x.1 (pre.tL x.2 (pre.F U))) ∈ pre.m}

variable {D G V H hS hlow}

namespace EvenCoords

variable {B : ℕ} (P : EvenCoords D G V H hS hlow B)

/-- The core of the first stage, with `det_orbit` and `two_fresh` from the Hecke laws
(PROVED). -/
def core : ConstituentCore D.T₂ B (typChar D.m₂) where
  toPreCore := P.pre
  det_orbit := P.pre.det_orbit_of_hecke P.coeff P.index P.index_surj P.expand_coeff P.hecke P.det
    P.closedD P.closedT
  two_fresh := by
    let _ : CharZero P.pre.K := P.charZero
    exact P.pre.two_fresh_of_hecke P.coeff P.index P.index_surj P.expand_coeff
      (fun U => evenHOf (mappedHyp D G V H hS hlow P.ι) P.i U) P.forms
      (fun U hU _ _ _ _ hn hq hr hqr hqn hrn hqU hrU =>
        evenHOf_two_fresh (K := P.pre.K) P.integral_inclusion _ P.i hU hn hq hr hqr hqn hrn
          hqU hrU) P.hecke P.closed

/-- The constituent model of the first stage. -/
abbrev model : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂) :=
  P.core.toModel (RevGen S G.r) (apk W) (evenRadicals D)

/-- The Fourier data of the first stage. -/
def A : FourierData P.model where
  index := P.index
  coeff := P.coeff
  expand_coeff := P.expand_coeff
  integral_inclusion := P.integral_inclusion
  decode := P.decode
  decode_one := P.decode_one
  read_at_one := P.read_at_one

/-- **The good Hecke formula of the Fourier data** (PROVED from the Hecke laws). -/
theorem formwiseHecke : P.A.FormwiseHecke :=
  P.pre.formwiseHecke_of_hecke P.coeff P.hecke

/-- The first stage gives a package of `Assembly.lean`, once the local structure is supplied
(PROVED, definition). -/
def toPackage (hloc : LocalInput P.A) : EvenModelPackage D G V H hS hlow B where
  core := P.core
  charZero := P.charZero
  maximal := P.maximal
  ι := P.ι
  A := P.A
  hecke := P.formwiseHecke
  i := P.i
  forms := P.forms
  localData := hloc

end EvenCoords

/-- **The second stage: the local structure at the added primes** (tex 9799–9873, the
characteristic-zero (O.12) with the ramified eigenlines; PRINT: Casselman, Theorem 1, and
Carayol, Théorème A, `Leaves.CarayolThmARamifiedLine`; on Eisenstein blocks the character-pair
calculation, tex 9862–9864). -/
structure EvenLocal {B : ℕ} (P : EvenCoords D G V H hS hlow B) : Prop where
  localData : LocalInput P.A

/-- **`EvenDensityModels` from the finest explicit inputs** (PROVED). Inputs: the label support,
the lower bound `hlow`, the order provenance `hG`, a place `V` with the phases (`H`), and at
every budget the two stages `EvenCoords` and `EvenLocal`. -/
theorem evenDensityModels_of_coords (hG : PhaseOrigin G.P)
    (P : ∀ B, ∃ Q : EvenCoords D G V H hS hlow B, EvenLocal Q) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_packages hG fun B =>
    (Classical.choose (P B)).toPackage (Classical.choose_spec (P B)).localData

end Coords

/-- **`EvenDensityModels` from the finest explicit inputs, with the lower bound from the old
unit and the place chosen by `common_phase_scalars`** (PROVED). -/
theorem evenDensityModels_of_coords_oldUnit (D : LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S) {S₀ B₀ : Finset ℕ} {D₀ : ℕ}
    (O : KSplitOldUnit.OldSource L S₀ B₀ D₀)
    (hS₀ : S₀ ⊆ S) (hB₀ : B₀ ⊆ S) (hkS : W.kfin.natAbs.primeFactors ⊆ S)
    (hunit : KSplitOldUnit.CompanionOldUnit O W.kfin) (hG : PhaseOrigin G.P)
    (P : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V) (B : ℕ),
      ∃ Q : EvenCoords D G V H hS
        (KSplitOldUnit.transported_lower_of_companion_old_unit O G hS₀ hB₀ hkS hunit) B,
        EvenLocal Q) :
    EvenDensityModels W D (RevGen S G.r) := by
  obtain ⟨e, V, H, -⟩ := common_phase_scalars hG hG
  exact evenDensityModels_of_coords hG (P e V H)

end ZInQ.Manuscript.RC.EvenDensity
