import ZInQKernel.Contrib.OneProof.Ms2OddSide.SievedModel
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Assembly

/-!
# The corrected odd stage model at the actual stage with the unit-squareclass factor (lane T8)

Manuscript `diophantine_zq.tex`, the finite Schwartz function of the odd source (tex 8563–8566:
"Additional fixed unit-squareclass conditions multiply them by locally constant characteristic
functions. They are preserved by `x ↦ ux`, which multiplies the norm by `u²`"), the recurrence
(O.6) with an added sieve (tex 9094–9098), the support of the odd source (tex 9471–9489: the
coefficients vanish off the coefficient support; later stationary prime-selection tests do not
resieve the intrinsic odd source) and App F (tex 9638–9976).

The odd source of the manuscript is the actual theta stage whose Schwartz function carries the
fixed unit-squareclass conditions at the unit support `Sunit`. Its finite stage and lift are
`Ms2OddSide.sievedS`, `Ms2OddSide.sievedE` (the norm sieve `normSieve m Sunit`, which imposes
no coprimality at the primes of the companion `k`). This file states App F at that stage in the
corrected shape of the constituent package (`Ms2Constituents.OddPkg.OddPackage`: no global
good-operator family, openness of `N_U` within the budget):

* `SievedOddPackage` (definition, data): the fields of `OddPackage`, with `hexp` stated for the
  sieved stage and lift;
* `sievedOddStageModel` (definition): an `OddPkg.OddStageModel` at the sieved theta side. Every
  stage field (`hm`, `hH`, `zero`, `sieve`, `off`, `hζ`, `hphase`) is PROVED from the actual
  stage; `hgood`, `hap`, `hbad`, `extend` come from statements about the actual stage alone
  (`hgood0`, `hap0`, `hbad0`, `OddFilterCoeff`);
* `sieved_oddDensityModels` (PROVED): `OddDensityModels` at any coordinated label data from
  (F.5), the attained minimum on the intrinsic odd filter and, eventually on the ultrafilter
  for every cutoff, (O.7) at the extra indices and a sieved package.

No vanishing statement off the odd filter is asked of the actual stage: it is a property of the
sieved stage (`off`, PROVED).
-/

noncomputable section

open scoped Classical
open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12 ZInQ.Manuscript.RC.O12Theta
open ZInQ.Manuscript.RC.O12StageVal ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.OddDensity
open ZInQ.Manuscript.RC.MsOddModel ZInQ.Manuscript.RC.Ms2OddSide
open ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
open ZInQ.Manuscript.RC.Visibility
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Stages
open scoped MatrixGroups

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

/-! ## The corrected package at the sieved stage -/

section Package

variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime) {ℓ : ℕ} (W : WData ℓ)
  (D : LabelData W) {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N} (Wc θ : ℕ)
  (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))

/-- **The corrected constituent package at the sieved actual stage** (tex 9638–9976): the
fields of `OddPkg.OddPackage`, with `hexp` stated for the sieved stage and lift
(`sievedS`, `sievedE`). Kind: definition (data). -/
structure SievedOddPackage : Type 1 where
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  ι : O →+* X.O
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions (sievedE Sunit hU ι st) W.δo Wc 2 (fun n => D.oddAdmissible θ n))
    (U : Finset ℕ) (hu : Admissible (sievedS Sunit hU ι st) Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) →
      U.card + 1 ≤ Wc + 1 → ∀ n, A.coeff n (X.F U) = (sievedE Sunit hU ι st).FourierF Dv hu n
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  nOpen : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    IsOpen (X.N U : Set GalQ)

attribute [instance] SievedOddPackage.czO SievedOddPackage.domO SievedOddPackage.czK

end Package


/-! ## The sieved package from the constituent data of the sieved lift -/

section Coords

variable {Sunit : Finset ℕ} {hU : ∀ q ∈ Sunit, q.Prime} {ℓ : ℕ} {W : WData ℓ} {D : LabelData W}
  {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  {st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)}

variable (Sunit hU W D Wc θ st) in
/-- **The constituent inputs at the sieved actual stage** (tex 9618–9873): a coefficient ring
`Oc` with an inclusion `ι` of the character ring of the stage, the constituent data of `θ H_U`
for the sieved lift `sievedE Sunit hU ι st` (`OddPkg.OddCoordData`) and its local structure at
the added primes (`OddPkg.OddLocalData`); as `OddPkg.OddConstituentInputs` for the sieved lift.
Kind: definition (data). -/
structure SievedConstituentInputs : Type 1 where
  Oc : Type
  [ringO : CommRing Oc]
  [domO : IsDomain Oc]
  [czO : CharZero Oc]
  [topO : TopologicalSpace Oc]
  [trO : IsTopologicalRing Oc]
  ι : O →+* Oc
  coords : OddCoordData (D.T₁ θ) (sievedE Sunit hU ι st) W.δo Wc (fun n => D.oddAdmissible θ n)
  localData : OddLocalData coords

attribute [instance] SievedConstituentInputs.ringO SievedConstituentInputs.domO
  SievedConstituentInputs.czO SievedConstituentInputs.topO SievedConstituentInputs.trO

/-- **The sieved package from the constituent inputs of the sieved lift** (definition; every
field PROVED from the inputs, as `OddPkg.oddPackage_of_coords`: the two-fresh evenness of the
lift and the radical detection of the stage type character are PROVED). -/
def sievedOddPackage_of_coords (P : SievedConstituentInputs Sunit hU W D Wc θ st) :
    SievedOddPackage Sunit hU W D Wc θ st :=
  haveI : NeZero D.m₁ := ⟨D.m₁_pos.ne'⟩
  let h1 := openTypeKernel_stageChar D.m₁ (D.ℓ₀ θ)
  let h2 := isTypeChar_T₁ D θ
  let hrad := stageRadicals D θ
  { X := P.coords.model (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    czO := inferInstanceAs (CharZero P.Oc)
    domO := inferInstanceAs (IsDomain P.Oc)
    czK := P.coords.czK
    ι := P.ι
    hmax := P.coords.maximal
    A := P.coords.fourierData (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    hexp := P.coords.hexp (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    hhecke := P.coords.hhecke (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    localData := P.localData.localInput (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad
      (twoFreshEven _ _ _ _)
    unr := P.coords.unr (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    nOpen := P.coords.nOpen (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _) }

end Coords

/-! ## The corrected stage model at the sieved theta side -/

section Model

variable {Sunit : Finset ℕ} {hU : ∀ q ∈ Sunit, q.Prime} {ℓ : ℕ} {W : WData ℓ}
  (D : LabelData W) {O : Type} [CommRing O] (T : ThetaSide W.toRCData O) {N : ℕ} {hN : 0 < N}
  {Wc θ : ℕ} (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))

/-- **The corrected stage model at the sieved theta side** (definition), for a theta side `T`
whose stage at `θ` has the theta series of the actual stage `st`. The stage fields are PROVED
as in `Ms2OddSide.sievedStageModel`. -/
def sievedOddStageModel (g : ℕ → ℚ → Prop)
    (hgT : ∀ θ Dd, W.admissible θ Dd → g θ (((-W.hstar * Dd : ℤ)) : ℚ))
    (hgθ : g θ = ratSieve (normSieve st.weights.m Sunit))
    (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x)
    (hm0 : 0 < st.weights.m) (Lg : ℤ → Prop)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ Lg d)
    (hleg : ∀ n : ℕ, ¬ Lg n → (2 : O) ^ W.Mθ θ ∣ thetaCoeff (T.S θ) ((-W.hstar * n : ℤ) : ℚ))
    (hT₁ : ∀ q ∈ Sunit, q ∣ (D.T₁ θ).m)
    (hgood0 : ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ st.weights.support)
    (hap0 : st.ap = apo ℓ)
    (hbad0 : ∀ p, p.Prime → p ∉ st.weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ))
    (hsupp : SupportVanish st)
    (hζ : ∀ n : ℕ, Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (hext : OddFilterCoeff D T θ) (P : SievedOddPackage Sunit hU W D Wc θ st) :
    OddStageModel W D (sieveThetaSide T g hgT) Wc θ where
  X := P.X
  ι := P.ι
  S := sievedS Sunit hU P.ι st
  E := sievedE Sunit hU P.ι st
  hm := actualS_m P.ι st
  hH := fun x => by
    rw [sieveLift_H, sieveThetaSide_coeff, hgθ, hS, actualE_H]
    by_cases h : normSieve st.weights.m Sunit x
    · simp only [(ratSieve_natCast _ x).mpr h, h, ↓reduceIte]
    · simp only [mt (ratSieve_natCast _ x).mp h, h, ↓reduceIte, map_zero]
  hgood := fun p hp => by
    refine ⟨hgood0 p hp, fun hpU => ?_⟩
    obtain ⟨hpp, hcp⟩ := hp
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mp hcp (hT₁ p hpU)
  hap := hap0
  hbad := fun p hp => hbad0 p hp.1.1 hp.1.2
  zero := by
    rw [sieveLift_aθ]
    split_ifs
    · exact actualE_zero P.ι st
    · rfl
  sieve := fun p hp hng n hpn => by
    rw [sieveLift_aθ]
    by_cases hg : (actualS P.ι st).Good p
    · have hpU : p ∈ Sunit := by
        by_contra hpU
        exact hng ⟨hg, hpU⟩
      rw [show (actualS P.ι st).m = st.weights.m from rfl, normSieve_mul_iff hm0]
      have : ¬ PrepSieve Sunit ∅ n := fun h =>
        (h.1 p hpU).1 (Int.natCast_dvd_natCast.mpr hpn)
      simp only [this, ↓reduceIte]
    · split_ifs
      · exact sieve_of_supportVanish P.ι st hsupp p hp hg n hpn
      · rfl
  off := fun n hn ho => by
    rw [sieveAppStage_aθ, show (actualS P.ι st).m = st.weights.m from rfl,
      normSieve_mul_iff hm0]
    by_cases hs : PrepSieve Sunit ∅ n
    · simp only [hs, ↓reduceIte]
      have hpp : positivePrepared Sunit (n : ℤ) :=
        ⟨by exact_mod_cast Nat.pos_of_ne_zero (Squarefree.ne_zero hn),
          Int.squarefree_natCast.mpr hn, hs.1⟩
      rw [hD] at ho
      obtain ⟨c, hc⟩ := hleg n fun hl => ho ⟨hpp, hl⟩
      rw [← (actualE P.ι st).aθ_reduce, actualE_aθ_hstar P.ι T st hS, hc, map_mul, map_pow,
        map_ofNat, ThetaCoeff.stageReduction, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · simp only [hs, ↓reduceIte]
  hζ := hζ
  extend := fun n hn ho hw => by
    obtain ⟨ζ, hζ', he⟩ := extend_of_oddFilterCoeff D P.ι T st hS hext n hn ho hw
    refine ⟨ζ, hζ', ?_⟩
    rw [sieveAppStage_aθ, show (actualS P.ι st).m = st.weights.m from rfl,
      normSieve_mul_iff hm0]
    have hs : PrepSieve Sunit ∅ n := ⟨((hD n).mp ho).1.2.2, by simp⟩
    simp only [hs, ↓reduceIte]
    exact he
  hphase := fun p hp => actualE_phase P.ι st p (hgood0 p hp)
  hmax := P.hmax
  A := P.A
  hexp := P.hexp
  hhecke := P.hhecke
  localData := P.localData
  unr := P.unr
  nOpen := P.nOpen

end Model


/-! ## The unit-squareclass statement on the sieved stage -/

section UnitSieve

variable {Sunit : Finset ℕ} {hU : ∀ q ∈ Sunit, q.Prime} {O O' : Type} [CommRing O] [CommRing O']
  {N M : ℕ} {hN : 0 < N} {m : ℤ}

/-- **The unit-squareclass statement holds on the sieved stage** (PROVED; tex 8563–8566): at a
squarefree index outside `positivePrepared Sunit`, the coefficient of the sieved finite stage
vanishes. This is the analogue of `Ms2OddSide.UnitSieveAt` for the stage whose Schwartz function
carries the factor; no Legendre condition is needed. -/
theorem sievedS_aθ_eq_zero (ι : O →+* O') (st : O7Actual.StageAt O N M hN m)
    (hm0 : 0 < st.weights.m) (n : ℕ) (hn : Squarefree n)
    (hp : ¬ positivePrepared Sunit (n : ℤ)) : (sievedS Sunit hU ι st).aθ n = 0 := by
  rw [sieveAppStage_aθ, show (actualS ι st).m = st.weights.m from rfl, normSieve_mul_iff hm0]
  have hs : ¬ PrepSieve Sunit ∅ n := fun hs => hp
    ⟨by exact_mod_cast Nat.pos_of_ne_zero (Squarefree.ne_zero hn),
      Int.squarefree_natCast.mpr hn, hs.1⟩
  simp only [hs, ↓reduceIte]

end UnitSieve

/-! ## The odd density models at coordinated label data -/

section Density

/-- **Every admissible row passes the unit-squareclass norm sieve** (PROVED), for coordinated
inputs `I` of the datum (`prepared = preparedSeparated Sunit S`) and any stage index `m = -h_*`. -/
theorem admissible_normSieve {ℓ : ℕ} {W : WData ℓ} (I : AddressLeaf.CoordInputs W) {m : ℕ}
    (hm : (m : ℤ) = -W.hstar) (θ : ℕ) (Dd : ℤ) (hD : W.admissible θ Dd) :
    ratSieve (normSieve m I.Sunit) (((-W.hstar * Dd : ℤ)) : ℚ) := by
  rw [I.stages.admissible_eq] at hD
  have hp := hD.1
  rw [I.prepared_eq] at hp
  obtain ⟨⟨hpos, -, hloc⟩, -⟩ := hp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  refine ⟨m * n, ?_, ⟨n, rfl, fun q hq => hloc q hq, by simp⟩⟩
  have h' : (m : ℚ) = -(W.hstar : ℚ) := by exact_mod_cast hm
  push_cast
  rw [h']

/-- **The odd density models through the sieved actual stages** (PROVED), at the label data of
any coordinated inputs `I`, for a theta side `T` whose stages have the theta series of actual
stages `st θ` of index `m = -h_*`: from (F.5) and the attained minimum on the intrinsic odd
filter, and eventually on the ultrafilter for every cutoff, the statements about the actual
stage (`hgood0`, `hap0`, `hbad0`, `SupportVanish`, the Legendre vanishing, the phases), (O.7) at
the extra indices, and a sieved package. -/
theorem sieved_oddDensityModels {ℓ : ℕ} {W : WData ℓ} (I : AddressLeaf.CoordInputs W)
    {O : Type} [CommRing O] (T : ThetaSide W.toRCData O) {N : ℕ} {hN : 0 < N}
    (st : ∀ θ, O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)) {m : ℕ} (hm : (m : ℤ) = -W.hstar)
    (hmpos : 0 < m) (hstm : ∀ θ, (st θ).weights.m = m)
    (hS : ∀ θ x, thetaCoeff (T.S θ) x = thetaCoeff (st θ).visibility x)
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), I.labelData.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) I.labelData.oddAdmissible) W.δo)
    (hleg : ∀ θ (n : ℕ), ¬ stageTest I.q θ n →
      (2 : O) ^ W.Mθ θ ∣ thetaCoeff (T.S θ) ((-W.hstar * n : ℤ) : ℚ))
    (hgood0 : ∀ θ p, (I.labelData.T₁ θ).Good p → p.Prime ∧ p ∉ (st θ).weights.support)
    (hap0 : ∀ θ, (st θ).ap = apo ℓ)
    (hbad0 : ∀ θ p, p.Prime → p ∉ (st θ).weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ))
    (hsupp : ∀ θ, SupportVanish (st θ))
    (hζ : ∀ θ (n : ℕ), Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ),
      OddFilterCoeff I.labelData T θ ∧
        Nonempty (SievedOddPackage I.Sunit I.Sunit_prime W I.labelData Wc θ (st θ))) :
    OddDensityModels W I.labelData :=
  oddDensityModels_of_oddStageModels I.labelData
    (sieveThetaSide T (fun _ => ratSieve (normSieve m I.Sunit)) (admissible_normSieve I hm))
    hM C hF5 hmin fun Wc => (hdata Wc).mono fun θ ⟨hext, ⟨P⟩⟩ =>
      ⟨sievedOddStageModel I.labelData T (st θ) (fun _ => ratSieve (normSieve m I.Sunit))
        (admissible_normSieve I hm) (by rw [hstm θ]) (hS θ) (by rw [hstm θ]; exact hmpos)
        (stageTest I.q θ) (fun _ => Iff.rfl) (hleg θ)
        (fun q hq => by
          rw [AddressGenuine.LabelData.T₁_m]
          exact dvd_mul_of_dvd_left (AddressLeaf.dvd_modOf_of_mem hq) _)
        (hgood0 θ) (hap0 θ) (hbad0 θ) (hsupp θ) (hζ θ) hext P⟩

end Density

end ZInQ.Contrib.OneProof.Ms3OddAppF
