import ZInQKernel.Contrib.OneProof.Ms2OddSide.SievedStage

/-!
# The odd density models at the actual stage with the prepared-filter factor

Manuscript `diophantine_zq.tex`, App F (tex 9638–9976) read at the actual theta stage whose
Schwartz function carries the fixed unit-squareclass conditions (tex 8563–8566, 9094–9098,
9477–9479).

For a faithful theta side `Φ`, a unit support `Sunit` and a stage `θ`:

* `sievedS Sunit hU ι st`, `sievedE Sunit hU ι st` (definitions): the actual finite stage and lift
  (`MsOddModel.actualS`, `actualE`) with the unit-squareclass factor `normSieve m Sunit`, and the
  good primes outside `Sunit`;
* `sievedTheta Φ Sunit` (definition): the theta side `Φ.theta` with the factor in every stage;
  every admissible row passes it, so its coefficient congruence is that of `Φ.theta`;
* `SievedPackage` (structure): the constituent package of App F (tex 9638–9976) stated for the
  sieved stage and lift (the fields of `MsOddModel.ConstituentPackage`);
* `sievedStageModel` (definition): a `StageModel` at the sieved theta side. The fields `hm`,
  `hH`, `zero`, `sieve`, `off`, `hζ`, `hphase` are PROVED; `hgood`, `hap`, `hbad` come from the
  statements about the actual stage (`hgood0`, `hap0`, `hbad0`) and the fact that the primes of
  `Sunit` divide the type modulus; `extend` comes from (O.7) at the extra indices
  (`MsOddModel.OddFilterCoeff`).
* `oddDensityModels_sieved` (PROVED): `OddDensityModels` from (F.5), the attained minimum on the
  odd filter, and eventually the statements above with a sieved package.

The unit-squareclass factor does not need the statement `UnitSieveAt` here: the vanishing off
the odd filter is a property of the sieved stage.
-/

noncomputable section

open scoped Classical
open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.TraceLimits ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.O12Theta ZInQ.Manuscript.RC.OddDensity
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.O12StageVal
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound MsOddModel
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose AtkinPin

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- The index `m` of every actual stage is `Φ.m` (PROVED). -/
theorem stage_m (θ : ℕ) : (Φ.stage θ).weights.m = Φ.m := by
  have h1 : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := (Φ.stage θ).m_eq
  have h2 : (Φ.m : ℤ) = -W.hstar := Φ.hm
  exact_mod_cast h1.trans h2.symm

/-- `0 < m` (PROVED, `m` is odd). -/
theorem m_pos : 0 < Φ.m := by
  have := (Φ.H 0).odd
  omega

variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)

section Generic

variable {O O' : Type} [CommRing O] [CommRing O'] {N M : ℕ} {hN : 0 < N} {m : ℤ}

include hU in
/-- The invariance of the norm sieve at the good primes of an actual stage outside `Sunit`
(PROVED). -/
theorem sieve_inv (ι : O →+* O') (st : O7Actual.StageAt O N M hN m) :
    ∀ p, (actualS ι st).Good p → ¬ (p ∈ Sunit) → ∀ k,
      normSieve st.weights.m Sunit (p ^ 2 * k) ↔ normSieve st.weights.m Sunit k :=
  fun p hp hpU k => normSieve_sq_mul_iff hU ((actualS ι st).good_prime p hp)
    ((actualS ι st).good_m p hp) hpU k

/-- **The sieved actual finite stage** (definition). -/
abbrev sievedS (ι : O →+* O') (st : O7Actual.StageAt O N M hN m) :
    AppF.ThetaStage (Odd.StageRing O' M) :=
  sieveAppStage (actualS ι st) (· ∈ Sunit) (normSieve st.weights.m Sunit) (sieve_inv Sunit hU ι st)

/-- **The sieved actual lift** (definition). -/
abbrev sievedE (ι : O →+* O') (st : O7Actual.StageAt O N M hN m) :
    ThetaCoeff.Lift (sievedS Sunit hU ι st) :=
  sieveLift (actualE ι st) (· ∈ Sunit) (normSieve st.weights.m Sunit) (sieve_inv Sunit hU ι st)

/-- **The constituent package at the sieved stage** (tex 9638–9976): the fields of
`MsOddModel.ConstituentPackage`, with `hexp` stated for the sieved stage and lift. -/
structure SievedPackage {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) (Wc θ : ℕ)
    (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)) : Type 1 where
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  [topK : TopologicalSpace X.K]
  [trK : IsTopologicalRing X.K]
  ι : O →+* X.O
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions (sievedE Sunit hU ι st) W.δo Wc 2 (fun n => D.oddAdmissible θ n))
    (U : Finset ℕ) (hu : Admissible (sievedS Sunit hU ι st) Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) →
      U.card + 1 ≤ Wc + 1 → ∀ n, A.coeff n (X.F U) = (sievedE Sunit hU ι st).FourierF Dv hu n
  avoid : Finset ℕ
  ops : GoodOperators (D.T₁ θ) avoid X.frob X.ρ X.Λ
  DF : ∀ U, DeterminantFourierData ops X.m (X.F U)
  hDF : ∀ U, (DF U).coeff = A.coeff
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia ZInQ.Manuscript.RC.PrintsArith.GalQ,
          ∀ g : ZInQ.Manuscript.RC.PrintsArith.GalQ, ∀ U' ⊆ U,
            tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  hcont : ContinuousOperators X.ρ X.Λ
  hmfrak : IsOpen ((X.m • (⊤ : Submodule X.O X.Λ) : Submodule X.O X.Λ) : Set X.Λ)

end Generic

/-- Every admissible row passes the norm sieve of the stage at `-h_* D` (PROVED). -/
theorem admissible_ratSieve {Sexcl : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit Sexcl) (θ : ℕ) (Dd : ℤ)
    (hD : (boundData s (StageKummer.level ℓ)).admissible θ Dd) :
    ratSieve (normSieve (Φ.stage θ).weights.m Sunit)
      (((-(boundData s (StageKummer.level ℓ)).hstar * Dd : ℤ)) : ℚ) := by
  change W.admissible θ Dd at hD
  rw [s.hstages.admissible_eq] at hD
  have hp := hD.1
  rw [hprepV] at hp
  obtain ⟨⟨hpos, -, hloc⟩, -⟩ := hp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  refine ⟨(Φ.stage θ).weights.m * n, ?_, ⟨n, rfl, fun q hq => hloc q hq, by simp⟩⟩
  have h' : ((Φ.stage θ).weights.m : ℚ) = -(W.hstar : ℚ) := by
    exact_mod_cast (Φ.stage θ).m_eq
  change (((Φ.stage θ).weights.m * n : ℕ) : ℚ) = (((-W.hstar * (n : ℤ) : ℤ)) : ℚ)
  push_cast
  rw [h']

/-- **The theta side with the prepared-filter factor** (definition). -/
def sievedTheta {Sexcl : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit Sexcl) :
    ThetaSide (boundData s (StageKummer.level ℓ)).toRCData Φ.Coeff :=
  sieveThetaSide Φ.theta (fun θ => ratSieve (normSieve (Φ.stage θ).weights.m Sunit))
    (admissible_ratSieve Φ Sunit hprepV)

attribute [instance] SievedPackage.czO SievedPackage.domO SievedPackage.czK
  SievedPackage.topK SievedPackage.trK

section GenericModel

variable {Sunit hU} {ℓ' : ℕ} {W' : WData ℓ'} (D : LabelData W') {O : Type} [CommRing O]
  (T : ThetaSide W'.toRCData O) {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  (st : O7Actual.StageAt O N (W'.Mθ θ) hN (-W'.hstar))

/-- **A stage model at the sieved theta side** (definition), for a theta side `T` whose stage at
`θ` has the theta series of the actual stage `st`. -/
def sievedStageModel (g : ℕ → ℚ → Prop)
    (hgT : ∀ θ Dd, W'.admissible θ Dd → g θ (((-W'.hstar * Dd : ℤ)) : ℚ))
    (hgθ : g θ = ratSieve (normSieve st.weights.m Sunit))
    (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x)
    (hm0 : 0 < st.weights.m) (Lg : ℤ → Prop)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ Lg d)
    (hleg : ∀ n : ℕ, ¬ Lg n → (2 : O) ^ W'.Mθ θ ∣ thetaCoeff (T.S θ) ((-W'.hstar * n : ℤ) : ℚ))
    (hT₁ : ∀ q ∈ Sunit, q ∣ (D.T₁ θ).m)
    (hgood0 : ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ st.weights.support)
    (hap0 : st.ap = apo ℓ')
    (hbad0 : ∀ p, p.Prime → p ∉ st.weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ' : ℤ))
    (hsupp : SupportVanish st)
    (hζ : ∀ n : ℕ, Squarefree n → W'.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (hext : OddFilterCoeff D T θ) (P : SievedPackage Sunit hU W' D Wc θ st) :
    StageModel W' D (sieveThetaSide T g hgT) Wc θ where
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
  avoid := P.avoid
  ops := P.ops
  DF := P.DF
  hDF := P.hDF
  hhecke := P.hhecke
  localData := P.localData
  unr := P.unr
  hcont := P.hcont
  hmfrak := P.hmfrak

end GenericModel

variable {Φ Sunit hU}

/-- **The odd density models from the sieved stage models** (PROVED). -/
theorem oddDensityModels_sieved {Sexcl : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit Sexcl)
    (D : LabelData (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      (boundData s (StageKummer.level ℓ)).stages (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      D.oddAdmissible) (boundData s (StageKummer.level ℓ)).δo)
    (hD : ∀ θ (d : ℤ), D.oddAdmissible θ d ↔
      positivePrepared Sunit d ∧ legendreSym (Φ.stage θ).ell d = 1)
    (hT₁ : ∀ θ, ∀ q ∈ Sunit, q ∣ (D.T₁ θ).m)
    (hgood0 : ∀ θ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ (Φ.stage θ).weights.support)
    (hap0 : ∀ θ, (Φ.stage θ).ap = apo ℓ)
    (hbad0 : ∀ θ p, p.Prime → p ∉ (Φ.stage θ).weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ))
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ),
      OddFilterCoeff D Φ.theta θ ∧
        Nonempty (SievedPackage Sunit hU (boundData s (StageKummer.level ℓ))
        D Wc θ (Φ.stage θ))) :
    OddDensityModels (boundData s (StageKummer.level ℓ)) D :=
  oddDensityModels_of_stageModels D (sievedTheta Φ Sunit hprepV) hM C hF5 hmin
    (fun Wc => (hdata Wc).mono fun θ ⟨hext, ⟨P⟩⟩ =>
      ⟨sievedStageModel D Φ.theta (Φ.stage θ) _ (admissible_ratSieve Φ Sunit hprepV) rfl
        (fun _ => rfl) (by rw [stage_m Φ θ]; exact m_pos Φ) _ (hD θ)
        (fun n hl => (mk_eq_zero_iff _ _).mp (stageCoeff_eq_zero_of_legendre Φ θ n hl))
        (hT₁ θ) (hgood0 θ) (hap0 θ) (hbad0 θ)
        (actualStages_supportVanish I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr)
          (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ)
        (rowTheta_hζ I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop
          Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ Φ.sel Φ.refs θ) hext P⟩)

end ZInQ.Manuscript.RC.Ms2OddSide
