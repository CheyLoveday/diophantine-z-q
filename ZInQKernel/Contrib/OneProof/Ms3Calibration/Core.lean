import ZInQKernel.Contrib.OneProof.Ms3Calibration.FrobTie
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Primitive
import ZInQKernel.Contrib.OneProof.Ms3Calibration.CentralRoute

/-!
# Calibration: the per-address model `Cal2ModelCore` from the genuine data

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141),
Definition `ex:arith-coordinate` (tex 3877–3892) and the determinant bookkeeping (tex 4041–4080).

The final theorem's input `hmod : cal2ModelLeafCore …` asks, at every address of a final family
with analytic ranks `(1, 0)`, for a `Cal2ModelCore`. This file builds it from

* the package's genuine moving prime: `imov = c_E + 1` (`exists_moving_index`, tex 4073–4074),
  the moving prime `r = Ψ.r imov`, its trace `a_r` and sign `χ_h(r)` with `MovingPrimeData` from
  the package (`movingFields_pkg`, from `PackagePresentations` and `PackageMovingTraceBound`);
* the genuine Kummer data `G = genuineKummerDataAt` (file `Setup`: the places above `6hℓ`, the
  tree's `√h ∈ K_S`, full `2`-power torsion, all PROVED) and `hS` (PROVED);
* the local blocks over the places above `6hℓr` (`kummerSupport … r`), built by
  `leafBlockFields` (the integral Frobenius is the Tate-module Frobenius of the Frobenius lift, so
  the Frobenius ties `hFrGal`, `hFrGal'` are PROVED there), with `hSG`, `hSmov` PROVED;
* `ℬ`'s orders `shaB`, `tB` (file `Torsion`: the genuine orders of the product), `hsB` PROVED from
  finiteness of `Ш`, `hgB` PROVED from the isolated uniform torsion bound with `G₀ = 2c`;
* inputs that belong to other lanes or are isolated (each a field of `Ms3AddressInputs`, see the
  field docstrings there): the Milne I.7.3 data, `H`, `arith`, `link`, `pt`, the two-term
  models, the presentations and the places.

Results:

* `Ms3Places`, `Ms3Places.toLocalPlaces` (definitions): the split places above the moving prime
  and the active places above the primes of `h`, as local places over `kummerSupport … r`.
* `Ms3AddressInputs` (structure, data): the remaining per-address inputs.
* **`Ms3AddressInputs.toCore`** (definition): the `Cal2ModelCore`.
* **`cal2ModelLeafCore_of_ms3`** (PROVED): the final theorem's `hmod` from the global constants
  (`B`, `vL ≥ 0`, the uniform torsion bound) and `Ms3AddressInputs` at every address.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  localTateMatrix MovingPrimeData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes Places)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations
  CentralQuotientPresentation FrobeniusTateTracePrint TateInertiaTrivialPrint leafBlockFields
  LeafBlockFields)

attribute [local instance] Nat.fact_prime_two

/-! ### The places of the local blocks -/

/-- **The places of the local blocks** (tex 4062–4078): two distinct places of `K` above the split
moving prime `r`, and the `2ω(h)` places above the primes of `h` (each split in `K`), injectively
enumerated. Kind: definition (data). -/
structure Ms3Places (K : Type) [Field K] [NumberField K] (h : ℤ) (r ω : ℕ) : Type where
  /-- the first place above the moving prime -/
  wmov : HeightOneSpectrum (𝓞 K)
  /-- the second place above the moving prime -/
  wmov' : HeightOneSpectrum (𝓞 K)
  hwmov : ((r : ℕ) : 𝓞 K) ∈ wmov.asIdeal
  hwmov' : ((r : ℕ) : 𝓞 K) ∈ wmov'.asIdeal
  hwne : wmov ≠ wmov'
  /-- the active places -/
  act : Fin (2 * ω) → HeightOneSpectrum (𝓞 K)
  hact_inj : Function.Injective act
  hact_above : ∀ a, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ h ∧ ((p : ℕ) : 𝓞 K) ∈ (act a).asIdeal

variable {K : Type} [Field K] [NumberField K]

/-- **The local places over the places above `6 h ℓ r`**: the curve `E_ℓ`, the tree's `√h ∈ K_S`
and the full `2`-power torsion (file `Setup`). Definition. -/
def Ms3Places.toLocalPlaces {h : ℤ} {r ω : ℕ} (pl : Ms3Places K h r ω) (ℓ : ℕ)
    [(Ecurve ℓ).IsElliptic] (h0 : h ≠ 0) : LocalPlaces K (Ecurve ℓ) h r ω where
  S := kummerSupport K h ℓ r
  W := (Ecurve ℓ).baseChange K
  hW := rfl
  s := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := r) h0).choose
  hs := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := r) h0).choose_spec.1
  hs0 := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := r) h0).choose_spec.2
  hFull := fullTorsion_kummerSupport ℓ
  wmov := ⟨pl.wmov, mem_kummerSupport_of_dvd (a := r) ⟨6 * h * ℓ, by ring⟩ (by exact_mod_cast
      pl.hwmov)⟩
  wmov' := ⟨pl.wmov', mem_kummerSupport_of_dvd (a := r) ⟨6 * h * ℓ, by ring⟩
    (by exact_mod_cast pl.hwmov')⟩
  act := fun a => ⟨pl.act a, by
    obtain ⟨p, -, hp, hpv⟩ := pl.hact_above a
    obtain ⟨c, hc⟩ := hp
    exact mem_kummerSupport_of_dvd (a := p) ⟨6 * c * ℓ * r, by rw [hc]; ring⟩
      (by exact_mod_cast hpv)⟩
  hwmov := pl.hwmov
  hwmov' := pl.hwmov'
  hwne := fun e => pl.hwne (congrArg Subtype.val e)
  hact_inj := fun a b e => pl.hact_inj (congrArg Subtype.val e)
  hact_above := pl.hact_above

/-! ### The per-address inputs -/

/-- **The address parameter `h_x = ∏ q*^{λ_q(x)}` is nonzero** (tex 2678–2680). PROVED. -/
theorem fam_h_ne_zero {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k) (x : Addr F.b) :
    F.h x ≠ 0 := by
  unfold Family.h
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  apply pow_ne_zero
  unfold qstar
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (hF q hq).1.ne_zero)

/-- **`Ш[2^∞]` is finite at analytic rank at most one** (Kolyvagin, through the print bundle,
with modularity from BCDT). PROVED from the prints. -/
theorem finite_shaTwo_of_prints (Pr : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℤ} (hd : d ≠ 0) {r : ℕ}
    (hr : r ≤ 1) (hA : AnalyticRank (Etw ℓ d) r) :
    Finite (AddCommGroup.primaryComponent (sha (Etw ℓ d)) 2) := by
  have hE : (Etw ℓ d).IsElliptic := ZInQ.Manuscript.RC.Wiring.ellA_of hℓ hd
  have hS := (Pr.kolyvagin (Etw ℓ d) hE (Pr.bcdt (Etw ℓ d) hE) r hr hA).2
  exact Finite.of_injective _ Subtype.val_injective

/-- `h_x k ≠ 0` (`k < 0` by the companion facts). PROVED. -/
theorem hxk_ne_zero {ℓ : ℕ} {W : WData ℓ} (hc : CompanionFacts W.toRCData) {Co Ce : ℤ}
    {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    F.h x * W.toRCData.kfin ≠ 0 :=
  mul_ne_zero (fam_h_ne_zero hF.1 x) (ne_of_lt hc.neg)

/-- **`2` is not in a place above an odd prime.** PROVED. -/
theorem two_not_mem_of_odd {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hv : ((r : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hg : ((Nat.gcd 2 r : ℕ) : ℤ) = 2 * Nat.gcdA 2 r + r * Nat.gcdB 2 r := Nat.gcd_eq_gcd_ab 2 r
  rw [hcop, Nat.cast_one] at hg
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have e : (1 : 𝓞 K) = 2 * ((Nat.gcdA 2 r : ℤ) : 𝓞 K) + ((r : ℕ) : 𝓞 K) * ((Nat.gcdB 2 r : ℤ) :
        𝓞 K) := by
      have := congrArg (fun z : ℤ => (z : 𝓞 K)) hg
      push_cast at this
      exact this
    rw [e]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ h2) (v.asIdeal.mul_mem_right _ hv)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- **`2` is not in a place above the moving prime** (`r ∤ 6hℓ`, so `r ≠ 2`). PROVED. -/
theorem two_not_mem_of_moving {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {hZ : ℤ} {r : ℕ}
    {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : ((r : ℕ) : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∉ v.asIdeal := by
  refine two_not_mem_of_odd M.hprime (fun h => M.hgood ?_) hv
  subst h
  exact ⟨3 * hZ * ℓ, by ring⟩

/-- **A prime dividing `h_x` is odd** (the primes of a final family are odd, tex 2678–2680).
PROVED. -/
theorem prime_dvd_fam_h_ne_two {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ F.h x) : p ≠ 2 := by
  intro h2
  subst h2
  unfold Family.h at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp) _).mp hd
  have hdq' : (2 : ℤ) ∣ qstar q := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdq
  unfold qstar at hdq'
  have hq2 : (2 : ℤ) ∣ (q : ℤ) := by
    rcases (Int.prime_two.dvd_or_dvd hdq') with h | h
    · exact absurd (Int.prime_two.dvd_of_dvd_pow h) (by decide)
    · exact h
  have hqp := (hF q hq).1
  have : 2 ∣ q := by exact_mod_cast hq2
  exact (hF q hq).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp this).symm

/-- **All of `E_ℓ[2]` is rational over `K`** (`E_ℓ = y² = x(x − ℓ)(x + 3ℓ)`; the tree's
`card_two_torsion_ecurve`). PROVED. -/
theorem card_two_torsion_K (ℓ : ℕ) (hℓ : 0 < ℓ) (K : Type) [Field K] [NumberField K]
    (d : DecidableEq K) :
    letI := d
    Nat.card (AddSubgroup.torsionBy ((Ecurve ℓ).baseChange K).toAffine.Point (2 : ℤ)) = 4 := by
  let _ := d
  have h := ZInQ.Contrib.OneProof.GenuineSelmerB.card_two_torsion_ecurve (ℓ' := ℓ) (by omega) K
  have e : (((Ecurve ℓ).baseChange K).baseChange K) = (Ecurve ℓ).baseChange K := by
    simp [WeierstrassCurve.baseChange]
  rw [e] at h
  simpa using h

/-- **An arithmetic Frobenius lift** at a place: a preimage of the Frobenius of the unramified
quotient (the tree's `urRes_surjective`). Definition. -/
def frobLift (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Gloc K v :=
  (ZInQ.Manuscript.RC.SelmerComplex.urRes_surjective K v (frobElt (eUr K v))).choose

theorem frobLift_spec (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    urRes K v (frobLift K v) = frobElt (eUr K v) :=
  (ZInQ.Manuscript.RC.SelmerComplex.urRes_surjective K v (frobElt (eUr K v))).choose_spec

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The genuine Kummer data at the address (places above `6 h_x ℓ`). Definition. -/
abbrev addrG (W : WData ℓ) (hℓ : 0 < ℓ) {F : Family} (x : Addr F.b) (hx0 : F.h x ≠ 0) :
    GenuineKummerData (QuadraticField W.toRCData.kfin) (Ecurve ℓ) (F.h x) :=
  genuineKummerDataAt ℓ (F.h x) 1 hℓ hx0 one_ne_zero

/-- **The per-address inputs of the calibration model** (tex 3987–4141), over the genuine Kummer
data `addrG` and the package's moving prime at `imov = c_E + 1`. Each field is an input of another
lane, a printed leaf, or an isolated gap. Kind: definition (data). -/
structure Ms3AddressInputs (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) (hℓ : 0 < ℓ)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1 where
  /-- Milne ADT I.7.3 data (printed, other lane): `|Ш(𝒜)[2^∞]|`, `|𝒜(ℚ)_tors[2^∞]|` -/
  shaA : ℕ
  tA : ℕ
  shaA_ne : shaA ≠ 0
  tA_ne : tA ≠ 0
  aPull : ℤ
  bPull : ℤ
  hab : aPull * bPull = 4
  gam : ℕ
  kap : ℕ
  hgam : 1 ≤ gam ∧ gam ≤ 4
  hkap : 1 ≤ kap ∧ kap ≤ 4
  /-- Milne's identity, with `ℬ`'s orders the genuine ones (`Torsion.shaB`, `Torsion.tB`) -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
      (QuadraticField W.toRCData.kfin)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin) tA tA
      (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin) (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ (F.h x : ℚ) p)
      gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (F.h x : ℚ) (W.toRCData.kfin : ℚ) gB) 1
      ((rhoG aPull gam kap : ℚ) : ℝ)
  /-- the Kummer two-term model (Definition `ex:arith-coordinate`, tex 3877–3892) -/
  nK : ℕ
  DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])
  zK : Fin nK → PowerSeries ℚ_[2]
  wK : Fin nK → PowerSeries ℚ_[2]
  uK : PowerSeries ℚ_[2]
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  hadj : DK.adjugate ≠ 0
  /-- the quotient block at the moving and active places, indexed by the local quotients -/
  DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x)))
    ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2])
  /-- the cohomology shape of `C_K` (interface lane) -/
  H : CalibrationCohomologyShape (compactCentralComplex (addrG W hℓ x (fam_h_ne_zero hF.1 x)))
  /-- the point data, with `j = j_rc(h_x, k)` (isolated) -/
  pt : CentralPointData (addrG W hℓ x (fam_h_ne_zero hF.1 x))
    (hdiv_of_support (addrG W hℓ x (fam_h_ne_zero hF.1 x)) 
      (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
        (fam_h_ne_zero hF.1 x) one_ne_zero))
    (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  /-- the central Kummer comparison (Lemma 8.8; Lemma 8.8 lane) -/
  link : ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
    central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf (addrG W hℓ x (fam_h_ne_zero
        hF.1 x))
      (hfinite_of_genuine B (addrG W hℓ x (fam_h_ne_zero hF.1 x))) H
      (centralClassFunctional (bookDuality (addrG W hℓ x (fam_h_ne_zero hF.1 x))
        (hfinite_of_genuine B (addrG W hℓ x (fam_h_ne_zero hF.1 x))) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
        (h2_of_genuine (addrG W hℓ x (fam_h_ne_zero hF.1 x)))) pt
        (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
          (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.1))).coord
  /-- the genuine orders (interface lane) -/
  arith : DiskArith (addrG W hℓ x (fam_h_ne_zero hF.1 x)) tA shaA
  /-- the places of the local blocks -/
  pl : Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
    (omega (F.h x))
  /-- the unramified local computation at the two moving places (PRINT, UNREAD; Milne ADT I.2.6,
  I.3.8; Serre, Local Fields XIII §1) -/
  hU : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1)
  hU' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1)
  /-- the local computation at the active places (PRINT, UNREAD; Milne ADT I.2.3, I.2.8, I.3.4;
  Edixhoven 1992, Thm 5.3, Rem. 5.4.1) -/
  hA : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ (i : ℕ) (a : Fin (2 * omega (F.h x))), ActiveQuotientPrint P.W i
      (centralChar i P.s P.hs P.hs0) (P.act a) P.s P.hs P.hs0 (P.hFull i)
      (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 (P.act a).1)
  /-- local side conditions at the moving places (GLUE): good reduction of the local twist, and
  the Frobenius lifts are arithmetic Frobenius elements -/
  hgood : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov.1)
  hgood' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov'.1)
  hσ : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1) ((pkg.fam
      Co Ce F hF).Ψ.r (cE + 1))
  hσ' : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  /-- local side conditions at the active places (GLUE) -/
  hgooda : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion (QuadraticField
        W.toRCData.kfin)))
  hval : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, ∃ hO : 𝓞 (QuadraticField W.toRCData.kfin),
    algebraMap (𝓞 (QuadraticField W.toRCData.kfin)) (QuadraticField W.toRCData.kfin) hO =
      ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2
  /-- the Tate-model identification (GLUE, isolated in file `FrobTie`) -/
  hId : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    TateModelIdentification (Ecurve ℓ) (QuadraticField W.toRCData.kfin) P.S P.W P.hFull
  /-- `D_W(0)` presents the sum of the genuine local degree-two groups (isolated) -/
  hpres : CentralQuotientPresentation (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) DW

/-- **The per-address inputs with the `Λ`-level primitive model** (the form the final theorem
`restrictedConverseGenuine_of_leavesMS2` reads; manuscript scope: only its central specialization
is supplied, tex 3486–3494; only that is consumed, file `Primitive`). Kind: definition (data). -/
structure Ms3AddressInputsL (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) (hℓ : 0 < ℓ)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1
    extends Ms3AddressInputs pkg B hc vL cE hN hT hPr hℓ hF x where
  /-- the primitive two-term model over the Kummer model (manuscript scope: only its central
  specialization is supplied, tex 3486–3488; only that is consumed, file `Primitive`) -/
  X : Matrix (Fin nK) ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2])
  zP : Fin nK ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) → PowerSeries ℚ_[2]
  wP : Fin nK ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) → PowerSeries ℚ_[2]
  hz : ∀ i, zP (Sum.inl i) = zK i
  hw : ∀ i, wP (Sum.inl i) = wK i
  hP : ∀ u : PowerSeries ℚ_[2], IsTExpansion (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG u →
    CommonCoordinate.IsCoordOn (fromBlocks DK X 0 DW) zP wP u

/-- **The per-address inputs with the central primitive model** (tex 3486–3494, 4041–4080: the
specialization `t = 0` of the primitive model, which is what the manuscript supplies and all that
its consumer reads; the form `restrictedConverseGenuine_of_leavesMS3` reads). Kind: definition
(data). -/
structure Ms3AddressInputsC (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) (hℓ : 0 < ℓ)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1
    extends Ms3AddressInputs pkg B hc vL cE hN hT hPr hℓ hF x where
  /-- the central primitive model at every `t`-expansion of the package's primitive coordinate -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG u →
    CentralPrimitiveModelAt DK zK wK DW u

namespace Ms3AddressInputs

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps} {hc : CompanionFacts W.toRCData}
  {vL : ℤ} {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {hℓ : 0 < ℓ}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}

/-- The moving prime data at `imov = c_E + 1`, from the package (`movingFields_pkg`). PROVED. -/
theorem moving (_I : Ms3AddressInputs pkg B hc vL cE hN hT hPr hℓ hF x) :
    MovingPrimeData ℓ (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
      (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x)) :=
  (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1

/-- The presentations of the central local quotients with the Frobenius tie
(`localPresentations_genuine_of_inertia`). Definition. -/
def presOf (I : Ms3AddressInputs pkg B hc vL cE hN hT hPr hℓ hF x)
    (hIn : TateInertiaTrivialPrint) :
    LocalPresentations (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x))
      (localTateMatrix (Ecurve ℓ) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov
        (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1)) := by
  refine localPresentations_genuine_of_inertia (finrank_quadraticField hc.neg)
    (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) (moving I) (frobLift _ (I.pl.toLocalPlaces ℓ
        (fam_h_ne_zero hF.1 x)).wmov.1)
    (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1) (frobLift_spec _ _)
        (frobLift_spec _ _) ?_ ?_
    (two_not_mem_of_moving (moving I) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).hwmov)
    (two_not_mem_of_moving (moving I) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).hwmov')
    ?_ ?_ I.hσ I.hσ' ?_ ?_ ?_ ?_ ?_ ?_ hIn
  · exact I.hU
  · exact I.hU'
  · exact I.hgood
  · exact I.hgood'
  · exact I.hA
  · intro a
    obtain ⟨p, hp, hd, hpv⟩ := I.pl.hact_above a
    exact two_not_mem_of_odd hp (prime_dvd_fam_h_ne_two hF.1 x hp hd) hpv
  · exact I.hgooda
  · exact card_two_torsion_K ℓ hℓ _ (fun a b => Classical.propDecidable (a = b))
  · exact I.hval
  · exact I.hId

/-- The local blocks with their Frobenius lifts and ties (`leafBlockFields`). Definition. -/
def blockFields (I : Ms3AddressInputs pkg B hc vL cE hN hT hPr hℓ hF x)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) :
    LeafBlockFields (QuadraticField W.toRCData.kfin) ℓ (F.h x) I.DW
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x)) (omega (F.h x)) :=
  leafBlockFields hTr hIn hH (ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.leafField_degree _)
    (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) (moving I) (frobLift _ (I.pl.toLocalPlaces ℓ
        (fam_h_ne_zero hF.1 x)).wmov.1)
    (frobLift_spec _ _) (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
        (frobLift_spec _ _) (Equiv.refl _)
    (presOf I hIn) I.hpres

end Ms3AddressInputs

namespace Ms3AddressInputsL

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps} {hc : CompanionFacts W.toRCData}
  {vL : ℤ} {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {hℓ : 0 < ℓ}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}

/-- **The calibration model `Cal2ModelCore` from the per-address inputs** (tex 3987–4141), with
`G₀ = 2c` for the uniform torsion bound `c`. Definition. -/
def toCore (I : Ms3AddressInputsL pkg B hc vL cE hN hT hPr hℓ hF x)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) {c : ℕ} (hU : TwistTorsionUniform ℓ c)
    (Pr : Prints) (hℓ0 : 0 < ℓ) (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) :
    Cal2ModelCore pkg B hc vL (2 * (c : ℤ)) cE hN hT hPr hF x where
  imov := cE + 1
  himov := by omega
  shaA := I.shaA
  shaB := Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin
  tA := I.tA
  tB := Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin
  shaA_ne := I.shaA_ne
  shaB_ne := by
    have := finite_shaTwo_of_prints Pr hℓ0 (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ0 (hxk_ne_zero hc hF x) zero_le_one h0
    exact shaB_ne_zero ℓ (F.h x) W.toRCData.kfin
  tA_ne := I.tA_ne
  tB_ne := tB_ne_zero hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  aPull := I.aPull
  bPull := I.bPull
  hab := I.hab
  gam := I.gam
  kap := I.kap
  hgam := I.hgam
  hkap := I.hkap
  hmilne := I.hmilne
  hsB := by
    have := finite_shaTwo_of_prints Pr hℓ0 (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ0 (hxk_ne_zero hc hF x) zero_le_one h0
    exact hsB_of_finite ℓ (F.h x) W.toRCData.kfin
  hgB := hgB_of_uniform hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  nK := I.nK
  κ := (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))
  DK := I.DK
  X := I.X
  DW := I.DW
  zK := I.zK
  wK := I.wK
  zP := I.zP
  wP := I.wP
  uK := I.uK
  hz := I.hz
  hw := I.hw
  hP := I.hP
  hKc := I.hKc
  hadj := I.hadj
  G := addrG W hℓ x (fam_h_ne_zero hF.1 x)
  hS := genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
      (fam_h_ne_zero hF.1 x) one_ne_zero
  H := I.H
  pt := I.pt
  link := I.link
  arith := I.arith
  blocks := (I.blockFields hTr hIn hH).blocks
  hSG := fun v hv => (mem_kummerSupport_of_dvd (h := F.h x) (ℓ := ℓ)
    (m := ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)) (a := 6 * F.h x * ℓ * 1)
    ⟨((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ), by ring⟩ hv :
      v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
        ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ))
  hSmov := by
    intro v hv
    change v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) at hv
    have hv' : (((6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) : ℤ) :
        𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal := by
      have e : (6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) =
          6 * F.h x * ℓ * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) := by ring
      rw [e]; exact hv
    rw [Int.cast_mul] at hv'
    rcases v.isPrime.mem_or_mem hv' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by exact_mod_cast h2)
  frob := (I.blockFields hTr hIn hH).frob
  frob_ur := (I.blockFields hTr hIn hH).frob_ur
  hFrGal := (I.blockFields hTr hIn hH).hFrGal
  frob' := (I.blockFields hTr hIn hH).frob'
  frob_ur' := (I.blockFields hTr hIn hH).frob_ur'
  hFrGal' := (I.blockFields hTr hIn hH).hFrGal'

end Ms3AddressInputsL

namespace Ms3AddressInputsC

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps} {hc : CompanionFacts W.toRCData}
  {vL : ℤ} {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {hℓ : 0 < ℓ}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}

/-- **The central calibration model `Cal3ModelCoreC` from the per-address inputs** (tex 3987–4141), with
`G₀ = 2c` for the uniform torsion bound `c`. Definition. -/
def toCoreC (I : Ms3AddressInputsC pkg B hc vL cE hN hT hPr hℓ hF x)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) {c : ℕ} (hU : TwistTorsionUniform ℓ c)
    (Pr : Prints) (hℓ0 : 0 < ℓ) (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) :
    Cal3ModelCoreC pkg B hc vL (2 * (c : ℤ)) cE hN hT hPr hF x where
  imov := cE + 1
  himov := by omega
  shaA := I.shaA
  shaB := Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin
  tA := I.tA
  tB := Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin
  shaA_ne := I.shaA_ne
  shaB_ne := by
    have := finite_shaTwo_of_prints Pr hℓ0 (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ0 (hxk_ne_zero hc hF x) zero_le_one h0
    exact shaB_ne_zero ℓ (F.h x) W.toRCData.kfin
  tA_ne := I.tA_ne
  tB_ne := tB_ne_zero hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  aPull := I.aPull
  bPull := I.bPull
  hab := I.hab
  gam := I.gam
  kap := I.kap
  hgam := I.hgam
  hkap := I.hkap
  hmilne := I.hmilne
  hsB := by
    have := finite_shaTwo_of_prints Pr hℓ0 (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ0 (hxk_ne_zero hc hF x) zero_le_one h0
    exact hsB_of_finite ℓ (F.h x) W.toRCData.kfin
  hgB := hgB_of_uniform hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  nK := I.nK
  κ := (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))
  DK := I.DK
  DW := I.DW
  zK := I.zK
  wK := I.wK
  uK := I.uK
  hPc := I.hPc
  hKc := I.hKc
  hadj := I.hadj
  G := addrG W hℓ x (fam_h_ne_zero hF.1 x)
  hS := genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
      (fam_h_ne_zero hF.1 x) one_ne_zero
  H := I.H
  pt := I.pt
  link := I.link
  arith := I.arith
  blocks := (I.blockFields hTr hIn hH).blocks
  hSG := fun v hv => (mem_kummerSupport_of_dvd (h := F.h x) (ℓ := ℓ)
    (m := ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)) (a := 6 * F.h x * ℓ * 1)
    ⟨((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ), by ring⟩ hv :
      v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
        ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ))
  hSmov := by
    intro v hv
    change v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) at hv
    have hv' : (((6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) : ℤ) :
        𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal := by
      have e : (6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) =
          6 * F.h x * ℓ * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) := by ring
      rw [e]; exact hv
    rw [Int.cast_mul] at hv'
    rcases v.isPrime.mem_or_mem hv' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by exact_mod_cast h2)
  frob := (I.blockFields hTr hIn hH).frob
  frob_ur := (I.blockFields hTr hIn hH).frob_ur
  hFrGal := (I.blockFields hTr hIn hH).hFrGal
  frob' := (I.blockFields hTr hIn hH).frob'
  frob_ur' := (I.blockFields hTr hIn hH).frob_ur'
  hFrGal' := (I.blockFields hTr hIn hH).hFrGal'

end Ms3AddressInputsC

/-- **The final theorem's `hmod` from the per-address inputs** (tex 3987–4141): the book
statements `B`, the multiplier valuation `vL ≥ 0`, the uniform torsion bound (`G₀ = 2c`), the
prints, and `Ms3AddressInputs` at every address of a final family with analytic ranks `(1, 0)`.
PROVED. -/
theorem cal2ModelLeafCore_of_ms3 {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} (hℓ : 0 < ℓ)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (Pr : Prints)
    (B : CalibrationBookProps) (vL : ℤ) (hvL : 0 ≤ vL) (c : ℕ) (hU : TwistTorsionUniform ℓ c)
    (I : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      AnalyticRank (Etw ℓ (F.h x)) 1 → AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (Ms3AddressInputsL pkg B hc vL cE hN hT hPr hℓ hF x)) :
    cal2ModelLeafCore pkg hc cE hN hT hPr :=
  ⟨B, vL, 2 * (c : ℤ), hvL, fun Co Ce F hF x h1 h0 =>
    (I Co Ce F hF x h1 h0).map (·.toCore hTr hIn hH hU Pr hℓ h1 h0)⟩

/-- **The central leaf `hmodC` of `restrictedConverseGenuine_of_leavesMS3` from the per-address
inputs with the central primitive model.** PROVED. -/
theorem cal3ModelLeafCoreC_of_ms3 {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} (hℓ : 0 < ℓ)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (Pr : Prints)
    (B : CalibrationBookProps) (vL : ℤ) (hvL : 0 ≤ vL) (c : ℕ) (hU : TwistTorsionUniform ℓ c)
    (I : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      AnalyticRank (Etw ℓ (F.h x)) 1 → AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (Ms3AddressInputsC pkg B hc vL cE hN hT hPr hℓ hF x)) :
    cal3ModelLeafCoreC pkg hc cE hN hT hPr :=
  ⟨B, vL, 2 * (c : ℤ), hvL, fun Co Ce F hF x h1 h0 =>
    (I Co Ce F hF x h1 h0).map (·.toCoreC hTr hIn hH hU Pr hℓ h1 h0)⟩

end ZInQ.Contrib.OneProof.Ms3Calibration
