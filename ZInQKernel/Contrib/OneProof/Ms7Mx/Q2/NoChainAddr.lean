import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.NoChainCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.NoChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportMain

/-!
# Q2′, part 27: `nc_centralKummerDims` at the address (piece CP4b3b)

Lemma 8.8 (M: tex 3470–3499, 3951–3968, 5315–5353) for the no-chain slots at the address shape
of the tree: `W = (canonDataK D₀ kSel ℓ h).withChoices h δ`, `G₁ = addrG W hℓ x hx0` over
`ℚ(√W.kfin)` and the stage complexes over `C.K`, `C = coreCoefK D₀ kSel ℓ h hℓ`.

* `addrSupport K h ℓ = S* = S_K ∪ S_{2N}`: the places above `6 h ℓ` and those above `2N`; finite
  (`addrSupport_finite`), with full `2`-power torsion of the twist (`fullTorsion_addrSupport`),
  no place above `2` outside `S_K` (`addrSupport_not_two`), and inside every stage support of the
  no-chain presentation (`addrSupport_subset_S₀`);
* `addrE`: the field transport `Hⁿ(C_{K₁}) ≃ Hⁿ(C_K)` of T1 (`trAddrKummerEquiv`, with `hkfin` by
  `rfl` and `hk` from a companion leaf) followed by the support change `S_K → S*` (the E-row);
* **`nc_centralKummerDims_addr`**: `CentralKummerDims` for `C_{K₁} ⊗ ℚ₂`, from the PRINT
  `NekovarProp788ii`, the E-row, the rows `StageRowsAt` at the retained stages (with
  `MovingTraceBound` for `c_E`), `cal`'s shape and the central fibre equations.

Kinds: definitions and PROVED; the PRINT and the rows are hypotheses.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC (RCData Family Addr)
open ZInQ.Manuscript.RC.Wiring (WData CompanionLeaf placesTwoN placesOf
  GenuineFamilyMovingCharacter CalibrationBookProps cD1 cD2)
open ZInQ.Manuscript.RC.Wiring.KernelFields (canonDataK)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion acoefTop acoefTop_discrete)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.SelmerComplex (Places NekovarProp788ii)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Limits (ulimMat)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex rationalKummerComplex)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex centralCurve
  centralFullTorsion)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Contrib.RC53Assist.OldOrthogonality.SupportCoefficients (fullTorsion_afterSupport)
open ZInQ.Contrib.OneProof.Ms3Calibration (addrG genuineKummerDataAt kummerSupport
  kummerSupport_finite)
open ZInQ.Contrib.OneProof.Ms3Eq35 (placesTwoN_finite)
open ZInQ.Contrib.OneProof.Ms4Address (mem_placesTwoN_of_sixEll)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (coreCoefK)
open ZInQ.Contrib.OneProof.GenuineSelmerW (companionFactSeven_of_companionLeaf)
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (ρQ)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs StartPin0 NoChainPrints noChainPresOf ncShape
  ncGs ncSt)
open scoped PowerSeries.WithPiTopology

/-! ### The support `S*` -/

section Support

variable (K : Type) [Field K] [NumberField K] (hZ : ℤ) (ℓ : ℕ)

/-- **The support of the field transport**, `S* = S_K ∪ S_{2N}`: the places above `6 hZ ℓ` and
the places above `2N`. Definition. -/
def addrSupport : Set (HeightOneSpectrum (𝓞 K)) := kummerSupport K hZ ℓ 1 ∪ placesTwoN K ℓ

/-- `S*` is finite. PROVED. -/
theorem addrSupport_finite (h0 : hZ ≠ 0) (hℓ : 0 < ℓ) (hN0 : newformLevel (Ecurve ℓ) ≠ 0) :
    (addrSupport K hZ ℓ).Finite :=
  (kummerSupport_finite h0 hℓ one_ne_zero).union (placesTwoN_finite K hN0)

omit [NumberField K] in
/-- No place of `S* ∖ S_K` lies above `2`. PROVED. -/
theorem addrSupport_not_two :
    ∀ v ∈ addrSupport K hZ ℓ \ kummerSupport K hZ ℓ 1, ((2 : ℤ) : 𝓞 K) ∉ v.asIdeal := by
  rintro v ⟨-, hv⟩ h2
  apply hv
  show ((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) ∈ v.asIdeal
  have e : ((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) = ((2 : ℤ) : 𝓞 K) * ((3 * hZ * ℓ : ℤ) : 𝓞 K) := by
    push_cast; ring
  rw [e]
  exact Ideal.mul_mem_right _ _ h2

omit [NumberField K] in
/-- The places above `hZ` lie in `S_K`. PROVED. -/
theorem placesOf_subset_kummerSupport : placesOf K hZ ⊆ kummerSupport K hZ ℓ 1 := fun v hv => by
  show ((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) ∈ v.asIdeal
  have e : ((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) = (hZ : 𝓞 K) * ((6 * ℓ : ℤ) : 𝓞 K) := by
    push_cast; ring
  rw [e]
  exact Ideal.mul_mem_right _ _ hv

omit [NumberField K] in
/-- `S_K ⊆ S_{2N} ∪ {v ∣ hZ}` when the primes dividing `3ℓ` divide `2N`. PROVED. -/
theorem kummerSupport_subset (hℓ : 0 < ℓ)
    (hN : ∀ q, Nat.Prime q → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    kummerSupport K hZ ℓ 1 ⊆ placesTwoN K ℓ ∪ placesOf K hZ := fun v hv => by
  have e : ((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) = ((6 * ℓ : ℕ) : 𝓞 K) * (hZ : 𝓞 K) := by
    push_cast; ring
  have hv' : ((6 * ℓ : ℕ) : 𝓞 K) * (hZ : 𝓞 K) ∈ v.asIdeal := e ▸ hv
  rcases v.isPrime.mem_or_mem hv' with h6 | hh
  · exact Or.inl (mem_placesTwoN_of_sixEll hℓ hN v h6)
  · exact Or.inr hh

variable [(Ecurve ℓ).IsElliptic]

/-- The twist `E_ℓ^{(hZ)} / K` is elliptic (the central curve of `genuineKummerDataAt`). -/
theorem isElliptic_addrCurve (hℓ : 0 < ℓ) (h0 : hZ ≠ 0) :
    (twistK ((Ecurve ℓ).baseChange K) ((hZ : ℤ) : K)).IsElliptic :=
  inferInstanceAs (centralCurve (genuineKummerDataAt (K := K) ℓ hZ 1 hℓ h0 one_ne_zero)).IsElliptic

/-- Full `2`-power torsion of the twist over `K_{S_K}` (that of the central curve). PROVED. -/
theorem fullTorsion_kummerTwist (hℓ : 0 < ℓ) (h0 : hZ ≠ 0) (i : ℕ) :
    FullTorsion K (kummerSupport K hZ ℓ 1) (twistK ((Ecurve ℓ).baseChange K) ((hZ : ℤ) : K))
      (2 ^ i) :=
  centralFullTorsion (genuineKummerDataAt (K := K) ℓ hZ 1 hℓ h0 one_ne_zero) i

omit [NumberField K] [(Ecurve ℓ).IsElliptic] in
/-- `S_K ⊆ S*`. PROVED. -/
theorem kummerSupport_subset_addrSupport : kummerSupport K hZ ℓ 1 ⊆ addrSupport K hZ ℓ :=
  Set.subset_union_left

omit [NumberField K] [(Ecurve ℓ).IsElliptic] in
/-- `S_{2N} ⊆ S*`. PROVED. -/
theorem placesTwoN_subset_addrSupport : placesTwoN K ℓ ⊆ addrSupport K hZ ℓ :=
  Set.subset_union_right

/-- **Full `2`-power torsion of the twist over `K_{S*}`**: from that over `K_{S_K}`. PROVED. -/
theorem fullTorsion_addrSupport (hℓ : 0 < ℓ) (h0 : hZ ≠ 0) (i : ℕ) :
    FullTorsion K (addrSupport K hZ ℓ) (twistK ((Ecurve ℓ).baseChange K) ((hZ : ℤ) : K)) (2 ^ i) :=
  haveI := isElliptic_addrCurve K hZ ℓ hℓ h0
  fullTorsion_afterSupport (kummerSupport_subset_addrSupport K hZ ℓ) _ (2 ^ i)
    (fullTorsion_kummerTwist K hZ ℓ hℓ h0 i)

end Support

/-! ### The field transport at `S*` -/

section Transport

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (D₀ : (ℓ : ℕ) → ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
  (h δ : ℤ) (hℓ : 0 < ℓ) {F : Family} (x : Addr F.b) (hx0 : F.h x ≠ 0)

/-- **The field transport at `S*`** (T1 followed by the E-row): for the address data
`W = (canonDataK D₀ kSel ℓ h).withChoices h δ` (`hkfin` by `rfl`), `hk` from a companion leaf,
`Hⁿ(C_{K₁}) ≃ Hⁿ(C_K)` with `C_K` the compact Kummer complex of `E_ℓ^{(F.h x)} / C.K` over
`S*`. Definition. -/
def addrE [IsTotallyComplex (coreCoefK D₀ kSel ℓ h hℓ).K]
    (c : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hodd : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hN0 : newformLevel (Ecurve ℓ) ≠ 0)
    (hE : haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
      KummerSupportRow (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
          ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K))
        (kummerSupport_subset_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ)
        (fullTorsion_kummerTwist (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)
        (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)) (n : ℤ) :
    haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
    (compactCentralComplex (addrG ((canonDataK D₀ kSel ℓ h).withChoices h δ) hℓ x hx0)).homology
        n ≃ₗ[ℤ_[2]]
      (compactKummerComplex (addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ)
        (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
          ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K))
        (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)).homology n :=
  haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
  (trAddrKummerEquiv ((canonDataK D₀ kSel ℓ h).withChoices h δ) hℓ x hx0 D₀ kSel h rfl
    (companionFactSeven_of_companionLeaf c hodd).1
    (fullTorsion_kummerTwist (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0) n).trans
    (Classical.choice (hE (addrSupport_finite _ (F.h x) ℓ hx0 hℓ hN0)
      (addrSupport_not_two _ (F.h x) ℓ) n))

end Transport

/-! ### The no-chain presentation over `C.K` -/

section Pres

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : ZInQ.Manuscript.RC.Wiring.TateCoef (Ecurve ℓ)}
  {D : RCData ℓ} {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : NoChainInputs (D := D) (x := x) G)

omit [(Ecurve ℓ).IsElliptic] in
include I in
/-- The level of `E_ℓ` is nonzero: every prime dividing `2N` lies in the finite set `D.S`.
PROVED. -/
theorem nc_newformLevel_ne_zero : newformLevel (Ecurve ℓ) ≠ 0 := by
  intro h0
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (D.S.sup id + 1)
  have hmem := I.hS2N p hpp (by rw [h0, mul_zero]; exact dvd_zero p)
  have hle : id p ≤ D.S.sup id := Finset.le_sup hmem
  simp only [id] at hle
  omega

/-- `S*` lies in every stage support `S₀ s = S_{2N} ∪ {v ∣ F.h x} ∪ S_r(s)`. PROVED. -/
theorem addrSupport_subset_S₀ (s : ℕ) : addrSupport C.K (F.h x) ℓ ⊆ (noChainPresOf I).S₀ s := by
  rw [(noChainPresOf I).hS₀ s]
  intro v hv
  rcases hv with hv | hv
  · rcases kummerSupport_subset C.K (F.h x) ℓ I.hℓ I.hN hv with h2N | hh
    · exact Or.inl (Or.inl h2N)
    · exact Or.inl (Or.inr hh)
  · exact Or.inl (Or.inl hv)

/-- The stage supports are finite. PROVED. -/
theorem nc_S₀_finite (hx0 : F.h x ≠ 0) (s : ℕ) : ((noChainPresOf I).S₀ s).Finite := by
  rw [(noChainPresOf I).hS₀ s]
  exact ((placesTwoN_finite C.K (nc_newformLevel_ne_zero I)).union
    ((kummerSupport_finite hx0 I.hℓ one_ne_zero).subset
      (placesOf_subset_kummerSupport C.K (F.h x) ℓ))).union (G.toFamily.Sr_finite s)

end Pres

/-! ### `nc_centralKummerDims` at the address -/

section Addr

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (D₀ : (ℓ : ℕ) → ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
  (h δ : ℤ) (hℓ : 0 < ℓ) {F : Family} (x : Addr F.b) (hx0 : F.h x ≠ 0)

/-- **`CentralKummerDims` for the no-chain slots at the address** (Lemma 8.8 at `t = 0`): for
`G₁ = addrG W hℓ x hx0`, `W = (canonDataK D₀ kSel ℓ h).withChoices h δ`, with a companion leaf
and `cal`'s shape, and the no-chain inputs over `C.K`, `C = coreCoefK D₀ kSel ℓ h hℓ`, the
central fibre `Cq` realizes `C_{K₁} ⊗ ℚ₂` in dimensions `(0, 1, 1, 0)`, given the PRINT
`NekovarProp788ii`, the E-row for `S_K ⊆ S*` and the rows `StageRowsAt` (exponents `e`, `c_E`)
at the retained stages. PROVED. -/
theorem nc_centralKummerDims_addr
    (c : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hodd : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    {D : RCData ℓ} {G : GenuineFamilyMovingCharacter (coreCoefK D₀ kSel ℓ h hℓ).K ℓ F.Q}
    (I : NoChainInputs (C := coreCoefK D₀ kSel ℓ h hℓ) (D := D) (x := x) G)
    (cd : CCLData (coreCoefK D₀ kSel ℓ h hℓ)) (hcomp : CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : ∀ s, StartPin0 (noChainPresOf I) s)
    (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (B : CalibrationBookProps)
    (hsh : CalibrationCohomologyShape
      (compactCentralComplex (addrG ((canonDataK D₀ kSel ℓ h).withChoices h δ) hℓ x hx0)))
    (hR : NekovarProp788ii (coreCoefK D₀ kSel ℓ h hℓ).K)
    (hE : haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
      haveI := I.htc
      KummerSupportRow (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
          ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K))
        (kummerSupport_subset_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ)
        (fullTorsion_kummerTwist (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)
        (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0))
    (v₀ : HeightOneSpectrum (𝓞 (coreCoefK D₀ kSel ℓ h hℓ).K)) (e c_E : ℕ)
    (hrows : haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
      ∀ s', s' + 1 ∈ ncGs I cd hcomp hrk P pr hsplit U hU →
        letI := acoefTop (s' + 1); haveI := acoefTop_discrete (s' + 1)
        StageRowsAt (addrSupport_subset_S₀ I (s' + 1))
          ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K) (s' + 1)
          ((noChainPresOf I).sh (s' + 1)) ((noChainPresOf I).hs (s' + 1))
          ((noChainPresOf I).hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1))
          ((noChainPresOf I).ξ (s' + 1)) ((noChainPresOf I).ψf (s' + 1) (s' + 1))
          (placesTwoN (coreCoefK D₀ kSel ℓ h hℓ).K ℓ) ((noChainPresOf I).hΨ (s' + 1) (s' + 1))
          (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0) e c_E)
    {Cq : FourCx ℚ_[2] (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).1)
      (cD1 (ncShape I cd hcomp hrk P pr hsplit U hU).1
        (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 0)
      (cD2 (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
        (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 0)
      (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).2.2)}
    (hC0 : Cq.d0 = (ulimMat U (ncT0 I cd hcomp hrk P pr hsplit U hU)).map ρQ)
    (hC1 : Cq.d1 = (ulimMat U (ncT1 I cd hcomp hrk P pr hsplit U hU)).map ρQ)
    (hC2 : Cq.d2 = (ulimMat U (ncT2 I cd hcomp hrk P pr hsplit U hU)).map ρQ) :
    CentralKummerDims Cq (rationalKummerComplex
      (addrG ((canonDataK D₀ kSel ℓ h).withChoices h δ) hℓ x hx0).S
      (centralCurve (addrG ((canonDataK D₀ kSel ℓ h).withChoices h δ) hℓ x hx0))
      (centralFullTorsion _)) :=
  haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
  haveI := I.htc
  letI : Fintype (Places _ (addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ)) :=
    (addrSupport_finite _ (F.h x) ℓ hx0 hℓ (nc_newformLevel_ne_zero I)).fintype
  nc_centralKummerDims I cd hcomp hrk P pr hsplit U hU B _ hsh
    (addrE D₀ kSel h δ hℓ x hx0 c hodd (nc_newformLevel_ne_zero I) hE)
    (ncIotaP (noChainPresOf I) (hfin := fun s => (nc_S₀_finite I hx0 s).fintype)
      (hFull := fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)
      (hS := addrSupport_subset_S₀ I)
      (hPS := placesTwoN_subset_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ) (v₀ := v₀) _)
    (ncConeH (noChainPresOf I) (hfin := fun s => (nc_S₀_finite I hx0 s).fintype)
      (hFull := fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0)
      (hS := addrSupport_subset_S₀ I)
      (hPS := placesTwoN_subset_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ) (v₀ := v₀)
      (ncFibreMatch I cd hcomp hrk P pr hsplit U hU) hR e c_E hrows)
    hC0 hC1 hC2

end Addr

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
