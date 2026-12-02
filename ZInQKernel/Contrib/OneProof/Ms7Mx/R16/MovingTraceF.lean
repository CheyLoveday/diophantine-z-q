import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.QuadSplitFrob
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.NoChainAddr

/-!
# The moving trace bound at the address (determinant form)

The named manuscript row `MovingTraceBound` of the no-chain slots (tex 3509–3510, 3686–3691) at the
address shape: at every new place `q ∈ S₀(s) ∖ S*` of a stage support, `det(1 − Φ_q | T₂E^{(h)})`
divides `2^{c_E}` in `ℤ₂`, for the twist `E^{(h)}` of `E_ℓ` over the coefficient field and
`S* = S_K ∪ S_{2N}`.

The moving character is one carrying the trace bounds (`GenuineFamilyMovingCharacterT`: its moving
primes `r_s` satisfy `2^{c_E+1} ∤ 1 ± a_{r_s} + r_s`, chosen jointly with the moving-character and
split conditions by finite Chebotarev, tex 3686–3693). A new place `q` lies above `r_s`; a Frobenius
element at `r_s` fixing the field (from `GoodPrime`) has a prime above `r_s` lying over `q` or its
conjugate, the residue degree is one, and the determinant is `1 ∓ a_{r_s} + r_s`.

* `sqrt_addrSupport`, `hasFullTwoTorsion_of_twist`, `addrSupport_conjStable` (PROVED): the square
  root of `h`, the full `2`-power torsion of `E` and the conjugation stability over `S*`;
* `movingTraceBound_noChain` (PROVED): the row at every stage;
* `stageRowsAt_of_moving` (PROVED): the stage rows from the other four rows and the trace bound.

Kinds: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.MovingTraceF

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.SelmerComplex (GKS NewPlaces)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion ActualConj conjPlace)
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.TwistDictionary (twistK twistK_map)
open ZInQ.Manuscript.RC.Wiring (placesTwoN placesOf urFrobElt GenuineFamilyMovingCharacter)
open ZInQ.Manuscript.RC.PrintsArith (GalQ Qbar)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2 (addrSupport MovingTraceBound frobT)
open ZInQ.Contrib.OneProof.Ms3Calibration (kummerSupport)
open ZInQ.Contrib.OneProof.Ms2Calibration (GenuineFamilyMovingCharacterT)
open ZInQKernel.OneProof.R16.MovingTraceDet
open ZInQKernel.OneProof.R16.QuadSplit

/-! ### The support `S*` -/

section Support

variable {K : Type} [Field K] [NumberField K]

/-- **A square root of `h` in `K_{S*}`.** -/
theorem sqrt_addrSupport (hZ : ℤ) (ℓ : ℕ) (h0 : hZ ≠ 0) :
    ∃ s : KS K (addrSupport K hZ ℓ), s ^ 2 = algebraMap K (KS K (addrSupport K hZ ℓ)) hZ ∧
      s ≠ 0 := by
  obtain ⟨s₀, hs₀, hs₀0⟩ := ZInQ.Contrib.OneProof.Ms3Calibration.exists_sqrt_kummerSupport
    (K := K) (ℓ := ℓ) (m := 1) h0
  let ι := IntermediateField.inclusion (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside_mono K
    (Set.subset_union_left : kummerSupport K hZ ℓ 1 ⊆ addrSupport K hZ ℓ))
  refine ⟨ι s₀, ?_, ?_⟩
  · have h1 := congrArg ι hs₀
    rw [map_pow, ι.commutes] at h1
    exact h1
  · intro h
    exact hs₀0 (ι.injective (h.trans (map_zero ι).symm))

/-- **Full `2`-power torsion of `W` from that of a quadratic twist** with `√h ∈ K_S`. -/
theorem hasFullTwoTorsion_of_twist (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K)
    (h : K) (h2 : (2 : K) ≠ 0) {s : KS K S} (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K (KS K S) h)
    (hW : ∀ n : ℕ, FullTorsion K S (twistK W h) (2 ^ n)) : HasFullTwoTorsion K S W where
  full n := by
    have h1 := hW n
    unfold FullTorsion at h1 ⊢
    rw [← h1]
    exact (Nat.card_congr (twLev S W h h2 hs0 hs n).toEquiv).symm

omit [NumberField K] in
/-- **`S*` is stable under every ring automorphism** (it is cut out by rational integers). -/
theorem addrSupport_conjStable (hZ : ℤ) (ℓ : ℕ) (κ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(NumberField.RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    (v ∈ addrSupport K hZ ℓ ↔ w ∈ addrSupport K hZ ℓ) := by
  have h1 := intPlaces_stable (6 * hZ * ℓ * 1) κ v w hw
  have h2 := intPlaces_stable ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) κ v w hw
  simp only [Int.cast_natCast] at h2
  change (v ∈ kummerSupport K hZ ℓ 1 ∨ v ∈ placesTwoN K ℓ) ↔
    (w ∈ kummerSupport K hZ ℓ 1 ∨ w ∈ placesTwoN K ℓ)
  change (((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) ∈ v.asIdeal ∨
      ((2 * newformLevel (Ecurve ℓ) : ℕ) : 𝓞 K) ∈ v.asIdeal) ↔
    (((6 * hZ * ℓ * 1 : ℤ) : 𝓞 K) ∈ w.asIdeal ∨
      ((2 * newformLevel (Ecurve ℓ) : ℕ) : 𝓞 K) ∈ w.asIdeal)
  rw [h1, h2]

end Support

/-! ### The row at every stage -/

section Main

open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : ZInQ.Manuscript.RC.Wiring.TateCoef (Ecurve ℓ)}
  {D : ZInQ.Manuscript.RC.RCData ℓ} {F : ZInQ.Manuscript.RC.Family}
  {x : ZInQ.Manuscript.RC.Addr F.b} {cE : ℕ}

omit [(Ecurve ℓ).IsElliptic] in
/-- The integer `r` lies in the place below a prime `P` of `ℤ̄` above `r`. -/
theorem intCast_mem_under (e : AlgebraicClosure C.K ≃ₐ[ℚ] Qbar) (r : ℕ)
    (P : Ideal ZInQ.Contrib.ChebFD.C10.Zbar) (hPr : Ideal.under ℤ P = Ideal.span {(r : ℤ)}) :
    ((r : ℤ) : 𝓞 C.K) ∈ Ideal.under (𝓞 C.K)
      (Ideal.comap (ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv e) P) := by
  change ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv e
    (algebraMap (𝓞 C.K) (𝓞 (AlgebraicClosure C.K)) ((r : ℤ) : 𝓞 C.K)) ∈ P
  have h1 : (algebraMap ℤ ZInQ.Contrib.ChebFD.C10.Zbar (r : ℤ)) ∈ P := by
    have : (r : ℤ) ∈ Ideal.under ℤ P := by rw [hPr]; exact Ideal.mem_span_singleton_self _
    exact this
  simpa using h1

/-- **The moving trace bound at every stage** (det form, tex 3509–3510, 3686–3691): for the
no-chain presentation of a moving character carrying the trace bounds, at every new place
`q ∈ S₀(s) ∖ S*`, `det(1 − Φ_q | T₂E^{(h)}) ∣ 2^{c_E}`. The hypothesis `hsq` records that the
moving inputs use the square root of the companion discriminant (as the construction does). -/
theorem movingTraceBound_noChain (G : GenuineFamilyMovingCharacterT C.K ℓ F.Q cE)
    (I : NoChainInputs (C := C) (D := D) (x := x) G.toGenuineFamilyMovingCharacter)
    (hx0 : F.h x ≠ 0)
    (hsq : ∀ i, (G.I i).sqrtD ^ 2 = algebraMap ℚ Qbar (D.kfin : ℚ))
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ)) (s : ℕ) :
    MovingTraceBound (S := addrSupport C.K (F.h x) ℓ) (S₀ := (noChainPresOf I).S₀ s)
      (twistK ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K)) cE := by
  intro q
  have := I.htc
  have h2K : (2 : C.K) ≠ 0 := two_ne_zero
  obtain ⟨sh, hsh, hsh0⟩ := sqrt_addrSupport (K := C.K) (F.h x) ℓ hx0
  have : HasFullTwoTorsion C.K (addrSupport C.K (F.h x) ℓ) ((Ecurve ℓ).baseChange C.K) :=
    hasFullTwoTorsion_of_twist _ _ _ h2K hsh0 hsh
      (ZInQ.Contrib.OneProof.Ms7Mx.Q2.fullTorsion_addrSupport C.K (F.h x) ℓ I.hℓ hx0)
  change LinearMap.det (1 - act (addrSupport C.K (F.h x) ℓ)
    (twistK ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K)) (urFrobElt C.K q)) ∣ _
  -- the new place lies above the moving prime `r = r_s`
  have key : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∈ (noChainPresOf I).S₀ s →
      v ∉ addrSupport C.K (F.h x) ℓ → ((G.r s : ℤ) : 𝓞 C.K) ∈ v.asIdeal := by
    intro v hv1 hv2
    rw [(noChainPresOf I).hS₀ s] at hv1
    rcases hv1 with (h2N | hh) | hr
    · exact absurd (Or.inr h2N) hv2
    · exact absurd (Or.inl (ZInQ.Contrib.OneProof.Ms7Mx.Q2.placesOf_subset_kummerSupport _ _ _ hh))
        hv2
    · have hr' : v ∈
          G.toGenuineFamilyMovingCharacter.C.Sr (G.toGenuineFamilyMovingCharacter.r s) := hr
      rw [I.hex s] at hr'
      exact hr'
  have hqS : (q : HeightOneSpectrum (𝓞 C.K)) ∉ addrSupport C.K (F.h x) ℓ := q.2.2
  have hqr : ((G.r s : ℤ) : 𝓞 C.K) ∈ (q : HeightOneSpectrum (𝓞 C.K)).asIdeal :=
    key _ q.2.1 hqS
  -- the Frobenius element at `r` fixing the field
  obtain ⟨hrp, hr2, hgood, -, g, ⟨P, hPp, hPr, hfrob⟩, hgs⟩ := G.r_good s
  have := Fact.mk hrp
  have hgK : ∀ y : C.K, g (C.e (algebraMap C.K (AlgebraicClosure C.K) y)) =
      C.e (algebraMap C.K (AlgebraicClosure C.K) y) := by
    refine galQ_fixes_of_generator C.e g I.r I.hgen ?_
    set t := C.e (algebraMap C.K (AlgebraicClosure C.K) I.r)
    have ht : t ^ 2 = (D.kfin : Qbar) := by
      simp only [t, ← map_pow, I.hr, map_intCast]
    have hs2 : (G.I s).sqrtD ^ 2 = t ^ 2 := by
      rw [hsq s, ht, map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with h | h
    · rw [← h]; exact hgs
    · have : g (-(G.I s).sqrtD) = -(G.I s).sqrtD := by rw [map_neg, hgs]
      rw [h, neg_neg] at this
      exact this
  -- the place below the Frobenius prime
  have hPq_prime : (Ideal.under (𝓞 C.K)
      (Ideal.comap (ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv C.e) P)).IsPrime :=
    Ideal.IsPrime.under _ _
  have hrq'' := intCast_mem_under C.e (G.r s) P hPr
  have hne_bot : Ideal.under (𝓞 C.K)
      (Ideal.comap (ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv C.e) P) ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at hrq''
    exact hrp.ne_zero (by exact_mod_cast hrq'')
  let q'' : HeightOneSpectrum (𝓞 C.K) := ⟨_, hPq_prime, hne_bot⟩
  have hcard := natCard_quotient_eq_of_frob C.e g (G.r s) hrp P hPr hfrob hgK q'' rfl
  have hb3 := (G.r_trace s).2.2.1
  have hb4 := (G.r_trace s).2.2.2
  have hq''S0 : q'' ∈ (noChainPresOf I).S₀ s := by
    rw [(noChainPresOf I).hS₀ s]
    right
    change q'' ∈ G.toGenuineFamilyMovingCharacter.C.Sr (G.toGenuineFamilyMovingCharacter.r s)
    rw [I.hex s]
    exact hrq''
  by_cases heq : q'' = (q : HeightOneSpectrum (𝓞 C.K))
  · have hPq : Ideal.under (𝓞 C.K)
        (Ideal.comap (ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv C.e) P) =
        (q : HeightOneSpectrum (𝓞 C.K)).asIdeal := by rw [← heq]
    exact det_one_sub_frob_twist_dvd (Ecurve ℓ) C.e ((F.h x : ℤ) : C.K) h2K hsh0 hsh q cE (G.r s)
      hr2 hgood hT hb3 hb4 g P hPr hfrob hgK hPq (by rw [← heq]; exact hcard)
  · obtain ⟨Cc, hCc⟩ := ActualConj.exists (S := addrSupport C.K (F.h x) ℓ) I.h2
      (fun κ v w hw => addrSupport_conjStable (F.h x) ℓ κ v w hw)
    have hconj : conjPlace Cc.κ q'' = (q : HeightOneSpectrum (𝓞 C.K)) :=
      conjPlace_eq_of_ne I.h2 Cc.κ hCc (G.r s) hrp _ q'' hqr hrq'' (Ne.symm heq)
    have hq''S : q'' ∉ addrSupport C.K (F.h x) ℓ := by
      rw [addrSupport_conjStable (F.h x) ℓ Cc.κ q'' q (by rw [← hconj]; rfl)]
      exact hqS
    let w'' : NewPlaces C.K (addrSupport C.K (F.h x) ℓ) ((noChainPresOf I).S₀ s) :=
      ⟨q'', hq''S0, hq''S⟩
    have hdet := det_one_sub_frob_twist_dvd (Ecurve ℓ) C.e ((F.h x : ℤ) : C.K) h2K hsh0 hsh w'' cE
      (G.r s) hr2 hgood hT hb3 hb4 g P hPr hfrob hgK rfl hcard
    obtain ⟨γ, hγ⟩ := ZInQ.Manuscript.RC.Wiring.frobConjugatePlaces_proved _ Cc w'' q hconj.symm
    have hV : (twistK ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K)).map ↑Cc.κ =
        twistK ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) := by
      rw [twistK_map, ZInQ.Manuscript.RC.KummerMaps.tate_baseChange_map_kappa (Ecurve ℓ) Cc,
        map_intCast]
    have hc := det_one_sub_smul_act_conj
      (twistK ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K)) (1 : ℤ_[2]) γ
      (Cc.conj (urFrobElt C.K w''))
    simp only [one_smul] at hc
    rw [hγ, hc, det_one_sub_act_conj_kappa Cc _ hV]
    exact hdet

end Main

/-! ### The stage rows of the address theorem -/

section Adapter

open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs StartPin0 NoChainPrints noChainPresOf ncGs)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2 (StageRowsAt addrSupport_subset_S₀ isElliptic_addrCurve
  fullTorsion_addrSupport)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (coreCoefK)
open ZInQ.Manuscript.RC.CoefModules (acoefTop acoefTop_discrete)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ)
  (kSel : ℕ → ℤ → ℤ) (h : ℤ) (hℓ : 0 < ℓ) {F : ZInQ.Manuscript.RC.Family}
  (x : ZInQ.Manuscript.RC.Addr F.b) (hx0 : F.h x ≠ 0)

/-- **The stage rows of `nc_centralKummerDims_addr` with the moving trace bound discharged**: for
the moving character carrying the trace bounds, the rows `StageRowsAt` at the retained stages
follow from the other rows (stated as functions of the trace bound) and
`movingTraceBound_noChain`. PROVED. -/
theorem hrows_of_moving {D : ZInQ.Manuscript.RC.RCData ℓ} {cE : ℕ}
    (G : GenuineFamilyMovingCharacterT (coreCoefK D₀ kSel ℓ h hℓ).K ℓ F.Q cE)
    (I : NoChainInputs (C := coreCoefK D₀ kSel ℓ h hℓ) (D := D) (x := x)
      G.toGenuineFamilyMovingCharacter)
    (cd : CCLData (coreCoefK D₀ kSel ℓ h hℓ)) (hcomp : CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : ∀ s, StartPin0 (noChainPresOf I) s)
    (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toGenuineFamilyMovingCharacter.toFamily)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (e : ℕ)
    (hsq : ∀ i, (G.I i).sqrtD ^ 2 = algebraMap ℚ Qbar (D.kfin : ℚ))
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hrows' : haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
      ∀ s', s' + 1 ∈ ncGs I cd hcomp hrk P pr hsplit U hU →
        letI := acoefTop (s' + 1); haveI := acoefTop_discrete (s' + 1)
        MovingTraceBound (S := addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ)
            (S₀ := (noChainPresOf I).S₀ (s' + 1))
            (twistK ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K)
              ((F.h x : ℤ) : (coreCoefK D₀ kSel ℓ h hℓ).K)) cE →
          StageRowsAt (addrSupport_subset_S₀ I (s' + 1))
            ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K) (s' + 1)
            ((noChainPresOf I).sh (s' + 1)) ((noChainPresOf I).hs (s' + 1))
            ((noChainPresOf I).hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1))
            ((noChainPresOf I).ξ (s' + 1)) ((noChainPresOf I).ψf (s' + 1) (s' + 1))
            (placesTwoN (coreCoefK D₀ kSel ℓ h hℓ).K ℓ) ((noChainPresOf I).hΨ (s' + 1) (s' + 1))
            (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0) e cE) :
    haveI := isElliptic_addrCurve (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0
    ∀ s', s' + 1 ∈ ncGs I cd hcomp hrk P pr hsplit U hU →
      letI := acoefTop (s' + 1); haveI := acoefTop_discrete (s' + 1)
      StageRowsAt (addrSupport_subset_S₀ I (s' + 1))
        ((Ecurve ℓ).baseChange (coreCoefK D₀ kSel ℓ h hℓ).K) (s' + 1)
        ((noChainPresOf I).sh (s' + 1)) ((noChainPresOf I).hs (s' + 1))
        ((noChainPresOf I).hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1))
        ((noChainPresOf I).ξ (s' + 1)) ((noChainPresOf I).ψf (s' + 1) (s' + 1))
        (placesTwoN (coreCoefK D₀ kSel ℓ h hℓ).K ℓ) ((noChainPresOf I).hΨ (s' + 1) (s' + 1))
        (fullTorsion_addrSupport (coreCoefK D₀ kSel ℓ h hℓ).K (F.h x) ℓ hℓ hx0) e cE :=
  fun s' hs' => hrows' s' hs' (movingTraceBound_noChain G I hx0 hsq hT (s' + 1))

end Adapter

end ZInQKernel.OneProof.R16.MovingTraceF
