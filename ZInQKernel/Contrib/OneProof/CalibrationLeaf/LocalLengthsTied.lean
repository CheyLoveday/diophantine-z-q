import ZInQKernel.Contrib.OneProof.CalibrationLeaf.TiedModel
import ZInQKernel.Contrib.OneProof.RC.CalLocalLengths.Calibration

/-!
# The calibration leaf: the local actions and the local lengths of the tied model

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4066–4080: the central
full/Kummer quotient has degree-two length `v₂ N` at the two places above the moving prime and
length two at each active place), with the local finite duality cited at tex 3442–3445.

The local-action route (`GenuineLengthBlockModelP`, `CalibrationModelHKL2P`) derives the local
lengths from the actual Galois action at the moving and active places and the printed local
duality `MilneLocalDualityOrder` (Milne, *Arithmetic Duality Theorems*, I.2.3). Its suppliers
(`MovingPrimeData.localAction`, `activeLocalAction_of_split_squarefree`, both PROVED in the tree)
produce the actions. This file runs that route on the tied model `CalibrationModelUTCore`
(`TiedModel.lean`), with the moving action built on the model's own Frobenius lift `frob`, the one
whose matrix is conjugate to the integral Frobenius `Fr_ℤ` of the local blocks.

* `mem_asIdeal_iff_dvd`: at a place above a rational prime `r`, an integer lies in the place iff
  `r` divides it. PROVED.
* `movingLocalAction_of_lift`: for a moving prime tied to the curve (`MovingPrimeData`) that splits
  into two places of a quadratic field, **every** arithmetic Frobenius lift `φ` at either place
  carries a `MovingLocalAction` with `frob = φ` (trace `a_r` and determinant `r` on the Tate module
  of `E`, quadratic sign `χ`, unramified untwisted torsion and sign); from the existing GLUE leaf
  `FrobeniusTrace E` (the trace of a Frobenius on the Tate module is `a_r`; the tree records its
  printed sources in Silverman, AEC, 2nd ed., VII.3.1(b), VII.4.1, V.2.3.1). PROVED.
* `CalibrationModelUTCore.movAction`, `movAction'`: the actions at the two places above the moving
  prime, with the model's lifts. `trace_FrZ_of_galois`, `det_FrZ_of_galois`, `hFtr_of_galois`,
  `hFdet_of_galois`: **the Galois tie recovers the trace and determinant fields of the local
  blocks** (`tr Fr(0) = a_r`, `det Fr(0) = r`). PROVED.
* `lengthMov_of_duality`, `lengthMov'_of_duality`: from `MilneLocalDualityOrder`, the degree-two
  length at each place above the moving prime is `v₂ N`, `N = r + 1 − χ a_r`, at every large
  precision. PROVED (from the print).
* `ActiveSplit`: at every active place, the prime below it is odd, prime to `3ℓ`, and has a second
  place in the support (it splits in `K`) — the hypotheses of the active supplier.
  `activeAction`: the active action (a genuine inertia element fixing the untwisted torsion and
  negating `√h`), for `h_x` squarefree. `lengthAct_of_duality`: the degree-two length at each
  active place is two. PROVED (from the print).
* `lengths_of_duality`: the three length statements together.

Kind: definitions and PROVED theorems; the inputs are the existing PRINT leaf
`MilneLocalDualityOrder` (Milne ADT I.2.3) and the existing GLUE leaf `FrobeniusTrace (Ecurve ℓ)`;
`ActiveSplit` and `Squarefree h_x` are hypotheses of the active lengths. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)

/-! ### Places above a rational prime -/

section Places

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- **At a place above a prime `r`, an integer `m` lies in the place iff `r ∣ m`.** PROVED. -/
theorem mem_asIdeal_iff_dvd (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (hr : r.Prime)
    (hAbove : (r : 𝓞 K) ∈ v.asIdeal) (m : ℤ) : (m : 𝓞 K) ∈ v.asIdeal ↔ (r : ℤ) ∣ m := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hI : v.asIdeal.under ℤ = Ideal.span {(r : ℤ)} := by
    symm
    apply (Int.ideal_span_isMaximal_of_prime r).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top)
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_under]
    simpa using hAbove
  change m ∈ v.asIdeal.under ℤ ↔ _
  rw [hI, Ideal.mem_span_singleton]

end Places

/-! ### The moving action of an arbitrary Frobenius lift -/

section Moving

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {s : KS K S} {hs0 : s ≠ 0}

/-- **Every arithmetic Frobenius lift at a place above the moving prime carries the moving local
action** (tex 4066–4071): the variant of `MovingPrimeData.localAction` with the lift prescribed.
PROVED (from `FrobeniusTrace`). -/
def movingLocalAction_of_lift {ℓ r : ℕ} {hZ a χ : ℤ} [(Ecurve ℓ).IsElliptic]
    [Algebra.IsQuadraticExtension ℚ K] (M : MovingPrimeData ℓ hZ r a χ)
    (v w : Places K S) (hne : v ≠ w)
    (hAbove : (r : 𝓞 K) ∈ v.1.asIdeal) (hw : (r : 𝓞 K) ∈ w.1.asIdeal)
    {hs : s ^ 2 = algebraMap K (KS K S) (hZ : K)}
    (hT : FrobeniusTrace (Ecurve ℓ)) (φ : Gloc K v.1) (hφ : urRes K v.1 φ = frobElt (eUr K v.1)) :
    MovingLocalAction (Ecurve ℓ) s hs hs0 v r a χ := by
  let _ : Fact r.Prime := ⟨M.hprime⟩
  have hbad : ¬ (r : ℤ) ∣ 6 * (ℓ : ℤ) := by
    intro hd
    apply M.hgood
    rw [show (6 : ℤ) * hZ * (ℓ : ℤ) = hZ * (6 * (ℓ : ℤ)) by ring]
    exact Dvd.dvd.mul_left hd _
  have hv := mem_asIdeal_iff_dvd v.1 M.hprime hAbove
  have h2 : (2 : 𝓞 K) ∉ v.1.asIdeal := fun h2 =>
    hbad (dvd_mul_of_dvd_left ((hv 2).1 (by simpa using h2) |>.trans (by decide : (2 : ℤ) ∣ 6)) _)
  have h3 : (3 : 𝓞 K) ∉ v.1.asIdeal := fun h3 =>
    hbad (dvd_mul_of_dvd_left ((hv 3).1 (by simpa using h3) |>.trans (by decide : (3 : ℤ) ∣ 6)) _)
  have hℓ : (ℓ : 𝓞 K) ∉ v.1.asIdeal := fun hℓ =>
    hbad (Dvd.dvd.mul_left ((hv (ℓ : ℤ)).1 (by simpa using hℓ)) _)
  have hGood : HasGoodReductionAt ((Ecurve ℓ).baseChange K) v.1 := by
    rw [tate_ecurve_baseChange]
    exact hasGoodReductionAt_curveEll v.1 (valuation_natCast_eq_one v.1 hℓ) h2 h3
  have hr2 : r ≠ 2 := by
    intro he
    have ho := M.odd
    rw [he] at ho
    exact (by decide : ¬ Odd (2 : ℕ)) ho
  have hQ : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r := by
    simpa only [Ecurve, Int.cast_natCast] using
      ZInQ.Manuscript.RC.Nonvanishing.goodAt_curve M.hprime hbad
  have hRed : ((ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map
      (Int.castRingHom (ZMod r))) = ZInQ.Manuscript.PoleRC.curveF ((ℓ : ℤ) : ZMod r) := by
    ext <;> simp [ZInQ.Contrib.CloudB3RC53.Calibration.E0Z, ZInQ.Manuscript.PoleRC.curveF]
  have ha : (Ecurve ℓ).LFunction r = a := by
    rw [M.htrace, hRed]
    simpa only [Ecurve, Int.cast_natCast] using
      ZInQ.Manuscript.RC.KSplit.LFunction_curve_apply_prime (ℓ : ℤ) r hbad
  have hR : ¬ (r : ℤ) ∣ hZ :=
    fun hd => M.hgood (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 6) _)
  have hNorm := movingPrime_absNorm_of_two_places M.hprime v w hne hAbove hw
  have H := moving_isFrobAt_of_residueDegreeOne v M.hprime hAbove hNorm
  have hsign (τ) (hτ : urRes K v.1 τ = frobElt (eUr K v.1)) :
      (quadChar s hs hs0 (locMap K S v.1 τ) : ℤ) = χ :=
    (localQuadChar_of_isFrobAt v τ M.hprime hr2 hR (H τ hτ)).trans M.hsign.symm
  refine ⟨φ, hφ, localUnramifiedTorsion_of_goodReduction _ v h2 hGood, ?_, ?_, ?_, hsign φ hφ⟩
  · intro σ hσ
    have hσφ : urRes K v.1 (σ * φ) = frobElt (eUr K v.1) := by
      rw [map_mul, hσ, one_mul, hφ]
    have he := Units.ext ((hsign _ hσφ).trans (hsign _ hφ).symm)
    have he' : quadChar s hs hs0 (locMap K S v.1 σ) *
        quadChar s hs hs0 (locMap K S v.1 φ) = 1 * quadChar s hs hs0 (locMap K S v.1 φ) := by
      simpa only [map_mul, one_mul] using he
    exact mul_right_cancel he'
  · rw [localTateMatrix, trace_tateMatrix, hT r M.hprime hr2 hQ _ (H φ hφ), ha]
  · rw [localTateMatrix, det_tateMatrix,
      ZInQ.Manuscript.RC.GlueSweep.Tate.det_tateRep_eq_of_isFrobAt (Ecurve ℓ) hr2 (H φ hφ)]

/-- The action built on a prescribed lift has that lift as its Frobenius. PROVED. -/
theorem movingLocalAction_of_lift_frob {ℓ r : ℕ} {hZ a χ : ℤ} [(Ecurve ℓ).IsElliptic]
    [Algebra.IsQuadraticExtension ℚ K] (M : MovingPrimeData ℓ hZ r a χ)
    (v w : Places K S) (hne : v ≠ w)
    (hAbove : (r : 𝓞 K) ∈ v.1.asIdeal) (hw : (r : 𝓞 K) ∈ w.1.asIdeal)
    {hs : s ^ 2 = algebraMap K (KS K S) (hZ : K)}
    (hT : FrobeniusTrace (Ecurve ℓ)) (φ : Gloc K v.1) (hφ : urRes K v.1 φ = frobElt (eUr K v.1)) :
    (movingLocalAction_of_lift (s := s) (hs0 := hs0) (hs := hs) M v w hne hAbove hw hT φ hφ).frob =
      φ := rfl

end Moving

/-! ### The tied model: actions, Frobenius, lengths -/

namespace CalibrationModelUTCore

open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps)

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b} [(Ecurve ℓ).IsElliptic]

section

variable (M : CalibrationModelUTCore B D hk vL G₀ Fam x)

/-- **The moving action at the first place above `r`, on the model's Frobenius lift.**
Kind: definition (PROVED from `FrobeniusTrace`). -/
def movAction (hT : FrobeniusTrace (Ecurve ℓ)) :
    MovingLocalAction (Ecurve ℓ) M.blocks.s M.blocks.hs M.blocks.hs0 M.blocks.wmov M.rmov M.amov
      M.chimov :=
  haveI := isQuadraticExtension_quadraticField hk
  movingLocalAction_of_lift M.moving M.blocks.wmov M.blocks.wmov' M.blocks.hwne M.blocks.hwmov
    M.blocks.hwmov' hT M.frob M.frob_ur

/-- **The moving action at the second place above `r`, on the model's second Frobenius lift.**
Kind: definition (PROVED from `FrobeniusTrace`). -/
def movAction' (hT : FrobeniusTrace (Ecurve ℓ)) :
    MovingLocalAction (Ecurve ℓ) M.blocks.s M.blocks.hs M.blocks.hs0 M.blocks.wmov' M.rmov M.amov
      M.chimov :=
  haveI := isQuadraticExtension_quadraticField hk
  movingLocalAction_of_lift M.moving M.blocks.wmov' M.blocks.wmov M.blocks.hwne.symm
    M.blocks.hwmov' M.blocks.hwmov hT M.frob' M.frob_ur'

/-- The moving actions use the model's lifts. PROVED. -/
theorem movAction_frob (hT : FrobeniusTrace (Ecurve ℓ)) :
    (M.movAction hT).frob = M.frob ∧ (M.movAction' hT).frob = M.frob' := ⟨rfl, rfl⟩

/-- **The Galois tie gives `tr Fr_ℤ = a_r`.** PROVED (from `FrobeniusTrace`). -/
theorem trace_FrZ_of_galois (hT : FrobeniusTrace (Ecurve ℓ)) :
    M.blocks.FrZ.trace = (M.amov : ℤ_[2]) := by
  obtain ⟨P, hP⟩ := M.hFrGal
  rw [hP, Matrix.trace_units_conj]
  exact (M.movAction hT).trace

/-- **The Galois tie gives `det Fr_ℤ = r`.** PROVED (from `FrobeniusTrace`). -/
theorem det_FrZ_of_galois (hT : FrobeniusTrace (Ecurve ℓ)) :
    M.blocks.FrZ.det = (M.rmov : ℤ_[2]) := by
  obtain ⟨P, hP⟩ := M.hFrGal
  rw [hP, Matrix.det_units_conj]
  exact (M.movAction hT).det

/-- **The same at the second place.** PROVED (from `FrobeniusTrace`). -/
theorem trace_det_FrZ_of_galois' (hT : FrobeniusTrace (Ecurve ℓ)) :
    M.blocks.FrZ.trace = (M.amov : ℤ_[2]) ∧ M.blocks.FrZ.det = (M.rmov : ℤ_[2]) := by
  obtain ⟨P, hP⟩ := M.hFrGal'
  rw [hP, Matrix.trace_units_conj, Matrix.det_units_conj]
  exact ⟨(M.movAction' hT).trace, (M.movAction' hT).det⟩

/-- **The trace field of the local blocks follows from the Galois tie**: `tr Fr(0) = a_r`.
PROVED (from `FrobeniusTrace`). -/
theorem hFtr_of_galois (hT : FrobeniusTrace (Ecurve ℓ)) :
    (M.blocks.Fr.map ZInQ.Manuscript.RC.central).trace = (M.amov : ℚ_[2]) := by
  rw [M.blocks.hFrZ, ← AddMonoidHom.map_trace]
  change ((M.blocks.FrZ.trace : ℤ_[2]) : ℚ_[2]) = _
  rw [M.trace_FrZ_of_galois hT, PadicInt.coe_intCast]

/-- **The determinant field of the local blocks follows from the Galois tie**: `det Fr(0) = r`.
PROVED (from `FrobeniusTrace`). -/
theorem hFdet_of_galois (hT : FrobeniusTrace (Ecurve ℓ)) :
    (M.blocks.Fr.map ZInQ.Manuscript.RC.central).det = (M.rmov : ℚ_[2]) := by
  rw [M.blocks.hFrZ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change ((M.blocks.FrZ.det : ℤ_[2]) : ℚ_[2]) = _
  rw [M.det_FrZ_of_galois hT, PadicInt.coe_natCast]

omit [(Ecurve ℓ).IsElliptic] in
/-- `N = r + 1 − χ a_r ≠ 0` and `χ = ±1` for the model's moving prime. PROVED. -/
theorem chi_and_norm :
    (M.chimov = 1 ∨ M.chimov = -1) ∧ (M.rmov : ℤ) + 1 - M.chimov * M.amov ≠ 0 :=
  ⟨M.moving.chimov_sign,
    (ZInQ.Manuscript.RC.Wiring.moving_odd_and_norm_ne_zero M.moving.chimov_sign M.hrmov M.hnd
      M.hcB).2⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- Full `2`-power torsion of the base change of `E` over the support of the local blocks. -/
theorem hFull_base (i : ℕ) :
    FullTorsion (QuadraticField D.kfin) M.blocks.S ((Ecurve ℓ).baseChange (QuadraticField D.kfin))
      (2 ^ i) := by
  simpa only [M.blocks.hW] using M.blocks.hFull i

/-- The moving-place degree-zero lengths, at a place carrying a moving action. -/
theorem lengthH0_moving (v : Places (QuadraticField D.kfin) M.blocks.S)
    (H : MovingLocalAction (Ecurve ℓ) M.blocks.s M.blocks.hs M.blocks.hs0 v M.rmov M.amov
      M.chimov) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) v 0) = 2 ^ (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov) * i) := by
  refine ⟨max 1 (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov)), fun i hi => ?_⟩
  simpa only [M.blocks.hW] using card_locH0_moving H M.chi_and_norm.1 M.chi_and_norm.2 i
    (by omega) ((le_max_right _ _).trans hi) (M.hFull_base i)

/-- **The degree-two length at the first place above the moving prime is `v₂ N`**, from the
printed local duality and the action of the model's Frobenius lift. PROVED (from
`MilneLocalDualityOrder`, `FrobeniusTrace`). -/
theorem lengthMov_of_duality (hM : MilneLocalDualityOrder) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) M.blocks.wmov 2) =
      2 ^ (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov) * i) :=
  length_H2_of_H0 hM M.blocks.hFull M.blocks.wmov (M.lengthH0_moving _ (M.movAction hT))

/-- **The same at the second place above the moving prime.** PROVED (from
`MilneLocalDualityOrder`, `FrobeniusTrace`). -/
theorem lengthMov'_of_duality (hM : MilneLocalDualityOrder) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) M.blocks.wmov' 2) =
      2 ^ (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov) * i) :=
  length_H2_of_H0 hM M.blocks.hFull M.blocks.wmov' (M.lengthH0_moving _ (M.movAction' hT))

end

/-- **The hypotheses of the active supplier at every active place**: the prime below the place
is odd, prime to `3ℓ`, divides `h_x`, and has a second place in the support of the local blocks
(it splits in `K`). -/
def ActiveSplit (M : CalibrationModelUTCore B D hk vL G₀ Fam x) : Prop :=
  ∀ a : Fin (2 * omega (Fam.h x)), ∃ (p : ℕ) (w : Places (QuadraticField D.kfin) M.blocks.S),
    p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ 3 * ℓ ∧ (p : ℤ) ∣ Fam.h x ∧
      (p : 𝓞 (QuadraticField D.kfin)) ∈ (M.blocks.act a).1.asIdeal ∧ w ≠ M.blocks.act a ∧
      (p : 𝓞 (QuadraticField D.kfin)) ∈ w.1.asIdeal

variable (M : CalibrationModelUTCore B D hk vL G₀ Fam x)

/-- **The active action at every active place**, from the split active supplier: a genuine inertia
element fixes the untwisted torsion and negates `√h_x`. PROVED. -/
theorem activeAction (hsq : Squarefree (Fam.h x)) (hA : M.ActiveSplit)
    (a : Fin (2 * omega (Fam.h x))) :
    ActiveLocalAction ((Ecurve ℓ).baseChange (QuadraticField D.kfin)) M.blocks.s M.blocks.hs
      M.blocks.hs0 (M.blocks.act a) := by
  have := isQuadraticExtension_quadraticField hk
  obtain ⟨p, w, hp, hp2, hp3, hd, hv, hne, hw⟩ := hA a
  have hmem := mem_asIdeal_iff_dvd (M.blocks.act a).1 hp hv
  have h2 : (2 : 𝓞 (QuadraticField D.kfin)) ∉ (M.blocks.act a).1.asIdeal := fun h2 => by
    have : (p : ℤ) ∣ 2 := (hmem 2).1 (by simpa using h2)
    have : p ∣ 2 := by exact_mod_cast this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h3 : (3 : 𝓞 (QuadraticField D.kfin)) ∉ (M.blocks.act a).1.asIdeal := fun h3 =>
    hp3 (((hmem 3).1 (by simpa using h3)).mul_right _)
  have hℓ : (ℓ : 𝓞 (QuadraticField D.kfin)) ∉ (M.blocks.act a).1.asIdeal := fun hℓ =>
    hp3 (((hmem (ℓ : ℤ)).1 (by simpa using hℓ)).mul_left _)
  have hGood : HasGoodReductionAt ((Ecurve ℓ).baseChange (QuadraticField D.kfin))
      (M.blocks.act a).1 := by
    rw [tate_ecurve_baseChange]
    exact hasGoodReductionAt_curveEll _ (valuation_natCast_eq_one _ hℓ) h2 h3
  exact activeLocalAction_of_split_squarefree _ hp hp2 (M.blocks.act a) w hne.symm hv hw hGood hsq
    hd

/-- **The degree-two length at each active place is two**, from the printed local duality and the
active action. PROVED (from `MilneLocalDualityOrder`). -/
theorem lengthAct_of_duality (hM : MilneLocalDualityOrder) (hsq : Squarefree (Fam.h x))
    (hA : M.ActiveSplit) (a : Fin (2 * omega (Fam.h x))) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) (M.blocks.act a) 2) = 2 ^ (2 * i) := by
  apply length_H2_of_H0 hM M.blocks.hFull (M.blocks.act a)
  refine ⟨1, fun i hi => ?_⟩
  simpa only [M.blocks.hW] using card_locH0_active (M.blocks.act a) (M.activeAction hsq hA a)
    ecurve_torsTwo_fixed i (by omega) (M.hFull_base i)

/-- **The local lengths of the tied model** (tex 4066–4080): `v₂ N` at both places above the moving
prime, two at each active place, at every large precision. PROVED (from `MilneLocalDualityOrder`,
`FrobeniusTrace`). -/
theorem lengths_of_duality (hM : MilneLocalDualityOrder) (hT : FrobeniusTrace (Ecurve ℓ))
    (hsq : Squarefree (Fam.h x)) (hA : M.ActiveSplit) :
    (∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) M.blocks.wmov 2) =
      2 ^ (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov) * i)) ∧
    (∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i (centralChar i M.blocks.s M.blocks.hs
        M.blocks.hs0) M.blocks.wmov' 2) =
      2 ^ (padicValInt 2 ((M.rmov : ℤ) + 1 - M.chimov * M.amov) * i)) ∧
    ∀ a : Fin (2 * omega (Fam.h x)), ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (locH M.blocks.W i
        (centralChar i M.blocks.s M.blocks.hs M.blocks.hs0) (M.blocks.act a) 2) = 2 ^ (2 * i) :=
  ⟨M.lengthMov_of_duality hM hT, M.lengthMov'_of_duality hM hT,
    M.lengthAct_of_duality hM hsq hA⟩

end CalibrationModelUTCore

end ZInQ.Manuscript.RC.CalibrationLeaf
