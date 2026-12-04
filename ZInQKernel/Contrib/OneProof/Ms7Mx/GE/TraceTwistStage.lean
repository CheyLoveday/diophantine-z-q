import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistMain
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreClassTwist

/-!
# G-E, E4.5 (D), part 4: `E2TraceCoherenceχ` for the twisted stage

Manuscript `diophantine_zq.tex`, tex 2914–2936, 3289–3295, 3912–3916. The isolated `Prop`
`E2TraceCoherenceχ` of `FibreClassTwist` is PROVED here for the stage's own E2 inputs `I`
(conductor `I.d = h r`, anchored datum `I.datum`) and the `χ_h`-twisted stage of the same datum:
the `χ`-weighted trace of the stage's actual point is `ε • W` read in `E(K_S)`, `W` the twisted
stage's weighted point and `ε = χ_h(σ_r)`. (The `χ`-version of main's
`Ms3Coherence.actualTrace_actualPt_zero_eq`.)

* `inclPt_eps_W` (PROVED): `ε • W` in `E(F)` is `Σ_ρ χ_h(ρ) ρ y_{hr}`;
* `incS_actualTraceχ_stage` (PROVED);
* `condH`, `condHS` (PROVED: the conductor of `H_h` lies in the stage's supports);
* **`actualTraceχ_heegnerActual_eq`** (PROVED; the `χ`-version of main's
  `actualTrace_heegnerActual_eq`);
* **`e2TraceCoherenceχ_twisted`** (PROVED, term-mode as main's `actualTrace_actualPt_zero_eq`),
  **`hdivH_stage`** (PROVED): the coherence and the division points that `fibreStageInputsχ`
  takes, from the stage's inputs.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData GalQ)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.BaseZeroAssembly
open WeierstrassCurve WeierstrassCurve.Affine TensorProduct
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST
open NumberField IsDedekindDomain

attribute [local instance] charZero_sub

/-! ### The twisted weighted point in `E(F)` -/

section Eps

variable {K : Type} [Field K] [NumberField K]
variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}
  {c r : ℕ} [NeZero c] [NeZero r] {s : ringField K c} {a : K}

/-- **`ε • W` is the `χ_h`-weighted trace of `y_{hr}` in `E(F)`** (PROVED; `ε² = 1`). -/
theorem inclPt_eps_W (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    inclPt E c r (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) •
        (twistedStageAt hN hA hadm hspl hs hs0).W) =
      ∑ ρ, ((chiF r hs hs0 ρ : ℤˣ) : ℤ) • galAct E ρ (stageYhr hA c r hadm) := by
  rw [map_zsmul]
  change ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • inclPt E c r
      ((((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r - 2) •
        basePointχ hA (admissible_coprime_d hadm) hs hs0) = _
  rw [twisted_hW hN hA hadm hspl hs hs0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [actχ_apply, map_zsmul, smul_comm (((chiF r hs hs0 δ : ℤˣ) : ℤ)), smul_smul, smul_smul,
    units_mul_self, one_mul]

end Eps

/-! ### The stage of the staged presentation -/

section Stage

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ}

/-- **The `χ`-weighted trace of an actual Heegner point of conductor `hr` at the stage `t + 1`,
read in `E(K̄)`** (PROVED), for an anchored datum with `(h, r)` admissible and a square root of
`h_x` in `H_h`. -/
theorem incS_actualTraceχ_stage {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} {H : HeegnerPointData (Ecurve ℓ)}
    (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H) {Tp : Finset P.ι}
    {S'' : Set (HeightOneSpectrum (𝓞 C.K))} (h'' : S'' ⊆ P.S (t + 1)) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (H.N * H.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 C.K), (d : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 C.K), ((2 ^ (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v)
    (hα : fixH (h''.trans (Set.Subset.refl (P.S (t + 1)))) (heegnerL d hSd) ≤
      (alphaInfl (Δ := (Acoef (t + 1))ˣ) (P.hS (t + 1)) (P.sh (t + 1)) (P.hs (t + 1))
        (P.hs0 (t + 1)) (P.piU (t + 1))).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (P.place (t + 1) j).1 ∉ S'')
    {c r : ℕ} [NeZero c] [NeZero r] (hdr : d = c * r) (hadm : H.Admissible c r)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((Fam.h x : ℤ) : C.K)) (hw0 : w ≠ 0) :
    incS (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K)
      (actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1))
        (let mk := heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1)) (P.hS (t + 1))
          (Set.Subset.refl (P.S (t + 1))) (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
          (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1)) (MonoidHom.id _) P.Pk
         mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1)) (P.place (t + 1)) (Tp := Tp) hA
          h'' d hcop hSd hmS hgood hα hplace)) =
      compQ (Ecurve ℓ) κ.toAlgHom (Point.map (W' := (Ecurve ℓ).toAffine)
        (embQ κ (stageFieldAt C.K c r))
        (∑ ρ, ((chiF r hw hw0 ρ : ℤˣ) : ℤ) • galAct (Ecurve ℓ) ρ (stageYhr hA c r hadm))) := by
  subst hdr
  let mk := incS_actualTraceχ_eq (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1)) (P.hS (t + 1))
    (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1))
    (P.piU (t + 1)) (MonoidHom.id _) P.Pk
  exact mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1))
    (P.place (t + 1)) (MonoidHom.id _) (chiG P (t + 1)) hA h'' c r hcop hSd hmS hgood hα hplace
    hadm hw hw0 (fun δ => quadChar_eq_chiF κ (P.hS (t + 1))
      (h''.trans (Set.Subset.refl (P.S (t + 1)))) c r hSd (P.sh (t + 1)) (P.hs (t + 1))
      (P.hs0 (t + 1)) hw hw0 δ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The conductor of `H_h` lies in the stage's support `S₀` (PROVED). -/
theorem condH (I : E2ChainInputsS P t) {c r : ℕ} [NeZero c] [NeZero r] (hd : I.d = c * r) :
    ∀ v : HeightOneSpectrum (𝓞 C.K), v.asIdeal ∣ (conductorOrder C.K c).conductor →
      v ∈ P.S₀ (t + 1) :=
  cond_primes c fun v hv => I.hdS0 v (by
    rw [hd, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hv)

omit [(Ecurve ℓ).IsElliptic] in
/-- The conductor of `H_h` lies in the stage's support `S` (PROVED). -/
theorem condHS (I : E2ChainInputsS P t) {c r : ℕ} [NeZero c] [NeZero r] (hd : I.d = c * r) :
    ∀ v : HeightOneSpectrum (𝓞 C.K), v.asIdeal ∣ (conductorOrder C.K c).conductor →
      v ∈ P.S (t + 1) :=
  fun v hv => P.hS (t + 1) (condH I hd v hv)

/-- **The `χ`-weighted trace of an actual Heegner point of conductor `hr` at the stage `t + 1` is
`ε • W` read in `E(K_S)`** (PROVED; the `χ`-version of main's `actualTrace_heegnerActual_eq`), for
an anchored datum with `(h, r)` admissible and split, and a square root of `h_x` in `H_h`. -/
theorem actualTraceχ_heegnerActual_eq {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} {H : HeegnerPointData (Ecurve ℓ)}
    (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H) {Tp : Finset P.ι}
    {S'' : Set (HeightOneSpectrum (𝓞 C.K))} (h'' : S'' ⊆ P.S (t + 1)) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (H.N * H.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 C.K), (d : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 C.K), ((2 ^ (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v)
    (hα : fixH (h''.trans (Set.Subset.refl (P.S (t + 1)))) (heegnerL d hSd) ≤
      (alphaInfl (Δ := (Acoef (t + 1))ˣ) (P.hS (t + 1)) (P.sh (t + 1)) (P.hs (t + 1))
        (P.hs0 (t + 1)) (P.piU (t + 1))).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (P.place (t + 1) j).1 ∉ S'')
    {c r : ℕ} [NeZero c] [NeZero r] (hdr : d = c * r) (hN : H.NormRelations)
    (hadm : H.Admissible c r) (hspl : jacobiSym H.DK r = 1)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((Fam.h x : ℤ) : C.K)) (hw0 : w ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 C.K), v.asIdeal ∣ (conductorOrder C.K c).conductor →
      v ∈ P.S (t + 1)) :
    actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1))
        (let mk := heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1)) (P.hS (t + 1))
          (Set.Subset.refl (P.S (t + 1))) (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
          (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1)) (MonoidHom.id _) P.Pk
         mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1)) (P.place (t + 1)) (Tp := Tp) hA
          h'' d hcop hSd hmS hgood hα hplace) =
      inclH (Ecurve ℓ) (P.S (t + 1)) c hS
        (((epsAt hA hadm hspl hw hw0 : ℤˣ) : ℤ) • (twistedStageAt hN hA hadm hspl hw hw0).W) := by
  apply incS_injective (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K)
  rw [incS_inclH (Ecurve ℓ) (P.S (t + 1)) c hS κ r, inclPt_eps_W hN hA hadm hspl hw hw0]
  exact incS_actualTraceχ_stage hA h'' d hcop hSd hmS hgood hα hplace hdr hadm hw hw0

/-- **`E2TraceCoherenceχ` for the stage's own inputs and the twisted stage of their datum**
(PROVED; the `χ`-version of main's `actualTrace_actualPt_zero_eq`, by the same term-mode
application): the `χ`-weighted trace of `I.actualPt 0` (conductor `I.d = h r`) is `ε • W` read in
`E(K_S)`. -/
theorem e2TraceCoherenceχ_twisted (I : E2ChainInputsS P t) {c r : ℕ} [NeZero c] [NeZero r]
    (hd : I.d = c * r) (hN : I.datum.NormRelations) (hadm : I.datum.Admissible c r)
    (hspl : jacobiSym I.datum.DK r = 1)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((Fam.h x : ℤ) : C.K)) (hw0 : w ≠ 0) :
    E2TraceCoherenceχ t I (inclH (Ecurve ℓ) (P.S (t + 1)) c (condHS I hd))
      (((epsAt I.anchor hadm hspl hw hw0 : ℤˣ) : ℤ) •
        (twistedStageAt hN I.anchor hadm hspl hw hw0).W) :=
  haveI : NeZero (chainCond I.d P.ps 0) := ⟨(I.chainCond_pos 0).ne'⟩
  actualTraceχ_heegnerActual_eq I.anchor (I.classSupport_subset 0) (chainCond I.d P.ps 0)
    (I.hcop 0) (I.hSd 0) (I.hm 0) (I.hgood' 0) (I.hα 0) (I.hpl 0) hd hN hadm hspl hw hw0
    (condHS I hd)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The division points that `fibreStageInputsχ` takes**, from the stage's inputs (PROVED). -/
theorem hdivH_stage (I : E2ChainInputsS P t) {c r : ℕ} [NeZero c] [NeZero r] (hd : I.d = c * r)
    [((Ecurve ℓ).baseChange C.K).IsElliptic] :
    ∀ X : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point,
      ∃ Y : PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K),
        ((2 ^ (t + 1) : ℕ) : ℤ) • Y = inclH (Ecurve ℓ) (P.S (t + 1)) c (condHS I hd) X :=
  hdivH (Ecurve ℓ) (P.S (t + 1)) c (condHS I hd) (P.hS (t + 1)) (condH I hd)
    (pow_ne_zero _ two_ne_zero)
    (fun v hv => I.htwo v (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood

end Stage

/-! ### The fibre stage at an address with `h_x ≠ 1`, all of G-E's fields PROVED -/

section Fibre

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop ptSAction

open scoped PowerSeries.WithPiTopology

open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroLimit

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {Gs : Set ℕ}

/-- **One retained stage of (4.5) on the fibre `t = 0` at an address with `h_x ≠ 1`, from the
stage's own inputs** (definition): `fibreStageInputsχ` at the `χ_h`-twisted stage of the
stage's datum, with the coherence (`e2TraceCoherenceχ_twisted`) and the division points
(`hdivH_stage`) PROVED. The remaining inputs are those of main's `fibreStageInputsCanonical`
(the comparison, the two local facts, the Kummer cycle of `P^χ` and its model coordinates). -/
def fibreStageInputsTwisted [((Ecurve ℓ).baseChange C.K).IsElliptic]
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {c r : ℕ} [NeZero c] [NeZero r] (hd : (I t hs).d = c * r)
    (hN : (I t hs).datum.NormRelations) (hadm : (I t hs).datum.Admissible c r)
    (hspl : jacobiSym (I t hs).datum.DK r = 1)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((Fam.h x : ℤ) : C.K)) (hw0 : w ≠ 0)
    (hC : ZInQ.Contrib.OneProof.Ms2Heegner.FibreCochainComparison P (t + 1))
    (honto : ∀ c : (stageFibreData P (t + 1)).L.X 0,
      (stageFibreData P (t + 1)).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P (t + 1)).ι.f 0 0 rfl w = c)
    (hinj : ∀ u : (stageFibreData P (t + 1)).U.X 1,
      (stageFibreData P (t + 1)).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P (t + 1)).L.X 0,
        (stageFibreData P (t + 1)).ι.f 1 1 rfl u = (stageFibreData P (t + 1)).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = u)
    (jG : (stageFibreData P (t + 1)).G.X 1) (jU : (stageFibreData P (t + 1)).U.X 1)
    (jL : (stageFibreData P (t + 1)).L.X 0)
    (hjG : (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0)
    (hjU : (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0)
    (hj : (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
      (stageFibreData P (t + 1)).L.d 0 1 rfl jL)
    (hjcls : fibClsχ P (t + 1) jG =
      ((((epsAt (I t hs).anchor hadm hspl hw hw0 : ℤˣ) : ℤ)) •
        kummerMapχ (inclH (Ecurve ℓ) (P.S (t + 1)) c (condHS (I t hs) hd))
          (hdivH_stage (I t hs) hd))
        (basePointχ (I t hs).anchor (admissible_coprime_d hadm) hw hw0))
    (jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((jG, jU, jL) : selT (stageFibreData P (t + 1)) 1))
        ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    FibreStageInputs (basePointχ (I t hs).anchor (admissible_coprime_d hadm) hw hw0) 1 Q hs :=
  fibreStageInputsχ I Q hs (inclH (Ecurve ℓ) (P.S (t + 1)) c (condHS (I t hs) hd))
    (hdivH_stage (I t hs) hd) (twistedStageAt hN (I t hs).anchor hadm hspl hw hw0)
    (epsAt (I t hs).anchor hadm hspl hw hw0) hC
    (e2TraceCoherenceχ_twisted (I t hs) hd hN hadm hspl hw hw0)
    honto hinj jG jU jL hjG hjU hj hjcls jay hjay

end Fibre

end ZInQ.Contrib.OneProof.Ms7Mx.GE
