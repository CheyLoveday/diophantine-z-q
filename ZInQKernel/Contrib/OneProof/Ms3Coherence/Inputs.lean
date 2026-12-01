import ZInQKernel.Contrib.OneProof.Ms3Coherence.Anchor
import ZInQKernel.Contrib.OneProof.Ms3Coherence.TraceBridge
import ZInQKernel.Contrib.OneProof.Ms2Heegner.StageCoherence

/-!
# The stage inputs with the Heegner datum as a field, and the trace coherence of a stage

Manuscript `diophantine_zq.tex`, tex 2914–2936 (one choice of CM points `x_d` for all conductors,
by compatible lattices and the fixed orientations at `N`; the old conductor is any `d` in use),
tex 2847–2855 (at the address `0` the conductor of the finite character is the moving prime) and
tex 3912–3916 (at the base, the class of the stage `i` is that of the point of conductor `r_i`,
compared with the weighted point `W_{r_i} = Tr y_{r_i}`).

## The obstruction in the tree's stage inputs

`E2ChainInputsS.datum` is a `Classical.choose` (through `gx_step_heegner_at`) over data with the
anchor `FullAnchor` only, and the anchored stage of the base uses another `Classical.choose`
(`printDatum`). Neither choice is controlled by any input, and `FullAnchor` does not fix the
orientation at `N`, so the two conductor-one points may lie in different `Gal(H_1/K)`-orbits.

## What this file does

* `datum_normRelations` (PROVED): the tree's stage datum carries the norm relations (4.1);
* **`E2ChainInputsS'`** (data): the stage inputs with the Heegner datum as a field: the
  orientation `β`, the datum `H` with its norm relations and the pinned anchor
  (`OrientedAnchor`, tex 2915–2917); `E2ChainInputsS'.toE2ChainInputsS` is the adapter to the
  tree's inputs;
* `E2ChainInputsS'.actualPtH` (definition): lane E2's actual point of the stage built from the
  field datum (the same construction `heegnerActual` as `E2ChainInputsS.actualPt`);
* **`E2ChainInputsS'.traceCoherenceH`** (PROVED): its trace is the weighted point
  `W = Tr_{H_r/K} y_r` of the same datum when the base conductor is `r`;
* `E2StageFacts`, **`stageInputsOfAnchor`** (definition): the stage inputs built from a pinned
  anchor, with base conductor `d = r_{t+1}` and the anchor's CM points; the pins `d = r`, `cp`,
  `emb`, `κ`, `H` hold by `rfl` (`stageInputsOfAnchor_pins`);
* **`stageInputsOfAnchor_coherent`** (PROVED): at such a stage, the trace of lane E2's point is the
  weighted point of the anchored split-norm stage `splitNormStageOfAnchor` of the same datum;
* **`e2TraceCoherence_of_oriented`** (PROVED, printed orientation leaf): for the tree's inputs
  `I`, `E2TraceCoherence` holds against any anchored datum with the norm relations, the same
  parametrization, embedding and identification, and the same orientation at conductor one as
  the stage's datum, when the base conductor is the prime `r`;
* **`e2TraceCoherence_of_y1`** (PROVED, no printed leaf): the same when the stage's conductor-one
  point is the anchor's (the clause `y_eq` of `StageE2Coherent` at `n = 1`).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Coherence

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData CCLThm2_15AppliedWithUnits)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (actualTrace inclK E2TraceCoherence
  GrossHeegnerOrbitOrientation coprime_of_not_dvd_six)

open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ}

/-- **The tree's stage datum carries the norm relations (4.1)** (PROVED: the second component of
the specification of `gx_step_heegner_at`). -/
theorem datum_normRelations (I : E2ChainInputsS P t) : I.datum.NormRelations := by
  let _ := Classical.decEq (Places C.K (P.S₀ (t + 1)))
  have h := (Classical.choose_spec (gx_step_heegner_at (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ)
    (P.hS (t + 1)) (P.hS (t + 1)) (Set.Subset.refl (P.S (t + 1))) (t + 1) (P.sh (t + 1))
    (P.hs (t + 1)) (P.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1))
    (MonoidHom.id _) P.Pk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1))
    (StageRing (t + 1)) (P.place (t + 1)) I.normRelations)).snd.1
  exact h

/-! ### The stage inputs with the datum as a field -/

/-- **The stage inputs with the Heegner datum as a field** (tex 2914–2936): the tree's inputs
`E2ChainInputsS P t` together with the orientation `β mod 2N`, the datum `H` of CM points with the
norm relations (4.1), and the anchor of `H` pinned to tex 2915–2917 for the stage's
parametrization, embedding and identification. Kind: definition (data). -/
structure E2ChainInputsS' (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    extends E2ChainInputsS P t where
  /-- the orientation at `N` (the class of `B mod 2N`) -/
  β : ℤ
  /-- the datum of CM points -/
  H : HeegnerPointData (Ecurve ℓ)
  /-- its norm relations (4.1) -/
  hNR : H.NormRelations
  /-- its anchor, pinned to the fixed orientation (tex 2915–2917) -/
  hA : OrientedAnchor (Ecurve ℓ) C.K cp emb κ β H

namespace E2ChainInputsS'

variable (I : E2ChainInputsS' P t)

omit [(Ecurve ℓ).IsElliptic] in
/-- The chain conductors are prime to `N D_K` for the field datum (PROVED). -/
theorem hcopH (j : ℕ) :
    Nat.Coprime (chainCond I.d P.ps j) (I.H.N * I.H.DK.natAbs) := by
  rw [I.hA.full.anchor.1, I.hA.full.anchor.2.1]
  exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 (by ring))
    (I.toE2ChainInputsS.chainCond_coprime j)

/-- **Lane E2's actual point of conductor `d_j` built from the field datum** (tex 3080–3084,
3203–3215): `heegnerActual` as in `E2ChainInputsS.actualPt`, with the anchor of `H`.
Kind: definition. -/
def actualPtH (j : ℕ) :=
  haveI : NeZero (chainCond I.d P.ps j) := ⟨(I.toE2ChainInputsS.chainCond_pos j).ne'⟩
  let mk := heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1)) (P.hS (t + 1))
    (Set.Subset.refl (P.S (t + 1))) (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1)) (MonoidHom.id _) P.Pk
  mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1)) (P.place (t + 1)) (Tp := chainT P.pidx j)
    I.hA.full (I.toE2ChainInputsS.classSupport_subset j) (chainCond I.d P.ps j) (I.hcopH j)
    (I.toE2ChainInputsS.hSd j) (I.toE2ChainInputsS.hm j) (I.toE2ChainInputsS.hgood' j)
    (I.toE2ChainInputsS.hα j) (I.toE2ChainInputsS.hpl j)

/-- **The trace coherence for the field datum** (tex 2914–2936, 3912–3916): when the base
conductor is `r`, the trace over `G_{K,S}/G_{H_r}` of lane E2's actual point built from `H` is
the weighted point `W = Tr_{H_r/K} y_r` of `H`. Kind: PROVED (the trace bridge). -/
theorem traceCoherenceH {r : ℕ} [NeZero r] (hd : I.d = r) (hadm : I.H.Admissible 1 r) :
    actualTrace (MonoidHom.id (Acoef (t + 1))ˣ) (I.actualPtH 0) =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) (stageW I.hA.full hadm) :=
  haveI : NeZero (chainCond I.d P.ps 0) := ⟨(I.toE2ChainInputsS.chainCond_pos 0).ne'⟩
  actualTrace_heegnerActual_eq I.hA.full (I.toE2ChainInputsS.classSupport_subset 0)
    (chainCond I.d P.ps 0) (I.hcopH 0) (I.toE2ChainInputsS.hSd 0) (I.toE2ChainInputsS.hm 0)
    (I.toE2ChainInputsS.hgood' 0) (I.toE2ChainInputsS.hα 0) (I.toE2ChainInputsS.hpl 0) hd hadm

end E2ChainInputsS'

/-! ### The stage inputs built from the anchor -/

/-- **The support facts of a stage** (tex 2595–2603, 2729–2741, 2920–2921, 3455–3463,
4142–4146): the fields of `E2ChainInputsS` that are not fixed by the anchor, at the base
conductor `d = r_{t+1}`. Kind: definition (`Prop`). -/
structure E2StageFacts (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ) : Prop where
  /-- `k < 0` -/
  hk0 : D.kfin < 0
  /-- `k` is squarefree -/
  hksq : Squarefree D.kfin
  /-- `k ≡ 1 (mod 4)` -/
  hk4 : D.kfin % 4 = 1
  /-- `k ≠ -3` -/
  hk3 : D.kfin ≠ -3
  /-- the primes of `r_{t+1}` lie in the support of the stage -/
  hdS0 : ∀ v : HeightOneSpectrum (𝓞 C.K), ((G.r (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
    v ∈ P.S₀ (t + 1)
  /-- the primes above `2` lie in the support of the stage -/
  htwo : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1)
  /-- good reduction outside the support of the stage -/
  hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ P.S₀ (t + 1) →
    ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v
  /-- distinct indices carry the places of distinct primes -/
  hsep : ∀ i < P.ps.length, ∀ (p : P.ι) (c : Bool), p ≠ P.pidx i →
    ((P.ps.getD i 1 : ℕ) : 𝓞 C.K) ∉ (P.pl (p, c)).asIdeal
  /-- the step primes are admissible -/
  hq : ∀ i < P.ps.length, ¬ P.ps.getD i 1 ∣
    6 * chainCond (G.r (t + 1)) P.ps i * newformLevel (Ecurve ℓ) * (discr C.K).natAbs

/-- **The stage inputs built from the pinned anchor** (tex 2914–2921, 2847–2855): the anchor's
parametrization, embedding, identification, printed leaf, orientation and datum; the base
conductor `d = r_{t+1}`, which is admissible (`r ∤ 6 N D_K`, tex 2920–2921) and divisible by the
conductor of the character (`hθ`; at the address `0` this is `thetaCond_zero_dvd_self`).
Kind: definition. -/
def stageInputsOfAnchor (𝒜 : PinnedHeegnerAnchor (Ecurve ℓ) C.K)
    (hr6 : ¬ G.r (t + 1) ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
    (hθ : thetaCond Fam x (G.r (t + 1)) ∣ G.r (t + 1)) (F : E2StageFacts P t) :
    E2ChainInputsS' P t where
  cp := 𝒜.cp
  emb := 𝒜.emb
  κ := 𝒜.κ
  print := 𝒜.print
  hk0 := F.hk0
  hksq := F.hksq
  hk4 := F.hk4
  hk3 := F.hk3
  d := G.r (t + 1)
  hd := (G.r_prime (t + 1)).pos
  hd2 := coprime_of_not_dvd_six (G.r_prime (t + 1)) hr6
  hfd := hθ
  hdS0 := F.hdS0
  htwo := F.htwo
  hgood := F.hgood
  hsep := F.hsep
  hq := F.hq
  β := 𝒜.β
  H := 𝒜.H
  hNR := 𝒜.hNR
  hA := 𝒜.hA

omit [(Ecurve ℓ).IsElliptic] in
/-- **The stage built from the anchor uses `d = r_{t+1}` and the anchor's data** (PROVED, by
definition): the coherence clauses of tex 2914–2921. -/
theorem stageInputsOfAnchor_pins (𝒜 : PinnedHeegnerAnchor (Ecurve ℓ) C.K)
    (hr6 : ¬ G.r (t + 1) ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
    (hθ : thetaCond Fam x (G.r (t + 1)) ∣ G.r (t + 1)) (F : E2StageFacts P t) :
    (stageInputsOfAnchor 𝒜 hr6 hθ F).d = G.r (t + 1) ∧
      (stageInputsOfAnchor 𝒜 hr6 hθ F).cp = 𝒜.cp ∧
      (stageInputsOfAnchor 𝒜 hr6 hθ F).emb = 𝒜.emb ∧
      (stageInputsOfAnchor 𝒜 hr6 hθ F).κ = 𝒜.κ ∧
      (stageInputsOfAnchor 𝒜 hr6 hθ F).β = 𝒜.β ∧
      (stageInputsOfAnchor 𝒜 hr6 hθ F).H = 𝒜.H :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The stage built from the anchor is coherent with the anchored split-norm stage**
(tex 2914–2936, 3912–3916): the trace of lane E2's actual point of conductor `r_{t+1}` built from
the anchor's datum is the weighted point `W` of `splitNormStageOfAnchor` of the same datum at
`r_{t+1}`. Kind: PROVED. -/
theorem stageInputsOfAnchor_coherent (𝒜 : PinnedHeegnerAnchor (Ecurve ℓ) C.K)
    (hr6 : ¬ G.r (t + 1) ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
    (hrs : jacobiSym (discr C.K) (G.r (t + 1)) = 1)
    (hθ : thetaCond Fam x (G.r (t + 1)) ∣ G.r (t + 1)) (F : E2StageFacts P t) :
    haveI := movingPrime_neZero G (t + 1)
    actualTrace (MonoidHom.id (Acoef (t + 1))ˣ)
        ((stageInputsOfAnchor 𝒜 hr6 hθ F).actualPtH 0) =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1))
        (splitNormStageOfAnchor 𝒜.hNR 𝒜.hA.full (G.r (t + 1))
          (admissible_of_anchor 𝒜.hA.full (G.r_prime (t + 1)) hr6)
          (split_of_anchor 𝒜.hA.full hrs)).W :=
  haveI := movingPrime_neZero G (t + 1)
  (stageInputsOfAnchor 𝒜 hr6 hθ F).traceCoherenceH rfl
    (admissible_of_anchor 𝒜.hA.full (G.r_prime (t + 1)) hr6)

/-! ### The tree's stage inputs -/

/-- **`E2TraceCoherence` for the tree's inputs from the orientation** (tex 2914–2936,
3912–3916): if the stage uses the base conductor `r` (a prime outside `6 N D_K`, split in `K`)
and the parametrization, embedding and identification `(cp, emb, κ)`, and its datum has the
orientation `β` at conductor one, then for every anchored datum `H` (norm relations, same
`(cp, emb, κ)`, same orientation) the trace of lane E2's actual point of the stage is the weighted
point `W_r = Tr_{H_r/K} y_r` of `H`. Kind: PROVED from the trace bridge, the norm relations of both
data (`W_r = (a_r − 2) P`) and the printed orientation leaf (`P` agrees). -/
theorem e2TraceCoherence_of_oriented (I : E2ChainInputsS P t) {cp : CSTParam (Ecurve ℓ)}
    {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} (hcp : I.cp = cp)
    (hemb : I.emb = emb) (hκ : I.κ = κ) {H : HeegnerPointData (Ecurve ℓ)}
    (hNR : H.NormRelations) (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H)
    (hG : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hcop : Nat.Coprime (newformLevel (Ecurve ℓ)) (discr C.K).natAbs) {β : ℤ}
    (hO : OrientedAtOne C.K cp emb β I.datum) (hO' : OrientedAtOne C.K cp emb β H)
    {r : ℕ} [NeZero r] (hd : I.d = r) (hr : r.Prime)
    (hr6 : ¬ r ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
    (hspl : jacobiSym (discr C.K) r = 1) :
    E2TraceCoherence t I (stageW hA (admissible_of_anchor hA hr hr6)) := by
  have hAI : FullAnchor (Ecurve ℓ) C.K cp emb κ I.datum := by
    have h := I.anchor
    rw [hcp, hemb, hκ] at h
    exact h
  unfold E2TraceCoherence
  rw [actualTrace_actualPt_zero_eq I hd (admissible_of_anchor I.anchor hr hr6)]
  congr 1
  rw [splitNormStageOfAnchor_weightedPoint I.anchor r _ (datum_normRelations I)
      (split_of_anchor I.anchor hspl),
    splitNormStageOfAnchor_weightedPoint hA r _ hNR (split_of_anchor hA hspl),
    anchorBasePoint_congr hcp hemb hκ I.anchor hAI,
    anchorBasePoint_eq_of_oriented hG hcop hA hAI hO' hO]

/-- **`E2TraceCoherence` for the tree's inputs from the conductor-one point** (tex 2914–2917):
if the stage uses the base conductor `r` and `(cp, emb, κ)`, and its datum has the conductor-one
point `y_1` of the anchored datum `H`, the trace of lane E2's actual point of the stage is the
weighted point of `H`. Kind: PROVED (no printed leaf). -/
theorem e2TraceCoherence_of_y1 (I : E2ChainInputsS P t) {cp : CSTParam (Ecurve ℓ)}
    {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} (hcp : I.cp = cp)
    (hemb : I.emb = emb) (hκ : I.κ = κ) {H : HeegnerPointData (Ecurve ℓ)}
    (hNR : H.NormRelations) (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H)
    (hy : I.datum.y 1 = H.y 1) {r : ℕ} [NeZero r] (hd : I.d = r) (hr : r.Prime)
    (hr6 : ¬ r ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
    (hspl : jacobiSym (discr C.K) r = 1) :
    E2TraceCoherence t I (stageW hA (admissible_of_anchor hA hr hr6)) := by
  have hAI : FullAnchor (Ecurve ℓ) C.K cp emb κ I.datum := by
    have h := I.anchor
    rw [hcp, hemb, hκ] at h
    exact h
  unfold E2TraceCoherence
  rw [actualTrace_actualPt_zero_eq I hd (admissible_of_anchor I.anchor hr hr6)]
  congr 1
  rw [splitNormStageOfAnchor_weightedPoint I.anchor r _ (datum_normRelations I)
      (split_of_anchor I.anchor hspl),
    splitNormStageOfAnchor_weightedPoint hA r _ hNR (split_of_anchor hA hspl),
    anchorBasePoint_congr hcp hemb hκ I.anchor hAI, anchorBasePoint_eq_of_y1 hAI hA hy]

end ZInQ.Contrib.OneProof.Ms3Coherence
