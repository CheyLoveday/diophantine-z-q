import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Class

/-!
# The genuine model of `C_∅` at an address with no unused prime

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150:
when `U_x = ∅` there is no chain and `ũ_x = η_x u_prim`), Definition `ex:arith-coordinate`
(tex 3877–3892: the actual class `z` and the closed functional `λ`), Lemma
`ex:limits-inner-limit` (tex 4385–4451: bounded finite free models of the actual complexes with
their retained maps, and their inner limit along one ultrafilter).

MS6's no-chain core (`Ms6Final.EmptyChain.NoChainCore`) is a tuple of matrices over the
coefficient stages with their identities at `U`-many stages; nothing ties them to the complex
`C_∅` of the address, so the zero chain fills it. Here the core is pinned to the genuine model:

* `st0Mat`, **`st0Mat_holds`** (definition, PROVED): the chain matrices of a retained finite free
  model (`CMState`) of a complex with no step — exactly the tree's `CMChainData.toChainMat` with
  no step: the differentials of the model, the coordinates of the class through the retraction
  and the functional through the inclusion (**`toChainMat_noStep`**, PROVED);
* `StartPairing0` (data): the retained pairing of the start functional over `C_∅` (the tree's
  `StartPairing`, over the text's support);
* **`NoChainGenuine D G Nc`** (data): the genuine pin of a no-chain core `Nc`: the no-chain
  presentation over the text's support, `U`-many retained positive stages, at each the retained
  finite free model of the stage complex `C_∅ = cx0` whose class is the actual class (lane E2's
  Heegner class, `NoChainE2Inputs.zAct`) and whose functional is the retained paired functional,
  and the stage matrices of `Nc` are the stage lifts of these models;
* `genMats`, **`limitChain_congr`**, **`NoChainGenuine.limitChain_eq`** (definition, PROVED): the
  limit model of `Nc` is the limit of the genuine models of `C_∅`;
* **`NoChainGenuine.limCxL_eq`**, **`NoChainGenuine.startStage_model`** (PROVED): the model of
  the start configuration of Proposition 9.6 at the no-chain slot (`startStageL`, built from
  `limCxL`) is the limit of the retained models of `C_∅`.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped PowerSeries.WithPiTopology

/-! ### The chain matrices of a model with no step -/

section St0

variable {A : Type} [CommRing A] {m0 m1 m2 : ℕ} {X : GCx A}

/-- **The chain matrices of a retained model with no step** (tex 4185–4193, 4391–4406): the
differentials of the model, the coordinates of the class through the retraction and of the
functional through the inclusion; no step. Kind: definition. -/
def st0Mat (st : CMState m0 m1 m2 X 0) : ChainMat A m0 m1 m2 where
  d0 := st.d0
  d1 := st.d1
  d2 := st.d2
  Q := fun _ => 0
  V := fun _ => 0
  B := fun _ => 0
  zP0 := st.R.p.f 1 1 rfl st.z
  lP0 := funVec (st.lam ∘ₗ st.R.i.f 2 2 rfl)
  z := fun _ => 0
  l := fun _ => 0
  w := fun _ => 0
  ν := fun _ => 0

/-- **The identities of a model with no step hold exactly** (PROVED, as `toChainMat_holds` with no
step). -/
theorem st0Mat_holds (st : CMState m0 m1 m2 X 0) (f : FrobSeq A) : (st0Mat st).Holds ⊥ f 0 := by
  refine ⟨fun r t => ?_, fun r t => ?_, fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun r => ?_, fun r => ?_,
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rw [Ideal.mem_bot]
    change (st.d1 * st.d0) r t = 0
    rw [st.h10]
    rfl
  · rw [Ideal.mem_bot]
    change (st.d2 * st.d1) r t = 0
    rw [st.h21]
    rfl
  · exact Ideal.mem_bot.2 (congrFun (retract_p_cycle st.R (rfl : (1 : ℤ) + 1 = 2) st.hz) r)
  · exact Ideal.mem_bot.2 (congrFun (funVec_vecMul_eq_zero (ι := cD2 m1 m2 0) _ st.d1
      (retract_closed_comp_i st.R (rfl : (1 : ℤ) + 1 = 2) st.lam st.hlam)) r)

/-- **With no step, the tree's chain matrices are those of the start model** (PROVED): the
construction of `CMChainData.toChainMat` at `n = 0` is `st0Mat` of its start state. -/
theorem toChainMat_noStep {ι : Type} [DecidableEq ι] {Cx : Finset ι → GCx A}
    {E : (T : Finset ι) → (p : ι) → ZInQ.Manuscript.RC.Limits.SplitInclusion (Cx T)
      (Cx (insert p T))} {ps : ℕ → ι} (cd : CMChainData Cx E m0 m1 m2 ps 0)
    (bw : (i : ℕ) → ↑((Cx (insert (ps i) (chainT ps i))).X 0))
    (μ : (i : ℕ) → ↑((Cx (chainT ps i)).X 3) →ₗ[A] A) :
    cd.toChainMat bw μ = st0Mat cd.st0 := by
  unfold CMChainData.toChainMat st0Mat
  simp only [Nat.not_lt_zero, ↓reduceDIte]

end St0

/-! ### Limits along the ultrafilter only read `U`-many stages -/

/-- **The limit chain only reads `U`-many stages** (PROVED, from `ulim_congr`). -/
theorem limitChain_congr {m0 m1 m2 : ℕ} {c c' : ℕ → ChainMat LamI m0 m1 m2} {U : Ultrafilter ℕ}
    (h : ∀ᶠ s in (U : Filter ℕ), c s = c' s) : limitChain c U = limitChain c' U := by
  have key : ∀ g g' : ℕ → LamI, (∀ᶠ s in (U : Filter ℕ), g s = g' s) →
      ZInQ.Manuscript.RC.Limits.ulimHom U g = ZInQ.Manuscript.RC.Limits.ulimHom U g' := by
    intro g g' hg
    rw [ZInQ.Manuscript.RC.Limits.ulimHom_apply, ZInQ.Manuscript.RC.Limits.ulimHom_apply]
    exact ZInQ.Manuscript.RC.Limits.ulim_congr hg
  have e : ∀ {β : Type} (f : ChainMat LamI m0 m1 m2 → β → LamI) (b : β),
      ZInQ.Manuscript.RC.Limits.ulimHom U (fun s => f (c s) b) =
        ZInQ.Manuscript.RC.Limits.ulimHom U (fun s => f (c' s) b) :=
    fun f b => key _ _ (h.mono fun s hs => by rw [hs])
  unfold limitChain ChainMat.map prodChain
  congr 1
  · exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.d0 p.1 p.2) (a, b)
  · exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.d1 p.1 p.2) (a, b)
  · exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.d2 p.1 p.2) (a, b)
  · funext i
    exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.Q i p.1 p.2) (a, b)
  · funext i
    exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.V i p.1 p.2) (a, b)
  · funext i
    exact Matrix.ext fun a b => e (fun c (p : _ × _) => c.B i p.1 p.2) (a, b)
  · funext a
    exact e (fun c a => c.zP0 a) a
  · funext a
    exact e (fun c a => c.lP0 a) a
  · funext i a
    exact e (fun c a => c.z i a) a
  · funext i a
    exact e (fun c a => c.l i a) a
  · funext i a
    exact e (fun c a => c.w i a) a
  · funext i a
    exact e (fun c a => c.ν i a) a

/-! ### The genuine pin of a no-chain core -/

section Genuine

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

open scoped Classical in
/-- **The retained pairing of the start functional over `C_∅`** (tex 4171–4172; the tree's
`GenuineSelmer.StartPairing`, over the text's support with no chain place). Kind: definition
(data). -/
structure StartPairing0 (N : NoChainPres C D F x G.toFamily) (s : ℕ) : Type 1 where
  /-- the paired Selmer data -/
  DPp : SelData (StageRing s)
  /-- the pairing with the support data of `C_∅` -/
  Q : SelPairData DPp (suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s)
    (famConds0 N s s) (placeE N s) (famXE N s s) (famEUE N s s) ∅)
  /-- the trace functional of the cone -/
  tr : ↑((coneCx Q.resE).X 3) →ₗ[StageRing s] StageRing s
  /-- it is closed -/
  htr : ∀ y : ↑((coneCx Q.resE).X 2), tr (((coneCx Q.resE).d 2 3 rfl) y) = 0
  /-- the paired class -/
  zP : ↑((selCx DPp).X 1)

open scoped Classical in
/-- **The genuine model of `C_∅` behind a no-chain core** (tex 3877–3892, 4150, 4153, 4185–4193,
4391–4451): the no-chain presentation of the address over the text's support; a set `Gs` of
retained positive stages, `U`-many; at each retained stage the retained finite free model
(`CMState`, with its retraction to the actual cochains) of the stage complex `C_∅ = cx0`, whose
class is the actual class (lane E2's Heegner class of the stage, `zAct`) and whose functional is
the retained paired functional; and the stage matrices of the core are the stage lifts of these
models. Kind: definition (data). -/
structure NoChainGenuine (D : RCData ℓ) (G : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
    (Nc : Ms6Final.EmptyChain.NoChainCore C F x U hU) : Type 1 where
  /-- the no-chain presentation of the address (support `S₀(s)`, no pad) -/
  pres : NoChainPres C D F x G.toFamily
  /-- the retained stages -/
  Gs : Set ℕ
  /-- they are `U`-many -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- they are positive -/
  hpos : ∀ s ∈ Gs, 0 < s
  /-- the inputs of the Heegner point of each retained stage -/
  inp : ∀ t, t + 1 ∈ Gs → NoChainE2Inputs pres t
  /-- the retained finite free model of `C_∅` at each retained stage -/
  st : ∀ s, s ∈ Gs → CMState Nc.m0 Nc.m1 Nc.m2 (cx0 pres s) 0
  /-- its class is the actual class -/
  hz : ∀ t (h : t + 1 ∈ Gs), (st (t + 1) h).z = (inp t h).zAct
  /-- its functional is the retained paired functional -/
  hlam : ∀ s (h : s ∈ Gs), ∃ R : StartPairing0 pres s, (st s h).lam = pairedFun R.Q R.tr R.zP
  /-- the stage matrices of the core are the stage lifts of the models -/
  hc : ∀ s (h : s ∈ Gs), Nc.c s = stageLift s (st0Mat (st s h))

namespace NoChainGenuine

variable {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {Nc : Ms6Final.EmptyChain.NoChainCore C F x U hU} (M : NoChainGenuine D G Nc)

open scoped Classical in
/-- **The genuine stage matrices**: the stage lifts of the retained models of `C_∅` at the
retained stages (and the zero matrices elsewhere, which no limit reads). Kind: definition. -/
def genMats : ℕ → ChainMat LamI Nc.m0 Nc.m1 Nc.m2 := fun s =>
  if h : s ∈ M.Gs then stageLift s (st0Mat (M.st s h)) else ChainMat.zeroMat LamI _ _ _

/-- The core's stage matrices are the genuine ones along `U` (PROVED). -/
theorem eventually_eq_genMats : ∀ᶠ s in (U : Filter ℕ), Nc.c s = M.genMats s :=
  M.hG.mono fun s hs => by
    unfold genMats
    rw [dite_eq_left hs]
    exact M.hc s hs

/-- **The genuine models satisfy their identities at the retained stages** (PROVED, from
`st0Mat_holds` and `stageLift_holds`). -/
theorem genMats_holds (f : FrobSeq LamI) :
    ∀ᶠ s in (U : Filter ℕ), (M.genMats s).Holds (ZInQ.Manuscript.RC.Limits.stageIdeal s) f 0 :=
  M.hG.mono fun s hs => by
    unfold genMats
    rw [dite_eq_left hs]
    exact stageLift_holds s _ f 0 (st0Mat_holds _ _)

/-- **The limit model of the core is the limit of the genuine models of `C_∅`** (PROVED). -/
theorem limitChain_eq : limitChain Nc.c U = limitChain M.genMats U :=
  limitChain_congr M.eventually_eq_genMats

/-- **The model of the start configuration at the no-chain slot is the limit of the genuine
models of `C_∅`** (tex 4153, 4185–4193, 4444–4448, 4976–4993; PROVED): for the inner-limit datum
of the no-chain slot of the core (with any pins `hp`, `ht`), the differentials, the actual cycle
and the actual functional of `limCxL` (the model from which `startStageL` is built) are those of
the ultralimit of the stage lifts of the retained models of the stage complexes `cx0`. -/
theorem limCxL_eq {D' : RCData ℓ}
    (hp : IsTExpansion Nc.uP (D'.uPrim F x)) (ht : IsTExpansion Nc.uT (D'.uTilde F x)) :
    (Ms6Final.EmptyChain.limCxL (Nc.toLimitSTE hp ht)).d0 = (limitChain M.genMats U).d0 ∧
      (Ms6Final.EmptyChain.limCxL (Nc.toLimitSTE hp ht)).d1 = (limitChain M.genMats U).d1 ∧
      (Ms6Final.EmptyChain.limCxL (Nc.toLimitSTE hp ht)).d2 = (limitChain M.genMats U).d2 ∧
      Ms6Final.EmptyChain.limZL (Nc.toLimitSTE hp ht) = (limitChain M.genMats U).zP0 ∧
      Ms6Final.EmptyChain.limLL (Nc.toLimitSTE hp ht) = (limitChain M.genMats U).lP0 := by
  have e : limitChain (Nc.toLimitSTE hp ht).c U = limitChain M.genMats U := M.limitChain_eq
  exact ⟨congrArg ChainMat.d0 e, congrArg ChainMat.d1 e, congrArg ChainMat.d2 e,
    congrArg ChainMat.zP0 e, congrArg ChainMat.lP0 e⟩

/-- **At `U_x = ∅` the start stage is built from the genuine model of `C_∅`** (tex 4150, 4153,
4976–4993; PROVED): the start stage of Proposition 9.6 at a height-one prime is, by definition,
the cancellation of the localized model `startCxL = fcMap (limCxL L)` with the images of the actual
cycle and functional; by `limCxL_eq` these are the ultralimit of the retained models of `C_∅`.
Stated as the equality of the localized model with the localization of the genuine limit. -/
theorem startStage_model {D' : RCData ℓ}
    (hp : IsTExpansion Nc.uP (D'.uPrim F x)) (ht : IsTExpansion Nc.uT (D'.uTilde F x))
    (P : Ideal Lambda) [P.IsPrime] :
    (Ms6Final.EmptyChain.startCxL (Nc.toLimitSTE hp ht) P).d1 =
        ((limitChain M.genMats U).d1).map (algebraMap Lambda (Localization.AtPrime P)) ∧
      Ms6Final.EmptyChain.startZL (Nc.toLimitSTE hp ht) P =
        algebraMap Lambda (Localization.AtPrime P) ∘ (limitChain M.genMats U).zP0 ∧
      Ms6Final.EmptyChain.startLL (Nc.toLimitSTE hp ht) P =
        algebraMap Lambda (Localization.AtPrime P) ∘ (limitChain M.genMats U).lP0 := by
  obtain ⟨-, h1, -, hz, hl⟩ := M.limCxL_eq hp ht
  refine ⟨?_, ?_, ?_⟩
  · change ((Ms6Final.EmptyChain.limCxL (Nc.toLimitSTE hp ht)).d1).map _ = _
    rw [h1]
    rfl
  · change algebraMap Lambda (Localization.AtPrime P) ∘
      Ms6Final.EmptyChain.limZL (Nc.toLimitSTE hp ht) = _
    rw [hz]
    rfl
  · change algebraMap Lambda (Localization.AtPrime P) ∘
      Ms6Final.EmptyChain.limLL (Nc.toLimitSTE hp ht) = _
    rw [hl]
    rfl

end NoChainGenuine

end Genuine

end ZInQ.Contrib.OneProof.Ms7E9
