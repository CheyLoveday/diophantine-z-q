import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer

/-!
# The step data of the stage chains at an address, from the genuine objects

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
4153 and 4157–4175) and Lemma `ex:limits-inner-limit` (tex 4391–4406).

`StageChainInputs P h28 hI hInj G HC` asks, at every retained stage, for the model ranks, the
model of `C_∅` with its class and functional (`st0`), the relaxed classes and closed functionals
(`zR`, `lamR`), the retention `R` at each switch, and the pins `hz0`, `hzR`, `hzR'`, `he`, `hR`,
`hP`. Following the text, most of these are determined by the genuine objects:

* the class of `C_∅` and the relaxed classes are the provider's classes `(g_j, u_j, 0)`
  (tex 4153, 4169–4171): here they are *defined* so, and `hz0`, `hzR'` hold by definition;
* the relaxed functional of step `i` is the paired functional `β_R(z_S, ·)` of the retention at
  that switch (tex 4171–4172): defined so, `hR` holds by definition;
* the functional of `C_∅` is the paired functional `β_P(z_{P⊥}, ·)` of the first retention
  (tex 4153, 4171–4172): defined so, `hP` at step `0` holds by definition;
* the functional of the state at step `i + 1` is the relaxed functional of step `i` (the chain's
  recursion), so `hP` at step `i + 1` is the identity of the paired functionals of consecutive
  retentions on the common support complex (the docstring of `StepRetention`: `R_{i+1}` is the
  restriction of `R_i`, with the same pairing and trace and `z_P(R_{i+1}) = z_S(R_i)`);
* the retention's factor is the point factor `e_q = a_q − z − z⁻¹` (tex 4158, 4169), stated with
  the leaf's values at the stage, which are the chain's values by definition.

What remains is isolated as three exact statements:

* `EmptyModels P G`: one shape `(m₀, m₁, m₂)` and, at every retained stage, a model of `C_∅` of
  that shape (tex 4391–4406; the class and functional of the model are replaced by the genuine
  ones);
* `RetentionChain P G`: at every retained stage and every switch, lane RC30's retention data
  (`StepRetention`, through `SwitchRetentionInputs`), with factor `e_q`, closed paired
  functionals, and the identity of consecutive paired functionals (tex 4157–4175);
* `ProviderClosed P G HC`: the provider's classes `(g_j, u_j, 0)`, `j ≤ |U_x|`, are cocycles of
  the support complexes (beyond the chain the provider is `0` and this is PROVED,
  `presClass_zero_closed`).

**`StepGap.toInputs`** builds `StageChainInputs` from these, with every pin PROVED.
**`StepGap.ofInputs`** recovers them from `StageChainInputs` (when `U_x ≠ ∅`), so the three
statements together are no stronger than `StageChainInputs` itself.

Beyond the chain (indices `i ≥ |U_x|`, which no step of the chain reads) the relaxed functional is
`0`, the tree's convention for the provider (`StageClassesAtS.gx`, "extended by `0` beyond the
chain"); the relaxed classes there are the provider's, hence `0`, by the original pin `hzR'`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E10

open NumberField IsDedekindDomain
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.Ms4Address (StageChainInputs)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-! ### The three isolated statements -/

/-- **One shape of models of `C_∅` at the retained stages** (tex 4391–4406): ranks
`(m₀, m₁, m₂)` and, at every stage of `G`, a model of the complex of the empty support of that
shape. Only the model (matrices and retract) is used; its class and functional are replaced by the
genuine ones (`st0Of`). Definition (data). -/
structure EmptyModels (G : Set ℕ) : Type where
  /-- the rank in degree `0` -/
  m0 : ℕ
  /-- the rank in degree `1` besides the class -/
  m1 : ℕ
  /-- the rank in degree `3` -/
  m2 : ℕ
  /-- a model of `C_∅` of this shape at every retained stage -/
  model : ∀ s, s ∈ G → Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0)

/-- The point of step `i` at the stage `s`, the leaf's value. Definition. -/
abbrev leafZ (s i : ℕ) : StageRing s := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).z i

/-- The inverse point of step `i` at the stage `s`, the leaf's value. Definition. -/
abbrev leafZi (s i : ℕ) : StageRing s := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).zi i

/-- **Lane RC30's retentions along the chain** (tex 4157–4175): at every retained stage and every
switch `C_{T_i} ⊂ C_{T_{i+1}}` of the chain, the retention data `StepRetention` with

* factor the point factor `e_q = a_q − z − z⁻¹` at the leaf's values (tex 4158, 4169);
* closed relaxed paired functional `β_R(z_S, ·)` (tex 4171–4172; it holds when `z_S` is a cocycle,
  `closedR_of_cocycle`);
* closed primitive paired functional `β_P(z_{P⊥}, ·)` at the first switch (the functional of
  `C_∅`, tex 4153; `closedP_of_cocycle`);
* the relaxed paired functional of step `i` is the primitive paired functional of step `i + 1` on
  the common support complex `C_{T_{i+1}}` (tex 4171–4172, 4185–4193).

Definition (data). -/
structure RetentionChain (G : Set ℕ) : Type 1 where
  /-- the retention data at the switches -/
  R : ∀ s (_ : s ∈ G) i (hi : i < P.ps.length), StepRetention C.K (P.S₀ s) (P.S s) (famM P s)
    (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx i) (P.pidx i)
      (P.hnew i hi)
  /-- the factor is the point factor (tex 4158, 4169) -/
  he : ∀ s (h : s ∈ G) i (hi : i < P.ps.length),
    (R s h i hi).e = pointFactor (leafTrS P s i) (leafZ P s i) (leafZi P s i)
  /-- the relaxed paired functional is closed (tex 4171–4172) -/
  closedR : ∀ s (h : s ∈ G) i (hi : i < P.ps.length),
    pairedFun (R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR
      ((R s h i hi).tr : (coneCx (R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) (R s h i hi).zS ∘ₗ
      (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0
  /-- the primitive paired functional of the first switch is closed (tex 4153) -/
  closedP0 : ∀ s (h : s ∈ G) (h0 : 0 < P.ps.length),
    pairedFun (R s h 0 h0).I.toPlaceRetentionG.toRetainedPairing.QP (R s h 0 h0).tr
      (R s h 0 h0).zP ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0
  /-- consecutive retentions have the same paired functional on the common support complex
  (tex 4171–4172, 4185–4193) -/
  share : ∀ s (h : s ∈ G) i (hi : i + 1 < P.ps.length),
    pairedFun (R s h i (Nat.lt_of_succ_lt hi)).I.toPlaceRetentionG.toRetainedPairing.QR
      ((R s h i (Nat.lt_of_succ_lt hi)).tr : (coneCx (R s h i
        (Nat.lt_of_succ_lt hi)).I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) (R s h i (Nat.lt_of_succ_lt hi)).zS =
      pairedFun (R s h (i + 1) hi).I.toPlaceRetentionG.toRetainedPairing.QP (R s h (i + 1) hi).tr
        (R s h (i + 1) hi).zP

/-- **The provider's classes are cocycles along the chain** (tex 4153, 4169–4171): at every
retained stage, for `j ≤ |U_x|`, the class `(g_j, u_j, 0)` of the support `C_{T_j}` is a cocycle.
Definition (statement). -/
def ProviderClosed (G : Set ℕ) (HC : ∀ s, s ∈ G → StageClassesAtS P s) : Prop :=
  ∀ s (h : s ∈ G) j, j ≤ P.ps.length →
    (stagedCx P s (chainT P.pidx j)).d 1 2 rfl (presClass C.K (P.S₀ s) (P.S s) (famM P s)
      (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx j) ((HC s h).gx j)
      ((HC s h).ux j)) = 0

/-- **The isolated step data of the text at the retained stages** (tex 4153, 4157–4175,
4391–4406). Definition (data). -/
structure StepGap (G : Set ℕ) (HC : ∀ s, s ∈ G → StageClassesAtS P s) : Type 1 where
  /-- the models of `C_∅` -/
  models : EmptyModels P G
  /-- the retentions along the chain -/
  chain : RetentionChain P G
  /-- the provider's classes are cocycles -/
  closed : ProviderClosed P G HC

/-! ### Helpers -/

variable {P}

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **A paired functional of a cocycle is closed** over any coefficient ring (the proof of lane
RC30's `pairedFun_closed`, from `pairedFun_add_coboundary`). PROVED. -/
theorem pairedFun_closedS {S : Type} [CommRing S] {D D' : SelData S} (Q : SelPairData D D')
    (tr : (coneCx Q.resE).X 3 →ₗ[S] S) (htr : ∀ x, tr ((coneCx Q.resE).d 2 3 rfl x) = 0)
    (z : (selCx D).X 1) (hz : (selCx D).d 1 2 rfl z = 0) :
    pairedFun Q tr z ∘ₗ (selCx D').d 1 2 rfl = 0 := by
  apply LinearMap.ext
  intro c
  have h := pairedFun_add_coboundary Q tr htr z hz 0 c
  rw [zero_add, map_zero] at h
  exact h

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- A relaxed paired functional is closed when the strict class is a cocycle (lane RC30's
`pairedFun_closed`). PROVED. -/
theorem closedR_of_cocycle {s : ℕ} {T : Finset P.ι} {p : P.ι} {hp : p ∉ T}
    (R : StepRetention C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s T p hp)
    (hz : (selCx (selRestrict R.DPp R.fS)).d 1 2 rfl R.zS = 0) :
    pairedFun R.I.toPlaceRetentionG.toRetainedPairing.QR
      (R.tr : (coneCx R.I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) R.zS ∘ₗ (stagedCx P s (insert p T)).d 1 2 rfl = 0 :=
  pairedFun_closedS R.I.toPlaceRetentionG.toRetainedPairing.QR R.tr R.htr R.zS hz

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- A primitive paired functional is closed when the orthogonal class is a cocycle (lane RC30's
`pairedFun_closed`). PROVED. -/
theorem closedP_of_cocycle {s : ℕ} {T : Finset P.ι} {p : P.ι} {hp : p ∉ T}
    (R : StepRetention C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s T p hp)
    (hz : (selCx R.DPp).d 1 2 rfl R.zP = 0) :
    pairedFun R.I.toPlaceRetentionG.toRetainedPairing.QP R.tr R.zP ∘ₗ
      (stagedCx P s T).d 1 2 rfl = 0 := by
  have h := pairedFun_closedS R.I.toPlaceRetentionG.toRetainedPairing.QP R.tr R.htr R.zP hz
  refine LinearMap.ext fun c => ?_
  exact (congrArg (pairedFun R.I.toPlaceRetentionG.toRetainedPairing.QP R.tr R.zP)
    (switchPrim_d C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
      (famX P s s) (famEU P s s) T p 1 2 rfl c)).symm.trans (LinearMap.congr_fun h c)

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **A class `(g, u, 0)` of a Selmer complex is a cocycle when its components are and
`ι(u) = res(g)`** (`d(a, u, x) = (da, du, res a − ι u − dx)`). PROVED. -/
theorem selClass_closed {S : Type} [CommRing S] (D : SelData S) (g : D.G.X 1) (u : D.U.X 1)
    (hg : D.G.d 1 2 rfl g = 0) (hu : D.U.d 1 2 rfl u = 0)
    (hι : D.ι.f 1 1 rfl u = D.res.f 1 1 rfl g) :
    (selCx D).d 1 2 rfl ((g, u, 0) : selT D 1) = 0 := by
  refine Prod.ext hg (Prod.ext hu ?_)
  change D.res.f 1 1 rfl g - D.ι.f 1 1 rfl u - D.L.d 0 1 rfl 0 = 0
  rw [hι, sub_self, map_zero, sub_zero]

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **A provider class is a cocycle when its components are** (tex 4157–4170): if the global
component `g` and the local component `u` are cocycles and `ι(u) = res(g)`, the class
`(g, u, 0)` of the Selmer complex is a cocycle (`d(a, u, x) = (da, du, res a − ι u − dx)`).
PROVED. -/
theorem presClass_closed_of {s : ℕ} {T : Finset P.ι}
    (g : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1)
    (u : (piCx (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
      (P.place s) (famX P s s) (famEU P s s) T).U).X 1)
    (hg : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 1 2 rfl g = 0)
    (hu : (piCx (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
      (P.place s) (famX P s s) (famEU P s s) T).U).d 1 2 rfl u = 0)
    (hι : (piMap (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
      (P.place s) (famX P s s) (famEU P s s) T).i).f 1 1 rfl u =
      (resS (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
        (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (famM P s s)).f 1 1 rfl g) :
    (stagedCx P s T).d 1 2 rfl (presClass C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s)
      (P.place s) (famX P s) (famEU P s) s T g u) = 0 := by
  exact selClass_closed (suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s)
    (famConds P s s) (P.place s) (famX P s s) (famEU P s s) T) g u hg hu hι

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **`ProviderClosed` from the cocycle property of the components** (tex 4157–4171): if at every
retained stage the provider's global classes `g_j` and their chosen local lifts `u_j`
(`j ≤ |U_x|`) are cocycles, the provider's classes are cocycles. PROVED. -/
theorem providerClosed_of_cocycles {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}
    (hg : ∀ s (h : s ∈ G) j, j ≤ P.ps.length →
      (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 1 2 rfl ((HC s h).gx j) = 0)
    (hu : ∀ s (h : s ∈ G) j, j ≤ P.ps.length →
      (piCx (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
        (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx j)).U).d 1 2 rfl
        ((HC s h).ux j) = 0) :
    ProviderClosed P G HC :=
  fun s h j hj => presClass_closed_of _ _ (hg s h j hj) (hu s h j hj) ((HC s h).hux j)

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- Beyond the chain the provider's class is `0`, hence a cocycle. PROVED. -/
theorem presClass_zero_closed {s : ℕ} (HC : StageClassesAtS P s) {j : ℕ}
    (hj : ¬ j ≤ P.ps.length) :
    (stagedCx P s (chainT P.pidx j)).d 1 2 rfl (presClass C.K (P.S₀ s) (P.S s) (famM P s)
      (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx j) (HC.gx j)
      (HC.ux j)) = 0 := by
  have hg : HC.gx j = 0 := by simp only [StageClassesAtS.gx, hj, ↓reduceIte]
  have hu : HC.ux j = 0 := by simp only [StageClassesAtS.ux, hj, ↓reduceDIte]
  rw [hg, hu]
  exact map_zero _

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The provider's classes are cocycles at every index, from `ProviderClosed`. PROVED. -/
theorem ProviderClosed.all {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}
    (hcl : ProviderClosed P G HC) (s : ℕ) (h : s ∈ G) (j : ℕ) :
    (stagedCx P s (chainT P.pidx j)).d 1 2 rfl (presClass C.K (P.S₀ s) (P.S s) (famM P s)
      (famConds P s) (P.place s) (famX P s) (famEU P s) s (chainT P.pidx j) ((HC s h).gx j)
      ((HC s h).ux j)) = 0 := by
  by_cases hj : j ≤ P.ps.length
  · exact hcl s h j hj
  · exact presClass_zero_closed (HC s h) hj

/-! ### The construction -/

variable {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The primitive paired functional of the retention at step `i`. Definition. -/
abbrev lamPOf (Rc : RetentionChain P G) (s : ℕ) (h : s ∈ G) (i : ℕ) (hi : i < P.ps.length) :=
  pairedFun (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QP (Rc.R s h i hi).tr
    (Rc.R s h i hi).zP

/-- **The model of `C_∅` with the genuine class and functional** (tex 4153, 4391–4399): the
chosen model of the shape, with class the provider's first class `(g_0, u_0, 0)` and functional
the primitive paired functional `β_P(z_{P⊥}, ·)` of the first retention. Definition. -/
def st0Of (Q : StepGap P G HC) (hne : 0 < P.ps.length) (s : ℕ) (h : s ∈ G) :
    CMState Q.models.m0 Q.models.m1 Q.models.m2 (stagedCx P s ∅) 0 where
  d0 := (Classical.choice (Q.models.model s h)).d0
  d1 := (Classical.choice (Q.models.model s h)).d1
  d2 := (Classical.choice (Q.models.model s h)).d2
  h10 := (Classical.choice (Q.models.model s h)).h10
  h21 := (Classical.choice (Q.models.model s h)).h21
  R := (Classical.choice (Q.models.model s h)).R
  z := presClass C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
    (famEU P s) s ∅ ((HC s h).gx 0) ((HC s h).ux 0)
  hz := Q.closed.all s h 0
  lam := lamPOf Q.chain s h 0 hne
  hlam := Q.chain.closedP0 s h hne

/-- **The relaxed classes** (tex 4169–4171): the provider's classes `(g_{i+1}, u_{i+1}, 0)` of
the supports `C_{T_{i+1}}`. Definition. -/
abbrev zROf (s : ℕ) (h : s ∈ G) (i : ℕ) :
    (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 1 :=
  presClass C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s) (famEU P s) s
    (chainT P.pidx (i + 1)) ((HC s h).gx (i + 1)) ((HC s h).ux (i + 1))

open Classical in
/-- **The relaxed functionals** (tex 4171–4172): at a step of the chain the relaxed paired
functional `β_R(z_S, ·)` of its retention; beyond the chain `0` (no step reads it).
Definition. -/
def lamROf (Rc : RetentionChain P G) (s : ℕ) (h : s ∈ G) (i : ℕ) :
    (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[StageRing s] StageRing s :=
  if hi : i < P.ps.length then
    pairedFun (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR
      ((Rc.R s h i hi).tr : (coneCx (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) (Rc.R s h i hi).zS
  else 0

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- At a step of the chain the relaxed functional is the retention's. PROVED. -/
theorem lamROf_of_lt (Rc : RetentionChain P G) (s : ℕ) (h : s ∈ G) {i : ℕ}
    (hi : i < P.ps.length) :
    lamROf Rc s h i = pairedFun (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR
      ((Rc.R s h i hi).tr : (coneCx (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR.resE).X 3
        →ₗ[StageRing s] StageRing s) (Rc.R s h i hi).zS := by
  simp only [lamROf, hi, ↓reduceDIte]

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The relaxed functionals are closed. PROVED. -/
theorem lamROf_closed (Rc : RetentionChain P G) (s : ℕ) (h : s ∈ G) (i : ℕ) :
    lamROf Rc s h i ∘ₗ (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0 := by
  by_cases hi : i < P.ps.length
  · rw [lamROf_of_lt Rc s h hi]
    exact Rc.closedR s h i hi
  · simp only [lamROf, hi, ↓reduceDIte, LinearMap.zero_comp]

variable {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}

/-- **The step data of the text from the genuine objects and the isolated statements**
(tex 4153, 4157–4175, 4391–4406): the classes are the provider's, the functionals the
retentions' paired functionals; every pin of `StageChainInputs` is PROVED. Definition. -/
def StepGap.toInputs (Q : StepGap P G HC) (hpos : ∀ s ∈ G, 0 < s) (hne : 0 < P.ps.length) :
    StageChainInputs P h28 hI hInj G HC where
  hpos := hpos
  m0 := Q.models.m0
  m1 := Q.models.m1
  m2 := Q.models.m2
  st0 := st0Of Q hne
  zR := zROf
  hzR := fun s h i => Q.closed.all s h (i + 1)
  lamR := lamROf Q.chain
  hlamR := lamROf_closed Q.chain
  hz0 := fun _ _ => rfl
  hzR' := fun _ _ _ => rfl
  R := Q.chain.R
  he := Q.chain.he
  hR := fun s h _ hi => lamROf_of_lt Q.chain s h hi
  hP := fun s h i hi => by
    cases i with
    | zero => rfl
    | succ i =>
      exact (lamROf_of_lt Q.chain s h (Nat.lt_of_succ_lt hi)).trans (Q.chain.share s h i hi)

/-! ### The isolated statements are no stronger than the step data -/

/-- **The isolated statements from the step data** (`U_x ≠ ∅`): the models are those of `st0`,
the retentions those of `R`, the closedness and the identity of consecutive functionals follow
from `hlamR`, `st0.hlam`, `hR` and `hP`, the cocycle property of the provider's classes from
`hz0`, `st0.hz`, `hzR'` and `hzR`. PROVED (definition). -/
def StepGap.ofInputs (Qc : StageChainInputs P h28 hI hInj G HC) : StepGap P G HC where
  models := ⟨Qc.m0, Qc.m1, Qc.m2, fun s h => ⟨Qc.st0 s h⟩⟩
  chain :=
    { R := Qc.R
      he := Qc.he
      closedR := fun s h i hi => by
        rw [← Qc.hR s h i hi]
        exact Qc.hlamR s h i
      closedP0 := fun s h h0 => by
        rw [← Qc.hP s h 0 h0]
        exact (Qc.st0 s h).hlam
      share := fun s h i hi => (Qc.hR s h i (Nat.lt_of_succ_lt hi)).symm.trans (Qc.hP s h (i + 1) hi) }
  closed := fun s h j _ => by
    cases j with
    | zero =>
      have h0 := (Qc.st0 s h).hz
      rw [Qc.hz0 s h] at h0
      exact h0
    | succ j =>
      rw [← Qc.hzR' s h j]
      exact Qc.hzR s h j

/-! ### Satisfiability of the retention statement -/

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom) in
/-- **The retention statement is satisfiable** (consistency only, never used as data): for every
staged presentation and every set of stages, retentions with zero targets, zero classes, zero
trace and the required factor satisfy every field. PROVED. -/
theorem nonempty_retentionChain (G : Set ℕ) : Nonempty (RetentionChain P G) := by
  classical
  refine ⟨{ R := fun s _ i hi => ?_, he := ?_, closedR := ?_, closedP0 := ?_, share := ?_ }⟩
  · exact
      { DPp := suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
          (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx i)
        US := (suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
          (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx i)).U
        fS := idGHom _
        I := Classical.choice (nonempty_switchRetentionInputs _ _ _ _ _)
        tr := 0
        htr := fun _ => rfl
        zS := 0
        zP := 0
        e := pointFactor (leafTrS P s i) (leafZ P s i) (leafZi P s i)
        b := 0
        hlift := by rw [map_zero, map_zero, smul_zero, add_zero] }
  · intro s h i hi
    rfl
  · intro s h i hi
    exact LinearMap.ext fun _ => rfl
  · intro s h h0
    exact LinearMap.ext fun _ => rfl
  · intro s h i hi
    exact LinearMap.ext fun _ => rfl

end ZInQ.Contrib.OneProof.Ms7E10
