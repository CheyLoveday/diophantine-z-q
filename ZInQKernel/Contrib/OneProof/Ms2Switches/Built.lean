import ZInQKernel.Contrib.OneProof.Ms2Switches.Tie
import ZInQKernel.Contrib.OneProof.Ms2Switches.StageFibre

/-!
# Switching configurations built from limit models: the fibre links derived

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–4993: cancel the degree-zero and degree-three disks over
`R = Λ_𝔭`, `s = dim_k H¹(C ⊗_R k)`), Lemma `ex:limits-inner-limit` (tex 4448–4450: "Retained
homotopy inverses remain homotopy inverses"), and the switches (tex 4994–5158).

In `NqSwitch` / `QData` the fibre dimensions of the two stages are linked to the fibre of the limit
switch diagram by the fields `linkF`, `linkS`. Here the stages are BUILT, and the links are
PROVED:

* `LimCfg` (data): a configuration's limit model over `Λ` — a four-term complex of finite free
  `Λ`-modules with a cycle `z` and a closed functional `λ`, an orientation, ranks with Euler
  characteristic zero, and a nonzero generic Knudsen–Mumford coordinate (generic exactness);
* **`LimCfg.stage 𝔭 h𝔭`** (definition): its square two-term stage over `Λ_𝔭` (the cancellation of
  the degree-zero and degree-three disks, as `actualStartStage`); **`LimCfg.fiberDim_add`**
  (PROVED): `fiberDim + h⁰ + b¹ = z¹` of the fibre; `LimCfg.stage_z_ne` (PROVED): the class is
  nonzero;
* `startCfg A hne` (definition) and **`startCfg_stage`** (PROVED, by definition): the package's
  limit model of `C_∅` with the actual cycle and functional; its stage IS `actualStartStage`;
* `BuiltNqSwitch`, `BuiltQData` (data): a switch from `L` to `L'`: the stage diagrams and, instead
  of the links, retained homotopy equivalences over `Λ` from `L`'s model to `C_F` and from `L'`'s
  model to `C_S` of the limit diagram (`FourCxHtpyEquiv`); **`BuiltNqSwitch.toNqSwitch`**,
  **`BuiltQData.toQData`** (PROVED: the links follow from `LimCfg.fiberDim_add` and the homotopy
  invariance of the fibre `h⁰`, `h¹`);
* `BuiltNqChain`, `BuiltQChain`, `BuiltSwitchConfigs` (with the tie `StageData` of `Tie.lean`),
  **`switchPrimesRegular_of_builtSwitchConfigs`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage CoordStep toFracAt toFracAt_injective)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsProp96 (CancelData fcMap fcMap_hz fcMap_hlam stageOf stageOf_kernel
  nonempty_cancelData nonempty_contraction_of_kmCoord_ne_zero injective_d0_of_map
  injective_d0_of_contraction injective_d2T_of_map injective_d2T_of_contraction kmCoord_congr'
  actualStartStage SwitchPrimesRegular)
open scoped PowerSeries.WithPiTopology

/-- **A configuration's limit model over `Λ`** (tex 4444–4448, 4153, 4185–4193): see the module
docstring. Kind: definition (data). -/
structure LimCfg : Type 1 where
  ι0 : Type
  ι1 : Type
  ι2 : Type
  ι3 : Type
  [f0 : Fintype ι0]
  [f1 : Fintype ι1]
  [f2 : Fintype ι2]
  [f3 : Fintype ι3]
  [d0 : DecidableEq ι0]
  [d1 : DecidableEq ι1]
  [d2 : DecidableEq ι2]
  [d3 : DecidableEq ι3]
  C : FourCx Lambda ι0 ι1 ι2 ι3
  z : ι1 → Lambda
  lam : ι2 → Lambda
  hz : C.d1 *ᵥ z = 0
  hlam : lam ᵥ* C.d1 = 0
  σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)
  n : ℕ
  hn1 : Fintype.card ι1 = Fintype.card ι0 + (n + 1)
  hn2 : Fintype.card ι2 = Fintype.card ι3 + (n + 1)
  hne : kmCoord (fcMap C lamToF) (lamToF ∘ z) (lamToF ∘ lam) (fcMap_hz _ _ hz)
    (fcMap_hlam _ _ hlam) σ ≠ 0

namespace LimCfg

attribute [instance] f0 f1 f2 f3 d0 d1 d2 d3

variable (L : LimCfg) (P : Ideal Lambda) [P.IsPrime]

/-- The localized model over `Λ_𝔭`. Kind: definition. -/
abbrev cxAt : FourCx (Localization.AtPrime P) L.ι0 L.ι1 L.ι2 L.ι3 :=
  fcMap L.C (algebraMap Lambda (Localization.AtPrime P))

/-- The localized cycle. Kind: definition. -/
abbrev zAt : L.ι1 → Localization.AtPrime P := algebraMap Lambda (Localization.AtPrime P) ∘ L.z

/-- The localized functional. Kind: definition. -/
abbrev lamAt : L.ι2 → Localization.AtPrime P :=
  algebraMap Lambda (Localization.AtPrime P) ∘ L.lam

theorem coord_eq :
    kmCoord (fcMap (L.cxAt P) (toFracAt P)) (toFracAt P ∘ L.zAt P) (toFracAt P ∘ L.lamAt P)
        (fcMap_hz _ _ (fcMap_hz _ _ L.hz)) (fcMap_hlam _ _ (fcMap_hlam _ _ L.hlam)) L.σ =
      kmCoord (fcMap L.C lamToF) (lamToF ∘ L.z) (lamToF ∘ L.lam) (fcMap_hz _ _ L.hz)
        (fcMap_hlam _ _ L.hlam) L.σ := by
  apply kmCoord_congr'
  · apply ZInQ.Manuscript.RC.Wiring.fourCx_eq_of <;>
      · ext i j
        simp [fcMap]
  · ext i; simp
  · ext i; simp

/-- The generic augmented fibre is contractible. Kind: PROVED. -/
theorem contraction :
    Nonempty (Contraction ((fcMap (L.cxAt P) (toFracAt P)).aug (toFracAt P ∘ L.zAt P)
      (toFracAt P ∘ L.lamAt P) (fcMap_hz _ _ (fcMap_hz _ _ L.hz))
      (fcMap_hlam _ _ (fcMap_hlam _ _ L.hlam))).toBased) := by
  apply nonempty_contraction_of_kmCoord_ne_zero _ _ _ _ _ L.σ
  rw [coord_eq]
  exact L.hne

/-- The degree-zero and degree-three disks cancel over `Λ_𝔭` (tex 4983–4986). Kind: PROVED. -/
theorem cancel (hP : P.height = 1) : Nonempty (CancelData (L.cxAt P) (L.n + 1)) := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨h⟩ := L.contraction P
  exact nonempty_cancelData _
    (injective_d0_of_map _ _ (toFracAt_injective P) (injective_d0_of_contraction _ _ _ _ _ h))
    (injective_d2T_of_map _ _ (toFracAt_injective P) (injective_d2T_of_contraction _ _ _ _ _ h))
    _ L.hn1 L.hn2

/-- **The square two-term stage of the configuration over `Λ_𝔭`** (tex 4976–4993).
Kind: definition. -/
def stage (hP : P.height = 1) : TwoTermStage (toFracAt P) :=
  stageOf (toFracAt P) (toFracAt_injective P) (L.cancel P hP).some (L.zAt P) (L.lamAt P)
    (fcMap_hz _ _ L.hz) (fcMap_hlam _ _ L.hlam) L.σ (L.contraction P)

/-- The class of the stage is nonzero. Kind: PROVED. -/
theorem stage_z_ne (hP : P.height = 1) : ∃ i, (L.stage P hP).z i ≠ 0 :=
  (stageOf_kernel _ _ _ _ _ _ _ _ _).2

/-- The residue map of the localized model is the residue map `toRes 𝔭` of `Λ`. -/
theorem cxAt_map :
    (L.cxAt P).d0.map (resAt P) = L.C.d0.map (toRes P) ∧
      (L.cxAt P).d1.map (resAt P) = L.C.d1.map (toRes P) := by
  refine ⟨?_, ?_⟩ <;> · ext i j; rfl

/-- **The fibre dimension of the stage is `h¹ − h⁰` of the fibre of the model** (tex 4983–4991):
`fiberDim + dim ker (d⁰ ⊗ k) + dim im (d⁰ ⊗ k) = dim ker (d¹ ⊗ k)`. Kind: PROVED. -/
theorem fiberDim_add (hP : P.height = 1) :
    (L.stage P hP).fiberDim (resAt P) +
        finrank (ResAt P) (LinearMap.ker (L.C.d0.map (toRes P)).mulVecLin) +
        finrank (ResAt P) (LinearMap.range (L.C.d0.map (toRes P)).mulVecLin) =
      finrank (ResAt P) (LinearMap.ker (L.C.d1.map (toRes P)).mulVecLin) := by
  have h := fiberDim_stageOf_add (toFracAt P) (toFracAt_injective P) (L.cancel P hP).some
    (L.zAt P) (L.lamAt P) (fcMap_hz _ _ L.hz) (fcMap_hlam _ _ L.hlam) L.σ (L.contraction P)
    (resAt P)
  rw [(L.cxAt_map P).1, (L.cxAt_map P).2] at h
  exact h

end LimCfg

section Start

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}

/-- **The package's limit model of `C_∅` as a configuration** (tex 4153, 4185–4193, 4444–4448):
the limit chain's model with the actual cycle and functional. Kind: definition. -/
def startCfg (A : AddressPackage C D F x Ψ U hU h28 hI) (hne : A.uPrimG ≠ 0) : LimCfg where
  ι0 := Fin A.Q.pre.m0
  ι1 := cD1 A.Q.pre.m0 A.Q.pre.m1 0
  ι2 := cD2 A.Q.pre.m1 A.Q.pre.m2 0
  ι3 := Fin A.Q.pre.m2
  C := ZInQ.Contrib.OneProof.MsProp96.limitCx A
  z := ZInQ.Contrib.OneProof.MsProp96.limZ A
  lam := ZInQ.Contrib.OneProof.MsProp96.limL A
  hz := ZInQ.Contrib.OneProof.MsProp96.limZ_cycle A
  hlam := ZInQ.Contrib.OneProof.MsProp96.limL_closed A
  σ := ZInQ.Contrib.OneProof.MsProp96.σ0 A
  n := A.Q.pre.m1
  hn1 := by simp [Fintype.card_sum]; omega
  hn2 := by simp [Fintype.card_sum]; omega
  hne := by rw [← ZInQ.Contrib.OneProof.MsProp96.uPrimG_eq_kmCoord]; exact hne

/-- **The stage of the start configuration is the actual start stage.** Kind: PROVED. -/
theorem startCfg_stage (A : AddressPackage C D F x Ψ U hU h28 hI) (hne : A.uPrimG ≠ 0)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) :
    (startCfg A hne).stage P hP = actualStartStage A P hP hne :=
  rfl

end Start

/-! ### Built switches -/

section Built

variable (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)

theorem ker_fromRows_zero {k : Type*} [Field k] {ι0 ι1 : Type*} [Fintype ι0] (A : Matrix ι1 ι0 k) :
    LinearMap.ker (fromRows A (0 : Matrix (Fin 2) ι0 k)).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec, zero_mulVec]
  constructor
  · intro h; funext i; exact congrFun h (Sum.inl i)
  · intro h; ext (i | i) <;> simp [h]

/-- **A nonquadratic switch between built configurations**: the fields of `NqSwitch` except the
links, and retained homotopy equivalences over `Λ` from the old model to `C_F` and from the new
model to `C_S` of the limit diagram (tex 4448–4450, 5072–5082). Kind: definition (data). -/
structure BuiltNqSwitch (L L' : LimCfg) : Type 1 where
  ι0 : Type
  ι1 : Type
  ι2 : Type
  ι3 : Type
  [f0 : Fintype ι0]
  [f1 : Fintype ι1]
  [f2 : Fintype ι2]
  [f3 : Fintype ι3]
  [d0 : DecidableEq ι0]
  [d1 : DecidableEq ι1]
  [d2 : DecidableEq ι2]
  [d3 : DecidableEq ι3]
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ Filter.cofinite
  Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3
  hst : ∀ᶠ i in (U : Filter ℕ), (Dst i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i)
  HF : ZInQ.Contrib.OneProof.Ms2Switches.FourCxHtpyEquiv L.C
    ((SwData.ulimD U Dst).cxF
      (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU Dst hst))
  HS : ZInQ.Contrib.OneProof.Ms2Switches.FourCxHtpyEquiv L'.C
    ((SwData.ulimD U Dst).cxS
      (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU Dst hst))
  detect : SwData.finPlane ≤ ((SwData.ulimD U Dst).map (toRes P)).relImg
  coord : Nonempty (CoordStep (toFracAt P) (L.stage P hP).u (L'.stage P hP).u)

attribute [instance] BuiltNqSwitch.f0 BuiltNqSwitch.f1 BuiltNqSwitch.f2 BuiltNqSwitch.f3
  BuiltNqSwitch.d0 BuiltNqSwitch.d1 BuiltNqSwitch.d2 BuiltNqSwitch.d3

/-- The fibre link of a configuration with the `C_X` side of a limit diagram through a retained
homotopy equivalence (`X = F` or `S`). Kind: PROVED. -/
theorem link_of_htpy (L : LimCfg) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (E : SwData Lambda ι0 ι1 ι2 ι3) (g : Matrix ι2 (Fin 2) Lambda)
    (C' : FourCx Lambda ι0 (ι1 ⊕ Fin 2) ι2 ι3) (hC0 : C'.d0 = fromRows E.e0 0)
    (hC1 : C'.d1 = fromCols E.e1 g)
    (H : ZInQ.Contrib.OneProof.Ms2Switches.FourCxHtpyEquiv L.C C') :
    (L.stage P hP).fiberDim (resAt P) +
        finrank (ResAt P) (LinearMap.ker ((E.map (toRes P)).e0.mulVecLin)) =
      finrank (ResAt P)
          (LinearMap.ker (fromCols (E.map (toRes P)).e1 (g.map (toRes P))).mulVecLin) -
        finrank (ResAt P)
          (LinearMap.range
            (fromRows (E.map (toRes P)).e0 (0 : Matrix (Fin 2) ι0 _)).mulVecLin) := by
  have h1 := L.fiberDim_add P hP
  have h0 := H.h0_eq_map (toRes P)
  have hh := H.h1_eq_map (toRes P)
  have e0 : C'.d0.map (toRes P) = fromRows (E.map (toRes P)).e0 (0 : Matrix (Fin 2) ι0 _) := by
    rw [hC0]; ext (i | i) j <;> simp [SwData.map]
  have e1 : C'.d1.map (toRes P) = fromCols (E.map (toRes P)).e1 (g.map (toRes P)) := by
    rw [hC1]; ext i (j | j) <;> simp [SwData.map]
  rw [e0] at h0 hh
  rw [e1] at hh
  rw [ker_fromRows_zero] at h0
  omega

/-- **The switch data of a built switch**, with the links PROVED. Kind: definition. -/
def BuiltNqSwitch.toNqSwitch {L L' : LimCfg} (B : BuiltNqSwitch P hP L L') :
    NqSwitch P (L.stage P hP) (L'.stage P hP) where
  ι0 := B.ι0
  ι1 := B.ι1
  ι2 := B.ι2
  ι3 := B.ι3
  U := B.U
  hU := B.hU
  Dst := B.Dst
  hst := B.hst
  linkF := link_of_htpy P hP L _ _ _ rfl rfl B.HF
  linkS := link_of_htpy P hP L' _ _ _ rfl rfl B.HS
  detect := B.detect
  coord := B.coord

/-- **The data of a quadratic switch between built configurations** (links replaced by retained
homotopy equivalences, as `BuiltNqSwitch`). Kind: definition (data). -/
structure BuiltQData (L L' : LimCfg) : Type 1 where
  ι0 : Type
  ι1 : Type
  ι2 : Type
  ι3 : Type
  [f0 : Fintype ι0]
  [f1 : Fintype ι1]
  [f2 : Fintype ι2]
  [f3 : Fintype ι3]
  [d0 : DecidableEq ι0]
  [d1 : DecidableEq ι1]
  [d2 : DecidableEq ι2]
  [d3 : DecidableEq ι3]
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ Filter.cofinite
  Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3
  hst : ∀ᶠ i in (U : Filter ℕ), (Dst i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i)
  Tst : ℕ → InvData Lambda ι0 ι1 ι2 ι3
  hTst : ∀ᶠ i in (U : Filter ℕ),
    (Tst i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (Dst i)
  h0 : LinearMap.ker (((SwData.ulimD U Dst).map (toRes P)).e0.mulVecLin) = ⊥
  HF : ZInQ.Contrib.OneProof.Ms2Switches.FourCxHtpyEquiv L.C
    ((SwData.ulimD U Dst).cxF
      (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU Dst hst))
  HS : ZInQ.Contrib.OneProof.Ms2Switches.FourCxHtpyEquiv L'.C
    ((SwData.ulimD U Dst).cxS
      (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU Dst hst))
  coord : Nonempty (CoordStep (toFracAt P) (L.stage P hP).u (L'.stage P hP).u)

attribute [instance] BuiltQData.f0 BuiltQData.f1 BuiltQData.f2 BuiltQData.f3 BuiltQData.d0
  BuiltQData.d1 BuiltQData.d2 BuiltQData.d3

/-- **The quadratic switch data of a built switch**, with the links PROVED. Kind: definition. -/
def BuiltQData.toQData {L L' : LimCfg} (B : BuiltQData P hP L L') :
    QData P (L.stage P hP) (L'.stage P hP) where
  ι0 := B.ι0
  ι1 := B.ι1
  ι2 := B.ι2
  ι3 := B.ι3
  U := B.U
  hU := B.hU
  Dst := B.Dst
  hst := B.hst
  Tst := B.Tst
  hTst := B.hTst
  h0 := B.h0
  linkF := link_of_htpy P hP L _ _ _ rfl rfl B.HF
  linkS := link_of_htpy P hP L' _ _ _ rfl rfl B.HS
  coord := B.coord

/-- **Built nonquadratic switching configurations** (tex 4976–5002): configurations given by limit
models, the start's stage `S₀`, built switches satisfying the side condition `tie` from every
stage of fibre dimension `> 1`. Kind: definition (data). -/
structure BuiltNqChain (S₀ : TwoTermStage (toFracAt P))
    (tie : ∀ {L L' : LimCfg}, BuiltNqSwitch P hP L L' → Prop) : Type 2 where
  Cfg : Type
  cfg : Cfg → LimCfg
  c₀ : Cfg
  hc₀ : (cfg c₀).stage P hP = S₀
  step : ∀ c, 1 < ((cfg c).stage P hP).fiberDim (resAt P) →
    ∃ c', ∃ B : BuiltNqSwitch P hP (cfg c) (cfg c'), tie B

/-- The switching configurations of a built chain (classes nonzero by generic exactness).
Kind: definition. -/
def BuiltNqChain.toNqChain {S₀ : TwoTermStage (toFracAt P)}
    {tie : ∀ {L L' : LimCfg}, BuiltNqSwitch P hP L L' → Prop} (Ch : BuiltNqChain P hP S₀ tie) :
    NqChain P S₀ where
  Cfg := Ch.Cfg
  st c := (Ch.cfg c).stage P hP
  c₀ := Ch.c₀
  hc₀ := Ch.hc₀
  hz c := (Ch.cfg c).stage_z_ne P hP
  step c hs := by
    obtain ⟨c', B, -⟩ := Ch.step c hs
    exact ⟨c', ⟨B.toNqSwitch P hP⟩⟩

/-- **Built quadratic switching configurations** (tex 5004–5158), each switch satisfying the side
condition `tie`. Kind: definition (data). -/
structure BuiltQChain (S₀ : TwoTermStage (toFracAt P))
    (tie : ∀ {L L' : LimCfg}, BuiltQData P hP L L' → Prop) : Type 2 where
  Cfg : Type
  cfg : Cfg → LimCfg
  sp : Cfg → ℕ
  sm : Cfg → ℕ
  c₀ : Cfg
  hc₀ : (cfg c₀).stage P hP = S₀
  sign_sum : ∀ c, sp c + sm c = ((cfg c).stage P hP).fiberDim (resAt P)
  mixed : ∀ c, 0 < sp c ∧ 0 < sm c → 1 < ((cfg c).stage P hP).fiberDim (resAt P) →
    ∃ c', ∃ B : BuiltQData P hP (cfg c) (cfg c'), tie B ∧
      (sp c = B.toQData.fibre.h1FSign B.toQData.fibreT 1 ∧
        sm c = B.toQData.fibre.h1FSign B.toQData.fibreT (-1)) ∧
      (sp c' = B.toQData.fibre.h1SSign B.toQData.fibreT 1 ∧
        sm c' = B.toQData.fibre.h1SSign B.toQData.fibreT (-1)) ∧
      (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = f ∧ f ≠ 0) ∧
      (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = -f ∧ f ≠ 0)
  single : ∀ c, ¬ (0 < sp c ∧ 0 < sm c) → 1 < ((cfg c).stage P hP).fiberDim (resAt P) →
    ∃ c', ∃ B : BuiltQData P hP (cfg c) (cfg c'), tie B ∧
      B.toQData.fibre.h1FSign B.toQData.fibreT (-1) = 0 ∧
      1 < B.toQData.fibre.h1FSign B.toQData.fibreT 1 ∧
      (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = f ∧ f ≠ 0) ∧
      ((sp c' = B.toQData.fibre.h1SSign B.toQData.fibreT 1 ∧
          sm c' = B.toQData.fibre.h1SSign B.toQData.fibreT (-1)) ∨
        (sp c' = B.toQData.fibre.h1SSign B.toQData.fibreT (-1) ∧
          sm c' = B.toQData.fibre.h1SSign B.toQData.fibreT 1))

/-- The quadratic switching configurations of a built chain. Kind: definition. -/
def BuiltQChain.toQChain {S₀ : TwoTermStage (toFracAt P)}
    {tie : ∀ {L L' : LimCfg}, BuiltQData P hP L L' → Prop} (Ch : BuiltQChain P hP S₀ tie) :
    QChain S₀ where
  Cfg := Ch.Cfg
  st c := (Ch.cfg c).stage P hP
  sp := Ch.sp
  sm := Ch.sm
  c₀ := Ch.c₀
  hc₀ := Ch.hc₀
  sign_sum := Ch.sign_sum
  hz c := (Ch.cfg c).stage_z_ne P hP
  mixed c hb hs := by
    obtain ⟨c', B, -, hF, hS, hp, hm⟩ := Ch.mixed c hb hs
    exact ⟨c', ⟨⟨B.toQData P hP, hF, hS, hp, hm⟩⟩⟩
  single c hns hs := by
    obtain ⟨c', B, -, hV0, hs1, hp, hab⟩ := Ch.single c hns hs
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨c', _, _, ⟨⟨B.toQData P hP, hV0, hs1, ⟨rfl, rfl⟩, hp⟩⟩, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨c', _, _, ⟨⟨B.toQData P hP, hV0, hs1, ⟨rfl, rfl⟩, hp⟩⟩, Or.inr ⟨ha, hb⟩⟩

end Built

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Built switching configurations at every switch-needed prime**, started at the package's own
limit model (`startCfg`), each switch's stage diagrams tied to the actual derivative Selmer
complexes of the stages (`StageData`). Kind: definition. -/
def BuiltSwitchConfigs (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (BuiltNqChain P hP (actualStartStage (pkg.at_ hF x) P hP hne)
            (fun B => Nonempty (StageData (pkg.at_ hF x) B.U B.Dst))) ∨
          Nonempty (BuiltQChain P hP (actualStartStage (pkg.at_ hF x) P hP hne)
            (fun B => Nonempty (StageData (pkg.at_ hF x) B.U B.Dst)))

/-- Built configurations are configurations. Kind: PROVED. -/
theorem switchConfigs_of_built {pkg : GenuineSelmerPackage W} (h : BuiltSwitchConfigs pkg) :
    SwitchConfigs pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  rcases h Co Ce F hF x P hP h2 hne h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
  · exact Or.inl ⟨Ch.toNqChain P hP⟩
  · exact Or.inr ⟨Ch.toQChain P hP⟩

/-- **The residual statement of Proposition 9.6 from built switching configurations.**
Kind: PROVED. -/
theorem switchPrimesRegular_of_builtSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : BuiltSwitchConfigs pkg) : SwitchPrimesRegular pkg :=
  switchPrimesRegular_of_switchConfigs (switchConfigs_of_built h)

/-- **The package leaf from built switching configurations.** Kind: PROVED. -/
theorem primRegularG_of_builtSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : BuiltSwitchConfigs pkg) : PrimRegularG pkg :=
  primRegularG_of_switchConfigs (switchConfigs_of_built h)

end ZInQ.Contrib.OneProof.Ms2Switches
