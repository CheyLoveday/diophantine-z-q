import ZInQKernel.Contrib.OneProof.Ms3Switches.QChain

/-!
# Proposition 9.6: the built switching configurations from the actual objects

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194).

The process of the manuscript is iterated from the start (`startCfg`, whose stage is the actual
start stage): while the fibre dimension exceeds one, take the switch of `nqStep` (nonquadratic) or
`qStep` (quadratic). The configurations are indexed by the number of switches made.

* `NqLeaves.chain` (definition, from PROVED steps): the built nonquadratic chain, its tie the
  stage data at the chain support `T` (`StageDataAt`);
* `QLeaves.chain` (definition, from PROVED steps): the built quadratic chain; its sign dimensions
  are those of the configurations' own conjugation (`QCfg.sp`, `QCfg.sm`), `sign_sum` is PROVED;
* `nqChainMapTie`, `qChainMapTie` (definitions): a chain with a stronger recorded tie has a weaker
  one;
* `chainSupp A full` (definition): the full chain support (`true`, the support fixed by
  `StageData`) or the empty one (`false`, the complex `C_∅` whose limit model is the start);
* `SwitchLeaves pkg full` (definition): at every address and every switch-needed prime, the
  nonquadratic inputs `NqLeaves`, or a conjugation on the start with the quadratic inputs
  `QLeaves`, with the tie at `chainSupp _ full`;
* **`switchConfigs_of_switchLeaves`**, **`switchPrimesRegular_of_switchLeaves`**,
  **`primRegularG_of_switchLeaves`** (PROVED, either support): `SwitchConfigs pkg`,
  `SwitchPrimesRegular pkg` and the package leaf `prim_regular` (Proposition 9.6);
* **`builtSwitchConfigs_of_switchLeaves`** (PROVED, full support): `BuiltSwitchConfigs pkg`, the
  input `sw` of the final theorem.

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms3Switches

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage SwitchPrimesRegular)

section Chains

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {A : AddressPackage C D F x Ψ U hU h28 hI} {P : Ideal Lambda} [P.IsPrime] {hP : P.height = 1}
  {T : Finset A.P.ι}

/-! ### The nonquadratic chain -/

/-- The next configuration of the nonquadratic process. Kind: definition. -/
def nqNext {hne : A.uPrimG ≠ 0} (Lv : NqLeaves A P hP T hne)
    (c : RCfg (P := P) (hP := hP) (T := T) hne) :
    RCfg (P := P) (hP := hP) (T := T) hne :=
  if hs : 1 < (c.1.L.stage P hP).fiberDim (resAt P) then Classical.choose (nqStep Lv c hs) else c

/-- The start, as a reached configuration. Kind: definition. -/
def nqStart (hne : A.uPrimG ≠ 0) : RCfg (P := P) (hP := hP) (T := T) hne :=
  ⟨⟨startCfg A hne, fun _ => ∅⟩, NqReach.start⟩

/-- The configuration after `n` switches. Kind: definition. -/
def nqSeq {hne : A.uPrimG ≠ 0} (Lv : NqLeaves A P hP T hne) (n : ℕ) :
    RCfg (P := P) (hP := hP) (T := T) hne :=
  (nqNext Lv)^[n] (nqStart hne)

/-- **The built nonquadratic switching configurations** started at the actual start stage
(tex 4976–5002, 5137–5158). Kind: definition (from PROVED steps). -/
def NqLeaves.chain {hne : A.uPrimG ≠ 0} (Lv : NqLeaves A P hP T hne) :
    BuiltNqChain P hP (actualStartStage A P hP hne)
      (fun B => Nonempty (StageDataAt A T B.U B.Dst)) where
  Cfg := ℕ
  cfg n := (nqSeq Lv n).1.L
  c₀ := 0
  hc₀ := startCfg_stage A hne P hP
  step n hs := by
    refine ⟨n + 1, ?_⟩
    have e : nqSeq Lv (n + 1) = nqNext Lv (nqSeq Lv n) := Function.iterate_succ_apply' _ _ _
    have hspec := Classical.choose_spec (nqStep Lv (nqSeq Lv n) hs)
    rw [e, nqNext, dite_eq_left_of_eq_true (eq_true hs)]
    exact hspec

/-! ### The quadratic chain -/

/-- The next configuration of the quadratic process. Kind: definition. -/
def qNext {hne : A.uPrimG ≠ 0} {S : StartConj (P := P) hne} (Lv : QLeaves (hP := hP) (Tc := T) S)
    (h2 : P ≠ Ideal.span {2}) (c : RQ (hP := hP) (Tc := T) S) : RQ (hP := hP) (Tc := T) S :=
  if hs : 1 < (c.1.L.stage P hP).fiberDim (resAt P) then
    Classical.choose (qStep (hP := hP) (Tc := T) Lv h2 c hs)
  else c

/-- The configuration after `n` switches. Kind: definition. -/
def qSeq {hne : A.uPrimG ≠ 0} {S : StartConj (P := P) hne} (Lv : QLeaves (hP := hP) (Tc := T) S)
    (h2 : P ≠ Ideal.span {2}) (n : ℕ) : RQ (hP := hP) (Tc := T) S :=
  (qNext Lv h2)^[n] ⟨S.cfg, QReach.start⟩

/-- **The built quadratic switching configurations** started at the actual start stage
(tex 5004–5158). Kind: definition (from PROVED steps). -/
def QLeaves.chain {hne : A.uPrimG ≠ 0} {S : StartConj (P := P) hne}
    (Lv : QLeaves (hP := hP) (Tc := T) S)
    (h2 : P ≠ Ideal.span {2}) :
    BuiltQChain P hP (actualStartStage A P hP hne)
      (fun B => Nonempty (StageDataAt A T B.U B.Dst)) where
  Cfg := ℕ
  cfg n := (qSeq Lv h2 n).1.L
  sp n := (qSeq Lv h2 n).1.sp
  sm n := (qSeq Lv h2 n).1.sm
  c₀ := 0
  hc₀ := startCfg_stage A hne P hP
  sign_sum n := (qSeq Lv h2 n).1.sign_sum hP h2
  mixed n hb hs := by
    refine ⟨n + 1, ?_⟩
    have e : qSeq Lv h2 (n + 1) = qNext Lv h2 (qSeq Lv h2 n) := Function.iterate_succ_apply' _ _ _
    obtain ⟨B, hB, hM, -⟩ :=
      Classical.choose_spec (qStep (hP := hP) (Tc := T) Lv h2 (qSeq Lv h2 n) hs)
    rw [e, qNext, dite_eq_left_of_eq_true (eq_true hs)]
    exact ⟨B, hB, hM hb⟩
  single n hns hs := by
    refine ⟨n + 1, ?_⟩
    have e : qSeq Lv h2 (n + 1) = qNext Lv h2 (qSeq Lv h2 n) := Function.iterate_succ_apply' _ _ _
    obtain ⟨B, hB, -, hS⟩ :=
      Classical.choose_spec (qStep (hP := hP) (Tc := T) Lv h2 (qSeq Lv h2 n) hs)
    rw [e, qNext, dite_eq_left_of_eq_true (eq_true hs)]
    exact ⟨B, hB, hS hns⟩

end Chains

/-! ### Changing the recorded tie -/

section Tie

variable {P : Ideal Lambda} [P.IsPrime] {hP : P.height = 1}

/-- A nonquadratic chain with a stronger recorded tie has the weaker one. Kind: definition. -/
def nqChainMapTie {S₀ : ZInQ.Contrib.CloudB3RC53.UniformSwitch.TwoTermStage
      (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}
    {tie tie' : ∀ {L L' : LimCfg}, BuiltNqSwitch P hP L L' → Prop}
    (h : ∀ {L L' : LimCfg} (B : BuiltNqSwitch P hP L L'), tie B → tie' B)
    (Ch : BuiltNqChain P hP S₀ tie) : BuiltNqChain P hP S₀ tie' where
  Cfg := Ch.Cfg
  cfg := Ch.cfg
  c₀ := Ch.c₀
  hc₀ := Ch.hc₀
  step c hs := by
    obtain ⟨c', B, hB⟩ := Ch.step c hs
    exact ⟨c', B, h B hB⟩

/-- A quadratic chain with a stronger recorded tie has the weaker one. Kind: definition. -/
def qChainMapTie {S₀ : ZInQ.Contrib.CloudB3RC53.UniformSwitch.TwoTermStage
      (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}
    {tie tie' : ∀ {L L' : LimCfg}, BuiltQData P hP L L' → Prop}
    (h : ∀ {L L' : LimCfg} (B : BuiltQData P hP L L'), tie B → tie' B)
    (Ch : BuiltQChain P hP S₀ tie) : BuiltQChain P hP S₀ tie' where
  Cfg := Ch.Cfg
  cfg := Ch.cfg
  sp := Ch.sp
  sm := Ch.sm
  c₀ := Ch.c₀
  hc₀ := Ch.hc₀
  sign_sum := Ch.sign_sum
  mixed c hb hs := by
    obtain ⟨c', B, hB, rest⟩ := Ch.mixed c hb hs
    exact ⟨c', B, h B hB, rest⟩
  single c hns hs := by
    obtain ⟨c', B, hB, rest⟩ := Ch.single c hns hs
    exact ⟨c', B, h B hB, rest⟩

end Tie

/-! ### The package -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The chain support of the tie**: the full chain support (`full = true`, the support fixed by
`StageData` of `Ms2Switches`) or the empty support (`full = false`: the complex `C_∅` whose limit
model is the start configuration, tex 4153, 4976–4993). Kind: definition. -/
def chainSupp {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators} (A : AddressPackage C D F x Ψ U hU h28 hI)
    (full : Bool) : Finset A.P.ι :=
  if full then chainT A.P.pidx A.P.ps.length else ∅

/-- **The remaining inputs of Proposition 9.6 on the package**, with the tie at the chain support
`chainSupp _ full`: at every address and every height-one prime `𝔭 ≠ (2)` where the actual start
stage has fibre dimension `≠ 1`, the nonquadratic inputs, or a conjugation on the start with the
quadratic inputs. Kind: definition. -/
def SwitchLeaves (pkg : GenuineSelmerPackage W) (full : Bool) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          NqLeaves (pkg.at_ hF x) P hP (chainSupp (pkg.at_ hF x) full) hne ∨
            ∃ S : StartConj (A := pkg.at_ hF x) (P := P) hne,
              QLeaves (hP := hP) (Tc := chainSupp (pkg.at_ hF x) full) S

/-- **Switching configurations from the actual objects** (tex 4976–5194), at either chain support
of the tie. Kind: PROVED. -/
theorem switchConfigs_of_switchLeaves {pkg : GenuineSelmerPackage W} {full : Bool}
    (h : SwitchLeaves pkg full) : SwitchConfigs pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  rcases h Co Ce F hF x P hP h2 hne h1 with Lv | ⟨S, Lv⟩
  · exact Or.inl ⟨Lv.chain.toNqChain P hP⟩
  · exact Or.inr ⟨(Lv.chain h2).toQChain P hP⟩

/-- **The residual statement of Proposition 9.6** from the actual switching objects, at either
chain support of the tie. Kind: PROVED. -/
theorem switchPrimesRegular_of_switchLeaves {pkg : GenuineSelmerPackage W} {full : Bool}
    (h : SwitchLeaves pkg full) : SwitchPrimesRegular pkg :=
  switchPrimesRegular_of_switchConfigs (switchConfigs_of_switchLeaves h)

/-- **Proposition 9.6 on the package** (`prim_regular`) from the actual switching objects.
Kind: PROVED. -/
theorem primRegularG_of_switchLeaves {pkg : GenuineSelmerPackage W} {full : Bool}
    (h : SwitchLeaves pkg full) : PrimRegularG pkg :=
  primRegularG_of_switchConfigs (switchConfigs_of_switchLeaves h)

/-- **Built switching configurations from the actual objects** (tex 4976–5194), with the tie at
the full chain support fixed by `StageData`: the input `sw` of the final theorem.
Kind: PROVED. -/
theorem builtSwitchConfigs_of_switchLeaves {pkg : GenuineSelmerPackage W}
    (h : SwitchLeaves pkg true) : BuiltSwitchConfigs pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  rcases h Co Ce F hF x P hP h2 hne h1 with Lv | ⟨S, Lv⟩
  · exact Or.inl ⟨nqChainMapTie (fun _ ⟨S⟩ => ⟨S.toStageData⟩) Lv.chain⟩
  · exact Or.inr ⟨qChainMapTie (fun _ ⟨S⟩ => ⟨S.toStageData⟩) (Lv.chain h2)⟩

end ZInQ.Contrib.OneProof.Ms3Switches
