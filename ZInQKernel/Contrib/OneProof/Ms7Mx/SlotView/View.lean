import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Switch

/-!
# `ClassLink`, the no-chain `SlotView`, and the readers it feeds

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; no chain when
`U_x = ∅`, tex 4150), Lemma `ex:limits-inner-limit` (tex 4385–4451), Proposition
`ex:limits-uniform-lower-bound`, "Height-one regularity" (tex 4976–5194).

The tree's no-chain slot reads its coordinate from one `Λ`-valued closed functional, the entry `lP0`
of its limit chain (`Ms6Final.EmptyChain.uPrimL`). The text gives no such cochain (tex 3705–3722,
4057–4058). A `SlotView` keeps the tree's stage matrices (the model of `C_∅` and the class) with
their functional entries zero by construction (`hlam`), and reads the coordinate from a
`ClassStart` on the limit model: the limit functional with its representatives.

* `limCxOf` (definition): the limit model of `C_∅` of a chain of stage matrices;
* **`ClassLink u₀ n Step`** (data) and `ClassLink.nil` (definition): the (4.7) link of the
  coordinates of a chain of length `n`, abstract in the step relation; at `n = 0` it is the nil
  link (phase 1 ships only that case);
* **`View C D F x U hU`** (data): the no-chain slot view: no unused prime, the stage matrices of
  `C_∅` with zero functional entries, a `ClassStart` on their limit model tied to their class,
  the nil link, and the pins `hprim`, `htilde`;
* `View.uPrim` (definition), `uPrim_isTExpansion` (PROVED);
* **`NoChainSwitchLeavesV`** (definition, Prop) and **`View.regularAt`** (PROVED): the reader
  `Ms6Final.EmptyChain.slot_regularAt` at the no-chain view: the switching chains are started at
  the start stage of a representative at `𝔭` (`LimFun.startStageAt`);
* **`AddrSlotV`** (data), `AddrSlotV.uPrim`, `uPrim_isTExpansion`, `regularAt` (PROVED): the
  slot with the view in the no-chain case;
* `FamilyPackageV`, `GenuineSelmerPackageV` (data), **`CommonCoordinateInputsLimitV`**
  (definition, Prop) and **`GenuineSelmerPackageV.toLimitV`** (PROVED): the reader
  `GenuineSelmerPackageE.toLimitE` on the package with views (the inner-limit datum at a chain, the
  view at a no-chain address).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt regularAt_of_stage)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 stageIdeal)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-! ### The limit model of a chain of stage matrices -/

section LimCx

variable {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
  (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)

/-- **The limit model of `C_∅`** of a chain of stage matrices whose identities hold at `U`-many
stages (tex 4185–4193, 4444–4448; as `Ms6Final.EmptyChain.limCxL`). Definition. -/
def limCxOf : FourCx Lambda (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2) where
  d0 := (limitChain c U).d0
  d1 := (limitChain c U).d1
  d2 := (limitChain c U).d2
  d10 := Matrix.ext fun a b => Ideal.mem_bot.mp ((limit_holds c hU f n hs).h10 a b)
  d21 := Matrix.ext fun a b => Ideal.mem_bot.mp ((limit_holds c hU f n hs).h21 a b)

/-- The limit class is a cycle of the limit model. PROVED. -/
theorem limZ_cycle : (limCxOf c hU f n hs).d1 *ᵥ (limitChain c U).zP0 = 0 :=
  funext fun a => Ideal.mem_bot.mp ((limit_holds c hU f n hs).hzP0 a)

end LimCx

/-- The orientation of the block model (tex 3877–3892). -/
abbrev σV (m0 m1 m2 : ℕ) : (Fin m0 ⊕ Unit) ⊕ cD2 m1 m2 0 ≃ cD1 m0 m1 0 ⊕ (Fin m2 ⊕ Unit) :=
  σBlock m0 (m1 + 4 * 0) m2

theorem card_cD1 (m0 m1 : ℕ) :
    Fintype.card (cD1 m0 m1 0) = Fintype.card (Fin m0) + (m1 + 1) := by
  simp [Fintype.card_sum]
  omega

theorem card_cD2 (m1 m2 : ℕ) :
    Fintype.card (cD2 m1 m2 0) = Fintype.card (Fin m2) + (m1 + 1) := by
  simp [Fintype.card_sum]
  omega

/-! ### The link -/

/-- **The (4.7) link of the coordinates of a chain of length `n`** (tex 4185–4187, 4147–4152):
the coordinates `u i` with `u 0 = u₀`, each step related by `Step i`, and the corrected
coordinate `ũ = η · u n`. The step relation is a parameter (phase 2 instantiates it with the
point and quotient factors and a unit, tex 4185–4197). Definition (data). -/
structure ClassLink (u₀ : FractionRing Lambda) (n : ℕ)
    (Step : ℕ → FractionRing Lambda → FractionRing Lambda → Prop) : Type where
  /-- the coordinates along the chain -/
  u : ℕ → FractionRing Lambda
  /-- the first is the start coordinate -/
  hu0 : u 0 = u₀
  /-- the steps -/
  step : ∀ i < n, Step i (u i) (u (i + 1))
  /-- the correction factor `η` (tex 4198–4231) -/
  eta : FractionRing Lambda
  /-- the corrected coordinate -/
  uTilde : FractionRing Lambda
  /-- `ũ = η · u n` -/
  huTilde : uTilde = eta * u n

/-- **The nil link** (tex 4150): no step, `u = u₀`, `ũ = η u₀`. Definition. -/
def ClassLink.nil (u₀ eta : FractionRing Lambda)
    (Step : ℕ → FractionRing Lambda → FractionRing Lambda → Prop) : ClassLink u₀ 0 Step where
  u _ := u₀
  hu0 := rfl
  step i hi := absurd hi (Nat.not_lt_zero i)
  eta := eta
  uTilde := eta * u₀
  huTilde := rfl

/-! ### The no-chain view -/

section View

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The no-chain slot view** (tex 4150, 4153, 4385–4451): the address has no unused prime; the
stage matrices of the retained models of `C_∅` over the text's support, with their identities at
`U`-many stages and **zero functional entries** (the functional is never read from them); a
`ClassStart` on their limit model, tied to their class; the nil link with `η = η_x`; and the pins
`hprim`, `htilde` (with `ε = 1`, tex 4150–4152). Definition (data). -/
structure View (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : Type where
  /-- the address has no unused prime (tex 4150) -/
  hU0 : unusedAt F x = ∅
  /-- the graph primes are odd primes (tex 4143) -/
  hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2
  /-- the graph primes are primes of good reduction (tex 4143) -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the Frobenius data of the empty chain -/
  f : FrobSeq LamI
  /-- they are the leaf Frobenius data of the empty chain -/
  hf : LeafFrob C F x [] f
  /-- the ranks of the model of `C_∅` -/
  m0 : ℕ
  /-- the middle rank -/
  m1 : ℕ
  /-- the top rank -/
  m2 : ℕ
  /-- the stage matrices of the retained models of `C_∅` (tex 4391–4406) -/
  model : ℕ → ChainMat LamI m0 m1 m2
  /-- their identities hold at `U`-many stages, with no step (tex 4444–4448) -/
  hs : ∀ᶠ s in (U : Filter ℕ), (model s).Holds (stageIdeal s) f 0
  /-- their functional entries are zero: the functional is not read from them -/
  hlam : ∀ s, (model s).lP0 = 0
  /-- the class-level start datum on the limit model -/
  start : ClassStart (limCxOf model hU f 0 hs)
  /-- its class is the limit class of the stage matrices -/
  hz : start.z = (limitChain model U).zP0
  /-- the link (no step) -/
  link : ClassLink (start.uprim (σV m0 m1 m2)) 0 fun _ _ _ => True
  /-- its correction factor is `η_x` -/
  heta : link.eta = etaF ℓ F x
  /-- the primitive coordinate has `t`-expansion `u_{prim,x}` (tex 4153) -/
  hprim : IsTExpansion (start.uprim (σV m0 m1 m2)) (D.uPrim F x)
  /-- the corrected coordinate has `t`-expansion `ũ_x` (tex 4150–4152) -/
  htilde : IsTExpansion link.uTilde (D.uTilde F x)

namespace View

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : View C D F x U hU)

/-- The limit model of the view. -/
abbrev X : FourCx Lambda (Fin V.m0) (cD1 V.m0 V.m1 0) (cD2 V.m1 V.m2 0) (Fin V.m2) :=
  limCxOf V.model hU V.f 0 V.hs

/-- **The primitive coordinate of the view** (tex 4153): the class start's coordinate.
Definition. -/
def uPrim : FractionRing Lambda := V.start.uprim (σV V.m0 V.m1 V.m2)

/-- Its `t`-expansion is `u_{prim,x}`. PROVED. -/
theorem uPrim_isTExpansion : IsTExpansion V.uPrim (D.uPrim F x) := V.hprim

/-- **`ũ_x = u_{prim,x}` at the view** (`η_x = 1` when every prime is used). PROVED. -/
theorem uTilde_eq : V.link.uTilde = V.uPrim := by
  rw [V.link.huTilde, V.heta, V.link.hu0,
    ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty V.hU0, one_mul]
  rfl

/-- **The start stage of a representative at a height-one prime** (tex 4976–4993). Definition. -/
def startStage (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P} (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) : TwoTermStage (toFracAt P) :=
  startStageAt P V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz lamP h.1 hP V.m1
    (card_cD1 V.m0 V.m1) (card_cD2 V.m1 V.m2) hne

/-- The coordinate of the start stage is the view's coordinate. PROVED. -/
theorem startStage_u (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P} (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) :
    (V.startStage P hP h hne).u = V.uPrim := by
  unfold startStage
  exact (startStageAt_u P V.X _ _ _ lamP h.1 hP _ _ _ hne).trans (V.start.uprim_eq_rep _ P h)

end View

/-- **The switching chains at a no-chain view** (tex 4976–5194; the reader of
`Ms6Final.EmptyChain.NoChainSwitchLeaves`, at the start stage of a representative): at every
height-one prime `𝔭 ≠ (2)`, some representative there such that, where its start stage has fibre
dimension `≠ 1`, a built nonquadratic or quadratic switching chain starts at that stage (the
coordinate does not depend on the representative, `ClassStart.uprim_eq_rep`). Definition. -/
def NoChainSwitchLeavesV {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : View C D F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∃ (lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P) (h : IsRepAt V.X V.start.lam.lam P lamP),
      ∀ (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
        (FractionRing Lambda) lamP h.1 ≠ 0),
      (V.startStage P hP h hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (V.startStage P hP h hne) (fun _ => True)) ∨
          Nonempty (BuiltQChain P hP (V.startStage P hP h hne) (fun _ => True))

/-- **Regularity of the view's coordinate at a height-one prime `𝔭 ≠ (2)`** (tex 4976–5194; the
no-chain case of `Ms6Final.EmptyChain.slot_regularAt`): zero, or terminal integrality at fibre
dimension one, or the switching chains. PROVED. -/
theorem View.regularAt {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : View C D F x U hU)
    (hsw : NoChainSwitchLeavesV V) (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (h2 : P ≠ Ideal.span {2}) : RegularAt P V.uPrim := by
  obtain ⟨lamP, hr, hsw'⟩ := hsw P hP h2
  by_cases h0 : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP hr.1 = 0
  · have e : V.uPrim = 0 := by
      rw [View.uPrim, ← V.start.uprim_eq_rep _ P hr]
      exact h0
    exact ⟨0, by rw [map_zero, e]⟩
  · rw [← V.startStage_u P hP hr h0]
    by_cases h1 : (V.startStage P hP hr h0).fiberDim (resAt P) = 1
    · exact regularAt_of_stage P hP _ h1 rfl
    · rcases hsw' h0 h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
      · exact (Ch.toNqChain P hP).regularAt hP
      · exact (Ch.toQChain P hP).regularAt hP h2

/-! ### The slot with the view -/

/-- **The address slot with the view**: an address package at an address with an unused prime,
or the no-chain view. Definition (data). -/
inductive AddrSlotV (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1
  /-- the chain case: an address package, at an address with an unused prime -/
  | chain (A : AddressPackage C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
  /-- the no-chain view -/
  | noChain (V : View C D F x U hU)

namespace AddrSlotV

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The primitive coordinate of a slot**: the package's at a chain, the view's at a no-chain
address (tex 4153). Definition. -/
def uPrim : AddrSlotV C D F x Ψ U hU h28 hI → FractionRing Lambda
  | .chain A _ => A.uPrimG
  | .noChain V => V.uPrim

/-- Its `t`-expansion is `u_{prim,x}` (tex 4153). PROVED. -/
theorem uPrim_isTExpansion : ∀ A : AddrSlotV C D F x Ψ U hU h28 hI,
    IsTExpansion A.uPrim (D.uPrim F x)
  | .chain A hne => (AddrSlot.chain A hne).uPrim_isTExpansion
  | .noChain V => V.uPrim_isTExpansion

/-- **The switching leaf of one slot with the view**: the original per-address inputs at a chain,
the switching chains of the view at a no-chain address. Definition. -/
def SwitchLeaves : AddrSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms6Final.EmptyChain.SwitchLeavesAt A false
  | .noChain V => NoChainSwitchLeavesV V

/-- **Regularity of the primitive coordinate of a slot at a height-one prime `𝔭 ≠ (2)`**
(tex 4976–5194; `Ms6Final.EmptyChain.slot_regularAt` with the view). PROVED. -/
theorem regularAt (A : AddrSlotV C D F x Ψ U hU h28 hI) (h : A.SwitchLeaves)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P A.uPrim := by
  cases A with
  | chain A hne => exact Ms6Final.EmptyChain.slot_regularAt (.chain A hne) h P hP h2
  | noChain V => exact V.regularAt h P hP h2

end AddrSlotV

/-! ### The packages with the view, and the inner-limit reader -/

/-- **The family package with the view** (as `Ms5Final.EmptyChain.FamilyPackageE`). Definition
(data). -/
structure FamilyPackageV (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family)
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1 where
  /-- the family's ultrafilter (tex 4401–4406) -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the family's genuine moving character (tex 3500–3702) -/
  Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q
  /-- its moving supports are exactly the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)
  /-- the address slots -/
  addr : ∀ x : Addr F.b, AddrSlotV C D F x Ψ U hU h28 hI

/-- **The genuine Selmer package with the view** (as
`Ms5Final.EmptyChain.GenuineSelmerPackageE`). Definition (data). -/
structure GenuineSelmerPackageV (W : WData ℓ) : Type 1 where
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 (tex 3470–3487) -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 (tex 3470–3480) -/
  iwasawa : IwasawaGenerators
  /-- the coefficient datum (tex 2747–2781) -/
  C : TateCoef (Ecurve ℓ)
  /-- the family packages -/
  fam : ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F →
    FamilyPackageV C W.toRCData F milne iwasawa

end View

/-- **The inner-limit form of the common-coordinate leaf with views** (tex 4142–4194,
4385–4451, 4401–4404): as `CommonCoordinateInputsLimitE`, with, at every address, the inner-limit
datum or (at a no-chain address) the view. Definition. -/
def CommonCoordinateInputsLimitV {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∃ (hE : (Ecurve ℓ).IsElliptic) (C : TateCoef (Ecurve ℓ)),
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∃ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite), ∀ x : Addr F.b,
        Nonempty (@CommonCoordinateLimitSTE ℓ hE C D F x U hU) ∨
          Nonempty (@View ℓ hE C D F x U hU)

/-- **The inner-limit reader on the package with views** (the reader
`Ms5Final.EmptyChain.GenuineSelmerPackageE.toLimitE`): one ultrafilter per family, the package's
inner-limit datum at a chain, the view at a no-chain address. PROVED. -/
theorem GenuineSelmerPackageV.toLimitV {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageV W) : CommonCoordinateInputsLimitV W.toRCData :=
  ⟨‹_›, pkg.C, fun Co Ce F hF =>
    ⟨(pkg.fam Co Ce F hF).U, (pkg.fam Co Ce F hF).hU, fun x =>
      match (pkg.fam Co Ce F hF).addr x with
      | .chain A hne => Or.inl ⟨(AddrSlot.chain A hne).toLimitSTE⟩
      | .noChain V => Or.inr ⟨V⟩⟩⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
