import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin

/-!
# The core of an address over the view (`NoChainCoreV`, `CoreSlotV`)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; no chain when
`U_x = ∅`, tex 4150), Lemma `ex:limits-inner-limit` (tex 4385–4451).

As `Ms6Final.EmptyChain.NoChainCore` and `Ms6Final.EmptyChain.CoreSlot`, with the no-chain case
read from a class start: `NoChainCoreV` is a `View` without the coordinate pins (it reads no base
datum), and `CoreSlotV` is an address core at a chain or a `NoChainCoreV`.

* **`NoChainCoreV C F x U hU`** (data); `.uP`, `.uT` (definitions), `uT_eq_uP` (PROVED);
  **`.toView`** (definition) with the two pins; `NoChainCoreF.toCoreVOf` (any stage cycles of
  `C_∅`) and `NoChainCoreF.toCoreV` (the actual classes `E9.ncZ`) (definitions);
* **`CoreSlotV`** (data); `.uP`, `.uT`, `.retarget` (definitions); `uP_retarget`, `uT_retarget`,
  `uT_of_nil` (PROVED); **`.toSlot`** (definition), `toSlot_uPrim` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 stageIdeal)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The no-chain core over a class start** (tex 4150, 4385–4451): as `View`, without the
coordinate pins `hprim`, `htilde` and the link (it reads no base datum). Definition (data). -/
structure NoChainCoreV (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) : Type where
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
  /-- the stage matrices of the retained models of `C_∅` -/
  model : ℕ → ChainMat LamI m0 m1 m2
  /-- their identities hold at `U`-many stages, with no step -/
  hs : ∀ᶠ s in (U : Filter ℕ), (model s).Holds (stageIdeal s) f 0
  /-- their functional entries are zero -/
  hlam : ∀ s, (model s).lP0 = 0
  /-- the class-level start datum on the limit model -/
  start : ClassStart (limCxOf model hU f 0 hs)
  /-- its class is the limit class of the stage matrices -/
  hz : start.z = (limitChain model U).zP0

namespace NoChainCoreV

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} (N : NoChainCoreV C F x U hU)

/-- **The primitive coordinate** (tex 3886–3888, 4153). Definition. -/
def uP : FractionRing Lambda := N.start.uprim (σV N.m0 N.m1 N.m2)

/-- **The corrected coordinate** `ũ_x = η_x u_prim` (tex 4150). Definition. -/
def uT : FractionRing Lambda := etaF ℓ F x * N.uP

/-- **`ũ_x = u_{prim,x}`** (`η_x = 1` when every prime is used). PROVED. -/
theorem uT_eq_uP : N.uT = N.uP := by
  unfold uT
  rw [ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty N.hU0, one_mul]

/-- **The view of the no-chain core at a base datum** whose coordinates at `x` are the
expansions of the two coordinates (`ε = 1`, tex 4150–4153). Definition. -/
def toView {D : RCData ℓ} (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) : View C D F x U hU where
  hU0 := N.hU0
  hprime := N.hprime
  hgood := N.hgood
  f := N.f
  hf := N.hf
  m0 := N.m0
  m1 := N.m1
  m2 := N.m2
  model := N.model
  hs := N.hs
  hlam := N.hlam
  start := N.start
  hz := N.hz
  link := ClassLink.nil N.uP (etaF ℓ F x) _
  heta := rfl
  hprim := hp
  htilde := ht

/-- The view's coordinate is the core's. PROVED (`rfl`). -/
theorem uPrim_toView {D : RCData ℓ} (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) : (N.toView hp ht).uPrim = N.uP :=
  rfl

end NoChainCoreV

/-- **The no-chain core from the pin** (`NoChainCoreF`, on the pin's retained models), for a
family of stage cycles `z` of `C_∅`. Definition. -/
def NoChainCoreF.toCoreVOf {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G} {U : Ultrafilter ℕ}
    {c : ∀ s, ↑((ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Contrib.OneProof.Ms7Mx.SPF.selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)).X 1)}
    (Pn : ZInQ.Contrib.OneProof.Ms7Mx.SPF.StartPinLim
      (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c)
    (z : ∀ s, ↑((ZInQ.Contrib.OneProof.Ms7E9.cx0
      (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((ZInQ.Contrib.OneProof.Ms7E9.cx0
      (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    (hU : (U : Filter ℕ) ≤ cofinite) (N : NoChainCoreF (ℓ := ℓ) C F x) :
    NoChainCoreV C F x U hU where
  hU0 := N.hU0
  hprime := N.hprime
  hgood := N.hgood
  f := N.f
  hf := N.hf
  m0 := Pn.mX.1
  m1 := Pn.mX.2.1
  m2 := Pn.mX.2.2
  model := pinModelOf I Pn z
  hs := pinModelOf_holds I Pn z hzc N.f
  hlam _ := rfl
  start := pinStartOf I Pn z hzc (hU := hU) N.f
  hz := rfl

/-- **The no-chain core from the pin, at the tree's actual stage classes** `E9.ncZ`.
Definition. -/
abbrev NoChainCoreF.toCoreV {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) {U : Ultrafilter ℕ}
    {c : ∀ s, ↑((ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (ZInQ.Contrib.OneProof.Ms7Mx.SPF.selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)).X 1)}
    (Pn : ZInQ.Contrib.OneProof.Ms7Mx.SPF.StartPinLim
      (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c)
    (hU : (U : Filter ℕ) ≤ cofinite) (N : NoChainCoreF (ℓ := ℓ) C F x) :
    NoChainCoreV C F x U hU :=
  N.toCoreVOf Pn (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncZ I cd hcomp hrk)
    (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncZ_closed I cd hcomp hrk) hU

/-! ### The core slot -/

/-- **The core of an address over the view** (tex 4142–4194, 4385–4451): an address core at an
address with an unused prime, or the no-chain core over a class start. Definition (data). -/
inductive CoreSlotV (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1
  /-- the chain case: an address core, at an address with an unused prime -/
  | chain (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
  /-- the no-chain case -/
  | noChain (N : NoChainCoreV C F x U hU)

namespace CoreSlotV

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The primitive limit coordinate** (tex 4153, 4185–4193). Definition. -/
def uP : CoreSlotV C D F x Ψ U hU h28 hI → FractionRing Lambda
  | .chain A _ => A.uPrimLim
  | .noChain N => N.uP

/-- **The corrected limit coordinate** (tex 4147–4152, 4150). Definition. -/
def uT : CoreSlotV C D F x Ψ U hU h28 hI → FractionRing Lambda
  | .chain A _ => A.uTildeLim
  | .noChain N => N.uT

/-- **Retargeting to another base datum with the same `k`** (the no-chain core reads no base
datum). Definition. -/
def retarget (D' : RCData ℓ) :
    CoreSlotV C D F x Ψ U hU h28 hI → CoreSlotV C { D' with kfin := D.kfin } F x Ψ U hU h28 hI
  | .chain A hne => .chain (A.retarget D') hne
  | .noChain N => .noChain N

/-- Retargeting keeps the primitive coordinate. PROVED. -/
theorem uP_retarget (A : CoreSlotV C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uP = A.uP := by
  cases A with
  | chain A hne => exact AddrCore.uPrimLim_retarget A D'
  | noChain N => rfl

/-- Retargeting keeps the corrected coordinate. PROVED. -/
theorem uT_retarget (A : CoreSlotV C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uT = A.uT := by
  cases A with
  | chain A hne => exact AddrCore.uTildeLim_retarget A D'
  | noChain N => rfl

/-- **At an address with no unused prime, `ũ = u_prim`** (tex 4150). PROVED. -/
theorem uT_of_nil (A : CoreSlotV C D F x Ψ U hU h28 hI) (h0 : unusedAt F x = ∅) :
    A.uT = A.uP := by
  cases A with
  | chain A hne =>
    rw [h0] at hne
    exact absurd hne Finset.not_nonempty_empty
  | noChain N => exact N.uT_eq_uP

/-- **The slot of a core slot**, given that the coordinates of `D` at `x` are the expansions of
its limit coordinates. Definition. -/
def toSlot : (A : CoreSlotV C D F x Ψ U hU h28 hI) → IsTExpansion A.uP (D.uPrim F x) →
    IsTExpansion A.uT (D.uTilde F x) → AddrSlotV C D F x Ψ U hU h28 hI
  | .chain A hne, hp, ht => .chain (A.toPackage hp ht) hne
  | .noChain N, hp, ht => .noChain (N.toView hp ht)

/-- The primitive coordinate of the slot is that of the core slot. PROVED. -/
theorem toSlot_uPrim (A : CoreSlotV C D F x Ψ U hU h28 hI)
    (hp : IsTExpansion A.uP (D.uPrim F x)) (ht : IsTExpansion A.uT (D.uTilde F x)) :
    (A.toSlot hp ht).uPrim = A.uP := by
  cases A <;> rfl

end CoreSlotV

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
