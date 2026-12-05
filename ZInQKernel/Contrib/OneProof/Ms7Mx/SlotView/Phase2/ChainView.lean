import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ClassChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View

/-!
# The chain view: class-level start and derived chain functionals at a chain address

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194: (4.7) at each
step, the relaxed functional `λ_R ∘ i = e_q λ_P` determined up to a coboundary, tex 4160–4168),
Lemma `ex:limits-inner-limit` (tex 4385–4451), Proposition `ex:limits-uniform-lower-bound`,
"Height-one regularity" (tex 4976–5194).

At an address with an unused prime, the tree reads its coordinates from a chain of stage matrices
whose functional entries carry a Λ-valued start functional and stagewise step functionals. The
text gives neither (tex 3705–3722, 3769–3771). A `ChainView` keeps the stage matrices with their
functional entries zero (only their class part is asserted), reads the start from a `ClassStart`
on the limit model of `C_∅`, and derives the step functionals over `Frac Λ` from a generic
representative of the start (`withFun`): (4.7) then holds at every step (`ChainMat.chain_h47`).

* `ClassStart.genRep` (definition), `genRep_closed`, `genRep_spec`, `exists_genRep` (PROVED);
* `classChain`, `classVal` (definitions), `classChain_holds`, `classVal_eq` (PROVED): the
  class-level chain over `Frac Λ` and its values;
* `classVal_zero` (PROVED): its first value is the start coordinate `ClassStart.uprim`;
* **`ChainView C D F x U hU`** (data);
* `ChainView.uPrim`, `.h47` (PROVED), **`.toChainValuesE`** (definition), **`.link`**
  (definition): the values, (4.7) at every step, the leaf's chain values and the (4.7) link;
* `ChainView.startStage`, `startStage_u` (PROVED), **`ChainSwitchLeavesV`** (definition) and
  **`ChainView.regularAt`** (PROVED): height-one regularity from the start stage of a
  representative, as at a no-chain view.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Central
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt regularAt_of_stage fcMap fcMap_hz)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-- The algebra map `Λ → Frac Λ`. -/
local notation "φF" => algebraMap Lambda (FractionRing Lambda)

/-! ### A generic representative of a class start -/

section GenRep

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  {X : FourCx Lambda ι0 ι1 ι2 ι3}

open Classical in
/-- **A generic representative of the start functional** (zero if there is none; there is one as
soon as `Λ` has a height-one prime `≠ (2)`, `exists_genRep`). Definition. -/
def ClassStart.genRep (S : ClassStart X) : ι2 → FractionRing Lambda :=
  if h : ∃ v, IsGenericRep X S.lam.lam v then h.choose else 0

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- The generic representative is closed on the generic model. PROVED. -/
theorem ClassStart.genRep_closed (S : ClassStart X) : S.genRep ᵥ* X.d1.map φF = 0 := by
  unfold ClassStart.genRep
  split
  · rename_i h
    exact h.choose_spec.1
  · exact zero_vecMul _

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- When a generic representative exists, `genRep` is one. PROVED. -/
theorem ClassStart.genRep_spec (S : ClassStart X) (h : ∃ v, IsGenericRep X S.lam.lam v) :
    IsGenericRep X S.lam.lam S.genRep := by
  unfold ClassStart.genRep
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **A representative at a height-one prime `𝔭 ≠ (2)` gives a generic representative.**
PROVED. -/
theorem ClassStart.exists_genRep (S : ClassStart X) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {(2 : Lambda)}) :
    ∃ v, IsGenericRep X S.lam.lam v := by
  obtain ⟨lamP, h⟩ := S.hrep P hP h2
  exact ⟨_, S.isGenericRep_of_rep P h⟩

end GenRep

/-! ### The class-level chain over `Frac Λ` -/

/-- The coordinate on equal complexes, at equal cycles and functionals. PROVED. -/
theorem kmCoord_congr_all {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
    [DecidableEq ι3] {C C' : FourCx K ι0 ι1 ι2 ι3} (hC : C = C') {z z' : ι1 → K}
    {lam lam' : ι2 → K} (hzz : z = z') (hll : lam = lam') (hz : C.d1 *ᵥ z = 0)
    (hz' : C'.d1 *ᵥ z' = 0) (hlam : lam ᵥ* C.d1 = 0) (hlam' : lam' ᵥ* C'.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    kmCoord C z lam hz hlam σ = kmCoord C' z' lam' hz' hlam' σ := by
  subst hC hzz hll
  rfl

section Chain

variable {m0 m1 m2 : ℕ} (model : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
  (hs : ∀ᶠ s in (U : Filter ℕ), (model s).Holds (stageIdeal s) f n)

/-- **The class-level chain** (tex 4157–4194, 4160–4168): the limit class data of the stage
matrices over `Frac Λ`, with the step functionals derived from a generic representative of the
start functional of a class start on their limit model. Definition. -/
def classChain (S : ClassStart (limCxOf model hU f n hs)) : ChainMat FracLam m0 m1 m2 :=
  withFun (fracChain model U) (f.map lamToF) S.genRep

/-- **Its identities hold exactly** when the two-place blocks are invertible. PROVED. -/
theorem classChain_holds (S : ClassStart (limCxOf model hU f n hs))
    (hU2 : ∀ i < n, IsUnit (twoPlaceBlock ((f.map lamToF).Fr i) ((f.map lamToF).q i)
      ((f.map lamToF).z i) ((f.map lamToF).zi i)).det) :
    (classChain model hU f n hs S).Holds ⊥ (f.map lamToF) n :=
  holds_withFun _ _ _ (ClassHolds.of_holds (fracChain_holds model hU f n hs))
    S.genRep_closed hU2

open Classical in
/-- **The values of the class-level chain** (zero if its identities fail). Definition. -/
def classVal (S : ClassStart (limCxOf model hU f n hs)) (i : ℕ) : FracLam :=
  if H : (classChain model hU f n hs S).Holds ⊥ (f.map lamToF) n then
    (classChain model hU f n hs S).chainV H i
  else 0

/-- The values are those of the chain under any proof of its identities. PROVED. -/
theorem classVal_eq (S : ClassStart (limCxOf model hU f n hs))
    (H : (classChain model hU f n hs S).Holds ⊥ (f.map lamToF) n) (i : ℕ) :
    classVal model hU f n hs S i = (classChain model hU f n hs S).chainV H i := by
  unfold classVal
  exact dite_eq_left H

/-- **The first value is the start coordinate** (tex 3886–3888, 4153), when the start's class is
the limit class and a generic representative exists. PROVED. -/
theorem classVal_zero (S : ClassStart (limCxOf model hU f n hs))
    (hz : S.z = (limitChain model U).zP0)
    (H : (classChain model hU f n hs S).Holds ⊥ (f.map lamToF) n)
    (hgen : ∃ v, IsGenericRep (limCxOf model hU f n hs) S.lam.lam v) :
    classVal model hU f n hs S 0 = S.uprim (σV m0 m1 m2) := by
  rw [classVal_eq model hU f n hs S H, ChainMat.chainV_zero,
    S.uprim_eq (σV m0 m1 m2) (S.genRep_spec hgen)]
  unfold ChainMat.vPrim
  refine kmCoord_congr_all ?_ ?_ rfl _ _ _ _ _
  · exact ZInQ.Manuscript.RC.Wiring.fourCx_eq_of rfl rfl rfl
  · change lamToF ∘ (limitChain model U).zP0 = φF ∘ S.z
    rw [hz]

end Chain

/-! ### The chain view -/

section View

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The chain data of an address with an unused prime** (tex 4142–4194, 4385–4451): an order
`ps` of the unused primes with the leaf's Frobenius data; the stage matrices of the chain with
their identities at `U`-many stages and **zero functional entries** (only the class part is
asserted: no stagewise functional, no retention); a `ClassStart` on the limit model of `C_∅`,
tied to the limit class. No base datum is read. Definition (data). -/
structure ChainData (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : Type where
  /-- the address has an unused prime -/
  hne : (unusedAt F x).Nonempty
  /-- the graph primes are odd primes (tex 4143) -/
  hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2
  /-- the graph primes are primes of good reduction (tex 4143) -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the order in which the unused primes are relaxed -/
  ps : List ℕ
  /-- each unused prime is relaxed once -/
  hnd : ps.Nodup
  /-- the chain relaxes exactly the unused primes -/
  hps : ps.toFinset = unusedAt F x
  /-- the Frobenius data over `Λ` -/
  f : FrobSeq LamI
  /-- they are the leaf's values -/
  hf : LeafFrob C F x ps f
  /-- the ranks of the model of `C_∅` -/
  m0 : ℕ
  /-- the middle rank -/
  m1 : ℕ
  /-- the top rank -/
  m2 : ℕ
  /-- the stage matrices of the chain (tex 4391–4406) -/
  model : ℕ → ChainMat LamI m0 m1 m2
  /-- their identities hold at `U`-many stages (tex 4444–4448) -/
  hs : ∀ᶠ s in (U : Filter ℕ), (model s).Holds (stageIdeal s) f ps.length
  /-- their functional entries are zero: no functional is read from them -/
  hlam : ∀ s, FunZero (model s)
  /-- the class-level start datum on the limit model of `C_∅` -/
  start : ClassStart (limCxOf model hU f ps.length hs)
  /-- its class is the limit class of the stage matrices -/
  hz : start.z = (limitChain model U).zP0

/-- **The chain view of an address with an unused prime** (tex 4142–4194, 4385–4451): the chain
data and the pins `hprim` (the first value of the class-level chain) and `htildeE` (up to a
`Λ`-unit, `η_x` times its last value; tex 4147–4152). The step functionals and (4.7) are derived,
not asserted. Definition (data). -/
structure ChainView (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : Type extends ChainData C F x U hU where
  /-- the first value of the class-level chain has `t`-expansion `u_{prim,x}` (tex 4153) -/
  hprim : IsTExpansion (classVal model hU f ps.length hs start 0) (D.uPrim F x)
  /-- up to a `Λ`-unit, `η_x` times its last value has `t`-expansion `ũ_x` (tex 4147–4152,
  4187–4194) -/
  htildeE : ∃ ε : Lambdaˣ, IsTExpansion (lamToF (ε : Lambda) *
    (etaF ℓ F x * classVal model hU f ps.length hs start ps.length)) (D.uTilde F x)

namespace ChainData

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainData C F x U hU)

/-- The limit model of `C_∅` of the view. -/
abbrev X : FourCx Lambda (Fin V.m0) (cD1 V.m0 V.m1 0) (cD2 V.m1 V.m2 0) (Fin V.m2) :=
  limCxOf V.model hU V.f V.ps.length V.hs

/-- The class-level chain of the view. -/
abbrev chain : ChainMat FracLam V.m0 V.m1 V.m2 :=
  classChain V.model hU V.f V.ps.length V.hs V.start

/-- **The two-place blocks of the steps are invertible** (`leaf_det_twoPlaceBlock_ne_zero`).
PROVED. -/
theorem unit_twoPlace (i : ℕ) (hi : i < V.ps.length) :
    IsUnit (twoPlaceBlock ((V.f.map lamToF).Fr i) ((V.f.map lamToF).q i)
      ((V.f.map lamToF).z i) ((V.f.map lamToF).zi i)).det := by
  obtain ⟨hFr, hq, _, _, hz, hzi⟩ := V.hf i hi
  have hmem : V.ps[i] ∈ unusedAt F x := by
    rw [← V.hps, List.mem_toFinset]
    exact List.getElem_mem hi
  have hpQ : V.ps[i] ∈ F.Q := (mem_unusedAt.mp hmem).1
  obtain ⟨hpr, hp2⟩ := V.hprime _ hpQ
  rw [hFr, hq, hz, hzi]
  exact isUnit_iff_ne_zero.2 (leaf_det_twoPlaceBlock_ne_zero C F x hpr hp2 (V.hgood _ hpQ))

/-- The identities of the class-level chain of the view. PROVED. -/
theorem holds : V.chain.Holds ⊥ (V.f.map lamToF) V.ps.length :=
  classChain_holds V.model hU V.f V.ps.length V.hs V.start V.unit_twoPlace

/-- **The values along the chain** (tex 4185–4193). Definition. -/
abbrev vals (i : ℕ) : FracLam := classVal V.model hU V.f V.ps.length V.hs V.start i

/-- The values are the chain values of the class-level chain. PROVED. -/
theorem vals_eq (i : ℕ) : V.vals i = V.chain.chainV V.holds i :=
  classVal_eq V.model hU V.f V.ps.length V.hs V.start V.holds i

/-- **The primitive coordinate of the view** (tex 4153): the first value. Definition. -/
def uPrim : FractionRing Lambda := V.vals 0

/-- **The primitive coordinate is the start coordinate** when a generic representative exists
(always at a height-one prime `≠ (2)`, `ClassStart.exists_genRep`). PROVED. -/
theorem uPrim_eq_uprim (hgen : ∃ v, IsGenericRep V.X V.start.lam.lam v) :
    V.uPrim = V.start.uprim (σV V.m0 V.m1 V.m2) :=
  classVal_zero V.model hU V.f V.ps.length V.hs V.start V.hz V.holds hgen

/-- **(4.7) at every step of the class-level chain** (tex 4157–4194, 4185–4193), at the leaf's
values (`ChainMat.chain_h47`). PROVED. -/
theorem h47 : ∀ i (hi : i < V.ps.length),
    quotientFactor ((frobMat C V.ps[i]).map zTwoToF) (V.ps[i] : FracLam)⁻¹
        (lamToF (zAt F x V.ps[i] : Lambda)) (lamToF ((zAt F x V.ps[i])⁻¹ : Lambdaˣ)) *
        V.vals (i + 1) =
      pointFactor (apE ℓ V.ps[i] : FracLam) (lamToF (zAt F x V.ps[i] : Lambda))
          (lamToF ((zAt F x V.ps[i])⁻¹ : Lambdaˣ)) ^ 2 *
        (V.ps[i] : FracLam)⁻¹ ^ 4 * ((chainSign V.m0 V.m1 V.m2 i : ℤ) : FracLam) *
        V.vals i := fun i hi => by
  obtain ⟨hFr, hq, hqi, ha, hz, hzi⟩ := V.hf i hi
  have hmem : V.ps[i] ∈ unusedAt F x := by
    rw [← V.hps, List.mem_toFinset]
    exact List.getElem_mem hi
  have hpQ : V.ps[i] ∈ F.Q := (mem_unusedAt.mp hmem).1
  obtain ⟨hpr, hp2⟩ := V.hprime _ hpQ
  obtain ⟨hta, hde⟩ := leafFr_trace_det C hpr hp2 (V.hgood _ hpQ)
  have hp0 : (V.ps[i] : FracLam) ≠ 0 := natCast_ne_zero_F hpr.ne_zero
  have h := ChainMat.chain_h47 V.chain V.holds i hi
    (by rw [hq, hqi]; exact mul_inv_cancel₀ hp0)
    (by rw [hFr, ha]; exact hta)
    (by rw [hFr, hq]; exact hde)
    (V.unit_twoPlace i hi)
  rw [hFr, hqi, hz, hzi, ha] at h
  rw [V.vals_eq, V.vals_eq]
  exact h

/-- The chain is not empty. PROVED. -/
theorem ps_ne_nil : V.ps ≠ [] := by
  intro h
  have h' := V.hps
  rw [h, List.toFinset_nil] at h'
  exact Finset.not_nonempty_empty (h' ▸ V.hne)

end ChainData

namespace ChainView

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainView C D F x U hU)

/-- Its `t`-expansion is `u_{prim,x}`. PROVED. -/
theorem uPrim_isTExpansion : IsTExpansion V.uPrim (D.uPrim F x) := V.hprim

/-- **The leaf's chain values of the view** (as `CommonCoordinateLimitSTE.toChainValuesE`): the
values of the class-level chain, the signs of the cone bases, (4.7) at every step, and the two
pins. Definition. -/
def toChainValuesE : ChainValuesE C D F x where
  hprime := V.hprime
  hgood := V.hgood
  ps := V.ps
  hnd := V.hnd
  hps := V.hps
  v := V.vals
  σ := chainSign V.m0 V.m1 V.m2
  h47 := V.h47
  hprim := V.hprim
  htildeE := by
    obtain ⟨ε, hε⟩ := V.htildeE
    exact ⟨ε, fun h => absurd h V.ps_ne_nil, hε⟩

/-- **The step relation of the link** (tex 4185–4187): `l_i u' = e_i² p_i⁻⁴ u` at the leaf's
values (the sign is one, `chainSign_eq_one`). Definition. -/
def Step (i : ℕ) (u u' : FractionRing Lambda) : Prop :=
  ∀ hi : i < V.ps.length,
    quotientFactor ((frobMat C V.ps[i]).map zTwoToF) (V.ps[i] : FracLam)⁻¹
        (lamToF (zAt F x V.ps[i] : Lambda)) (lamToF ((zAt F x V.ps[i])⁻¹ : Lambdaˣ)) * u' =
      pointFactor (apE ℓ V.ps[i] : FracLam) (lamToF (zAt F x V.ps[i] : Lambda))
          (lamToF ((zAt F x V.ps[i])⁻¹ : Lambdaˣ)) ^ 2 * (V.ps[i] : FracLam)⁻¹ ^ 4 * u

/-- **The (4.7) link of the view** (tex 4147–4152, 4185–4187): the values along the chain, each
step by (4.7), with `η = η_x`. Definition (all fields derived). -/
def link : ClassLink V.uPrim V.ps.length V.Step where
  u := V.vals
  hu0 := rfl
  step := fun i hi hi' => by
    have h := V.h47 i hi'
    rw [chainSign_eq_one, Units.val_one, Int.cast_one, mul_one] at h
    exact h
  eta := etaF ℓ F x
  uTilde := etaF ℓ F x * V.vals V.ps.length
  huTilde := rfl

/-- **The corrected coordinate of the view is a `Λ`-unit times `ũ_x`'s fraction**: the pin
`htildeE` on the link's corrected coordinate. PROVED. -/
theorem link_htilde : ∃ ε : Lambdaˣ,
    IsTExpansion (lamToF (ε : Lambda) * V.link.uTilde) (D.uTilde F x) :=
  V.htildeE

/-- **The start stage of a representative at a height-one prime** (tex 4976–4993). Definition. -/
def startStage (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P} (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) : TwoTermStage (toFracAt P) :=
  startStageAt P V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz lamP h.1 hP V.m1
    (card_cD1 V.m0 V.m1) (card_cD2 V.m1 V.m2) hne

/-- The coordinate of the start stage is the view's primitive coordinate. PROVED. -/
theorem startStage_u (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (h2 : P ≠ Ideal.span {(2 : Lambda)})
    {lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P} (h : IsRepAt V.X V.start.lam.lam P lamP)
    (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP h.1 ≠ 0) :
    (V.startStage P hP h hne).u = V.uPrim := by
  unfold startStage
  rw [V.uPrim_eq_uprim (V.start.exists_genRep P hP h2)]
  exact (startStageAt_u P V.X _ _ _ lamP h.1 hP _ _ _ hne).trans (V.start.uprim_eq_rep _ P h)

end ChainView

/-- **The switching chains at a chain view** (tex 4976–5194; as `NoChainSwitchLeavesV`, in the
∃-representative form): at every height-one prime `𝔭 ≠ (2)`, some representative of the start
there such that, where its start stage has fibre dimension `≠ 1`, a built nonquadratic or
quadratic switching chain is started at that stage. Main's switching-chain predicate on this
start stage with the ties forgotten. Definition. -/
def ChainSwitchLeavesV {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainView C D F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∃ (lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P) (h : IsRepAt V.X V.start.lam.lam P lamP),
      ∀ (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
        (FractionRing Lambda) lamP h.1 ≠ 0),
      (V.startStage P hP h hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (V.startStage P hP h hne) (fun _ => True)) ∨
          Nonempty (BuiltQChain P hP (V.startStage P hP h hne) (fun _ => True))

/-- **Regularity of the chain view's coordinate at a height-one prime `𝔭 ≠ (2)`** (tex 4976–5194):
zero, or terminal integrality at fibre dimension one, or the switching chains. PROVED. -/
theorem ChainView.regularAt {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainView C D F x U hU)
    (hsw : ChainSwitchLeavesV V) (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (h2 : P ≠ Ideal.span {2}) : RegularAt P V.uPrim := by
  obtain ⟨lamP, hr, hsw'⟩ := hsw P hP h2
  by_cases h0 : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
      (FractionRing Lambda) lamP hr.1 = 0
  · have e : V.uPrim = 0 := by
      rw [V.uPrim_eq_uprim (V.start.exists_genRep P hP h2), ← V.start.uprim_eq_rep _ P hr]
      exact h0
    exact ⟨0, by rw [map_zero, e]⟩
  · rw [← V.startStage_u P hP h2 hr h0]
    by_cases h1 : (V.startStage P hP hr h0).fiberDim (resAt P) = 1
    · exact regularAt_of_stage P hP _ h1 rfl
    · rcases hsw' h0 h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
      · exact (Ch.toNqChain P hP).regularAt hP
      · exact (Ch.toQChain P hP).regularAt hP h2

end View

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
