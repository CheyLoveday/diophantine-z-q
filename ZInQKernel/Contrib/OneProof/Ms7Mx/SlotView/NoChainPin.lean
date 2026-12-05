import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core

/-!
# The no-chain view from the start pin (`NoChainCoreF`)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3837–3872), Lemma `ex:limits-inner-limit` (tex 4391–4451), no chain when `U_x = ∅` (tex 4150).

One model: the view is built on the pin's own retained models of `C_∅` (`SPF.StartPinLim.RX`),
so the limit model of the view's stage matrices is the pin's limit model `X`
(`pinModel_lim_d0/d1/d2`, from the ultralimit ties `hX`). The class is the ultralimit of the model
coordinates of the tree's actual stage classes `E9.ncZ` (`zAct_closed` gives the stage cycles;
the class is derived, not a pin field). The functional and its representatives are the pin's,
verbatim (`pinStart`): there is no second functional and no `ncLam`/`lP0`.

* `liftMat_mul_mem`, `liftMat_mulVec_mem` (PROVED): identities over a stage ring lift modulo the
  stage ideal;
* `pinModelOf` (definition): the stage matrices of the pin's models of `C_∅`, with the class
  coordinates of a family of stage cycles `z` and zero functional entries; `pinModelOf_holds`
  (PROVED): their identities hold at the pin's stages;
* `pinModelOf_lim_d0`, `_d1`, `_d2` (PROVED): their limit model is the pin's `X`;
* **`pinStartOf`** (definition): the class start from the pin;
* `pinModel`, `pinModel_holds`, `pinStart`: the same at the tree's actual classes `E9.ncZ`;
* **`NoChainCoreF`** (data) and **`NoChainCoreF.toView`** (definition): the no-chain core from the
  pin, and its view with the two pins `hprim`, `htilde`.

The conjugate classes `c` of the pin are a parameter here; tying them to the actual points (C3)
belongs to the faithful pin `StartPin0F`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun Classical

/-! ### Lifting stage identities -/

/-- **A product identity over the stage ring lifts modulo the stage ideal.** PROVED. -/
theorem liftMat_mul_mem {m k n : Type} [Fintype k] (s : ℕ) (M : Matrix m k (StageRing s))
    (N : Matrix k n (StageRing s)) (h : M * N = 0) (a : m) (b : n) :
    (liftMat s M * liftMat s N) a b ∈ stageIdeal s := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.mul_apply, map_sum]
  have e : ∀ j, Ideal.Quotient.mk (stageIdeal s) (liftMat s M a j * liftMat s N j b) =
      M a j * N j b := fun j => by
    simp only [liftMat, liftS, Matrix.map_apply, map_mul, Ideal.Quotient.mk_out]
  simp only [e]
  rw [← Matrix.mul_apply, h]
  rfl

/-- **A vector identity over the stage ring lifts modulo the stage ideal.** PROVED. -/
theorem liftMat_mulVec_mem {m k : Type} [Fintype k] (s : ℕ) (M : Matrix m k (StageRing s))
    (v : k → StageRing s) (h : M *ᵥ v = 0) (a : m) :
    (liftMat s M *ᵥ fun j => liftS s (v j)) a ∈ stageIdeal s := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [mulVec, dotProduct, map_sum]
  have e : ∀ j, Ideal.Quotient.mk (stageIdeal s) (liftMat s M a j * liftS s (v j)) =
      M a j * v j := fun j => by
    simp only [liftMat, liftS, Matrix.map_apply, map_mul, Ideal.Quotient.mk_out]
  simp only [e]
  have := congrFun h a
  simpa [mulVec, dotProduct] using this

/-! ### The stage matrices of the pin's models -/

section Pin

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (I : @NoChainInputs ℓ C D F x G)
  (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
  (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) {U : Ultrafilter ℕ}
  {c : ∀ s, ↑((selCx (selT (noChainPresOf I) s)).X 1)}
  (Pn : StartPinLim (noChainPresOf I) U KHat OAt2 c)

/-- **The stage matrices of the pin's retained models of `C_∅`** for a family of stage classes
`z` (tex 4391–4406): the lifts of the model matrices, the model coordinates of `z`, and zero
functional and step entries (zero off the pin's stages). Definition. -/
def pinModelOf (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) (s : ℕ) :
    ChainMat LamI Pn.mX.1 Pn.mX.2.1 Pn.mX.2.2 where
  d0 := if h : s ∈ Pn.G then liftMat s (Pn.RX s h).d0 else 0
  d1 := if h : s ∈ Pn.G then liftMat s (Pn.RX s h).d1 else 0
  d2 := if h : s ∈ Pn.G then liftMat s (Pn.RX s h).d2 else 0
  Q _ := 0
  V _ := 0
  B _ := 0
  zP0 := if h : s ∈ Pn.G then fun a => liftS s (classCoord (Pn.RX s h) (z s) a) else 0
  lP0 := 0
  z _ := 0
  l _ := 0
  w _ := 0
  ν _ := 0

/-- The model coordinates of a stage cycle are a cycle of the model (the retraction is a map of
complexes). PROVED. -/
theorem classCoord_cycle (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0) (s : ℕ) (h : s ∈ Pn.G) :
    (Pn.RX s h).d1 *ᵥ classCoord (Pn.RX s h) (z s) = 0 := by
  have hc := (Pn.RX s h).R.p.comm 1 2 1 2 rfl rfl rfl rfl (z s)
  rw [hzc s, map_zero] at hc
  exact hc.symm

/-- **The identities of the pin's stage matrices hold at the pin's stages** (no step).
PROVED. -/
theorem pinModelOf_holds (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0) (f : FrobSeq LamI) :
    ∀ᶠ s in (U : Filter ℕ), (pinModelOf I Pn z s).Holds (stageIdeal s) f 0 := by
  refine Pn.hG.mono fun s hs => ?_
  exact {
    h10 := fun a b => by
      simpa [pinModelOf, hs] using liftMat_mul_mem s _ _ (Pn.RX s hs).h10 a b
    h21 := fun a b => by
      simpa [pinModelOf, hs] using liftMat_mul_mem s _ _ (Pn.RX s hs).h21 a b
    hQVB := fun i hi => absurd hi (Nat.not_lt_zero i)
    hB := fun i hi => absurd hi (Nat.not_lt_zero i)
    hzP0 := fun a => by
      simpa [pinModelOf, hs] using
        liftMat_mulVec_mem s _ _ (classCoord_cycle I Pn z hzc s hs) a
    hlP0 := fun a => by simp [pinModelOf]
    hz := fun i hi => absurd hi (Nat.not_lt_zero i)
    hl := fun i hi => absurd hi (Nat.not_lt_zero i)
    hnorm := fun i hi => absurd hi (Nat.not_lt_zero i)
    hnormN := fun i hi => absurd hi (Nat.not_lt_zero i)
    hfun := fun i hi => absurd hi (Nat.not_lt_zero i) }

/-- **One model**: the limit of the pin's stage matrices is the pin's limit model (degree 0).
PROVED. -/
theorem pinModelOf_lim_d0 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I Pn z) U).d0 = Pn.X.d0 := by
  rw [Pn.hX.1]
  rfl

/-- (degree 1). PROVED. -/
theorem pinModelOf_lim_d1 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I Pn z) U).d1 = Pn.X.d1 := by
  rw [Pn.hX.2.1]
  rfl

/-- (degree 2). PROVED. -/
theorem pinModelOf_lim_d2 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I Pn z) U).d2 = Pn.X.d2 := by
  rw [Pn.hX.2.2]
  rfl

/-- **The class start from the pin** for the stage classes `z` (tex 3705–3722, 3837–3872): the
class is the limit class of the pin's stage matrices; the functional, `a = 0` and the
representatives are the pin's, on the same limit model. Definition. -/
def pinStartOf (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    {hU : (U : Filter ℕ) ≤ cofinite} (f : FrobSeq LamI) :
    ClassStart (limCxOf (pinModelOf I Pn z) hU f 0 (pinModelOf_holds I Pn z hzc f)) where
  z := (limitChain (pinModelOf I Pn z) U).zP0
  hz := limZ_cycle _ hU f 0 _
  lam :=
    { a := Pn.lam.a
      lam := Pn.lam.lam
      closed := by
        show Pn.lam.lam ᵥ* (limitChain (pinModelOf I Pn z) U).d1.map _ = 0
        rw [pinModelOf_lim_d1]
        exact Pn.lam.closed
      integral := Pn.lam.integral }
  ha := Pn.ha
  hrep P _ hP h2 := by
    obtain ⟨lamP, h1, ν, hν⟩ := Pn.hrep P hP h2
    refine ⟨lamP, ?_, ν, ?_⟩
    · show lamP ᵥ* (limitChain (pinModelOf I Pn z) U).d1.map _ = 0
      rw [pinModelOf_lim_d1]
      exact h1
    · show _ = Pn.lam.lam + ν ᵥ* (limitChain (pinModelOf I Pn z) U).d2.map _
      rw [pinModelOf_lim_d2]
      exact hν

/-- **The stage matrices for the tree's actual stage classes** `E9.ncZ`. Definition. -/
abbrev pinModel : ℕ → ChainMat LamI Pn.mX.1 Pn.mX.2.1 Pn.mX.2.2 :=
  pinModelOf I Pn (ncZ I cd hcomp hrk)

/-- Their identities hold at the pin's stages (`ncZ_closed`). PROVED. -/
theorem pinModel_holds (f : FrobSeq LamI) :
    ∀ᶠ s in (U : Filter ℕ), (pinModel I cd hcomp hrk Pn s).Holds (stageIdeal s) f 0 :=
  pinModelOf_holds I Pn _ (ncZ_closed I cd hcomp hrk) f

/-- **The class start from the pin, at the actual stage classes** `E9.ncZ`. Definition. -/
abbrev pinStart {hU : (U : Filter ℕ) ≤ cofinite} (f : FrobSeq LamI) :
    ClassStart (limCxOf (pinModel I cd hcomp hrk Pn) hU f 0
      (pinModel_holds I cd hcomp hrk Pn f)) :=
  pinStartOf I Pn _ (ncZ_closed I cd hcomp hrk) f

/-- **The no-chain core from the pin** (tex 4150, 4385–4451): no unused prime, the graph-prime
facts and the Frobenius data of the empty chain; the start pin at the address (whose retained
models are the view's) is supplied with it (`toView`). Definition (data). -/
structure NoChainCoreF (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b) : Type where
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

namespace NoChainCoreF

variable {hU : (U : Filter ℕ) ≤ cofinite} (N : NoChainCoreF C F x)

/-- **The primitive coordinate of the no-chain core from the pin** (tex 3886–3888, 4153).
Definition. -/
def uP : FractionRing Lambda :=
  (pinStart I cd hcomp hrk Pn (hU := hU) N.f).uprim (σV Pn.mX.1 Pn.mX.2.1 Pn.mX.2.2)

/-- **The view of the no-chain core from the pin**, with the two pins (`ε = 1`, tex 4150–4153).
Definition. -/
def toView (hp : IsTExpansion (N.uP I cd hcomp hrk Pn (hU := hU)) (D.uPrim F x))
    (ht : IsTExpansion (etaF ℓ F x * N.uP I cd hcomp hrk Pn (hU := hU)) (D.uTilde F x)) :
    View C D F x U hU where
  hU0 := N.hU0
  hprime := N.hprime
  hgood := N.hgood
  f := N.f
  hf := N.hf
  m0 := Pn.mX.1
  m1 := Pn.mX.2.1
  m2 := Pn.mX.2.2
  model := pinModel I cd hcomp hrk Pn
  hs := pinModel_holds I cd hcomp hrk Pn N.f
  hlam _ := rfl
  start := pinStart I cd hcomp hrk Pn N.f
  hz := rfl
  link := ClassLink.nil (N.uP I cd hcomp hrk Pn (hU := hU)) (etaF ℓ F x) _
  heta := rfl
  hprim := hp
  htilde := ht

/-- The view's coordinate is the core's. PROVED (`rfl`). -/
theorem uPrim_toView (hp : IsTExpansion (N.uP I cd hcomp hrk Pn (hU := hU)) (D.uPrim F x))
    (ht : IsTExpansion (etaF ℓ F x * N.uP I cd hcomp hrk Pn (hU := hU)) (D.uTilde F x)) :
    (N.toView I cd hcomp hrk Pn hp ht).uPrim = N.uP I cd hcomp hrk Pn (hU := hU) :=
  rfl

end NoChainCoreF

end Pin

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
