import ZInQKernel.Contrib.OneProof.Ms2Switches.NonquadStep
import ZInQKernel.Contrib.OneProof.Ms2Switches.QuadFibre
import ZInQKernel.Contrib.OneProof.Ms2Switches.TwoNotMem

/-!
# A quadratic switch at a height-one prime, from retained stage diagrams

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, the quadratic case
(tex 5004–5136): at `𝔭 = (t)` or `(t + 2)` the actual conjugation `τ` acts on cohomology, by `J` on
the finite plane and by `−J` on the singular plane of a new inert derivative prime; "Suppose first
that both `V_+` and `V_-` are nonzero … `dim V' = s − 2`" and "Suppose instead that only one sign
occurs … the first switch introduces the other sign and preserves total dimension".

* `QMixed 𝔭 S S' sp sm sp' sm'` (data): a mixed-sign switch: retained stage diagrams with retained
  conjugate-transport data (`InvData`) modulo the stage ideals for `U`-many stages; the vanishing of
  the fibre `H⁰`; the fibre and sign links of the two stages; detection in both finite axes; the
  coordinate step;
* `QSingle 𝔭 S S' a b` (data): a single-sign switch, likewise, with detection in one axis;
* **`QMixed.quadMixedDims`**, **`QSingle.quadSingleDims`** (PROVED): the repo's `QuadMixedDims`,
  `QuadSingleDims` from the fibre (via `SwData.quad_mixed_drop`, `SwData.quad_single_result`);
* `QChain 𝔭 S₀` (data) and **`QChain.regularAt`** (PROVED): quadratic switching configurations
  started at `S₀` give the regularity of `S₀.u` at `𝔭 ≠ (2)` (`2 ≠ 0` in `k(𝔭)` by
  `two_ne_zero_residue`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Wiring (ResAt resAt)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt SwitchedFrom regularAt_of_switchedFrom)
open scoped PowerSeries.WithPiTopology

variable (P : Ideal Lambda) [P.IsPrime]

/-- **The retained data of a quadratic switch** from the stage `S` to the stage `S'`: as
`NqSwitch` without the nonquadratic detection, with conjugate-transport data, the vanishing of the
fibre `H⁰` (tex 4757–4767, used at characteristic-zero tests), and the fibre links.
Kind: definition (data). -/
structure QData (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)) :
    Type 1 where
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
  linkF : S.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker (((SwData.ulimD U Dst).map (toRes P)).e0.mulVecLin)) =
    ((SwData.ulimD U Dst).map (toRes P)).h1F
  linkS : S'.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker (((SwData.ulimD U Dst).map (toRes P)).e0.mulVecLin)) =
    ((SwData.ulimD U Dst).map (toRes P)).h1S
  coord : Nonempty (CoordStep (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P) S.u S'.u)

namespace QData

attribute [instance] f0 f1 f2 f3 d0 d1 d2 d3

variable {P} {S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}

/-- The limit diagram at the fibre. Kind: definition. -/
abbrev fibre (X : QData P S S') : SwData (ResAt P) X.ι0 X.ι1 X.ι2 X.ι3 :=
  (SwData.ulimD X.U X.Dst).map (toRes P)

/-- The limit conjugate-transport data at the fibre. Kind: definition. -/
abbrev fibreT (X : QData P S S') : InvData (ResAt P) X.ι0 X.ι1 X.ι2 X.ι3 :=
  (InvData.ulim X.U X.Tst).map (toRes P)

theorem fibre_holds (X : QData P S S') : X.fibre.Holds :=
  SwData.holds_map _ (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero X.hU
    X.Dst X.hst)

/-- With the vanishing fibre `H⁰`, the fibre dimension of the old stage is `h¹(C_F ⊗ k)`.
Kind: PROVED. -/
theorem fiberDim_eq_h1F (X : QData P S S') : S.fiberDim (resAt P) = X.fibre.h1F := by
  have h := X.linkF
  have h0 : finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) = 0 := by
    rw [show LinearMap.ker X.fibre.e0.mulVecLin = ⊥ from X.h0, finrank_bot]
  have h' : S.fiberDim (resAt P) + finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) =
      X.fibre.h1F := h
  omega

/-- With the vanishing fibre `H⁰`, the fibre dimension of the new stage is `h¹(C_S ⊗ k)`.
Kind: PROVED. -/
theorem fiberDim_eq_h1S (X : QData P S S') : S'.fiberDim (resAt P) = X.fibre.h1S := by
  have h := X.linkS
  have h0 : finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) = 0 := by
    rw [show LinearMap.ker X.fibre.e0.mulVecLin = ⊥ from X.h0, finrank_bot]
  have h' : S'.fiberDim (resAt P) + finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) =
      X.fibre.h1S := h
  omega

theorem fibreT_holds (X : QData P S S') : X.fibreT.Holds X.fibre :=
  InvData.holds_map _ (InvData.holds_ulim ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero X.hU
    X.Dst X.Tst X.hTst)

end QData

variable {P}

/-- **A mixed-sign quadratic switch** (tex 5116–5122): the retained data, the sign links of the
stages (`sp, sm` are the `±` dimensions of `H¹(C_F ⊗ k)`, `sp', sm'` those of `H¹(C_S ⊗ k)`), and
the detection of the two prescribed classes of opposite signs in their finite axes (tex
5087–5112, realized by the Chebotarev step). Kind: definition (data). -/
structure QMixed (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P))
    (sp sm sp' sm' : ℕ) : Type 1 where
  X : QData P S S'
  signF : sp = X.fibre.h1FSign X.fibreT 1 ∧ sm = X.fibre.h1FSign X.fibreT (-1)
  signS : sp' = X.fibre.h1SSign X.fibreT 1 ∧ sm' = X.fibre.h1SSign X.fibreT (-1)
  detp : ∃ f ∈ X.fibre.UF, X.fibreT.J *ᵥ f = f ∧ f ≠ 0
  detm : ∃ f ∈ X.fibre.UF, X.fibreT.J *ᵥ f = -f ∧ f ≠ 0

/-- **The repo's `QuadMixedDims` from a mixed-sign switch.** Kind: PROVED. -/
theorem QMixed.quadMixedDims
    {S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}
    {sp sm sp' sm' : ℕ} (Y : QMixed S S' sp sm sp' sm') (h2 : (2 : ResAt P) ≠ 0) :
    Nonempty (QuadMixedDims (k := ResAt P) sp sm sp' sm') := by
  obtain ⟨hp, hm⟩ := Y.signF
  obtain ⟨hp', hm'⟩ := Y.signS
  have h := (Y.X.fibre.quad_mixed_drop Y.X.fibreT h2 Y.X.fibre_holds Y.X.fibreT_holds Y.detp
    Y.detm).1
  rw [← hp, ← hm, ← hp', ← hm'] at h
  exact h

/-- **A single-sign quadratic switch** (tex 5123–5136): the retained data with the conjugation
oriented so that the occurring sign is `+`, the old fibre `H¹` of that sign only and of dimension
`> 1`, detection of a class in its finite axis; `a, b` are the sign dimensions of the new fibre.
Kind: definition (data). -/
structure QSingle (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P))
    (a b : ℕ) : Type 1 where
  X : QData P S S'
  hV0 : X.fibre.h1FSign X.fibreT (-1) = 0
  hs : 1 < X.fibre.h1FSign X.fibreT 1
  signS : a = X.fibre.h1SSign X.fibreT 1 ∧ b = X.fibre.h1SSign X.fibreT (-1)
  detp : ∃ f ∈ X.fibre.UF, X.fibreT.J *ᵥ f = f ∧ f ≠ 0

/-- **The repo's `QuadSingleDims` from a single-sign switch**, at the old fibre dimension.
Kind: PROVED. -/
theorem QSingle.quadSingleDims
    {S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)} {a b : ℕ}
    (Y : QSingle S S' a b) (h2 : (2 : ResAt P) ≠ 0) :
    Nonempty (QuadSingleDims (k := ResAt P) (S.fiberDim (resAt P)) a b) := by
  have hF : S.fiberDim (resAt P) = Y.X.fibre.h1FSign Y.X.fibreT 1 := by
    rw [Y.X.fiberDim_eq_h1F,
      Y.X.fibre.h1F_eq_sign_add Y.X.fibreT h2 Y.X.fibre_holds Y.X.fibreT_holds, Y.hV0,
      add_zero]
  obtain ⟨ha, hb⟩ := Y.signS
  have h := (Y.X.fibre.quad_single_result Y.X.fibreT h2 Y.X.fibre_holds Y.X.fibreT_holds Y.hs
    Y.hV0 Y.detp).1
  rw [← hF, ← ha, ← hb] at h
  exact h

/-- **The quadratic switching configurations at `𝔭` started at `S₀`** (tex 5004–5158):
configurations with their stages and sign dimensions (the start is `S₀`), the sign sum, the
nonvanishing of the actual class, a mixed switch from every stage with both signs and fibre
dimension `> 1`, and a single-sign switch from every other stage of fibre dimension `> 1`.
Kind: definition (data). -/
structure QChain (S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)) :
    Type 2 where
  Cfg : Type
  st : Cfg → TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)
  sp : Cfg → ℕ
  sm : Cfg → ℕ
  c₀ : Cfg
  hc₀ : st c₀ = S₀
  sign_sum : ∀ c, sp c + sm c = (st c).fiberDim (resAt P)
  hz : ∀ c, ∃ i, (st c).z i ≠ 0
  mixed : ∀ c, 0 < sp c ∧ 0 < sm c → 1 < (st c).fiberDim (resAt P) →
    ∃ c', Nonempty (QMixed (st c) (st c') (sp c) (sm c) (sp c') (sm c'))
  single : ∀ c, ¬ (0 < sp c ∧ 0 < sm c) → 1 < (st c).fiberDim (resAt P) →
    ∃ c' a b, Nonempty (QSingle (st c) (st c') a b) ∧
      ((sp c' = a ∧ sm c' = b) ∨ (sp c' = b ∧ sm c' = a))

namespace QChain

variable {S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}

/-- **The repo's height-one switching data from the quadratic chain.** Kind: definition. -/
def toSwitchDataPK (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) (Ch : QChain S₀) :
    HeightOneSwitchDataPK (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P) (resAt P) where
  Stage := Ch.Cfg
  stage := Ch.st
  quadratic := True
  sp := Ch.sp
  sm := Ch.sm
  sign_sum _ := Ch.sign_sum
  primitiveKernel c := by
    have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
    exact exists_primitiveKernelVector
      (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt_injective P) _ _ (Ch.hz c)
  switch_mixed c hmix hs := by
    have hboth : 0 < Ch.sp c ∧ 0 < Ch.sm c := hmix.resolve_left (not_not.2 trivial)
    obtain ⟨c', ⟨Y⟩⟩ := Ch.mixed c hboth hs
    exact ⟨c', Y.X.coord, fun _ => Y.quadMixedDims (two_ne_zero_residue P hP h2),
      fun h => absurd trivial h⟩
  switch_single c _ hns hs := by
    obtain ⟨c', a, b, ⟨Y⟩, hab⟩ := Ch.single c hns hs
    exact ⟨c', a, b, Y.X.coord, Y.quadSingleDims (two_ne_zero_residue P hP h2), hab⟩

/-- **Regularity at `𝔭` from the quadratic switching configurations** (tex 5004–5191).
Kind: PROVED. -/
theorem regularAt (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) (Ch : QChain S₀) :
    RegularAt P S₀.u :=
  regularAt_of_switchedFrom P hP ⟨Ch.toSwitchDataPK hP h2, Ch.c₀, Ch.hc₀⟩

end QChain

end ZInQ.Contrib.OneProof.Ms2Switches
