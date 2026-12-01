import ZInQKernel.Contrib.OneProof.Ms2Switches.FibreSwitch
import ZInQKernel.Contrib.OneProof.MsProp96.Main

/-!
# A nonquadratic switch at a height-one prime, from retained stage diagrams

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`: "If the scalar
character specialized to `k` is nonquadratic, the rank-two detection of Lemma
`ex:limits-kernel-detection` applies to `v̄` and an independent vector whenever `s > 1`. The finite
localization then has rank two. Exact duality makes the relaxed localization image equal to the
finite plane, so switching to the singular plane lowers `s` by two" (tex 4997–5002), with the
retained limit data of Lemma `ex:limits-inner-limit` (tex 4444–4450) and the remark that "exact
annihilator and dimension assertions in the switch argument are made after passage to the stated
fraction or test field, using these integral diagrams and their retained dualities" (tex 4885–4887).

* `toRes 𝔭 : Λ →+* k(𝔭)`; `NqSwitch 𝔭 S S'` (data): one nonquadratic switch from the stage `S`
  to the stage `S'` over `Λ_𝔭`: stage diagrams `Dst i` (lifts to `Λ` of the retained split
  diagrams at the finite coefficient stages `A_i = Λ/(2^i, t^i)`, identities modulo the stage
  ideals for `U`-many stages), the fibre links of `S`, `S'` with `C_F`, `C_S` of the limit
  diagram at `k(𝔭)`, the rank-two detection at the fibre and the coordinate step;
* `NqSwitch.fibre`, `NqSwitch.fibre_holds` (PROVED): the fibre diagram satisfies the identities;
* **`NqSwitch.fiberDim_eq`** (PROVED): `fiberDim S = fiberDim S' + 2`;
* **`NqSwitch.nonquadDims`** (PROVED): the repo's `NonquadDims` for the two fibre dimensions, with
  `U` the actual relaxed image of the limit diagram (`U = F` by duality and detection);
* `NqChain 𝔭 S₀` (data): the switching configurations at `𝔭` started at `S₀`, each stage of fibre
  dimension `> 1` having a nonquadratic switch;
* **`NqChain.toSwitchDataPK`**, **`NqChain.switchedFrom`**, **`NqChain.regularAt`** (PROVED): the
  repo's height-one switching data started at `S₀`, hence `S₀.u` regular at `𝔭`.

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

/-- The residue map `Λ → k(𝔭) = Frac(Λ/𝔭)` through `Λ_𝔭`. Kind: definition. -/
abbrev toRes : Lambda →+* ResAt P := (resAt P).comp (algebraMap Lambda (Localization.AtPrime P))

/-- **One nonquadratic switch** from the stage `S` to the stage `S'` at the height-one prime `𝔭`
(tex 4942–4946, 4997–5002, 5137–5153). Fields:

* the index types of the retained models (ranks fixed along the ultrafilter, tex 4401–4406);
* `U`, `hU`: the family's nonprincipal ultrafilter on the coefficient stages;
* `Dst`, `hst`: lifts to `Λ` of the retained split diagrams of the four Selmer complexes with the
  strict, finite, singular and relaxed derivative conditions at the new inert prime of each stage,
  with their duality, homotopy inverse and compatibility homotopy, satisfying the identities modulo
  the stage ideal for `U`-many stages (tex 4391–4406, 4444–4450);
* `linkF`, `linkS`: the fibre dimensions of the stages are `h¹ − h⁰` of `C_F ⊗ k(𝔭)`, resp.
  `C_S ⊗ k(𝔭)` of the limit diagram (the old stage carries the finite, i.e. unramified, condition at
  the new prime; the new stage the singular one; tex 4983–4991, 5072–5082);
* `detect`: rank-two detection at the fibre — the finite localization of the old cycles fills the
  finite plane (tex 4942–4943, 4998–5000; Lemma `ex:limits-kernel-detection` with (5.4));
* `coord`: the determinant-preserving switch of the actual classes (Lemma
  `ex:limits-derivative-switch`, tex 4900–4906, 5137–5153).

Kind: definition (data). -/
structure NqSwitch (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)) :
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
  linkF : S.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker (((SwData.ulimD U Dst).map (toRes P)).e0.mulVecLin)) =
    ((SwData.ulimD U Dst).map (toRes P)).h1F
  linkS : S'.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker (((SwData.ulimD U Dst).map (toRes P)).e0.mulVecLin)) =
    ((SwData.ulimD U Dst).map (toRes P)).h1S
  detect : SwData.finPlane ≤ ((SwData.ulimD U Dst).map (toRes P)).relImg
  coord : Nonempty (CoordStep (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P) S.u S'.u)

namespace NqSwitch

attribute [instance] f0 f1 f2 f3 d0 d1 d2 d3

variable {P} {S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}

/-- The limit diagram at the fibre `k(𝔭)`. Kind: definition. -/
abbrev fibre (X : NqSwitch P S S') : SwData (ResAt P) X.ι0 X.ι1 X.ι2 X.ι3 :=
  (SwData.ulimD X.U X.Dst).map (toRes P)

/-- **The fibre diagram satisfies the identities** (tex 4444–4450): the stage identities survive
the inner limit and base change. Kind: PROVED. -/
theorem fibre_holds (X : NqSwitch P S S') : X.fibre.Holds :=
  SwData.holds_map _ (SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero X.hU
    X.Dst X.hst)

/-- **The nonquadratic switch lowers the fibre dimension by two** (tex 4945–4946, 5001–5002).
Kind: PROVED. -/
theorem fiberDim_eq (X : NqSwitch P S S') :
    S.fiberDim (resAt P) = S'.fiberDim (resAt P) + 2 := by
  have h : X.fibre.h1F = X.fibre.h1S + 2 :=
    (X.fibre.h1F_eq_h1S_add_two X.fibre_holds X.detect).2.2
  have hF : S.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) = X.fibre.h1F := X.linkF
  have hS : S'.fiberDim (resAt P) +
      finrank (ResAt P) (LinearMap.ker X.fibre.e0.mulVecLin) = X.fibre.h1S := X.linkS
  omega

/-- The coordinate transport `(F ⊕ S → k) ≃ (F → k) × (S → k)`. Kind: definition. -/
abbrev wdEquiv (k : Type*) [Field k] : (Wd → k) ≃ₗ[k] (Fin 2 → k) × (Fin 2 → k) :=
  LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 2) k k

theorem map_finPlane (k : Type*) [Field k] :
    (SwData.finPlane : Submodule k (Wd → k)).map (wdEquiv k).toLinearMap =
      ZInQ.Manuscript.RC.Uniform.finPlane k (Fin 2 → k) (Fin 2 → k) := by
  ext ⟨f, s⟩
  simp only [Submodule.mem_map, ZInQ.Manuscript.RC.Uniform.finPlane, Submodule.mem_prod,
    Submodule.mem_top, Submodule.mem_bot, true_and]
  constructor
  · rintro ⟨w, hw, he⟩
    have hw' : w ∘ Sum.inr = 0 := hw
    have := congrArg Prod.snd he
    simp only [LinearEquiv.coe_coe] at this
    rw [← this]; exact hw'
  · rintro rfl
    refine ⟨Sum.elim f 0, ?_, ?_⟩
    · show (Sum.elim f 0 : Wd → k) ∘ Sum.inr = 0
      rfl
    · ext i <;> rfl

/-- **The repo's `NonquadDims` from the switch**, with `U` the actual relaxed localization image of
the limit diagram at the fibre (`U = F`: duality and detection, tex 4942–4946). Kind: PROVED. -/
def nonquadDims (X : NqSwitch P S S') :
    NonquadDims (k := ResAt P) (S.fiberDim (resAt P)) (S'.fiberDim (resAt P)) where
  U := X.fibre.relImg.map (wdEquiv (ResAt P)).toLinearMap
  hU := by rw [X.fibre.relImg_eq_finPlane X.fibre_holds X.detect, map_finPlane]
  k0 := S'.fiberDim (resAt P)
  hs := by
    rw [X.fibre.relImg_eq_finPlane X.fibre_holds X.detect, map_finPlane, inf_idem,
      finrank_finPlane_two, X.fiberDim_eq]
  hs' := by
    rw [X.fibre.relImg_eq_finPlane X.fibre_holds X.detect, map_finPlane, finPlane_inf_singPlane,
      finrank_bot, add_zero]

end NqSwitch

/-- **The nonquadratic switching configurations at `𝔭` started at `S₀`** (tex 4976–5002,
5137–5158): configurations with their stages (the start is `S₀`), the nonvanishing of the actual
class at each (the derivative class `P_{I ∪ {ℓ}}` has singular coordinate `J f(P_I) ≠ 0`, tex
5137–5141), and a nonquadratic switch from every stage of fibre dimension `> 1`.
Kind: definition (data). -/
structure NqChain (S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)) :
    Type 2 where
  Cfg : Type
  st : Cfg → TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)
  c₀ : Cfg
  hc₀ : st c₀ = S₀
  hz : ∀ c, ∃ i, (st c).z i ≠ 0
  step : ∀ c, 1 < (st c).fiberDim (resAt P) → ∃ c', Nonempty (NqSwitch P (st c) (st c'))

namespace NqChain

variable {P} {S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P)}

/-- **The repo's height-one switching data from the chain** (nonquadratic: every step is a mixed
switch with `NonquadDims`). Kind: definition. -/
def toSwitchDataPK (hP : P.height = 1) (Ch : NqChain P S₀) :
    HeightOneSwitchDataPK (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt P) (resAt P) where
  Stage := Ch.Cfg
  stage := Ch.st
  quadratic := False
  sp _ := 0
  sm _ := 0
  sign_sum h := h.elim
  primitiveKernel c := by
    have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
    exact exists_primitiveKernelVector
      (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt_injective P) _ _ (Ch.hz c)
  switch_mixed c _ hs := by
    obtain ⟨c', ⟨X⟩⟩ := Ch.step c hs
    exact ⟨c', X.coord, fun h => h.elim, fun _ => ⟨X.nonquadDims⟩⟩
  switch_single _ h := h.elim

/-- The switching data started at `S₀`. Kind: definition. -/
def switchedFrom (hP : P.height = 1) (Ch : NqChain P S₀) : SwitchedFrom P S₀ :=
  ⟨Ch.toSwitchDataPK hP, Ch.c₀, Ch.hc₀⟩

/-- **Regularity at `𝔭` from the nonquadratic switching configurations** (tex 4976–5191).
Kind: PROVED. -/
theorem regularAt (hP : P.height = 1) (Ch : NqChain P S₀) : RegularAt P S₀.u :=
  regularAt_of_switchedFrom P hP (Ch.switchedFrom hP)

end NqChain

end ZInQ.Contrib.OneProof.Ms2Switches
