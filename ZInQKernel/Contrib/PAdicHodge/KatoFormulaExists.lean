import ZInQKernel.Contrib.PAdicHodge.GrDSurj
import ZInQKernel.Contrib.PAdicHodge.H1CpTwist
import ZInQKernel.Contrib.PAdicHodge.BdRQuotGraded
import ZInQKernel.Contrib.PAdicHodge.BdRQuotReduction
import ZInQKernel.Contrib.PAdicHodge.LogChi
import ZInQKernel.Contrib.PAdicHodge.KatoFormulaInj

/-!
# Kato's formula, existence (A8b): the `t`-adic successive approximation

For a finite-dimensional, Hausdorff, jointly continuous representation `V` of `G_K` and a continuous
cocycle `c : G_K → V`, we construct `d ∈ Fil⁰ D_dR(V)` and `b ∈ B_dR⁺ ⊗ V` with
`1 ⊗ c(g) − log χ(g) d = g b − b` (Kato's relation, `KatoRel`), from two graded inputs:

* `GrDSurj V`: `grⁱ D_dR(V) → (ℂ_p(i) ⊗ V)^{G_K}` (lane (a)'s `grD`) is onto, for every `i`;
* `H1CpTwist V`: every continuous cocycle `z : G_K → ℂ_p(i) ⊗ V` (twisted action `cpTensorAct V i`,
  product topology `tensorTopology` through a basis of `V`) is `log χ · w + ∂x` with
  `w ∈ (ℂ_p(i) ⊗ V)^{G_K}` (`Xinv V i`).

## The argument (Kato, LNM 1553, II.1; Berger, II.5)

All residuals `katoResidual V c D b g = 1 ⊗ c(g) − log χ(g) D − (g b − b)` live in `B_dR⁺ ⊗ V` (as
`bdRPlusSub p ⊗ V`), and are cocycles when `D` is invariant (`katoResidual_mul`).

1. If the residual vanishes modulo `tⁿ`, its reduction modulo `tⁿ⁺¹` lies in `(tⁿB⁺/tⁿ⁺¹B⁺) ⊗ V ≅
   ℂ_p(n) ⊗ V` (PK-D1's `gradedTensorIso`), giving a cocycle `z` (`gradedResidual_mul`), continuous for
   PK-D1's quotient topologies (`continuous_of_gradedTensorEmb_eq`).
2. `H1CpTwist` writes `z = log χ · w + ∂x₀`; `GrDSurj` lifts `w` to `e ∈ Filⁿ D_dR(V)`; `x₀` lifts to
   `x ∈ Filⁿ B_dR ⊗ V`. Correcting `(D, b)` by `(e, x)` makes the residual vanish modulo `tⁿ⁺¹`
   (`katoStep`; the bridge between lane (a)'s `grⁿ` and PK-D1's reductions is
   `subTensorReduce_succ_filBToPlusSub`).
3. The corrections `eₙ ∈ Filⁿ D_dR(V)` vanish for `n ≥ N` (`Filᴺ D_dR(V) = 0`, `exists_Fil_eq_bot`), and the
   `bₙ` are compatible modulo `tⁿ`, so they converge in `B_dR⁺ ⊗ V` (the inverse limit,
   `exists_subTensor_of_compatible`); the limit residual vanishes modulo every `tⁿ`, hence is `0`
   (`exists_katoRel_of_graded`).

With `kappa_inj_of_tateSen` (PK-E1) this gives `katoFormulaInput_of_graded` and
`katoFormulaLeaf_of_graded : TateSenH1 → (∀ p, TGalois p) → (∀ p K, BdRInvK p K) → (graded inputs) →
KatoFormulaLeaf`.

Six declarations carry a declaration-local `maxHeartbeats` at its measured minimum on PK-D1 ed3 (50000
granularity; each fails 50000 lower, the others held at their minima): `continuous_of_gradedTensorEmb_eq`
250000, `subTensorReduce_succ_katoResidual_add_eq` 250000, `subTensorReduce_succ_katoResidual_add` 450000,
`katoStep` 300000, `filZeroLift_add_filToFilZero` 250000, `exists_katoRel_of_graded` 550000. The cost is in unifying instance paths of the upstream statements
with the ones elaborated here.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

section Inputs

variable (V : TopRep.{u} ℚ_[p] (GK p K))

/-- **`H¹(G_K, ℂ_p(i) ⊗ V)` is spanned by `log χ ⊗ (ℂ_p(i) ⊗ V)^{G_K}`**, at the level of continuous
cocycles: every cocycle `z : G_K → ℂ_p ⊗ V` for the action `cpTensorAct V i`, continuous for the
product topology through a basis of `V` (`tensorTopology`), is `g ↦ log χ(g) · w + (g x − x)` with
`w ∈ Xinv V i`. -/
def H1CpTwist [FiniteDimensional ℚ_[p] V] : Prop :=
  ∀ (i : ℤ) (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V),
    @Continuous _ _ _ (tensorTopology p (M := ℂ_[p]) (V := V)) z →
    (∀ g h, z (g * h) = z g + cpTensorAct V i g (z h)) →
    ∃ w ∈ Xinv V i, ∃ x : ℂ_[p] ⊗[ℚ_[p]] V, ∀ g,
      z g = (logChi p K g).toAdd • w + (cpTensorAct V i g x - x)

end Inputs


section Bridge

/-! ### `Filⁿ B_dR ⊗ V` inside `B_dR⁺ ⊗ V`, and its reductions -/

theorem filB_natCast_mem_bdRPlusSub (n : ℕ) {x : BdR p} (hx : x ∈ FilB p n) : x ∈ bdRPlusSub p := by
  have h0 : x ∈ FilB p 0 := FilB_antitone p (Int.natCast_nonneg n) hx
  obtain ⟨y, hy⟩ := (mem_FilB_iff p 0 x).mp h0
  rw [tPow_zero, one_mul] at hy
  exact ⟨y, hy⟩

variable (p) in
/-- `Filⁿ B_dR → B_dR⁺` (as `bdRPlusSub p`), for `n ≥ 0`. -/
def filBToPlusSub (n : ℕ) : FilB p n →ₗ[ℚ_[p]] bdRPlusSub p where
  toFun x := ⟨x, filB_natCast_mem_bdRPlusSub n x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V : TopRep.{u} ℚ_[p] (GK p K)}

/-- `B_dR⁺ ⊗ V → B_dR ⊗ V` is injective (`ℚ_p` is a field). -/
theorem tensorSubIncl_plusSub_injective : Function.Injective (tensorSubIncl (bdRPlusSub p) V) :=
  Module.Flat.rTensor_preserves_injective_linearMap (bdRPlusSub p).val.toLinearMap
    Subtype.val_injective

theorem tensorSubIncl_filBToPlusSub (n : ℕ) (x : FilB p n ⊗[ℚ_[p]] V) :
    tensorSubIncl (bdRPlusSub p) V ((filBToPlusSub p n).rTensor V x) = (FilB p n).subtype.rTensor V x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An element `x = tⁿ y` of `Filⁿ B_dR`, `n ≥ 0`, as `plusSubEquiv` of `tⁿ y ∈ B_dR⁺`. -/
theorem filBToPlusSub_eq (n : ℕ) (x : FilB p n) :
    filBToPlusSub p n x = plusSubEquiv p (ttPlus p ^ n * filBLift p n x) := by
  apply Subtype.ext
  rw [plusSubEquiv_apply, map_mul, map_pow, ← tB_eq_algebraMap_ttPlus]
  exact (filBLift_spec p n x).symm

/-- **Reduction of `Filⁿ B_dR ⊗ V` modulo `tⁿ` vanishes.** -/
theorem subTensorReduce_filBToPlusSub (n : ℕ) (x : FilB p n ⊗[ℚ_[p]] V) :
    subTensorReduce p n V ((filBToPlusSub p n).rTensor V x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [LinearMap.rTensor_tmul, filBToPlusSub_eq, subTensorReduce_tmul]
    have h : ttPlus p ^ n * filBLift p n b ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
      rw [maximalIdeal_eq_span_ttPlus, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- **Reduction of `Filⁿ B_dR ⊗ V` modulo `tⁿ⁺¹` is `grⁿ`** followed by `ℂ_p ⊗ V ≅ (tⁿB⁺/tⁿ⁺¹B⁺) ⊗ V`. -/
theorem subTensorReduce_succ_filBToPlusSub (n : ℕ) (x : FilB p n ⊗[ℚ_[p]] V) :
    subTensorReduce p (n + 1) V ((filBToPlusSub p n).rTensor V x) =
      gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n ((gradedMap p n).rTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [LinearMap.rTensor_tmul, filBToPlusSub_eq, subTensorReduce_tmul, LinearMap.rTensor_tmul]
    let _ := qpPlusAlgebra p
    rw [gradedTensorEmb, TensorProduct.map_tmul, LinearMap.id_apply, gradedMap_apply, gradedEmb_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Bridge

section Residual

variable {V : TopRep.{u} ℚ_[p] (GK p K)}

variable (V) in
/-- The residual of Kato's relation for `(D, b)` in `B_dR⁺ ⊗ V`:
`g ↦ 1 ⊗ c(g) − log χ(g) D − (g b − b)`. -/
def katoResidual (c : Z1 V) (D b : bdRPlusSub p ⊗[ℚ_[p]] V) (g : GK p K) :
    bdRPlusSub p ⊗[ℚ_[p]] V :=
  (1 : bdRPlusSub p) ⊗ₜ (c : GK p K → V) g - (logChi p K g).toAdd • D -
    (subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g b - b)

/-- **The residual is a cocycle** when `D` is invariant. -/
theorem katoResidual_mul (c : Z1 V) (D b : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hD : ∀ g, subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g D = D) (g h : GK p K) :
    katoResidual V c D b (g * h) = katoResidual V c D b g +
      subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g (katoResidual V c D b h) := by
  have hc : (c : GK p K → V) (g * h) = (c : GK p K → V) g + V.ρ g ((c : GK p K → V) h) := c.2.2 g h
  have h1 : (1 : bdRPlusSub p) ⊗ₜ[ℚ_[p]] V.ρ g ((c : GK p K → V) h) =
      subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g
        ((1 : bdRPlusSub p) ⊗ₜ[ℚ_[p]] (c : GK p K → V) h) :=
    subTensorMk_equivariant (bdRPlusSub p) (gStable_bdRPlusSub p) V g _
  have hl : (logChi p K (g * h)).toAdd = (logChi p K g).toAdd + (logChi p K h).toAdd := by
    rw [map_mul, toAdd_mul]
  have hb : subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V (g * h) b =
      subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g
        (subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V h b) := by
    rw [map_mul, Module.End.mul_apply]
  simp only [katoResidual, map_sub, map_smul, hD, hc, TensorProduct.tmul_add, h1, hl, add_smul, hb]
  abel

end Residual

section Graded

variable {V : TopRep.{u} ℚ_[p] (GK p K)} [FiniteDimensional ℚ_[p] V]

attribute [local instance] tensorTopology moduleQuot

/-- `ℂ_p ⊗ V → (B_dR⁺/tⁿ⁺¹) ⊗ V` (`gradedEmb ⊗ id`) is injective. -/
theorem gradedTensorEmb_ttPlus_injective (n : ℕ) :
    Function.Injective (gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (V := V)) := by
  let _ := qpPlusAlgebra p
  let _ := instTopologicalSpaceQuot p (n + 1)
  exact fun _ _ h => (gradedTensorIso p (maximalIdeal_eq_span_ttPlus p) n).injective (Subtype.ext h)

/-- PK-D1's action on `ℂ_p(n) ⊗ V` is lane (a)'s `cpTensorAct V n`. -/
theorem cpTwistTensorRep_eq_cpTensorAct (n : ℕ) (g : GK p K) (y : ℂ_[p] ⊗[ℚ_[p]] V) :
    cpTwistTensorRep p n (GK p K) V g y = cpTensorAct V n g y := by
  induction y using TensorProduct.inductionOn with
  | tmul z v =>
    rw [cpTwistTensorRep_tmul, cpTensorAct, TensorProduct.map_tmul, cpTwistₗ_apply, cpTwist_apply,
      cycPow_natCast]
    rfl
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']

/-- **Equivariance of `ℂ_p(n) ⊗ V ≅ (tⁿB⁺/tⁿ⁺¹B⁺) ⊗ V`** for lane (a)'s action. -/
theorem quotTensorRep_gradedTensorEmb_ttPlus (hgal : TGalois p) (n : ℕ) (g : GK p K)
    (y : ℂ_[p] ⊗[ℚ_[p]] V) :
    quotTensorRep p (n + 1) (GK p K) V g (gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n y) =
      gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (cpTensorAct V n g y) := by
  rw [← cpTwistTensorRep_eq_cpTensorAct]
  exact quotTensorRep_gradedTensorEmb p n (isCycUniformizer_ttPlus_of_tGalois hgal) (GK p K) V g y

/-- An element of `B_dR⁺ ⊗ V` vanishing modulo `tⁿ` is, modulo `tⁿ⁺¹`, in the image of
`ℂ_p ⊗ V ≅ (tⁿB⁺/tⁿ⁺¹B⁺) ⊗ V`. -/
theorem exists_gradedTensorEmb_eq (n : ℕ) (x : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hx : subTensorReduce p n V x = 0) :
    ∃ y, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n y = subTensorReduce p (n + 1) V x := by
  have hmem : subTensorReduce p (n + 1) V x ∈ gradedTensorSub p n (V := V) := by
    rw [← ker_quotTensorTrans, LinearMap.mem_ker, quotTensorTrans_subTensorReduce]
    exact hx
  let _ := qpPlusAlgebra p
  let _ := instTopologicalSpaceQuot p (n + 1)
  refine ⟨(gradedTensorIso p (maximalIdeal_eq_span_ttPlus p) n).symm ⟨_, hmem⟩, ?_⟩
  rw [← gradedTensorIso_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- **The graded residual is a cocycle** for `cpTensorAct V n`. -/
theorem gradedResidual_mul (hgal : TGalois p) (c : Z1 V) (D b : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hD : ∀ g, subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g D = D) (n : ℕ)
    (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V)
    (hz : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
      subTensorReduce p (n + 1) V (katoResidual V c D b g)) (g h : GK p K) :
    z (g * h) = z g + cpTensorAct V n g (z h) := by
  apply gradedTensorEmb_ttPlus_injective n
  rw [map_add, ← quotTensorRep_gradedTensorEmb_ttPlus hgal, hz, hz, hz, katoResidual_mul c D b hD,
    map_add, subTensorReduce_equivariant]

end Graded

section Continuity

variable {V : TopRep.{u} ℚ_[p] (GK p K)} [FiniteDimensional ℚ_[p] V]

attribute [local instance] moduleQuot

section Aux

/-! PK-D1's quotient topologies, with PK-D1's local instances (quotient-only statements). -/

attribute [local instance] instTopologicalSpaceQuot isTopologicalRing_quot qpPlusAlgebra
  continuousSMul_quot t2Space_quot tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- `g ↦ 1 ⊗ c(g) − log χ(g) A − (g B − B)` is continuous on `(B_dR⁺/tᵐ) ⊗ V`. -/
theorem continuous_quotResidual (hgal : TGalois p) [T2Space V] (hVc : IsContAct V) (c : Z1 V)
    (m : ℕ) (A B : BdRPlusQuot p m ⊗[ℚ_[p]] V) :
    Continuous fun g => (1 : BdRPlusQuot p m) ⊗ₜ[ℚ_[p]] (c : GK p K → V) g -
      (logChi p K g).toAdd • A - (quotTensorRep p m (GK p K) V g B - B) :=
  (((continuous_quotTensorTopRep_incl p m (GK p K) V).comp c.2.1).sub
    (continuous_quotTensorTopRep_char p m (GK p K) V (logChi p K) (continuous_logChi p K) A)).sub
    (continuous_quotTensorTopRep_orbit_of m (GK p K) V (isCycUniformizer_ttPlus_of_tGalois hgal)
      hVc B)

/-- **A graded residual is continuous**: `z` with `gradedTensorEmb (z g) = 1 ⊗ c(g) − log χ(g) A − (g B − B)`. -/
theorem continuous_of_gradedTensorEmb_eq_quot (hgal : TGalois p) [T2Space V] (hVc : IsContAct V)
    (c : Z1 V) (n : ℕ) (A B : BdRPlusQuot p (n + 1) ⊗[ℚ_[p]] V) (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V)
    (hz : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
      (1 : BdRPlusQuot p (n + 1)) ⊗ₜ[ℚ_[p]] (c : GK p K → V) g -
        (logChi p K g).toAdd • A - (quotTensorRep p (n + 1) (GK p K) V g B - B)) :
    Continuous z := by
  set e := gradedTensorIso p (maximalIdeal_eq_span_ttPlus p) n (V := V)
  have hmem : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) ∈ gradedTensorSub p n :=
    fun g => gradedTensorEmb_mem p (maximalIdeal_eq_span_ttPlus p) n (z g)
  have hze : z = fun g => e.symm ⟨_, hmem g⟩ := funext fun g => (e.symm_apply_apply (z g)).symm
  rw [hze]
  refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  exact (continuous_quotResidual hgal hVc c (n + 1) A B).congr fun g => (hz g).symm

end Aux

attribute [local instance] tensorTopology in
set_option maxHeartbeats 250000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
/-- **The graded residual is continuous** (PK-D1's quotient topologies). -/
theorem continuous_of_gradedTensorEmb_eq (hgal : TGalois p) [T2Space V] (hVc : IsContAct V)
    (c : Z1 V) (D b : bdRPlusSub p ⊗[ℚ_[p]] V) (n : ℕ) (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V)
    (hz : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
      subTensorReduce p (n + 1) V (katoResidual V c D b g)) :
    Continuous z := by
  refine continuous_of_gradedTensorEmb_eq_quot hgal hVc c n (subTensorReduce p (n + 1) V D)
    (subTensorReduce p (n + 1) V b) z fun g => (hz g).trans ?_
  rw [katoResidual, map_sub (subTensorReduce p (n + 1) V), map_sub (subTensorReduce p (n + 1) V),
    map_sub (subTensorReduce p (n + 1) V), map_smul (subTensorReduce p (n + 1) V),
    subTensorReduce_one_tmul, subTensorReduce_equivariant (n + 1) V g b]

end Continuity

section Step

variable {V : TopRep.{u} ℚ_[p] (GK p K)} [FiniteDimensional ℚ_[p] V]

attribute [local instance] moduleQuot

omit [FiniteDimensional ℚ_[p] V] in
/-- The residual of `(D + E, b + X)`. -/
theorem katoResidual_add (c : Z1 V) (D b E X : bdRPlusSub p ⊗[ℚ_[p]] V) (g : GK p K) :
    katoResidual V c (D + E) (b + X) g = katoResidual V c D b g - (logChi p K g).toAdd • E -
      (subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g X - X) := by
  simp only [katoResidual, map_add, smul_add]
  abel

omit [FiniteDimensional ℚ_[p] V] in
/-- The lift of `e ∈ Filⁿ D_dR(V)` to `B_dR⁺ ⊗ V`. -/
theorem tensorSubIncl_filLift (n : ℕ) (e : Fil V n) :
    tensorSubIncl (bdRPlusSub p) V ((filBToPlusSub p n).rTensor V (filLift n e)) =
      ((e : DdR V) : BdR p ⊗[ℚ_[p]] V) := by
  rw [tensorSubIncl_filBToPlusSub, filLift_spec]

omit [FiniteDimensional ℚ_[p] V] in
/-- A lift to `B_dR⁺ ⊗ V` of an element of `D_dR(V)` is invariant. -/
theorem subTensorAct_eq_of_tensorSubIncl {D : bdRPlusSub p ⊗[ℚ_[p]] V} {d : DdR V}
    (hD : tensorSubIncl (bdRPlusSub p) V D = d) (g : GK p K) :
    subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g D = D := by
  apply tensorSubIncl_plusSub_injective
  rw [tensorSubIncl_subTensorAct, hD]
  exact d.2 g

attribute [local instance] tensorTopology in
/-- The graded residual of a residual vanishing modulo `tⁿ`: a continuous cocycle for `cpTensorAct V n`. -/
theorem exists_gradedResidual (hgal : TGalois p) [T2Space V] (hVc : IsContAct V) (c : Z1 V)
    (D b : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hD : ∀ g, subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g D = D) (n : ℕ)
    (hr : ∀ g, subTensorReduce p n V (katoResidual V c D b g) = 0) :
    ∃ z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V, Continuous z ∧
      (∀ g h, z (g * h) = z g + cpTensorAct V n g (z h)) ∧
      ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
        subTensorReduce p (n + 1) V (katoResidual V c D b g) := by
  choose z hz using fun g => exists_gradedTensorEmb_eq n _ (hr g)
  exact ⟨z, continuous_of_gradedTensorEmb_eq hgal hVc c D b n z hz,
    gradedResidual_mul hgal c D b hD n z hz, hz⟩

set_option maxHeartbeats 250000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
/-- The corrected residual modulo `tⁿ⁺¹`, expanded. -/
theorem subTensorReduce_succ_katoResidual_add_eq (c : Z1 V) (D b E X : bdRPlusSub p ⊗[ℚ_[p]] V) (n : ℕ)
    (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V)
    (hz : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
      subTensorReduce p (n + 1) V (katoResidual V c D b g)) (g : GK p K) :
    subTensorReduce p (n + 1) V (katoResidual V c (D + E) (b + X) g) =
      gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) -
        (logChi p K g).toAdd • subTensorReduce p (n + 1) V E -
        (quotTensorRep p (n + 1) (GK p K) V g (subTensorReduce p (n + 1) V X) -
          subTensorReduce p (n + 1) V X) := by
  rw [katoResidual_add, map_sub (subTensorReduce p (n + 1) V), map_sub (subTensorReduce p (n + 1) V),
    map_smul (subTensorReduce p (n + 1) V), map_sub (subTensorReduce p (n + 1) V),
    subTensorReduce_equivariant (n + 1) V g X, ← hz g]

set_option maxHeartbeats 450000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
/-- The corrected residual vanishes modulo `tⁿ⁺¹`. -/
theorem subTensorReduce_succ_katoResidual_add (hgal : TGalois p) (c : Z1 V)
    (D b : bdRPlusSub p ⊗[ℚ_[p]] V) (n : ℕ) (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V)
    (hz : ∀ g, gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (z g) =
      subTensorReduce p (n + 1) V (katoResidual V c D b g))
    (e : Fil V n) (x : FilB p n ⊗[ℚ_[p]] V)
    (hzx : ∀ g, z g = (logChi p K g).toAdd • grD n e +
      (cpTensorAct V n g ((gradedMap p n).rTensor V x) - (gradedMap p n).rTensor V x)) (g : GK p K) :
    subTensorReduce p (n + 1) V (katoResidual V c (D + (filBToPlusSub p n).rTensor V (filLift n e))
      (b + (filBToPlusSub p n).rTensor V x) g) = 0 := by
  set G := gradedTensorEmb p (maximalIdeal_eq_span_ttPlus p) n (V := V)
  rw [subTensorReduce_succ_katoResidual_add_eq c D b _ _ n z hz g,
    subTensorReduce_succ_filBToPlusSub n (filLift n e), subTensorReduce_succ_filBToPlusSub n x,
    ← grD_apply, quotTensorRep_gradedTensorEmb_ttPlus hgal n g, hzx g, ← map_smul G, ← map_sub G,
    ← map_sub G, ← map_sub G]
  convert map_zero G using 2
  abel

set_option maxHeartbeats 300000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
/-- **One step of the successive approximation** (PROVED from `GrDSurj V`, `H1CpTwist V`): a residual
vanishing modulo `tⁿ` is corrected, by `e ∈ Filⁿ D_dR(V)` and `x ∈ Filⁿ B_dR ⊗ V`, to one vanishing modulo
`tⁿ⁺¹`. -/
theorem katoStep (hgal : TGalois p) [T2Space V] (hVc : IsContAct V) (hS : GrDSurj V)
    (hH : H1CpTwist V) (c : Z1 V) (D b : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hD : ∀ g, subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g D = D) (n : ℕ)
    (hr : ∀ g, subTensorReduce p n V (katoResidual V c D b g) = 0) :
    ∃ (e : Fil V n) (x : FilB p n ⊗[ℚ_[p]] V), ∀ g,
      subTensorReduce p (n + 1) V (katoResidual V c (D + (filBToPlusSub p n).rTensor V (filLift n e))
        (b + (filBToPlusSub p n).rTensor V x) g) = 0 := by
  obtain ⟨z, hzc, hzm, hz⟩ := exists_gradedResidual hgal hVc c D b hD n hr
  obtain ⟨w, hw, x0, hx0⟩ := hH n z hzc hzm
  obtain ⟨e, he⟩ := hS n w hw
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective V (gradedMap_surjective p n) x0
  refine ⟨e, x, subTensorReduce_succ_katoResidual_add hgal c D b n z hz e x fun g => ?_⟩
  rw [he, hx, hx0 g]

end Step

section Assembly

variable {V : TopRep.{u} ℚ_[p] (GK p K)} [FiniteDimensional ℚ_[p] V]

omit [FiniteDimensional ℚ_[p] V] in
/-- Reduction modulo `t⁰` is `0`. -/
theorem subTensorReduce_zero_eq (x : bdRPlusSub p ⊗[ℚ_[p]] V) : subTensorReduce p 0 V x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    let _ := qpPlusAlgebra p
    obtain ⟨y, rfl⟩ := (plusSubEquiv p).surjective s
    rw [subTensorReduce_tmul]
    have h : y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ 0 := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

omit [FiniteDimensional ℚ_[p] V] in
/-- Vanishing modulo `tᵏ` gives vanishing modulo `tⁿ` for `n ≤ k`. -/
theorem subTensorReduce_eq_zero_of_le {n k : ℕ} (hnk : n ≤ k) {x : bdRPlusSub p ⊗[ℚ_[p]] V}
    (hx : subTensorReduce p k V x = 0) : subTensorReduce p n V x = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    apply ih
    rw [← quotTensorTrans_subTensorReduce, hx, map_zero]

omit [FiniteDimensional ℚ_[p] V] in
/-- `Filⁿ D_dR(V) ⊆ Fil⁰ D_dR(V)`. -/
def filToFilZero (n : ℕ) (e : Fil V n) : Fil V 0 :=
  ⟨(e : DdR V), Fil_antitone V (Int.natCast_nonneg n) e.2⟩

omit [FiniteDimensional ℚ_[p] V] in
/-- The lift `Fil⁰ D_dR(V) → B_dR⁺ ⊗ V`. -/
def filZeroLift (d : Fil V 0) : bdRPlusSub p ⊗[ℚ_[p]] V :=
  (filBToPlusSub p 0).rTensor V (filLift (0 : ℕ) d)

omit [FiniteDimensional ℚ_[p] V] in
theorem tensorSubIncl_filZeroLift (d : Fil V 0) :
    tensorSubIncl (bdRPlusSub p) V (filZeroLift d) = ((d : DdR V) : BdR p ⊗[ℚ_[p]] V) :=
  tensorSubIncl_filLift 0 d

omit [FiniteDimensional ℚ_[p] V] in
set_option maxHeartbeats 250000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
theorem filZeroLift_add_filToFilZero (d : Fil V 0) (n : ℕ) (e : Fil V n) :
    filZeroLift (d + filToFilZero n e) = filZeroLift d + (filBToPlusSub p n).rTensor V (filLift n e) := by
  apply tensorSubIncl_plusSub_injective
  have h1 := tensorSubIncl_filZeroLift (d + filToFilZero n e)
  have h2 := tensorSubIncl_filZeroLift d
  have h3 := tensorSubIncl_filLift n e
  rw [map_add (tensorSubIncl (bdRPlusSub p) V), h1, h2, h3]
  rfl

/-- Changing `b` by an element vanishing modulo `tⁿ` keeps the residual's vanishing modulo `tⁿ`. -/
theorem subTensorReduce_katoResidual_of_sub (c : Z1 V) (D b b' : bdRPlusSub p ⊗[ℚ_[p]] V) (n : ℕ)
    (hY : subTensorReduce p n V (b' - b) = 0) (g : GK p K)
    (h : subTensorReduce p n V (katoResidual V c D b g) = 0) :
    subTensorReduce p n V (katoResidual V c D b' g) = 0 := by
  have hsplit : katoResidual V c D b' g = katoResidual V c D b g -
      (subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g (b' - b) - (b' - b)) := by
    simp only [katoResidual, map_sub]
    abel
  rw [hsplit, map_sub (subTensorReduce p n V), map_sub (subTensorReduce p n V),
    subTensorReduce_equivariant n V g (b' - b), hY, map_zero, sub_zero, sub_zero]
  exact h

omit [FiniteDimensional ℚ_[p] V] in
/-- A vanishing residual is Kato's relation. -/
theorem katoRel_of_katoResidual_eq_zero (c : Z1 V) (d : Fil V 0) (B : bdRPlusSub p ⊗[ℚ_[p]] V)
    (h : ∀ g, katoResidual V c (filZeroLift d) B g = 0) : KatoRel (logChi p K) V c d := by
  refine ⟨B, fun g => ?_⟩
  have h' := congrArg (tensorSubIncl (bdRPlusSub p) V) (h g)
  rw [katoResidual, map_sub (tensorSubIncl (bdRPlusSub p) V), map_sub (tensorSubIncl (bdRPlusSub p) V),
    map_sub (tensorSubIncl (bdRPlusSub p) V), map_smul (tensorSubIncl (bdRPlusSub p) V),
    tensorSubIncl_filZeroLift, tensorSubIncl_subTensorAct, map_zero, sub_eq_zero] at h'
  exact h'

set_option maxHeartbeats 550000 in
-- Rewriting against upstream instance paths for `(B_dR⁺/tⁿ⁺¹) ⊗ V` (measured).
/-- **Kato's relation from the graded inputs** (PROVED): for a finite-dimensional, Hausdorff, jointly
continuous `V` with `GrDSurj V` and `H1CpTwist V`, every continuous cocycle `c` has `d ∈ Fil⁰ D_dR(V)` and
`b ∈ B_dR⁺ ⊗ V` with `1 ⊗ c(g) − log χ(g) d = g b − b`. The `d` is the finite sum of the corrections
`dₙ ∈ Filⁿ D_dR(V)` (`Filᴺ D_dR(V) = 0`), and `b` the `t`-adic limit of the `bₙ` (`B_dR⁺ ⊗ V` is the inverse
limit of the `(B_dR⁺/tⁿ) ⊗ V`). -/
theorem exists_katoRel_of_graded (hgal : TGalois p) [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    [T2Space V] (hVc : IsContAct V) (hS : GrDSurj V) (hH : H1CpTwist V) (c : Z1 V) :
    ∃ d, KatoRel (logChi p K) V c d := by
  have hstep : ∀ (n : ℕ) (d : Fil V 0) (b : bdRPlusSub p ⊗[ℚ_[p]] V), ∃ (e : Fil V n)
      (x : FilB p n ⊗[ℚ_[p]] V), (∀ g, subTensorReduce p n V (katoResidual V c (filZeroLift d) b g) = 0) →
        ∀ g, subTensorReduce p (n + 1) V (katoResidual V c (filZeroLift (d + filToFilZero n e))
          (b + (filBToPlusSub p n).rTensor V x) g) = 0 := by
    intro n d b
    by_cases hr : ∀ g, subTensorReduce p n V (katoResidual V c (filZeroLift d) b g) = 0
    · obtain ⟨e, x, hx⟩ := katoStep hgal hVc hS hH c (filZeroLift d) b
        (subTensorAct_eq_of_tensorSubIncl (tensorSubIncl_filZeroLift d)) n hr
      exact ⟨e, x, fun _ g => by rw [filZeroLift_add_filToFilZero]; exact hx g⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose E X hEX using hstep
  obtain ⟨st, hst0, hst⟩ : ∃ st : ℕ → Fil V 0 × (bdRPlusSub p ⊗[ℚ_[p]] V), st 0 = (0, 0) ∧
      ∀ k, st (k + 1) = ((st k).1 + filToFilZero k (E k (st k).1 (st k).2),
        (st k).2 + (filBToPlusSub p k).rTensor V (X k (st k).1 (st k).2)) :=
    ⟨fun n => Nat.rec (0, 0) (fun k s => (s.1 + filToFilZero k (E k s.1 s.2),
      s.2 + (filBToPlusSub p k).rTensor V (X k s.1 s.2))) n, rfl, fun _ => rfl⟩
  have hgood : ∀ n g, subTensorReduce p n V (katoResidual V c (filZeroLift (st n).1) (st n).2 g) = 0 := by
    intro n
    induction n with
    | zero => exact fun g => subTensorReduce_zero_eq _
    | succ k ih => rw [hst]; exact hEX k _ _ ih
  -- the corrections `dₙ` stop: `Filᴺ D_dR(V) = 0`
  obtain ⟨N, hN⟩ := exists_Fil_eq_bot hK (filBSeparated_proof p) (V := V)
  have hE0 : ∀ k, N ≤ k → filToFilZero k (E k (st k).1 (st k).2) = 0 := by
    intro k hk
    have hmem : ((E k (st k).1 (st k).2 : Fil V k) : DdR V) ∈ Fil V N :=
      Fil_antitone V (by exact_mod_cast hk) (E k (st k).1 (st k).2).2
    rw [hN, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hd : ∀ m, (st (N + m)).1 = (st N).1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have h := hst (N + m)
      rw [hE0 (N + m) (Nat.le_add_right N m), add_zero] at h
      rw [← add_assoc, h, ih]
  -- the `bₙ` are compatible
  have hb1 : ∀ k, subTensorReduce p k V (st (k + 1)).2 = subTensorReduce p k V (st k).2 := by
    intro k
    rw [hst, map_add (subTensorReduce p k V), subTensorReduce_filBToPlusSub, add_zero]
  have hbm : ∀ n m, subTensorReduce p n V (st (n + m)).2 = subTensorReduce p n V (st n).2 := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, ← ih, ← sub_eq_zero, ← map_sub (subTensorReduce p n V)]
      apply subTensorReduce_eq_zero_of_le (Nat.le_add_right n m)
      rw [map_sub (subTensorReduce p (n + m) V), hb1, sub_self]
  obtain ⟨B, hB⟩ := exists_subTensor_of_compatible p V (fun n => subTensorReduce p n V (st n).2)
    fun n => by
      rw [quotTensorTrans_subTensorReduce, hb1]
  refine ⟨(st N).1, katoRel_of_katoResidual_eq_zero c (st N).1 B fun g =>
    subTensor_eq_zero_of_forall p V _ fun n => ?_⟩
  have h1 := hgood (n + N) g
  rw [add_comm n N, hd] at h1
  refine subTensorReduce_katoResidual_of_sub c _ (st (N + n)).2 B n ?_ g
    (subTensorReduce_eq_zero_of_le (Nat.le_add_left n N) h1)
  rw [map_sub (subTensorReduce p n V), hB, add_comm N n, hbm, sub_self]

end Assembly

section Leaf

/-- **Kato's formula input from the graded inputs** (PROVED): `exists_katoRel_of_graded` with
`kappa_inj_of_tateSen` (PK-E1). -/
theorem katoFormulaInput_of_graded (hTS : TateSenH1) (hgal : TGalois p) [FiniteDimensional ℚ_[p] K]
    (hK : BdRInvK p K) {V : TopRep.{u} ℚ_[p] (GK p K)} [FiniteDimensional ℚ_[p] V] [T2Space V]
    (hVc : IsContAct V) (hV : ZInQ.Contrib.PAdicHodge.IsDeRham V) (hS : GrDSurj V) (hH : H1CpTwist V) :
    KatoFormulaInput (logChi p K) V :=
  ⟨exists_katoRel_of_graded hgal hK hVc hS hH, fun d hd => kappa_inj_of_tateSen hTS hgal hK hV d hd⟩

/-- **`KatoFormulaLeaf` from `TateSenH1` and the graded inputs** (PROVED). The hypotheses besides
`TateSenH1` are the cyclotomic law for `t`, `B_dR^{G_K} = K`, and the two graded inputs for de Rham `V`. -/
theorem katoFormulaLeaf_of_graded (hTS : TateSenH1) (hgal : ∀ (p : ℕ) [Fact p.Prime], TGalois p)
    (hK : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K], BdRInvK p K)
    (hS : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K] (V : TopRep.{0} ℚ_[p] (GK p K)) [FiniteDimensional ℚ_[p] V],
      ZInQ.Contrib.PAdicHodge.IsDeRham V → GrDSurj V)
    (hH : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K] (V : TopRep.{0} ℚ_[p] (GK p K)) [FiniteDimensional ℚ_[p] V],
      ZInQ.Contrib.PAdicHodge.IsDeRham V → H1CpTwist V) :
    KatoFormulaLeaf := by
  intro p _ K _ V _ _ hVc hV
  exact katoFormulaInput_of_graded hTS (hgal p) (hK p K) hVc hV (hS p K V hV) (hH p K V hV)

/-- **`KatoFormulaLeaf` from `TateSenH1`** (PROVED), given the cyclotomic law for `t` and `B_dR^{G_K} = K`
(discharged by `Discharge.lean`'s `tGalois_all` and `bdRInvK_all`). The graded inputs are lane (a)'s
`grD_surjective` and `h1CpTwist_of_tateSen`. -/
theorem katoFormulaLeaf_of_tateSen (hTS : TateSenH1) (hgal : ∀ (p : ℕ) [Fact p.Prime], TGalois p)
    (hK : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K], BdRInvK p K) :
    KatoFormulaLeaf :=
  katoFormulaLeaf_of_graded hTS hgal hK (fun p _ K _ _ _ hV => grD_surjective (hK p K) (hgal p) hV)
    (fun p _ K _ _ _ hV => h1CpTwist_of_tateSen hTS (hgal p) (hK p K) hV)

end Leaf

end ZInQ.Contrib.PAdicHodge

end
