import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Realization

/-!
# The fibre `t = 0` of the package's stage Selmer cones and the central fibre of the limit chain

Manuscript `diophantine_zq.tex`: Lemma 8.8 (tex 3895–3986), "the retained boundary (4.5) … in the
fibre `t = 0`" (tex 3912–3919), and Lemma 9.1 (`ex:limits-inner-limit`, tex 4391–4451): "One
fixed nonprincipal ultrafilter gives a diagram over `Λ` at all coefficient precisions, preserving
its matrix identities and retained homotopy inverses".

What the package gives, and how it compares with the central fibre `C = centralFibreOf Q`
(the step-0 matrices of the limit chain, `t ↦ 0`, over `ℚ₂`):

* **`stageFibreSelRetract`** (definition): at every retained stage `s`, the fibre `t = 0` of the
  package's own Selmer cone of `C_∅` **is a Selmer complex** — `selCx (stageFibreData P s)`, the
  cone of the base-changed Selmer data over `ℤ₂/2^s` — and it retracts onto the block model of
  the `t = 0` stage matrices (inclusion, projection, contraction homotopy). This is the
  finite-stage, integral form of the field `ret` of `CentralSelmer` (`Realization.lean`).
* **`centralD1_eq`, `centralD2_eq`** (PROVED; `centralD0_eq` is in the tree): the three
  differentials of the central fibre are the images in `ℚ₂` of the ultralimits of the `t = 0`
  stage matrices; **`fibre0_limit_spec_d1`, `fibre0_limit_spec_d2`** (PROVED;
  `fibre0_limit_spec_d0` is in the tree): at every precision `2^k`, for `U`-many stages, the
  `t = 0` stage matrices agree with the integral central matrices modulo `2^k`.
* **`StageChainsS.fibre0_d1`, `StageChainsS.fibre0_d2`** (PROVED; `fibre0_d0` is in the tree):
  the model matrices of the stage retract are those `t = 0` stage matrices modulo `2^s`.

So the identification of the `t = 0` fibre with the central fibre holds at the level of the
retained matrices at every precision. What does not follow from these data is the field `ret` of
`CentralSelmer` at the rational centre: the retracts above are stagewise, into infinitely
generated cochain modules over `ℤ₂/2^s`, and an ultralimit of their components is not defined.
`Repair.lean` takes the route of the text instead: one finite free model of `C_K` and retained
stagewise comparisons of finite matrices, which do pass to the limit.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (GRetract stageIdeal ulim ulimMat ulimMat_apply
  eventually_sub_ulim_mem stageIdeal_isOpen)
open ZInQ.Manuscript.RC.Rings (rhoT)
open ZInQ.Contrib.OneProof.GenuineSelmerB (fourMap baseCx toT)
open ZInQ.Contrib.OneProof.MsHeegnerStages (rhoT_toT fib0 fib0_stageMk Rz stageSelData
  stageFibreData selBcEquiv selBcEquiv_comm CMState.fibre0 CMState.fibre0_d1 CMState.fibre0_d2
  StageChainsS.mats_map)
open scoped PowerSeries.WithPiTopology

/-! ### The central fibre is the ultralimit of the `t = 0` stage matrices -/

section Limit

variable {m0 m1 m2 : ℕ}

/-- **`ρ(d¹)` of the step-0 model is the image of the ultralimit of the `t = 0` stage
differentials** (tex 4341–4344, 4444–4448). PROVED. -/
theorem centralD1_eq (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (fourMap rhoT (baseCx c hU f n hs)).d1 =
      (ulimMat U (fun s => (c s).d1.map PowerSeries.constantCoeff)).map PadicInt.Coe.ringHom := by
  refine Matrix.ext fun a b => ?_
  have h1 : ulim U (fun s => PowerSeries.constantCoeff ((c s).d1 a b)) =
      PowerSeries.constantCoeff ((limitChain c U).d1 a b) :=
    ulim_constantCoeff U (fun s => (c s).d1 a b)
  change rhoT (toT ((limitChain c U).d1 a b)) =
    PadicInt.Coe.ringHom (ulim U (fun s => PowerSeries.constantCoeff ((c s).d1 a b)))
  rw [h1, rhoT_toT]
  rfl

/-- **`ρ(d²)` of the step-0 model is the image of the ultralimit of the `t = 0` stage
differentials** (tex 4341–4344, 4444–4448). PROVED. -/
theorem centralD2_eq (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (fourMap rhoT (baseCx c hU f n hs)).d2 =
      (ulimMat U (fun s => (c s).d2.map PowerSeries.constantCoeff)).map PadicInt.Coe.ringHom := by
  refine Matrix.ext fun a b => ?_
  have h1 : ulim U (fun s => PowerSeries.constantCoeff ((c s).d2 a b)) =
      PowerSeries.constantCoeff ((limitChain c U).d2 a b) :=
    ulim_constantCoeff U (fun s => (c s).d2 a b)
  change rhoT (toT ((limitChain c U).d2 a b)) =
    PadicInt.Coe.ringHom (ulim U (fun s => PowerSeries.constantCoeff ((c s).d2 a b)))
  rw [h1, rhoT_toT]
  rfl

/-- **At every precision `k`, the `t = 0` stage differentials `d¹` agree with the `t = 0`
differential of the limit modulo `2^k`, for `U`-many stages** (tex 3912–3916, 4446). PROVED. -/
theorem fibre0_limit_spec_d1 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) (k : ℕ) (a b) :
    ∀ᶠ s in (U : Filter ℕ), PowerSeries.constantCoeff ((c s).d1 a b) -
      PowerSeries.constantCoeff ((limitChain c U).d1 a b) ∈ twoAdicStage k :=
  (eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d1 a b)).mono fun _ hs => by
    rw [← map_sub]
    exact constantCoeff_mem_twoAdicStage hs

/-- The same for `d²` (tex 3912–3916, 4446). PROVED. -/
theorem fibre0_limit_spec_d2 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) (k : ℕ) (a b) :
    ∀ᶠ s in (U : Filter ℕ), PowerSeries.constantCoeff ((c s).d2 a b) -
      PowerSeries.constantCoeff ((limitChain c U).d2 a b) ∈ twoAdicStage k :=
  (eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d2 a b)).mono fun _ hs => by
    rw [← map_sub]
    exact constantCoeff_mem_twoAdicStage hs

end Limit

/-! ### The fibre `t = 0` of the package's stage cones -/

section Package

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The `t = 0` stage model matrix `d¹` of the genuine chains** (tex 3912–3916):
`(st0.fibre0).d1 a b = mk (constantCoeff ((mats s).d1 a b))`. PROVED. -/
theorem StageChainsS.fibre0_d1 (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) (a b) :
    (CMState.fibre0 (Q.gs s h).st0).d1 a b =
      Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff ((Q.mats s).d1 a b)) := by
  have hm : stageMk s ((Q.mats s).d1 a b) = (Q.gs s h).st0.d1 a b :=
    congrFun (congrFun (congrArg ChainMat.d1 (StageChainsS.mats_map Q h)) a) b
  rw [CMState.fibre0_d1, Matrix.map_apply, ← hm, fib0_stageMk]

/-- **The `t = 0` stage model matrix `d²` of the genuine chains** (tex 3912–3916). PROVED. -/
theorem StageChainsS.fibre0_d2 (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) (a b) :
    (CMState.fibre0 (Q.gs s h).st0).d2 a b =
      Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff ((Q.mats s).d2 a b)) := by
  have hm : stageMk s ((Q.mats s).d2 a b) = (Q.gs s h).st0.d2 a b :=
    congrFun (congrFun (congrArg ChainMat.d2 (StageChainsS.mats_map Q h)) a) b
  rw [CMState.fibre0_d2, Matrix.map_apply, ← hm, fib0_stageMk]

/-- **At every retained stage, the fibre `t = 0` of the package's own Selmer cone of `C_∅` is a
Selmer complex over `ℤ₂/2^s` retracting onto the block model of the `t = 0` stage matrices**
(tex 3912–3919, 4391–4437, 4447–4450): the retract `CMState.fibre0` of the package's retained
model, read through the identification of the base-changed cone with the cone of the base-changed
data (`selBcEquiv`). Definition. -/
def stageFibreSelRetract (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (hs : s ∈ G) :
    GRetract (selCx (stageFibreData P s))
      (shapeBlock Q.m0 Q.m1 Q.m2 0 (CMState.fibre0 (Q.gs s hs).st0).d0
        (CMState.fibre0 (Q.gs s hs).st0).d1 (CMState.fibre0 (Q.gs s hs).st0).d2
        (CMState.fibre0 (Q.gs s hs).st0).h10 (CMState.fibre0 (Q.gs s hs).st0).h21).toGCx :=
  letI := (fib0 s).toAlgebra
  GRetract.ofEquiv (CMState.fibre0 (Q.gs s hs).st0).R
    (fun n => selBcEquiv (Rz s) (stageSelData P s) n)
    (fun a b h y => (selBcEquiv_comm (Rz s) (stageSelData P s) a b h y).symm)

end Package

end ZInQ.Contrib.OneProof.Ms2CentralFibre
