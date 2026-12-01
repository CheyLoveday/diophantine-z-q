import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core

/-!
# Base zero: the stage data of (4.5) in the coordinates of the retained models, at `t = 0`

Manuscript `diophantine_zq.tex`: the retained boundary (4.5) at the base `h₀ = 1`
(Lemma `ex:arith-central-specialization`, tex 3895–3921, display (4.5) at tex 3912–3916), the
finite free models of the stages and their inner limit (Lemma `ex:limits-inner-limit`,
tex 4391–4451), and its use in Lemma `ex:arith-base-zero` (tex 4330–4376).

The stage data of (4.5) at the stage `i` live "in the fibre `t = 0`" (tex 3912–3916) of the
retained finite free model of the stage. For the genuine stage chains of the address `x = 0` the
retained models are the stage matrices `c i : ChainMat Λ m₀ m₁ m₂` (lifts to `Λ = ℤ₂⟦t⟧` of the
models over `A_i`), so the fibre `t = 0` is read through the constant coefficient
`Λ → ℤ₂`, `t ↦ 0`:

* `stageZeta c i` (definition): the lifted model coordinates of `z_i(0)`, the constant
  coefficients of the retained primitive class `zP0` of the stage model;
* `stageD0 c i` (definition): the lifted model differential from degree zero to degree one at
  `t = 0`, the constant coefficients of `d⁰`;
* the ranks are those of the stage models: `N = |cD1 m₀ m₁ 0|` in degree one and `M₀ = m₀` in
  degree zero (fixed along the ultrafilter, tex 4444–4445).

Results (all PROVED):

* `ulimVec_stageZeta`, `ulimMat_stageD0`: the ultralimits of the `t = 0` stage data are the
  `t = 0` data of the limit chain (`ulim_constantCoeff`; tex 4444–4448 followed by `t ↦ 0`);
* `rhoT_toT`: the residue map of `Λ_(t)` restricted to `Λ` is `t ↦ 0`;
* `centralCycle_eq`, `centralD0_eq`: the central cycle `ρ(zP0)` and the central differential
  `ρ(d⁰)` of the step-0 model of `Λ_(t)` (`baseCx`) are the `ℚ₂`-images of the ultralimits of the
  `t = 0` stage data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.Limits
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open scoped PowerSeries.WithPiTopology

variable {m0 m1 m2 : ℕ}

/-- **The lifted model coordinates of `z_i(0)`** (tex 3912–3916, 4428–4437): the constant
coefficients of the retained primitive class `zP0` of the `i`-th stage model. Definition. -/
def stageZeta (c : ℕ → ChainMat LamI m0 m1 m2) (i : ℕ) : cD1 m0 m1 0 → ℤ_[2] :=
  fun a => PowerSeries.constantCoeff ((c i).zP0 a)

/-- **The lifted model differential from degree zero to degree one at `t = 0`** (tex 3912–3916,
4428–4437): the constant coefficients of `d⁰` of the `i`-th stage model. Definition. -/
def stageD0 (c : ℕ → ChainMat LamI m0 m1 m2) (i : ℕ) : Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2] :=
  (c i).d0.map PowerSeries.constantCoeff

/-- **The `t = 0` stage coordinates of the class have the `t = 0` limit coordinates as
ultralimit** (tex 4444–4448, then `t ↦ 0`). PROVED. -/
theorem ulimVec_stageZeta (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    ulimVec U (stageZeta c) = fun a => PowerSeries.constantCoeff ((limitChain c U).zP0 a) := by
  funext a
  exact ulim_constantCoeff U (fun s => (c s).zP0 a)

/-- **The `t = 0` stage differentials have the `t = 0` limit differential as ultralimit**
(tex 4444–4448, then `t ↦ 0`). PROVED. -/
theorem ulimMat_stageD0 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    ulimMat U (stageD0 c) = (limitChain c U).d0.map PowerSeries.constantCoeff := by
  exact Matrix.ext fun a b => ulim_constantCoeff U (fun s => (c s).d0 a b)

/-- **The residue map of `Λ_(t)` on `Λ` is `t ↦ 0`** followed by `ℤ₂ → ℚ₂`. PROVED. -/
theorem rhoT_toT (a : LamI) :
    rhoT (toT a) = ((PowerSeries.constantCoeff a : ℤ_[2]) : ℚ_[2]) := by
  unfold rhoT toT
  rw [IsLocalization.lift_eq]
  rfl

/-- The coordinatewise inclusion `ℤ₂^σ → ℚ₂^σ`. Definition. -/
def toQ {σ : Type*} (x : σ → ℤ_[2]) : σ → ℚ_[2] :=
  fun a => ((x a : ℤ_[2]) : ℚ_[2])

/-- **The central cycle of the step-0 model is the image of the ultralimit of the `t = 0` stage
coordinates** (tex 4345–4348, 4444–4448). PROVED. -/
theorem centralCycle_eq (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    (fun a => rhoT (baseZ c U a)) = toQ (ulimVec U (stageZeta c)) := by
  funext a
  rw [ulimVec_stageZeta]
  exact rhoT_toT _

/-- **The central differential `ρ(d⁰)` of the step-0 model is the image of the ultralimit of the
`t = 0` stage differentials** (tex 4341–4344, 4444–4448). PROVED. -/
theorem centralD0_eq (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (fourMap rhoT (baseCx c hU f n hs)).d0 = (ulimMat U (stageD0 c)).map PadicInt.Coe.ringHom := by
  rw [ulimMat_stageD0]
  exact Matrix.ext fun a b => rhoT_toT _

end ZInQ.Contrib.OneProof.MsHeegnerStages
