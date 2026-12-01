import ZInQKernel.Contrib.OneProof.Ms3Eq35.Central
import ZInQKernel.Contrib.OneProof.MsLemma88.Realization

/-!
# The three central fibre facts from a realization of the central fibre

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4934): "The starting generic kernel has rank one. Indeed, at a known simple zero the
ordinary class is nonzero. Equation (4.5), with its bounded nonzero multiplier, makes the retained
central class nonzero. [...] Semicontinuity bounds that kernel by the central dimension one."
Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986) identifies the central fibre of the
inner-limit model with the central complex `C_K`.

For a four-term model `c` over `Λ` whose identities hold, its central fibre over `ℚ₂` is a four-term
complex `fibreQ c hc`. Given a realization of that fibre by a complex `K₀` over `ℚ₂` (Lemma 8.8),
the three facts of `CentralFibreFacts c` follow from three statements about `K₀`:

* `H⁰(K₀) = 0` gives `h0` (`d0(0)` injective over `ℚ₂`);
* `dim H¹(K₀) ≤ 1` gives `dim1` (with `h0`, by rank–nullity);
* a nonzero class of `H¹(K₀)` realizing the class of `z(0)` gives `cls`.

PROVED here:
* `fibreQ`, `clsQ` (definitions);
* **`centralH0ZeroQ_of_ker`**, **`dim1_of_finrank_matH1`**, **`centralClassNonzeroQ_of_cls`**;
* **`centralFibreFacts_of_realization`**.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open Matrix
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Limits (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization)
open ZInQ.Contrib.OneProof.Ms3Eq35 (CentralFibreFacts CentralH0ZeroQ CentralClassNonzeroQ ev0Q)

variable {a : Fin 4 → ℕ}

/-- **The central fibre over `ℚ₂`** of a four-term model over `Λ` whose identities hold
(tex 3922–3950, 4444–4448). Kind: definition. -/
def fibreQ (c : FourModel Lambda a) (hc : c.Holds) :
    FourCx ℚ_[2] (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)) where
  d0 := (c.map ev0Q).d0
  d1 := (c.map ev0Q).d1
  d2 := (c.map ev0Q).d2
  d10 := (hc.map ev0Q).h10
  d21 := (hc.map ev0Q).h21

theorem fibreQ_cycle (c : FourModel Lambda a) (hc : c.Holds) :
    (c.map ev0Q).z ∈ LinearMap.ker (fibreQ c hc).d1.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (hc.map ev0Q).hz

/-- **The class of `z(0)` in the central fibre** (tex 3912–3921, 3958–3962). Kind: definition. -/
def clsQ (c : FourModel Lambda a) (hc : c.Holds) : matH1 (fibreQ c hc) :=
  Submodule.Quotient.mk ⟨(c.map ev0Q).z, fibreQ_cycle c hc⟩

/-- **`H⁰ = 0` at the central fibre from a trivial kernel of `d0(0)`.** Kind: PROVED. -/
theorem centralH0ZeroQ_of_ker (c : FourModel Lambda a) (hc : c.Holds)
    (h : LinearMap.ker (fibreQ c hc).d0.mulVecLin = ⊥) : CentralH0ZeroQ c.d0 := by
  intro y hy
  have hm : y ∈ LinearMap.ker (fibreQ c hc).d0.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hy
  rw [h] at hm
  exact (Submodule.mem_bot ℚ_[2]).1 hm

/-- **Central dimension one** (tex 4933–4934): if `d0(0)` is injective and `dim H¹ ≤ 1` at the
central fibre, then `a₁ ≤ rank d1(0) + a₀ + 1`. Kind: PROVED. -/
theorem dim1_of_finrank_matH1 (c : FourModel Lambda a) (hc : c.Holds)
    (h0 : LinearMap.ker (fibreQ c hc).d0.mulVecLin = ⊥)
    (h1 : Module.finrank ℚ_[2] (matH1 (fibreQ c hc)) ≤ 1) :
    a 1 ≤ (c.d1.map ev0Q).rank + a 0 + 1 := by
  classical
  set C := fibreQ c hc
  set f0 := C.d0.mulVecLin
  set f1 := C.d1.mulVecLin
  set N := (LinearMap.range f0).comap (LinearMap.ker f1).subtype
  -- `dim ker f1 = a₁ - rank d1(0)`
  have hk1 : Module.finrank ℚ_[2] (LinearMap.range f1) +
      Module.finrank ℚ_[2] (LinearMap.ker f1) = a 1 := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hr1 : Module.finrank ℚ_[2] (LinearMap.range f1) = (c.d1.map ev0Q).rank := rfl
  -- `dim range f0 = a₀`
  have hk0 : Module.finrank ℚ_[2] (LinearMap.range f0) +
      Module.finrank ℚ_[2] (LinearMap.ker f0) = a 0 := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hz0 : Module.finrank ℚ_[2] (LinearMap.ker f0) = 0 := by
    rw [show LinearMap.ker f0 = ⊥ from h0, finrank_bot]
  -- `range f0 ⊆ ker f1`, so `N ≃ range f0`
  have hle : LinearMap.range f0 ≤ LinearMap.ker f1 := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      C.d10, Matrix.zero_mulVec]
  have hN : Module.finrank ℚ_[2] N = Module.finrank ℚ_[2] (LinearMap.range f0) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  -- `dim H¹ = dim ker f1 - dim N`
  have hq : Module.finrank ℚ_[2] ((LinearMap.ker f1) ⧸ N) + Module.finrank ℚ_[2] N =
      Module.finrank ℚ_[2] (LinearMap.ker f1) := Submodule.finrank_quotient_add_finrank N
  have hH : Module.finrank ℚ_[2] (matH1 C) = Module.finrank ℚ_[2] ((LinearMap.ker f1) ⧸ N) := rfl
  omega

/-- **The class of `z(0)` is not a boundary from its nonvanishing.** Kind: PROVED. -/
theorem centralClassNonzeroQ_of_cls (c : FourModel Lambda a) (hc : c.Holds)
    (h : clsQ c hc ≠ 0) : CentralClassNonzeroQ c.d0 c.z := by
  intro y hy
  apply h
  rw [clsQ, Submodule.Quotient.mk_eq_zero]
  exact ⟨y, hy.symm⟩

/-- **The three central fibre facts from a realization** (tex 4927–4934 with Lemma 8.8,
tex 3951–3974): a realization `R` of the central fibre by `K₀` with `H⁰(K₀) = 0`,
`dim H¹(K₀) ≤ 1`, and a nonzero class `κ` of `H¹(K₀)` whose image is the class of `z(0)`.
Kind: PROVED. -/
theorem centralFibreFacts_of_realization (c : FourModel Lambda a) (hc : c.Holds)
    {K₀ : CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ}
    (R : CentralRealization (fibreQ c hc) K₀)
    (dim0 : Module.finrank ℚ_[2] (K₀.homology 0) = 0)
    (dim1 : Module.finrank ℚ_[2] (K₀.homology 1) ≤ 1)
    (κ : K₀.homology 1) (hκ : κ ≠ 0) (hcls : R.e1 κ = clsQ c hc) : CentralFibreFacts c := by
  have hker : LinearMap.ker (fibreQ c hc).d0.mulVecLin = ⊥ := by
    have e := ((R.hi 0).trans R.f0).finrank_eq
    rw [dim0] at e
    exact Submodule.finrank_eq_zero.1 e.symm
  refine ⟨centralH0ZeroQ_of_ker c hc hker, centralClassNonzeroQ_of_cls c hc ?_, ?_⟩
  · rw [← hcls]
    exact fun h => hκ (R.e1.injective (h.trans R.e1.map_zero.symm))
  · apply dim1_of_finrank_matH1 c hc hker
    rw [← R.e1.finrank_eq]
    exact dim1

end ZInQ.Contrib.OneProof.Ms7E6
