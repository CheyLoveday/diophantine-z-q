import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseChange
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate15Leaf
import ZInQKernel.Contrib.OneProof.RC.BaseZeroLimit.InnerLimit

/-!
# The fibre `t = 0` of the coefficient stages and of the retained finite free models

Manuscript `diophantine_zq.tex`: the finite-stage boundary (4.5) is "in the fibre `t = 0`"
(tex 3912–3921; tex 2725: `A_i/(t) = ℤ/2^i`); the retained finite free models with their inclusion,
projection and contraction homotopy (Lemma `ex:limits-inner-limit`, tex 4391–4451) are transported
to the fibre by `− ⊗_{A_s} A_s/(t)`, which preserves their identities (tex 4428–4437, 4448–4449).

* **`fib0 s : A_s → ℤ₂ ⧸ (2^s)`**, `t ↦ 0` at precision `s` (`fib0_stageMk`: it is the constant
  coefficient), with **`ker_fib0`**: its kernel is `(t)`, so it is the fibre `t = 0`, and
  `ker_fib0Λ`: the kernel of `Λ → ℤ₂ ⧸ (2^s)` is `(2^s, t^s) + (t)`.
* `CMState.bc`: the base change of a state of the chain (model, retract, class, functional);
  **`CMState.fibre0`**: its fibre `t = 0`, a state of `X ⊗ A_s/(t)` whose model is the block complex
  of the `fib0`-mapped matrices; **`CMState.fibre0_p_z`**: the model coordinates of the class
  `z ⊗ 1` are the `fib0`-images of the model coordinates of `z`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open TensorProduct Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (GRetract stageIdeal Lambda mem_stageIdeal_iff)
open ZInQ.Manuscript.RC.Wiring (StageRing stageMk LamI CMState shapeBlock cD1 cD2)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage constantCoeff_mem_twoAdicStage
  mem_twoAdicStage_iff)

/-! ### The fibre `t = 0` of the coefficient stages -/

/-- **`t ↦ 0` at precision `s`** on `Λ`: `Λ → ℤ₂ → ℤ₂ ⧸ (2^s)` (tex 2725, 3912–3916).
Kind: definition. -/
def fib0Λ (s : ℕ) : LamI →+* ℤ_[2] ⧸ twoAdicStage s :=
  (Ideal.Quotient.mk (twoAdicStage s)).comp PowerSeries.constantCoeff

/-- **The fibre `t = 0` of the stage `A_s = Λ ⧸ (2^s, t^s)`** (tex 2725, 3912–3916): the map
`A_s → ℤ₂ ⧸ (2^s)` induced by `t ↦ 0`; it is well defined since `t ↦ 0` maps `(2^s, t^s)` into
`(2^s)` (`constantCoeff_mem_twoAdicStage`). Kind: definition. -/
def fib0 (s : ℕ) : StageRing s →+* ℤ_[2] ⧸ twoAdicStage s :=
  Ideal.Quotient.lift (stageIdeal s) (fib0Λ s) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (constantCoeff_mem_twoAdicStage ha)

/-- **`fib0` is the constant coefficient** (tex 3912–3916). Kind: PROVED. -/
theorem fib0_stageMk (s : ℕ) (a : LamI) :
    fib0 s (stageMk s a) = Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff a) :=
  Ideal.Quotient.lift_mk _ _ _

/-- `fib0 ∘ stageMk = fib0Λ`. Kind: PROVED. -/
theorem fib0_comp_stageMk (s : ℕ) : (fib0 s).comp (stageMk s) = fib0Λ s :=
  RingHom.ext (fib0_stageMk s)

/-- `fib0` is onto. Kind: PROVED. -/
theorem fib0_surjective (s : ℕ) : Function.Surjective (fib0 s) := by
  intro y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨stageMk s (PowerSeries.C c), by rw [fib0_stageMk, PowerSeries.constantCoeff_C]⟩

/-- **The kernel of `t ↦ 0` on `Λ` at precision `s` is `(2^s, t^s) + (t)`**. Kind: PROVED. -/
theorem ker_fib0Λ (s : ℕ) :
    RingHom.ker (fib0Λ s) = stageIdeal s ⊔ Ideal.span {PowerSeries.X} := by
  apply le_antisymm
  · intro a ha
    have hc : PowerSeries.constantCoeff a ∈ twoAdicStage s :=
      Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp ha)
    obtain ⟨k, hk⟩ := mem_twoAdicStage_iff.mp hc
    have hC : PowerSeries.C (PowerSeries.constantCoeff a) ∈ stageIdeal s := by
      rw [hk, map_mul, map_pow, map_ofNat]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hX : a - PowerSeries.C (PowerSeries.constantCoeff a) ∈
        Ideal.span {(PowerSeries.X : LamI)} := by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
        sub_self]
    have e : a = PowerSeries.C (PowerSeries.constantCoeff a) +
        (a - PowerSeries.C (PowerSeries.constantCoeff a)) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hC) (Ideal.mem_sup_right hX)
  · refine sup_le (fun a ha => RingHom.mem_ker.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (constantCoeff_mem_twoAdicStage ha))) ?_
    rw [Ideal.span_le]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    change Ideal.Quotient.mk _ (PowerSeries.constantCoeff PowerSeries.X) = 0
    rw [PowerSeries.constantCoeff_X, map_zero]

/-- **The kernel of `fib0` is `(t)`**: `fib0` is the reduction `A_s → A_s/(t) = ℤ/2^s`
(tex 2725). Kind: PROVED. -/
theorem ker_fib0 (s : ℕ) :
    RingHom.ker (fib0 s) = Ideal.span {stageMk s PowerSeries.X} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ RingHom.ker (fib0Λ s) := by
      rw [RingHom.mem_ker, ← fib0_comp_stageMk]
      exact hx
    rw [ker_fib0Λ, Submodule.mem_sup] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, RingHom.mem_ker, fib0_stageMk, PowerSeries.constantCoeff_X, map_zero]

/-! ### The base change of a state of the chain -/

section State

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {m0 m1 m2 : ℕ}

/-- **The base change of a state of the chain** (tex 4391–4396, 4447–4449): the mapped model
matrices, the base-changed retract onto the model of the mapped matrices (`retractBC`), the class
`1 ⊗ z` and the functional `1 ⊗ λ`. Kind: definition (PROVED identities). -/
def CMState.bc {X : GCx A} {i : ℕ} (st : CMState m0 m1 m2 X i) :
    CMState m0 m1 m2 (bcCx B X) i where
  d0 := st.d0.map (algebraMap A B)
  d1 := st.d1.map (algebraMap A B)
  d2 := st.d2.map (algebraMap A B)
  h10 := by rw [← Matrix.map_mul, st.h10, Matrix.map_zero _ (map_zero _)]
  h21 := by rw [← Matrix.map_mul, st.h21, Matrix.map_zero _ (map_zero _)]
  R := retractBC B st.R
  z := ((1 : B) ⊗ₜ[A] st.z : B ⊗[A] X.X 1)
  hz := by
    change (X.d 1 2 rfl).baseChange B ((1 : B) ⊗ₜ[A] st.z) = 0
    rw [LinearMap.baseChange_tmul, st.hz, TensorProduct.tmul_zero]
  lam := (AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ st.lam.baseChange B
  hlam := by
    change ((AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ st.lam.baseChange B) ∘ₗ
      (X.d 1 2 rfl).baseChange B = 0
    rw [LinearMap.comp_assoc, ← LinearMap.baseChange_comp, st.hlam, LinearMap.baseChange_zero,
      LinearMap.comp_zero]

/-- **The model coordinates of the base-changed class** (tex 4447–4449). Kind: PROVED. -/
theorem CMState.bc_p_z {X : GCx A} {i : ℕ} (st : CMState m0 m1 m2 X i) :
    (CMState.bc B st).R.p.f 1 1 rfl (CMState.bc B st).z =
      (algebraMap A B ∘ (st.R.p.f 1 1 rfl st.z : cD1 m0 m1 i → A) : cD1 m0 m1 i → B) :=
  retractBC_p_tmul_one st.R st.z

/-- The base-changed functional on `1 ⊗ x` (tex 4447–4449). Kind: PROVED. -/
theorem CMState.bc_lam_tmul {X : GCx A} {i : ℕ} (st : CMState m0 m1 m2 X i) (x : X.X 2) :
    (CMState.bc B st).lam ((1 : B) ⊗ₜ[A] x : B ⊗[A] X.X 2) = algebraMap A B (st.lam x) := by
  change AlgebraTensorModule.rid A B B (st.lam.baseChange B ((1 : B) ⊗ₜ[A] x)) = _
  rw [LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, Algebra.algebraMap_eq_smul_one]

end State

/-! ### The fibre `t = 0` of a state -/

section Fibre

variable {m0 m1 m2 s i : ℕ} {X : GCx (StageRing s)}

/-- **The fibre `t = 0` of a state of the chain at the stage `s`** (tex 3912–3921 with
tex 4391–4396, 4447–4449): the state of `X ⊗_{A_s} A_s/(t)` with the `fib0`-mapped model matrices,
the base-changed retract onto their block complex, the class `z ⊗ 1` and the functional `λ ⊗ 1`.
Kind: definition. -/
def CMState.fibre0 (st : CMState m0 m1 m2 X i) :
    CMState m0 m1 m2 (GCx.baseChange (fib0 s) X) i :=
  letI := (fib0 s).toAlgebra
  CMState.bc (ℤ_[2] ⧸ twoAdicStage s) st

/-- The fibre model in degrees `0 → 1` is the `fib0`-image (tex 3912–3916). Kind: PROVED
(definitional). -/
theorem CMState.fibre0_d0 (st : CMState m0 m1 m2 X i) : (CMState.fibre0 st).d0 = st.d0.map (fib0 s) :=
  rfl

/-- The fibre model in degrees `1 → 2` (tex 3912–3916). Kind: PROVED (definitional). -/
theorem CMState.fibre0_d1 (st : CMState m0 m1 m2 X i) : (CMState.fibre0 st).d1 = st.d1.map (fib0 s) :=
  rfl

/-- The fibre model in degrees `2 → 3` (tex 3912–3916). Kind: PROVED (definitional). -/
theorem CMState.fibre0_d2 (st : CMState m0 m1 m2 X i) : (CMState.fibre0 st).d2 = st.d2.map (fib0 s) :=
  rfl

/-- The fibre class is `z ⊗ 1` (tex 3912–3916). Kind: PROVED (definitional). -/
theorem CMState.fibre0_z (st : CMState m0 m1 m2 X i) :
    (CMState.fibre0 st).z = GCx.tmulOne (fib0 s) X 1 st.z :=
  rfl

/-- The fibre retract is the base change of the retract (tex 4447–4449). Kind: PROVED
(definitional). -/
theorem CMState.fibre0_R (st : CMState m0 m1 m2 X i) :
    (CMState.fibre0 st).R = GRetract.baseChangeBlock (fib0 s) st.R :=
  rfl

/-- **The model coordinates of the fibre class are the `fib0`-images of the model coordinates of
the class** (tex 3912–3916, 4447–4449): `p(z ⊗ 1) = fib0 ∘ p(z)`. Kind: PROVED. -/
theorem CMState.fibre0_p_z (st : CMState m0 m1 m2 X i) :
    (CMState.fibre0 st).R.p.f 1 1 rfl (CMState.fibre0 st).z =
      (fib0 s ∘ (st.R.p.f 1 1 rfl st.z : cD1 m0 m1 i → StageRing s) :
        cD1 m0 m1 i → ℤ_[2] ⧸ twoAdicStage s) :=
  letI := (fib0 s).toAlgebra
  CMState.bc_p_z (ℤ_[2] ⧸ twoAdicStage s) st

/-- The fibre functional on `x ⊗ 1` is the `fib0`-image (tex 3912–3916). Kind: PROVED. -/
theorem CMState.fibre0_lam (st : CMState m0 m1 m2 X i) (x : X.X 2) :
    (CMState.fibre0 st).lam (GCx.tmulOne (fib0 s) X 2 x) = fib0 s (st.lam x) :=
  letI := (fib0 s).toAlgebra
  CMState.bc_lam_tmul (ℤ_[2] ⧸ twoAdicStage s) st x

end Fibre

end ZInQ.Contrib.OneProof.MsHeegnerStages
