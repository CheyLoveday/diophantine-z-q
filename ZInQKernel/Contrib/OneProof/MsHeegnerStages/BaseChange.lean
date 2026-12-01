import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate10Retract

/-!
# Base change of relation-indexed complexes and of their retained finite free models

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451): a bounded finite
free model "with actual inclusion, projection and contraction homotopy" (tex 4395–4396); the
retract identities `p i = 1`, `1 − i p = d h + h d` and the normalizations `h² = h i = p h = 0`
(tex 4428–4437) are identities between compositions of linear maps, so they are preserved by any
change of coefficients `A → B`, flat or not; "Retained homotopy inverses remain homotopy inverses"
(tex 4448–4449).

* `bcCx B X`: the complex `B ⊗[A] X` of `B`-modules, with differentials `1 ⊗ d`; `bcHom`,
  **`bcRetract`**: the base change of chain maps and of normalized graded deformation retracts.
* `bcBlock f D`: the block complex with the matrices mapped entrywise by `f`; **`blockEquiv`**,
  **`blockEquiv_comm`**: `B ⊗[A] Aⁿ ≅ Bⁿ` degreewise, commuting with the differentials, i.e. the
  base change of the free model is the free model of the mapped matrices.
* **`retractBC`**: the base change of a retract of `X` onto a block complex `D`, as a retract of
  `B ⊗[A] X` onto the block complex of the mapped matrices; **`retractBC_p_tmul_one`**: the model
  coordinates of `1 ⊗ x` are the images of the model coordinates of `x`.
* `GCx.baseChange f X`, `GRetract.baseChange f R`: the same along a ring homomorphism `f`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open TensorProduct Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Manuscript.RC.Wiring (retractOfModelEquiv)

section Alg

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

/-- A composite that vanishes still vanishes after base change. Kind: PROVED. -/
theorem baseChange_comp_apply_eq_zero {M N P : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P] (f : M →ₗ[A] N)
    (g : N →ₗ[A] P) (h : ∀ x, g (f x) = 0) (x : B ⊗[A] M) :
    g.baseChange B (f.baseChange B x) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show g ∘ₗ f = 0 from LinearMap.ext h, LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- **The base change of a complex** (tex 4447–4449): `B ⊗[A] X` with differentials `1 ⊗ d`.
Kind: definition (PROVED `d² = 0`). -/
def bcCx (X : GCx A) : GCx B where
  X n := ModuleCat.of B (B ⊗[A] X.X n)
  d i j h := (X.d i j h).baseChange B
  d_d i j k hij hjk x :=
    baseChange_comp_apply_eq_zero B (X.d i j hij) (X.d j k hjk) (X.d_d i j k hij hjk) x

/-- The differentials of the base change. Kind: PROVED (definitional). -/
theorem bcCx_d (X : GCx A) (i j : ℤ) (h : i + 1 = j) (x : (bcCx B X).X i) :
    (bcCx B X).d i j h x = (X.d i j h).baseChange B x :=
  rfl

/-- **The base change of a chain map** (tex 4447–4449). Kind: definition (PROVED
commutation). -/
def bcHom {X Y : GCx A} (φ : GHom X Y) : GHom (bcCx B X) (bcCx B Y) where
  f i j h := (φ.f i j h).baseChange B
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    change ((φ.f i₁ j₁ hj).baseChange B ∘ₗ (X.d i i₁ h₁).baseChange B) x =
      ((Y.d j j₁ h₂).baseChange B ∘ₗ (φ.f i j hij).baseChange B) x
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      show φ.f i₁ j₁ hj ∘ₗ X.d i i₁ h₁ = Y.d j j₁ h₂ ∘ₗ φ.f i j hij from
        LinearMap.ext (φ.comm i i₁ j j₁ hij h₁ h₂ hj)]

/-- The components of the base change of a chain map. Kind: PROVED (definitional). -/
theorem bcHom_f {X Y : GCx A} (φ : GHom X Y) (n : ℤ) (x : (bcCx B X).X n) :
    (bcHom B φ).f n n rfl x = (φ.f n n rfl).baseChange B x :=
  rfl

/-- **The base change of a normalized graded deformation retract** (tex 4428–4437, 4448–4449:
the identities `p i = 1`, `1 − i p = d h + h d`, `h² = h i = p h = 0` are polynomial identities in
the maps, preserved by `B ⊗[A] −`). Kind: definition (PROVED identities). -/
def bcRetract {X Y : GCx A} (R : GRetract X Y) : GRetract (bcCx B X) (bcCx B Y) where
  i := bcHom B R.i
  p := bcHom B R.p
  h a b hab := (R.h a b hab).baseChange B
  p_i n y := by
    change ((R.p.f n n rfl).baseChange B ∘ₗ (R.i.f n n rfl).baseChange B) y = y
    rw [← LinearMap.baseChange_comp, show R.p.f n n rfl ∘ₗ R.i.f n n rfl = LinearMap.id from
      LinearMap.ext (R.p_i n), LinearMap.baseChange_id]
    rfl
  homotopy n x := by
    have key : (LinearMap.id - R.i.f n n rfl ∘ₗ R.p.f n n rfl : X.X n →ₗ[A] X.X n) =
        X.d (n - 1) n (by omega) ∘ₗ R.h n (n - 1) (by omega) +
          R.h (n + 1) n rfl ∘ₗ X.d n (n + 1) rfl :=
      LinearMap.ext fun x => by
        simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          LinearMap.add_apply] using R.homotopy n x
    have e := congrArg (fun g => g.baseChange B x) key
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_add, LinearMap.baseChange_comp,
      LinearMap.baseChange_id] at e
    exact e
  h_h a b c hab hbc x :=
    baseChange_comp_apply_eq_zero B (R.h a b hab) (R.h b c hbc) (R.h_h a b c hab hbc) x
  h_i a b hab y :=
    baseChange_comp_apply_eq_zero B (R.i.f a a rfl) (R.h a b hab) (R.h_i a b hab) y
  p_h a b hab x :=
    baseChange_comp_apply_eq_zero B (R.h a b hab) (R.p.f b b rfl) (R.p_h a b hab) x

/-- The inclusion of the base-changed retract. Kind: PROVED (definitional). -/
theorem bcRetract_i {X Y : GCx A} (R : GRetract X Y) (n : ℤ) (y : (bcCx B Y).X n) :
    (bcRetract B R).i.f n n rfl y = (R.i.f n n rfl).baseChange B y :=
  rfl

/-- The projection of the base-changed retract. Kind: PROVED (definitional). -/
theorem bcRetract_p {X Y : GCx A} (R : GRetract X Y) (n : ℤ) (x : (bcCx B X).X n) :
    (bcRetract B R).p.f n n rfl x = (R.p.f n n rfl).baseChange B x :=
  rfl

end Alg

/-! ### Block complexes: the base change of the free model is the model of the mapped matrices -/

section Block

variable {A B : Type} [CommRing A] [CommRing B]

/-- **The block complex of the mapped matrices** (tex 4444–4448). Kind: definition. -/
def bcBlock (f : A →+* B) (D : BlockComplex A) : BlockComplex B where
  m0 := D.m0
  m1 := D.m1
  m2 := D.m2
  d0 := D.d0.map f
  d1 := D.d1.map f
  d2 := D.d2.map f
  d1_d0 := by rw [← Matrix.map_mul, D.d1_d0, Matrix.map_zero _ (map_zero f)]
  d2_d1 := by rw [← Matrix.map_mul, D.d2_d1, Matrix.map_zero _ (map_zero f)]

variable [Algebra A B]

/-- **The base change of a matrix map in coordinates**: under `B ⊗[A] Aⁿ ≅ Bⁿ`, the base change of
`v ↦ M v` is `w ↦ f(M) w`. Kind: PROVED. -/
theorem piScalarRight_baseChange_mulVecLin {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n A) (x : B ⊗[A] (n → A)) :
    piScalarRight A B B m (M.mulVecLin.baseChange B x) =
      (M.map (algebraMap A B)).mulVecLin (piScalarRight A B B n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    funext a
    simp only [LinearMap.baseChange_tmul, piScalarRight_apply, piScalarRightHom_tmul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (B) in
/-- `1 ⊗ v ↦ f ∘ v` under `B ⊗[A] Aⁿ ≅ Bⁿ`. Kind: PROVED. -/
theorem piScalarRight_one_tmul {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → A) :
    piScalarRight A B B ι ((1 : B) ⊗ₜ[A] v) = algebraMap A B ∘ v := by
  rw [piScalarRight_apply, piScalarRightHom_tmul]
  funext a
  simp only [Function.comp_apply, Algebra.algebraMap_eq_smul_one]

variable (B) in
/-- **The degreewise identification** `Bⁿ ≅ B ⊗[A] Aⁿ` of the model of the mapped matrices with
the base change of the model (tex 4444–4449). Kind: definition. -/
def blockEquiv (D : BlockComplex A) :
    ∀ n : ℤ, (bcBlock (algebraMap A B) D).toGCx.X n ≃ₗ[B] (bcCx B D.toGCx).X n
  | 0 => (piScalarRight A B B (Fin D.m0)).symm
  | 1 => (piScalarRight A B B (Fin D.m0 ⊕ Unit ⊕ Fin D.m1)).symm
  | 2 => (piScalarRight A B B (Fin D.m1 ⊕ Unit ⊕ Fin D.m2)).symm
  | 3 => (piScalarRight A B B (Fin D.m2)).symm
  | Int.ofNat (_ + 4) => (piScalarRight A B B Empty).symm
  | Int.negSucc _ => (piScalarRight A B B Empty).symm

/-- **The identification commutes with the differentials** (tex 4444–4449). Kind: PROVED. -/
theorem blockEquiv_comm (D : BlockComplex A) (a b : ℤ) (h : a + 1 = b)
    (y : (bcBlock (algebraMap A B) D).toGCx.X a) :
    (bcCx B D.toGCx).d a b h (blockEquiv B D a y) =
      blockEquiv B D b ((bcBlock (algebraMap A B) D).toGCx.d a b h y) := by
  subst h
  match a with
  | 0 =>
    change D.d0.mulVecLin.baseChange B ((piScalarRight A B B (Fin D.m0)).symm y) =
      (piScalarRight A B B (Fin D.m0 ⊕ Unit ⊕ Fin D.m1)).symm
        ((D.d0.map (algebraMap A B)).mulVecLin y)
    rw [LinearEquiv.eq_symm_apply, piScalarRight_baseChange_mulVecLin]
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)
  | 1 =>
    change D.d1.mulVecLin.baseChange B
        ((piScalarRight A B B (Fin D.m0 ⊕ Unit ⊕ Fin D.m1)).symm y) =
      (piScalarRight A B B (Fin D.m1 ⊕ Unit ⊕ Fin D.m2)).symm
        ((D.d1.map (algebraMap A B)).mulVecLin y)
    rw [LinearEquiv.eq_symm_apply, piScalarRight_baseChange_mulVecLin]
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)
  | 2 =>
    change D.d2.mulVecLin.baseChange B
        ((piScalarRight A B B (Fin D.m1 ⊕ Unit ⊕ Fin D.m2)).symm y) =
      (piScalarRight A B B (Fin D.m2)).symm ((D.d2.map (algebraMap A B)).mulVecLin y)
    rw [LinearEquiv.eq_symm_apply, piScalarRight_baseChange_mulVecLin]
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _)
  | 3 =>
    change (0 : (Fin D.m2 → A) →ₗ[A] (Empty → A)).baseChange B
        ((piScalarRight A B B (Fin D.m2)).symm y) =
      (piScalarRight A B B Empty).symm ((0 : (Fin D.m2 → B) →ₗ[B] (Empty → B)) y)
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact (map_zero (piScalarRight A B B Empty).symm).symm
  | Int.ofNat (n + 4) =>
    obtain rfl : y = 0 := Subsingleton.elim (α := Empty → B) _ _
    simp only [map_zero]
  | Int.negSucc n =>
    obtain rfl : y = 0 := Subsingleton.elim (α := Empty → B) _ _
    simp only [map_zero]

variable (B) in
/-- **The base change of a retained finite free model** (tex 4391–4396, 4428–4437, 4447–4449):
a retract of `X` onto the block complex `D` gives a retract of `B ⊗[A] X` onto the block complex
of the mapped matrices, with inclusion `i ⊗ 1`, projection `p ⊗ 1` and homotopy `h ⊗ 1` in the
coordinates `B ⊗[A] Aⁿ ≅ Bⁿ`. Kind: definition (PROVED identities). -/
def retractBC {X : GCx A} {D : BlockComplex A} (R : GRetract X D.toGCx) :
    GRetract (bcCx B X) (bcBlock (algebraMap A B) D).toGCx :=
  retractOfModelEquiv (bcRetract B R) (blockEquiv B D) (blockEquiv_comm D)

/-- **The model coordinates of `1 ⊗ x` in degree one** (tex 4447–4449): the images of the model
coordinates of `x`. Kind: PROVED. -/
theorem retractBC_p_tmul_one {X : GCx A} {D : BlockComplex A} (R : GRetract X D.toGCx)
    (x : X.X 1) :
    (retractBC B R).p.f 1 1 rfl ((1 : B) ⊗ₜ[A] x : B ⊗[A] X.X 1) =
      (algebraMap A B ∘ (R.p.f 1 1 rfl x : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → A) :
        Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → B) := by
  change piScalarRight A B B (Fin D.m0 ⊕ Unit ⊕ Fin D.m1)
    ((R.p.f 1 1 rfl).baseChange B ((1 : B) ⊗ₜ[A] x)) = _
  rw [LinearMap.baseChange_tmul]
  exact piScalarRight_one_tmul B (ι := Fin D.m0 ⊕ Unit ⊕ Fin D.m1) (R.p.f 1 1 rfl x)

/-- **The model coordinates of `1 ⊗ x` in degree zero** (tex 4447–4449). Kind: PROVED. -/
theorem retractBC_p_tmul_zero {X : GCx A} {D : BlockComplex A} (R : GRetract X D.toGCx)
    (x : X.X 0) :
    (retractBC B R).p.f 0 0 rfl ((1 : B) ⊗ₜ[A] x : B ⊗[A] X.X 0) =
      (algebraMap A B ∘ (R.p.f 0 0 rfl x : Fin D.m0 → A) : Fin D.m0 → B) := by
  change piScalarRight A B B (Fin D.m0) ((R.p.f 0 0 rfl).baseChange B ((1 : B) ⊗ₜ[A] x)) = _
  rw [LinearMap.baseChange_tmul]
  exact piScalarRight_one_tmul B (ι := Fin D.m0) (R.p.f 0 0 rfl x)

end Block

/-! ### Along a ring homomorphism -/

section Hom

variable {A B : Type} [CommRing A] [CommRing B]

/-- **The base change of a complex along a ring homomorphism** `f : A → B` (tex 4447–4449).
Kind: definition. -/
def GCx.baseChange (f : A →+* B) (X : GCx A) : GCx B :=
  letI := f.toAlgebra
  bcCx B X

/-- The element `1 ⊗ x` of the base change. Kind: definition. -/
def GCx.tmulOne (f : A →+* B) (X : GCx A) (n : ℤ) (x : X.X n) : (GCx.baseChange f X).X n :=
  letI := f.toAlgebra
  ((1 : B) ⊗ₜ[A] x : B ⊗[A] X.X n)

/-- **The base change of a retract along a ring homomorphism** (tex 4428–4437, 4447–4449).
Kind: definition. -/
def GRetract.baseChange (f : A →+* B) {X Y : GCx A} (R : GRetract X Y) :
    GRetract (GCx.baseChange f X) (GCx.baseChange f Y) :=
  letI := f.toAlgebra
  bcRetract B R

/-- **The base change of a retained finite free model along a ring homomorphism**: a retract of
`B ⊗ X` onto the block complex of the `f`-mapped matrices (tex 4391–4396, 4447–4449).
Kind: definition. -/
def GRetract.baseChangeBlock (f : A →+* B) {X : GCx A} {D : BlockComplex A}
    (R : GRetract X D.toGCx) : GRetract (GCx.baseChange f X) (bcBlock f D).toGCx :=
  letI := f.toAlgebra
  retractBC B R

/-- **The model coordinates of `1 ⊗ x` are the `f`-images of those of `x`** (degree one;
tex 4447–4449). Kind: PROVED. -/
theorem GRetract.baseChangeBlock_p_one (f : A →+* B) {X : GCx A} {D : BlockComplex A}
    (R : GRetract X D.toGCx) (x : X.X 1) :
    (GRetract.baseChangeBlock f R).p.f 1 1 rfl (GCx.tmulOne f X 1 x) =
      (f ∘ (R.p.f 1 1 rfl x : Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → A) :
        Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → B) :=
  letI := f.toAlgebra
  retractBC_p_tmul_one R x

/-- The same in degree zero (tex 4447–4449). Kind: PROVED. -/
theorem GRetract.baseChangeBlock_p_zero (f : A →+* B) {X : GCx A} {D : BlockComplex A}
    (R : GRetract X D.toGCx) (x : X.X 0) :
    (GRetract.baseChangeBlock f R).p.f 0 0 rfl (GCx.tmulOne f X 0 x) =
      (f ∘ (R.p.f 0 0 rfl x : Fin D.m0 → A) : Fin D.m0 → B) :=
  letI := f.toAlgebra
  retractBC_p_tmul_zero R x

end Hom

end ZInQ.Contrib.OneProof.MsHeegnerStages
