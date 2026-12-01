import ZInQKernel.Contrib.OneProof.RC.O12Local.Conductor

/-!
# The unnormalized principal series of `GL₂(ℚ_p)` over a field

For characters `ν₁ ν₂ : ℚ_pˣ → Eˣ` this file builds the space of functions
`f : GL₂(ℚ_p) → E` that are locally constant for the matrix topology and satisfy
`f (upper a d x * g) = ν₁ a * ν₂ d * f g`, with `GL₂(ℚ_p)` acting by right
translation, and the tautological normalized model of it (with trivial
half-modulus). This is the space of the manuscript's normalized induction
`Ind(μ₁, μ₂)` (tex 9813–9818) once `ν₁ = μ₁ |·|^{1/2}` and `ν₂ = μ₂ |·|^{-1/2}`;
the unnormalized form keeps every value inside the field of coefficients.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]

/-- The topology on `GL₂(ℚ_p)` induced from the matrix entries, the one used by
`InducedModel`. -/
abbrev matTop : TopologicalSpace (GL (Fin 2) ℚ_[p]) :=
  TopologicalSpace.induced (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]))
    inferInstance

/-- Left covariance under the upper Borel, unnormalized. -/
def Covariant (ν₁ ν₂ : LocalCharacter p E) (f : GL (Fin 2) ℚ_[p] → E) : Prop :=
  ∀ a d x g, f (upper a d x * g) = (ν₁ a : E) * (ν₂ d : E) * f g

/-- The principal congruence test (the same test as the realization files use). -/
def princ (n : ℕ) (g : GL (Fin 2) ℚ_[p]) : Prop :=
  let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := g
  (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 ∧
    ∀ i j, ‖M i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ ((p : ℝ)⁻¹) ^ n

theorem continuous_mul_right_matTop (t : GL (Fin 2) ℚ_[p]) :
    @Continuous _ _ (matTop p) (matTop p) (fun g : GL (Fin 2) ℚ_[p] => g * t) := by
  let := matTop p
  apply continuous_induced_rng.2
  change Continuous fun g : GL (Fin 2) ℚ_[p] =>
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (t : Matrix (Fin 2) (Fin 2) ℚ_[p])
  exact continuous_induced_dom.matrix_mul continuous_const

/-- The induced space: locally constant covariant functions. -/
def indSpace (ν₁ ν₂ : LocalCharacter p E) : Submodule E (GL (Fin 2) ℚ_[p] → E) where
  carrier := {f | @IsLocallyConstant _ _ (matTop p) f ∧ Covariant p E ν₁ ν₂ f}
  zero_mem' := ⟨@IsLocallyConstant.const _ _ (matTop p) (0 : E), fun a d x g => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨@IsLocallyConstant.add _ _ (matTop p) _ _ _ hf hg, fun a d x h => ?_⟩
    simp only [Pi.add_apply, hf' a d x h, hg' a d x h]
    ring
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨@IsLocallyConstant.comp _ _ _ (matTop p) _ hf (fun y => c • y), fun a d x h => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf' a d x h]
    ring

variable {p E}

theorem indSpace_locallyConstant {ν₁ ν₂ : LocalCharacter p E} (f : indSpace p E ν₁ ν₂) :
    @IsLocallyConstant _ _ (matTop p) (f : GL (Fin 2) ℚ_[p] → E) := f.2.1

theorem indSpace_covariant {ν₁ ν₂ : LocalCharacter p E} (f : indSpace p E ν₁ ν₂) :
    Covariant p E ν₁ ν₂ f := f.2.2

/-- Right translation by `t` on the induced space. -/
def rightTranslate (ν₁ ν₂ : LocalCharacter p E) (t : GL (Fin 2) ℚ_[p]) :
    indSpace p E ν₁ ν₂ →ₗ[E] indSpace p E ν₁ ν₂ where
  toFun f := ⟨fun g => f.1 (g * t),
    @IsLocallyConstant.comp_continuous _ _ _ (matTop p) (matTop p) _ _
      (indSpace_locallyConstant f) (continuous_mul_right_matTop p t),
    fun a d x g => by
      change f.1 (upper a d x * g * t) = _
      rw [mul_assoc]
      exact indSpace_covariant f a d x (g * t)⟩
  map_add' f g := rfl
  map_smul' c f := rfl

@[simp] theorem rightTranslate_apply (ν₁ ν₂ : LocalCharacter p E) (t : GL (Fin 2) ℚ_[p])
    (f : indSpace p E ν₁ ν₂) (g : GL (Fin 2) ℚ_[p]) :
    (rightTranslate ν₁ ν₂ t f : GL (Fin 2) ℚ_[p] → E) g = f.1 (g * t) := rfl

/-- **The principal-series action**: `GL₂(ℚ_p)` acting by right translation. -/
def indAction (ν₁ ν₂ : LocalCharacter p E) : LocalAction p E (indSpace p E ν₁ ν₂) where
  toFun t := rightTranslate ν₁ ν₂ t
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    simp
  map_mul' s t := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change f.1 (g * (s * t)) = f.1 (g * s * t)
    rw [mul_assoc]

@[simp] theorem indAction_apply (ν₁ ν₂ : LocalCharacter p E) (t : GL (Fin 2) ℚ_[p])
    (f : indSpace p E ν₁ ν₂) (g : GL (Fin 2) ℚ_[p]) :
    (indAction ν₁ ν₂ t f : GL (Fin 2) ℚ_[p] → E) g = f.1 (g * t) := rfl

/-- **The tautological model**: the induced space is its own principal-series model
for the trivial half-modulus. -/
def canonicalModel (ν₁ ν₂ : LocalCharacter p E) :
    InducedModel p (indAction ν₁ ν₂) 1 ν₁ ν₂ where
  realize := (indSpace p E ν₁ ν₂).subtype
  injective := Subtype.val_injective
  covariance f a d x g := by
    simp only [Submodule.subtype_apply, MonoidHom.one_apply, Units.val_one, mul_one]
    exact indSpace_covariant f a d x g
  locallyConstant f := indSpace_locallyConstant f
  full f hf hcov := ⟨⟨f, hf, fun a d x g => by
    simpa only [MonoidHom.one_apply, Units.val_one, mul_one] using hcov a d x g⟩, rfl⟩
  right_translate f g t := rfl

/-- The same model read with any half-modulus `h` and characters whose unnormalized
pair is `(ν₁, ν₂)`. -/
def modelOfEq {ν₁ ν₂ : LocalCharacter p E} (h μ₁ μ₂ : LocalCharacter p E)
    (h₁ : ∀ a, (μ₁ a : E) * (h a : E) = ν₁ a) (h₂ : ∀ d, (μ₂ d : E) * (h d : E)⁻¹ = ν₂ d) :
    InducedModel p (indAction ν₁ ν₂) h μ₁ μ₂ where
  realize := (indSpace p E ν₁ ν₂).subtype
  injective := Subtype.val_injective
  covariance f a d x g := by
    have hd : (h (a / d) : E) = (h a : E) * (h d : E)⁻¹ := by
      rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv]
    simp only [Submodule.subtype_apply]
    rw [indSpace_covariant f a d x g, ← h₁ a, ← h₂ d, hd]
    ring
  locallyConstant f := indSpace_locallyConstant f
  full f hf hcov := ⟨⟨f, hf, fun a d x g => by
    have hd : (h (a / d) : E) = (h a : E) * (h d : E)⁻¹ := by
      rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv]
    rw [hcov a d x g, ← h₁ a, ← h₂ d, hd]
    ring⟩, rfl⟩
  right_translate f g t := rfl

/-- The central character of the principal series is `ν₁ ν₂`. -/
theorem indAction_central (ν₁ ν₂ : LocalCharacter p E) :
    centralAction p (indAction ν₁ ν₂) (ν₁ * ν₂) := by
  intro u f
  apply Subtype.ext
  funext g
  have hz : g * upper u u 0 = upper u u 0 * g := by
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  change f.1 (g * upper u u 0) = ((ν₁ * ν₂) u : E) * f.1 g
  rw [hz, indSpace_covariant f u u 0 g]
  simp

/-! ## Shared elements and the cell vectors -/

variable (p E)

/-- The lower unipotent `!![1, 0; y, 1]`. -/
def lowerU (y : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; y, 1] (by simp [det_fin_two])

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def weylU : GL (Fin 2) ℚ_[p] :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [det_fin_two])

theorem det_ne_zero_GL (g : GL (Fin 2) ℚ_[p]) :
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 :=
  (Matrix.isUnits_det_units g).ne_zero

/-- The cell `B · N⁻(p^n ℤ_p)`: the lower row `(c, d)` has `d ≠ 0` and
`|c| ≤ p^{-n} |d|`. -/
def InCell (n : ℕ) (g : GL (Fin 2) ℚ_[p]) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 ∧
    ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤
      ((p : ℝ)⁻¹) ^ n * ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖

open Classical in
/-- **The cell vector of level `n`**: supported on `B · N⁻(p^n ℤ_p)`, with value
`ν₁(det g / g₂₂) ν₂(g₂₂)` there. At `n = 1` this is the newvector of tex 9836
(supported on `B K₀(p)`, value one at the identity). -/
def cellVec (ν₁ ν₂ : LocalCharacter p E) (n : ℕ) (g : GL (Fin 2) ℚ_[p]) : E :=
  if h : InCell p n g then
    (ν₁ (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det / (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1)
      (div_ne_zero (det_ne_zero_GL p g) h.1)) : E) *
      (ν₂ (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1) h.1) : E)
  else 0

end ZInQ.Manuscript.RC.MsAppFLocal
