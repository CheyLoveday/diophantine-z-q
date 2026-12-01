import ZInQKernel.Contrib.OneProof.RC.Even.AppEResZero

/-!
# E8 (Shapiro and Mackey): the induced module `Ind_n = 𝔽₂[G_S ⧸ H_n]` and the coset cocycle

`IndE7 h2 n` is the module of functions `G_S ⧸ H_n → 𝔽₂` with left translation
`(σ • f)(x) = f(σ⁻¹ • x)`, a finite discrete `G_S`-module (`H_n` is open and normal). All its instances
are local (`indAddCommGroup`, `indModule`, `indTop`, `indDiscrete`, `indAction`, `indSMulComm`,
`indContSMulR`, `indContSMul`, `indFinite`).

The coset space `Q = G_S ⧸ H_n` is a finite discrete group, `σ • x = σ̄ x` (`smul_quotE7`). The section
`secE7 : Q → G_S` is `secE7 1 = 1` and `secE7 x = (x⁻¹).out⁻¹` for `x ≠ 1`, so that
`(secE7 x)⁻¹ c secE7 x = cE7 h2 n x⁻¹` for `x ≠ 1` (the representatives of `cE7`). The coset cocycle
`aE7 x σ = (secE7 x)⁻¹ σ secE7 (σ⁻¹ • x) ∈ H_n` satisfies `aE7 x (στ) = aE7 x σ · aE7 (σ⁻¹ • x) τ`
(`aE7_mul`) and is continuous in `σ` (`continuous_aE7`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT

attribute [local instance] HE7_normal

section Quot

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- The coset space `G_S ⧸ H_n` is discrete (`H_n` is open). -/
theorem discreteTopology_quotE7 : DiscreteTopology (GS S ⧸ HE7 h2 n) :=
  QuotientGroup.discreteTopology (HE7_isOpen h2 n)

/-- The coset space `G_S ⧸ H_n` is finite, of order `2^n`. -/
theorem finite_quotE7 : Finite (GS S ⧸ HE7 h2 n) :=
  Nat.finite_of_card_ne_zero (by rw [card_quot_HE7]; exact pow_ne_zero n two_ne_zero)

attribute [local instance] discreteTopology_quotE7 finite_quotE7

variable {h2 n}

/-- On cosets of the normal subgroup `H_n`, left translation is multiplication in the quotient. -/
theorem smul_quotE7 (σ : GS S) (x : GS S ⧸ HE7 h2 n) :
    σ • x = (σ : GS S ⧸ HE7 h2 n) * x := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul]

theorem smul_quotE7_of_mem {σ : GS S} (hσ : σ ∈ HE7 h2 n) (x : GS S ⧸ HE7 h2 n) : σ • x = x := by
  rw [smul_quotE7, (QuotientGroup.eq_one_iff σ).2 hσ, one_mul]

variable (h2 n)

/-- `σ ↦ σ⁻¹ • x` is locally constant. -/
theorem continuous_inv_smul_quotE7 (x : GS S ⧸ HE7 h2 n) :
    Continuous fun σ : GS S => σ⁻¹ • x := by
  have h : (fun σ : GS S => σ⁻¹ • x) =
      (fun y : GS S ⧸ HE7 h2 n => y⁻¹ * x) ∘ (fun σ : GS S => (σ : GS S ⧸ HE7 h2 n)) := by
    funext σ
    simp only [Function.comp_apply, smul_quotE7, QuotientGroup.mk_inv]
  rw [h]
  exact continuous_of_discreteTopology.comp continuous_quotient_mk'

/-- **The section** `secE7 : G_S ⧸ H_n → G_S`: `1 ↦ 1`, and `x ↦ (x⁻¹).out⁻¹` otherwise. -/
def secE7 (x : GS S ⧸ HE7 h2 n) : GS S := by
  classical
  exact if x = 1 then 1 else ((x⁻¹ : GS S ⧸ HE7 h2 n).out)⁻¹

theorem secE7_one : secE7 h2 n 1 = 1 := by
  unfold secE7
  exact ite_eq_left rfl

theorem secE7_of_ne {x : GS S ⧸ HE7 h2 n} (hx : x ≠ 1) :
    secE7 h2 n x = ((x⁻¹ : GS S ⧸ HE7 h2 n).out)⁻¹ := by
  unfold secE7
  exact ite_eq_right hx

theorem mk_secE7 (x : GS S ⧸ HE7 h2 n) : ((secE7 h2 n x : GS S) : GS S ⧸ HE7 h2 n) = x := by
  by_cases hx : x = 1
  · rw [hx, secE7_one]
    rfl
  · rw [secE7_of_ne h2 n hx, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_inv]

theorem aE7_mem (x : GS S ⧸ HE7 h2 n) (σ : GS S) :
    (secE7 h2 n x)⁻¹ * σ * secE7 h2 n (σ⁻¹ • x) ∈ HE7 h2 n := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    mk_secE7, mk_secE7, smul_quotE7, QuotientGroup.mk_inv]
  group

/-- **The coset cocycle** `aE7 x σ = (secE7 x)⁻¹ σ secE7 (σ⁻¹ • x) ∈ H_n`. -/
def aE7 (x : GS S ⧸ HE7 h2 n) (σ : GS S) : HE7 h2 n :=
  ⟨(secE7 h2 n x)⁻¹ * σ * secE7 h2 n (σ⁻¹ • x), aE7_mem h2 n x σ⟩

theorem coe_aE7 (x : GS S ⧸ HE7 h2 n) (σ : GS S) :
    (aE7 h2 n x σ : GS S) = (secE7 h2 n x)⁻¹ * σ * secE7 h2 n (σ⁻¹ • x) := rfl

/-- **The cocycle identity** `aE7 x (στ) = aE7 x σ · aE7 (σ⁻¹ • x) τ`. -/
theorem aE7_mul (x : GS S ⧸ HE7 h2 n) (σ τ : GS S) :
    aE7 h2 n x (σ * τ) = aE7 h2 n x σ * aE7 h2 n (σ⁻¹ • x) τ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_aE7, coe_aE7, coe_aE7, mul_inv_rev, mul_smul]
  group

theorem aE7_one_right (x : GS S ⧸ HE7 h2 n) : aE7 h2 n x 1 = 1 := by
  apply Subtype.ext
  rw [coe_aE7, inv_one, one_smul, mul_one, inv_mul_cancel]
  rfl

theorem coe_aE7_of_mem (x : GS S ⧸ HE7 h2 n) {σ : GS S} (hσ : σ ∈ HE7 h2 n) :
    (aE7 h2 n x σ : GS S) = (secE7 h2 n x)⁻¹ * σ * secE7 h2 n x := by
  rw [coe_aE7, smul_quotE7_of_mem (inv_mem hσ)]

theorem aE7_one_left (h : HE7 h2 n) : aE7 h2 n 1 h = h := by
  apply Subtype.ext
  rw [coe_aE7_of_mem h2 n 1 h.2, secE7_one, inv_one, one_mul, mul_one]

/-- The coset cocycle is continuous in `σ`. -/
theorem continuous_aE7 (x : GS S ⧸ HE7 h2 n) : Continuous fun σ : GS S => aE7 h2 n x σ := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.mul continuous_id).mul
    ((continuous_of_discreteTopology (f := secE7 h2 n)).comp (continuous_inv_smul_quotE7 h2 n x))

/-- The coset cocycle is jointly continuous in the coset (discrete) and the group element. -/
theorem continuous_aE7_prod : Continuous fun p : (GS S ⧸ HE7 h2 n) × GS S => aE7 h2 n p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun x => continuous_aE7 h2 n x

end Quot

/-! ### The induced module -/

section Ind

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- **`Ind_n = 𝔽₂[G_S ⧸ H_n]`**, as functions on the cosets. -/
def IndE7 : Type := GS S ⧸ HE7 h2 n → ZMod 2

/-- The additive group of `Ind_n` (pointwise). -/
abbrev indAddCommGroup : AddCommGroup (IndE7 h2 n) := Pi.addCommGroup

attribute [local instance] indAddCommGroup

/-- The `𝔽₂`-structure of `Ind_n` (pointwise). -/
abbrev indModule : Module (ZMod 2) (IndE7 h2 n) := Pi.module _ _ _

/-- The discrete topology on `Ind_n`. -/
abbrev indTop : TopologicalSpace (IndE7 h2 n) := ⊥

attribute [local instance] indModule indTop

theorem indDiscrete : DiscreteTopology (IndE7 h2 n) := ⟨rfl⟩

attribute [local instance] indDiscrete

/-- **Left translation**: `(σ • f)(x) = f(σ⁻¹ • x)`. -/
abbrev indAction : DistribMulAction (GS S) (IndE7 h2 n) where
  smul σ f := fun x => f (σ⁻¹ • x)
  one_smul f := by
    funext x
    change f ((1 : GS S)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  mul_smul σ τ f := by
    funext x
    change f ((σ * τ)⁻¹ • x) = f (τ⁻¹ • σ⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] indAction

/-- Evaluation of `f ∈ Ind_n` at a coset. -/
def indEv (f : IndE7 h2 n) (x : GS S ⧸ HE7 h2 n) : ZMod 2 := f x

/-- The element of `Ind_n` with coordinates `F`. -/
def indMk (F : GS S ⧸ HE7 h2 n → ZMod 2) : IndE7 h2 n := F

theorem indEv_indMk (F : GS S ⧸ HE7 h2 n → ZMod 2) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (indMk h2 n F) x = F x := rfl

theorem indMk_indEv (f : IndE7 h2 n) : indMk h2 n (indEv h2 n f) = f := rfl

theorem indEv_smul (σ : GS S) (f : IndE7 h2 n) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (σ • f) x = indEv h2 n f (σ⁻¹ • x) := rfl

theorem indEv_add (f g : IndE7 h2 n) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (f + g) x = indEv h2 n f x + indEv h2 n g x := rfl

theorem indEv_sub (f g : IndE7 h2 n) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (f - g) x = indEv h2 n f x - indEv h2 n g x := rfl

theorem indEv_zero (x : GS S ⧸ HE7 h2 n) : indEv h2 n 0 x = 0 := rfl

theorem indEv_smul_scalar (r : ZMod 2) (f : IndE7 h2 n) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (r • f) x = r * indEv h2 n f x := rfl

theorem ind_ext {f g : IndE7 h2 n} (h : ∀ x, indEv h2 n f x = indEv h2 n g x) : f = g :=
  funext h

theorem indSMulComm : SMulCommClass (GS S) (ZMod 2) (IndE7 h2 n) := ⟨fun _ _ _ => rfl⟩

theorem indContSMulR : ContinuousSMul (ZMod 2) (IndE7 h2 n) := ⟨continuous_of_discreteTopology⟩

attribute [local instance] discreteTopology_quotE7 finite_quotE7

/-- `H_n` acts trivially on `Ind_n`. -/
theorem smul_ind_of_mem {σ : GS S} (hσ : σ ∈ HE7 h2 n) (f : IndE7 h2 n) : σ • f = f := by
  funext x
  exact congrArg f (smul_quotE7_of_mem (inv_mem hσ) x)

/-- `Ind_n` is a smooth (discrete) `G_S`-module: stabilizers contain the open `H_n`. -/
theorem indContSMul : ContinuousSMul (GS S) (IndE7 h2 n) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro f
  refine Subgroup.isOpen_mono (H₁ := HE7 h2 n) (fun σ hσ => ?_) (HE7_isOpen h2 n)
  rw [MulAction.mem_stabilizer_iff]
  exact smul_ind_of_mem h2 n hσ f

theorem indFinite : Finite (IndE7 h2 n) := Pi.finite

attribute [local instance] indSMulComm indContSMulR indContSMul indFinite

/-- A map into `Ind_n` is continuous once each coordinate is. -/
theorem continuous_toInd {X : Type*} [TopologicalSpace X] (F : X → IndE7 h2 n)
    (hF : ∀ x, Continuous fun y => indEv h2 n (F y) x) : Continuous F := by
  rw [continuous_discrete_rng]
  intro m
  have hpre : F ⁻¹' {m} = ⋂ x, (fun y => F y x) ⁻¹' {m x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact ⟨fun h x => by rw [h], fun h => funext h⟩
  rw [hpre]
  exact isOpen_iInter_of_finite fun x => continuous_discrete_rng.1 (hF x) (m x)

/-- `finrank Ind_n = 2^n`. -/
theorem finrank_indE7 : Module.finrank (ZMod 2) (IndE7 h2 n) = 2 ^ n := by
  have := Fintype.ofFinite (GS S ⧸ HE7 h2 n)
  change Module.finrank (ZMod 2) (GS S ⧸ HE7 h2 n → ZMod 2) = 2 ^ n
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, card_quot_HE7]

end Ind

end ZInQ.Manuscript.RC.Even.E7
