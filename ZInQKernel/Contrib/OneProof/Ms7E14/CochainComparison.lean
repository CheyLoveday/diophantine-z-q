import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.TauCetiComparison
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete

/-!
# Homogeneous continuous cochains versus standard continuous cochains, in all degrees

Mathlib's `continuousCohomology n X` is the homology of the homogeneous complex whose degree-`n`
term is the `G`-invariants of the iterated coinduced representation `C(G, C(G, …, C(G, X)))`
(`n + 1` copies of `G`). The repository's `contCohomology k G M n` is the homology of the standard
complex of continuous inhomogeneous cochains `Gⁿ → M` (Neukirch–Schmidt–Wingberg I §2), the complex
in which Milne, *Arithmetic Duality Theorems*, Ch. I, defines `H^r(G, M)` for a profinite group and a
discrete module.

This file proves that the two agree in every degree, for a compact topological group `G` and a
representation whose underlying module is discrete and whose action map `G × X → X` is jointly
continuous (a discrete `G`-module in Milne's sense):

* `ev X m F`: an element `F` of the `m`-th coinduced term, read as a function of `m` group
  elements; it is injective (`ev_injective`), continuous (`continuous_ev`), and every continuous
  function is attained (`exists_ev_eq`) when `G` is compact and `X` discrete;
* `ev_d`: the inductive differential of Mathlib's resolution is the alternating sum of face maps;
* `inhom`: the classical bijection between invariant homogeneous cochains and inhomogeneous
  cochains, `F ↦ (g ↦ F(1, g₁, g₁g₂, …))`, as a linear equivalence `inhomEquiv` commuting with the
  differentials (`inhom_d`);
* `continuousCohomologyLinearEquiv : continuousCohomology n X ≃ₗ[k] contCohomology k G X.V n`.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E14

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

attribute [local instance] TopRep.distribMulAction

variable {k : Type} [CommRing k] [TopologicalSpace k] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-! ### Reading coinduced terms as functions of several group elements -/

/-- An element of the `m`-th term `C(G, C(G, …, X))` of the coinduced resolution, read as a
function of `m` group elements, the outermost variable first. -/
def ev (X : TopRep k G) : (m : ℕ) → (TopRep.resolutionX X m).V → (Fin m → G) → X.V
  | 0, F, _ => F
  | m + 1, F, x => ev X m ((F : C(G, (TopRep.resolutionX X m).V)) (x 0)) (Fin.tail x)

variable (X : TopRep k G)

theorem ev_zero (F : (TopRep.resolutionX X 0).V) (x : Fin 0 → G) : ev X 0 F x = F := rfl

theorem ev_succ (m : ℕ) (F : (TopRep.resolutionX X (m + 1)).V) (x : Fin (m + 1) → G) :
    ev X (m + 1) F x = ev X m ((F : C(G, (TopRep.resolutionX X m).V)) (x 0)) (Fin.tail x) := rfl

theorem ev_add (m : ℕ) (F F' : (TopRep.resolutionX X m).V) (x : Fin m → G) :
    ev X m (F + F') x = ev X m F x + ev X m F' x := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih _ _ _

theorem ev_smul (m : ℕ) (c : k) (F : (TopRep.resolutionX X m).V) (x : Fin m → G) :
    ev X m (c • F) x = c • ev X m F x := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih _ _

theorem ev_sub (m : ℕ) (F F' : (TopRep.resolutionX X m).V) (x : Fin m → G) :
    ev X m (F - F') x = ev X m F x - ev X m F' x := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih _ _ _

theorem ev_zero_elem (m : ℕ) (x : Fin m → G) : ev X m 0 x = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih _

/-- An element of a coinduced term is determined by its values. -/
theorem ev_injective (m : ℕ) {F F' : (TopRep.resolutionX X m).V}
    (h : ∀ x, ev X m F x = ev X m F' x) : F = F' := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    apply ContinuousMap.ext
    intro y
    apply ih
    intro x
    have := h (Fin.cons y x)
    simpa [ev_succ] using this

/-- The `G`-action on a coinduced term, in function form: `(g • F)(x) = g • F(g⁻¹ x)`. -/
theorem ev_ρ (m : ℕ) (g : G) (F : (TopRep.resolutionX X m).V) (x : Fin m → G) :
    ev X m ((TopRep.resolutionX X m).ρ g F) x = X.ρ g (ev X m F (fun i => g⁻¹ * x i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ev_succ, ev_succ]
    exact ih _ _

/-- The coinduced terms carry the evaluation jointly continuously, for a locally compact `G`. -/
theorem continuous_ev_prod [LocallyCompactSpace G] (m : ℕ) :
    Continuous (fun p : (TopRep.resolutionX X m).V × (Fin m → G) => ev X m p.1 p.2) := by
  induction m with
  | zero => exact continuous_fst
  | succ m ih =>
    have h1 : Continuous (fun p : (TopRep.resolutionX X (m + 1)).V × (Fin (m + 1) → G) =>
        ((p.1 : C(G, (TopRep.resolutionX X m).V)) (p.2 0), Fin.tail p.2)) := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_eval.comp
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
      · exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact ih.comp h1

/-- Every element of a coinduced term is a continuous function of its arguments. -/
theorem continuous_ev [LocallyCompactSpace G] (m : ℕ) (F : (TopRep.resolutionX X m).V) :
    Continuous (ev X m F) :=
  (continuous_ev_prod X m).comp (continuous_const.prodMk continuous_id)

omit [Group G] [IsTopologicalGroup G] in
/-- `(y, x) ↦ (y, x₀, …)` is continuous. -/
theorem continuous_finCons {m : ℕ} :
    Continuous (fun p : G × (Fin m → G) => (Fin.cons p.1 p.2 : Fin (m + 1) → G)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

/-- **Every continuous function of `m` group elements is attained**, for a compact `G` and a
discrete `X`: the coinduced terms are exactly the continuous functions. -/
theorem exists_ev_eq [CompactSpace G] [DiscreteTopology X.V] (m : ℕ) (f : C(Fin m → G, X.V)) :
    ∃ F : (TopRep.resolutionX X m).V, ev X m F = f := by
  induction m with
  | zero =>
    refine ⟨(f Fin.elim0 : X.V), funext fun x => ?_⟩
    rw [ev_zero, Subsingleton.elim x Fin.elim0]
  | succ m ih =>
    let Ψ : C(Fin m → G, X.V) → (TopRep.resolutionX X m).V := fun f => Classical.choose (ih f)
    have hΨ : ∀ f, ev X m (Ψ f) = f := fun f => Classical.choose_spec (ih f)
    have hΨc : Continuous Ψ := continuous_of_discreteTopology
    let c : C(G × (Fin m → G), X.V) :=
      ⟨fun p => f (Fin.cons p.1 p.2), f.continuous.comp continuous_finCons⟩
    let F : C(G, (TopRep.resolutionX X m).V) := ⟨fun y => Ψ (c.curry y),
      hΨc.comp c.curry.continuous⟩
    refine ⟨F, funext fun x => ?_⟩
    rw [ev_succ]
    change ev X m (Ψ (c.curry (x 0))) (Fin.tail x) = f x
    rw [hΨ]
    change f (Fin.cons (x 0) (Fin.tail x)) = f x
    rw [Fin.cons_self_tail]

theorem removeNth_succ_zero {α : Type*} {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 2) → α) :
    Fin.removeNth i.succ x 0 = x 0 := by
  simp [Fin.removeNth]

theorem tail_removeNth_succ {α : Type*} {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 2) → α) :
    Fin.tail (Fin.removeNth i.succ x) = Fin.removeNth i (Fin.tail x) := by
  funext j
  simp [Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]

theorem removeNth_zero' {α : Type*} {m : ℕ} (x : Fin (m + 1) → α) : Fin.removeNth 0 x = Fin.tail x := by
  funext j
  simp [Fin.removeNth, Fin.tail]

/-- **The differential of the coinduced resolution is the alternating sum of the face maps**:
`(dF)(x₀, …, x_m) = ∑ᵢ (-1)ⁱ F(x₀, …, x̂ᵢ, …, x_m)`. -/
theorem ev_d (m : ℕ) (F : (TopRep.resolutionX X m).V) (x : Fin (m + 1) → G) :
    ev X (m + 1) ((TopRep.d X m).hom F) x =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • ev X m F (Fin.removeNth i x) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rfl
  | succ m ih =>
    have h1 : ((TopRep.d X (m + 1)).hom F : C(G, (TopRep.resolutionX X (m + 1)).V)) (x 0) =
        F - (TopRep.d X m).hom ((F : C(G, (TopRep.resolutionX X m).V)) (x 0)) := rfl
    rw [ev_succ, h1, ev_sub, ih]
    rw [Fin.sum_univ_succ (f := fun i : Fin (m + 2) =>
      (-1 : k) ^ (i : ℕ) • ev X (m + 1) F (Fin.removeNth i x))]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [removeNth_zero']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_succ, removeNth_succ_zero, tail_removeNth_succ]


/-! ### Invariant homogeneous cochains and inhomogeneous cochains -/

/-- The partial products `(1, g₀, g₀g₁, …)` depend continuously on `g`. -/
theorem continuous_partialProd {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun g : Fin n → G => Fin.partialProd g i) := by
  induction i using Fin.induction with
  | zero => simpa using continuous_const
  | succ j ih =>
    simp only [Fin.partialProd_succ]
    exact ih.mul (continuous_apply j)

theorem continuous_partialProd' {n : ℕ} :
    Continuous (fun g : Fin n → G => Fin.partialProd g) :=
  continuous_pi fun i => continuous_partialProd i

/-- An invariant element of a coinduced term is an equivariant function:
`F(h x₀, …, h x_m) = h • F(x₀, …, x_m)`. -/
theorem ev_mul_left_of_invariant {m : ℕ} {F : (TopRep.resolutionX X m).V}
    (hF : F ∈ (TopRep.resolutionX X m).ρ.invariants) (h : G) (x : Fin m → G) :
    ev X m F (fun i => h * x i) = X.ρ h (ev X m F x) := by
  have e := ev_ρ X m h F (fun i => h * x i)
  rw [(ContRepresentation.mem_invariants F).1 hF h] at e
  rw [e]
  congr 2
  funext i
  simp

section Inhom

attribute [local instance] TopRep.smulCommClass

variable [ContinuousSMul G X.V]

/-- The inhomogeneous cochain of an element of a coinduced term:
`g ↦ F(1, g₀, g₀g₁, …, g₀⋯g_{n-1})`. -/
def inhomFun {n : ℕ} (F : (TopRep.resolutionX X (n + 1)).V) : (Fin n → G) → X.V :=
  fun g => ev X (n + 1) F (Fin.partialProd g)

variable [CompactSpace G]

omit [ContinuousSMul G X.V] in
theorem continuous_inhomFun {n : ℕ} (F : (TopRep.resolutionX X (n + 1)).V) :
    Continuous (inhomFun X F) :=
  (continuous_ev X (n + 1) F).comp continuous_partialProd'

/-- **The inhomogeneous cochain of an invariant homogeneous cochain**, as a `k`-linear map into
the standard continuous cochains. -/
def inhomL (n : ℕ) :
    ((TopRep.resolutionX X (n + 1)).ρ.invariants) →ₗ[k] contCochain k G X.V n where
  toFun F := ⟨(inhomFun X F.1 : (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n),
    continuous_inhomFun X F.1⟩
  map_add' F F' := by
    apply Subtype.ext
    funext g
    exact ev_add X (n + 1) F.1 F'.1 _
  map_smul' c F := by
    apply Subtype.ext
    funext g
    exact ev_smul X (n + 1) c F.1 _

omit [ContinuousSMul G X.V] in
theorem inhomL_apply (n : ℕ) (F : (TopRep.resolutionX X (n + 1)).ρ.invariants) (g : Fin n → G) :
    asFun k G X.V ((inhomL X n F : contCochain k G X.V n) :
      (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n) g =
      ev X (n + 1) F.1 (Fin.partialProd g) := rfl

omit [ContinuousSMul G X.V] [CompactSpace G] in
/-- An invariant homogeneous cochain is determined by its inhomogeneous cochain:
`F(x) = x₀ • F(1, x₀⁻¹x₁, …)`. -/
theorem ev_eq_of_invariant {n : ℕ} {F : (TopRep.resolutionX X (n + 1)).V}
    (hF : F ∈ (TopRep.resolutionX X (n + 1)).ρ.invariants) (x : Fin (n + 1) → G) :
    ev X (n + 1) F x =
      X.ρ (x 0) (inhomFun X F (fun i => (x i.castSucc)⁻¹ * x i.succ)) := by
  rw [inhomFun, ← ev_mul_left_of_invariant X hF]
  congr 1
  have := Fin.partialProd_left_inv x
  funext i
  exact (congrFun this i).symm

omit [ContinuousSMul G X.V] in
theorem inhomL_injective (n : ℕ) : Function.Injective (inhomL X n) := by
  intro F F' h
  apply Subtype.ext
  apply ev_injective
  intro x
  rw [ev_eq_of_invariant X F.2, ev_eq_of_invariant X F'.2]
  have h' := congrArg (fun c : contCochain k G X.V n =>
    asFun k G X.V (c : (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n)
      (fun i => (x i.castSucc)⁻¹ * x i.succ)) h
  have h'' : ev X (n + 1) F.1 (Fin.partialProd fun i => (x i.castSucc)⁻¹ * x i.succ) =
      ev X (n + 1) F'.1 (Fin.partialProd fun i => (x i.castSucc)⁻¹ * x i.succ) := h'
  change X.ρ (x 0) (ev X (n + 1) F.1 _) = X.ρ (x 0) (ev X (n + 1) F'.1 _)
  rw [h'']

variable [DiscreteTopology X.V]

/-- The homogeneous function of an inhomogeneous cochain:
`x ↦ x₀ • φ(x₀⁻¹x₁, …, x_{n-1}⁻¹x_n)`. -/
def homFun {n : ℕ} (φ : (Fin n → G) → X.V) : (Fin (n + 1) → G) → X.V :=
  fun x => X.ρ (x 0) (φ (fun i => (x i.castSucc)⁻¹ * x i.succ))

omit [CompactSpace G] [DiscreteTopology X.V] in
theorem continuous_homFun {n : ℕ} {φ : (Fin n → G) → X.V} (hφ : Continuous φ) :
    Continuous (homFun X φ) := by
  have h1 : Continuous (fun x : Fin (n + 1) → G =>
      (fun i : Fin n => (x i.castSucc)⁻¹ * x i.succ)) :=
    continuous_pi fun i => ((continuous_apply _).inv).mul (continuous_apply _)
  have h2 : Continuous (fun x : Fin (n + 1) → G =>
      (x 0) • φ (fun i : Fin n => (x i.castSucc)⁻¹ * x i.succ)) :=
    (continuous_apply 0).smul (hφ.comp h1)
  exact h2

theorem inhomL_surjective (n : ℕ) : Function.Surjective (inhomL X n) := by
  intro φ
  have hφ : Continuous (asFun k G X.V
      (φ : (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n)) := φ.2
  obtain ⟨F, hF⟩ := exists_ev_eq X (n + 1) ⟨homFun X _, continuous_homFun X hφ⟩
  have hinv : F ∈ (TopRep.resolutionX X (n + 1)).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    apply ev_injective
    intro x
    rw [ev_ρ]
    have hF' : ∀ y, ev X (n + 1) F y = homFun X (asFun k G X.V
        (φ : (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n)) y :=
      fun y => congrFun hF y
    have hm : ∀ (a b : G) (v : X.V), X.ρ a (X.ρ b v) = X.ρ (a * b) v := fun a b v => by
      rw [map_mul]; rfl
    rw [hF', hF', homFun, homFun, hm]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  refine ⟨⟨F, hinv⟩, ?_⟩
  apply Subtype.ext
  funext g
  change ev X (n + 1) F (Fin.partialProd g) = _
  rw [congrFun hF (Fin.partialProd g)]
  change X.ρ (Fin.partialProd g 0) (asFun k G X.V
    (φ : (groupCohomology.inhomogeneousCochains (rep k G X.V)).X n)
      (fun i => (Fin.partialProd g i.castSucc)⁻¹ * Fin.partialProd g i.succ)) = _
  simp only [Fin.partialProd_zero, map_one, Fin.partialProd_right_inv]
  rfl

/-- **Invariant homogeneous cochains are the standard continuous inhomogeneous cochains**, for a
compact `G` and a discrete `G`-module. -/
def inhomEquiv (n : ℕ) :
    ((TopRep.resolutionX X (n + 1)).ρ.invariants) ≃ₗ[k] contCochain k G X.V n :=
  LinearEquiv.ofBijective (inhomL X n) ⟨inhomL_injective X n, inhomL_surjective X n⟩


omit [ContinuousSMul G X.V] [CompactSpace G] [DiscreteTopology X.V] in
/-- **The inhomogeneous form of the homogeneous differential** is the standard inhomogeneous
differential `(dφ)(g) = g₀ • φ(g₁, …) + ∑ⱼ (-1)^{j+1} φ(…, gⱼ g_{j+1}, …)`. -/
theorem inhom_d_fun {n : ℕ} {F : (TopRep.resolutionX X (n + 1)).V}
    (hF : F ∈ (TopRep.resolutionX X (n + 1)).ρ.invariants) (g : Fin (n + 1) → G) :
    ev X (n + 2) ((TopRep.d X (n + 1)).hom F) (Fin.partialProd g) =
      g 0 • ev X (n + 1) F (Fin.partialProd (fun i => g i.succ)) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
          ev X (n + 1) F (Fin.partialProd (Fin.contractNth j (· * ·) g)) := by
  rw [ev_d, Fin.sum_univ_succ (f := fun i : Fin (n + 2) =>
    (-1 : k) ^ (i : ℕ) • ev X (n + 1) F (Fin.removeNth i (Fin.partialProd g)))]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  congr 1
  · rw [removeNth_zero', TopRep.distribMulAction_smul, ← ev_mul_left_of_invariant X hF]
    congr 1
    funext i
    exact Fin.partialProd_succ' g i
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.partialProd_contractNth]
    rfl

/-- The degreewise identification of Mathlib's homogeneous complex with the standard continuous
cochains. -/
def Φ (n : ℕ) : (TopRep.homogeneousCochains X).X n ≃ₗ[k] (contCochains k G X.V).X n :=
  inhomEquiv X n

theorem Φ_apply_fun (n : ℕ) (σ : (TopRep.homogeneousCochains X).X n) (g : Fin n → G) :
    contFun (Φ X n σ) g = ev X (n + 1) (σ : (TopRep.resolutionX X (n + 1)).ρ.invariants).1
      (Fin.partialProd g) := rfl

/-- `Φ` commutes with the differentials `d^{n, n+1}`. -/
theorem Φ_d_succ (n : ℕ) (σ : (TopRep.homogeneousCochains X).X n) :
    Φ X (n + 1) (((TopRep.homogeneousCochains X).d n (n + 1)).hom σ) =
      ((contCochains k G X.V).d n (n + 1)).hom (Φ X n σ) := by
  apply contCochains_ext
  intro g
  rw [Φ_apply_fun]
  have e1 := TopRep.homogeneousCochains.d_apply X n σ
  change ev X (n + 2) (((TopRep.homogeneousCochains X).d n (n + 1)).hom σ :
    (TopRep.resolutionX X (n + 2)).ρ.invariants).1 (Fin.partialProd g) = _
  rw [e1, inhom_d_fun X (σ : (TopRep.resolutionX X (n + 1)).ρ.invariants).2]
  exact (contCochains_d_apply n (Φ X n σ) g).symm

/-- `Φ` commutes with every differential. -/
theorem Φ_d (i j : ℕ) (σ : (TopRep.homogeneousCochains X).X i) :
    Φ X j (((TopRep.homogeneousCochains X).d i j).hom σ) =
      ((contCochains k G X.V).d i j).hom (Φ X i σ) := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i + 1 = j := h
    exact Φ_d_succ X i σ
  · rw [(TopRep.homogeneousCochains X).shape i j h, (contCochains k G X.V).shape i j h]
    simp

end Inhom

section Homology

attribute [local instance] TopRep.smulCommClass

variable [ContinuousSMul G X.V] [CompactSpace G] [DiscreteTopology X.V]

theorem next_up (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 := by simp

theorem dΦsymm_eq_zero (n : ℕ) (φ : LinearMap.ker ((contCochains k G X.V).d n (n + 1)).hom) :
    ((TopRep.homogeneousCochains X).d n (n + 1)).hom ((Φ X n).symm φ) = 0 := by
  apply (Φ X (n + 1)).injective
  rw [Φ_d_succ, LinearEquiv.apply_symm_apply, map_zero]
  exact φ.2

/-- The cycle of the homogeneous complex attached to a standard cocycle. -/
def cycOf (n : ℕ) (φ : LinearMap.ker ((contCochains k G X.V).d n (n + 1)).hom) :
    (TopRep.homogeneousCochains X).cycles n :=
  (TopRep.homogeneousCochains X).cyclesMkOfEq ((Φ X n).symm φ) (n + 1) (next_up n)
    (dΦsymm_eq_zero X n φ)

theorem iCycles_cycOf (n : ℕ) (φ : LinearMap.ker ((contCochains k G X.V).d n (n + 1)).hom) :
    (TopRep.homogeneousCochains X).iCycles n (cycOf X n φ) = (Φ X n).symm φ :=
  HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _

/-- The class map from standard cocycles to Mathlib's continuous cohomology. -/
def ψ (n : ℕ) :
    LinearMap.ker ((contCochains k G X.V).d n (n + 1)).hom →ₗ[k] continuousCohomology n X where
  toFun φ := ((TopRep.homogeneousCochains X).homologyπ n).hom (cycOf X n φ)
  map_add' φ φ' := by
    rw [← map_add]
    congr 1
    apply HomologicalComplex.iCycles_injective
    rw [map_add, iCycles_cycOf, iCycles_cycOf, iCycles_cycOf, Submodule.coe_add, map_add]
  map_smul' c φ := by
    rw [← map_smul]
    congr 1
    apply HomologicalComplex.iCycles_injective
    rw [map_smul, iCycles_cycOf, iCycles_cycOf, Submodule.coe_smul, map_smul]
    rfl

theorem ψ_surjective (n : ℕ) : Function.Surjective (ψ X n) := by
  intro c
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective _ n c
  let x := (TopRep.homogeneousCochains X).iCycles n z
  have hx : ((contCochains k G X.V).d n (n + 1)).hom (Φ X n x) = 0 := by
    rw [← Φ_d_succ, HomologicalComplex.d_iCycles_apply, map_zero]
  refine ⟨⟨Φ X n x, hx⟩, ?_⟩
  change ((TopRep.homogeneousCochains X).homologyπ n).hom _ = _
  congr 1
  apply HomologicalComplex.iCycles_injective
  rw [iCycles_cycOf]
  exact (Φ X n).symm_apply_apply x

theorem ψ_eq_zero_iff (n : ℕ) (φ : LinearMap.ker ((contCochains k G X.V).d n (n + 1)).hom) :
    ψ X n φ = 0 ↔ ∃ y : (contCochains k G X.V).X ((ComplexShape.up ℕ).prev n),
      ((contCochains k G X.V).d ((ComplexShape.up ℕ).prev n) n).hom y = (φ : _) := by
  change ((TopRep.homogeneousCochains X).homologyπ n).hom (cycOf X n φ) = 0 ↔ _
  rw [HomologicalComplex.homologyπ_eq_zero_iff _ n rfl]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Φ X _ y, ?_⟩
    rw [← Φ_d]
    have h := congrArg ((TopRep.homogeneousCochains X).iCycles n) hy
    rw [HomologicalComplex.iCycles_toCycles_apply, iCycles_cycOf] at h
    rw [h, LinearEquiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨(Φ X _).symm y, ?_⟩
    apply HomologicalComplex.iCycles_injective
    rw [HomologicalComplex.iCycles_toCycles_apply, iCycles_cycOf]
    apply (Φ X n).injective
    rw [Φ_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy]

/-- **Mathlib's continuous cohomology is the standard continuous cochain cohomology**, additively,
in every degree, for a compact group and a discrete module with jointly continuous action. -/
def contCohomologyAddEquiv (n : ℕ) : contCohomology k G X.V n ≃+ continuousCohomology n X :=
  homologyAddEquivOfSurjective (contCochains k G X.V) ((ComplexShape.up ℕ).prev n) n (n + 1)
    rfl (next_up n) (ψ X n).toAddMonoidHom (ψ_surjective X n) (ψ_eq_zero_iff X n)

theorem contCohomologyAddEquiv_map_smul (n : ℕ) (c : k) (x : contCohomology k G X.V n) :
    contCohomologyAddEquiv X n (c • x) = c • contCohomologyAddEquiv X n x := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective_moduleCat (contCochains k G X.V) n x
  have h := fun z' => homologyAddEquivOfSurjective_homologyπ (contCochains k G X.V)
    ((ComplexShape.up ℕ).prev n) n (n + 1) rfl (next_up n) (ψ X n).toAddMonoidHom
    (ψ_surjective X n) (ψ_eq_zero_iff X n) z'
  rw [← LinearMap.map_smul]
  unfold contCohomologyAddEquiv
  rw [h, h]
  change ψ X n _ = c • ψ X n _
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  simp

/-- **Mathlib's continuous cohomology is the standard continuous cochain cohomology**, as
`k`-modules, in every degree: `Hⁿ_cont(G, X) ≅ continuousCohomology n X` for a compact group `G`
and a discrete `G`-module `X` (action map `G × X → X` jointly continuous). -/
def contCohomologyLinearEquiv (n : ℕ) :
    contCohomology k G X.V n ≃ₗ[k] continuousCohomology n X :=
  { contCohomologyAddEquiv X n with
    map_smul' := contCohomologyAddEquiv_map_smul X n }

end Homology

end ZInQ.Contrib.OneProof.Ms7E14
