import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohExt
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete

/-!
# Shapiro vanishing: `H^n(G, C(G, W)) = 0` for `n ≥ 1`

For a compact topological group `G` and a topological representation `W` with discrete underlying
module, the coinduced representation `W.coind₁ = C(G, W)` (action `(g • f)(t) = g • f(g⁻¹ t)`) has
vanishing continuous cohomology in every positive degree.

The proof is an explicit `G`-equivariant contracting homotopy on Mathlib's coinduced resolution of
`W.coind₁` (`TopRep.resolutionX`, with the inductive differential `d₀ = const`,
`d_{k+1} F = const F − d_k ∘ F`): `shapTau k : R_{k+1} → R_k` with

* `shapTau 0 F = (t ↦ F t t)`,
* `shapTau (k + 1) F = (x ↦ shapTau k (t ↦ F t x))`.

PROVED:

* `shapTau_const`: `shapTau k (const v) = v`;
* `shapTau_coind₁Map_d`: `shapTau (m + 1) (d_m ∘ H) = d_m (shapTau m H)`;
* `shapTau_d_add_d_shapTau`: `shapTau (m + 1) (d_{m+1} F) + d_m (shapTau m F) = F`;
* `shapTau_ρ`: `shapTau` is `G`-equivariant;
* **`subsingleton_continuousCohomology_coind₁`**: `H^{n+1}(G, W.coind₁) = 0`.

Local instances: `discreteTopology_coind₁V` (the compact-open topology on `C(G, W)` is discrete).
-/

noncomputable section

universe u

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

section Shapiro

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Swapping the two variables of a continuous map `G → C(G, A)`. -/
def shapFlip {A : Type*} [TopologicalSpace A] (F : C(G, C(G, A))) : C(G, C(G, A)) :=
  ((ContinuousMap.uncurry F).comp ⟨Prod.swap, continuous_swap⟩).curry

@[simp]
theorem shapFlip_apply {A : Type*} [TopologicalSpace A] (F : C(G, C(G, A))) (x t : G) :
    shapFlip F x t = F t x := rfl

variable (W : TopRep.{u} ℤ G) [DiscreteTopology W.V]

/-- `C(G, W)` is discrete (local instance). -/
local instance discreteTopology_coind₁V : DiscreteTopology W.coind₁.V :=
  inferInstanceAs (DiscreteTopology C(G, W.V))

/-- **The contracting homotopy** `shapTau k : R_{k+1}(W.coind₁) → R_k(W.coind₁)`. -/
def shapTau : (k : ℕ) →
    (TopRep.resolutionX W.coind₁ (k + 1)).V →+ (TopRep.resolutionX W.coind₁ k).V
  | 0 =>
    { toFun := fun F =>
        (⟨fun t => (F : C(G, C(G, W.V))) t t,
          continuous_eval.comp
            ((F : C(G, C(G, W.V))).continuous.prodMk continuous_id)⟩ : C(G, W.V))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | k + 1 =>
    { toFun := fun F =>
        (⟨fun x => shapTau k (shapFlip (F : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x),
          continuous_of_discreteTopology.comp (shapFlip _).continuous⟩ :
            C(G, (TopRep.resolutionX W.coind₁ k).V))
      map_zero' := by
        ext x
        exact map_zero (shapTau k)
      map_add' := fun F F' => by
        ext x
        exact map_add (shapTau k) (shapFlip (F : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x)
          (shapFlip (F' : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x) }

theorem shapTau_zero_apply (F : (TopRep.resolutionX W.coind₁ 1).V) (t : G) :
    (shapTau W 0 F : C(G, W.V)) t = (F : C(G, C(G, W.V))) t t := rfl

theorem shapTau_succ_apply (k : ℕ) (F : (TopRep.resolutionX W.coind₁ (k + 2)).V) (x : G) :
    (shapTau W (k + 1) F : C(G, (TopRep.resolutionX W.coind₁ k).V)) x =
      shapTau W k (shapFlip (F : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x) := rfl

/-- `shapTau k (const v) = v`. -/
theorem shapTau_const : ∀ (k : ℕ) (v : (TopRep.resolutionX W.coind₁ k).V),
    shapTau W k (ContinuousMap.const G v) = v
  | 0, _ => rfl
  | k + 1, v => by
    ext x
    rw [shapTau_succ_apply]
    have h : shapFlip (ContinuousMap.const G v : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x =
        ContinuousMap.const G ((v : C(G, (TopRep.resolutionX W.coind₁ k).V)) x) := by
      ext t
      rfl
    rw [h]
    exact shapTau_const k _

omit [CompactSpace G] in
/-- The degree-zero differential is `const`. -/
theorem d_zero_hom_apply (X : TopRep.{u} ℤ G) (v : X.V) :
    (TopRep.d X 0).hom v = ContinuousMap.const G v := rfl

omit [CompactSpace G] in
/-- The differential in degree `n + 1`: `(d F)(x) = F − d_n (F x)`. -/
theorem d_succ_hom_apply (X : TopRep.{u} ℤ G) (n : ℕ) (F : (TopRep.resolutionX X (n + 1)).V)
    (x : G) :
    ((TopRep.d X (n + 1)).hom F : C(G, (TopRep.resolutionX X (n + 1)).V)) x =
      F - (TopRep.d X n).hom ((F : C(G, (TopRep.resolutionX X n).V)) x) := rfl

omit [CompactSpace G] in
theorem coind₁Functor_map_hom_apply (X : TopRep.{u} ℤ G) (n : ℕ)
    (H : (TopRep.resolutionX X (n + 1)).V) (t : G) :
    (((TopRep.coind₁Functor ℤ G).map (TopRep.d X n)).hom H :
        C(G, (TopRep.resolutionX X (n + 1)).V)) t =
      (TopRep.d X n).hom ((H : C(G, (TopRep.resolutionX X n).V)) t) := rfl

/-- `shapTau` commutes with the differential applied pointwise. -/
theorem shapTau_coind₁Map_d : ∀ (m : ℕ) (H : (TopRep.resolutionX W.coind₁ (m + 1)).V),
    shapTau W (m + 1) (((TopRep.coind₁Functor ℤ G).map (TopRep.d W.coind₁ m)).hom H) =
      (TopRep.d W.coind₁ m).hom (shapTau W m H)
  | 0, H => by
    ext x t
    rfl
  | m + 1, H => by
    ext y
    rw [shapTau_succ_apply, d_succ_hom_apply]
    have h1 : shapFlip ((((TopRep.coind₁Functor ℤ G).map (TopRep.d W.coind₁ (m + 1))).hom H :
        (TopRep.resolutionX W.coind₁ (m + 3)).V) :
          C(G, C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V))) y =
        H - ((TopRep.coind₁Functor ℤ G).map (TopRep.d W.coind₁ m)).hom
            (shapFlip (H : C(G, C(G, (TopRep.resolutionX W.coind₁ m).V))) y) := by
      ext t
      rfl
    rw [h1, map_sub, shapTau_coind₁Map_d m]
    rfl

/-- **The homotopy identity** `shapTau (m + 1) (d_{m+1} F) + d_m (shapTau m F) = F`. -/
theorem shapTau_d_add_d_shapTau :
    ∀ (m : ℕ) (F : (TopRep.resolutionX W.coind₁ (m + 1)).V),
    shapTau W (m + 1) ((TopRep.d W.coind₁ (m + 1)).hom F) +
      (TopRep.d W.coind₁ m).hom (shapTau W m F) = F
  | 0, F => by
    ext x s
    change ((F : C(G, C(G, W.V))) x s - (F : C(G, C(G, W.V))) s s) +
      (F : C(G, C(G, W.V))) s s = (F : C(G, C(G, W.V))) x s
    exact sub_add_cancel _ _
  | m + 1, F => by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousMap.add_apply, shapTau_succ_apply, d_succ_hom_apply]
    have h1 : shapFlip (((TopRep.d W.coind₁ (m + 2)).hom F :
        (TopRep.resolutionX W.coind₁ (m + 3)).V) :
          C(G, C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V))) x =
        ContinuousMap.const G ((F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) x) - F +
          ((TopRep.coind₁Functor ℤ G).map (TopRep.d W.coind₁ m)).hom
            (shapFlip (F : C(G, C(G, (TopRep.resolutionX W.coind₁ m).V))) x) := by
      refine ContinuousMap.ext fun t => ?_
      change (F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) x -
          ((F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) t -
            (TopRep.d W.coind₁ m).hom
              (((F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) t :
                C(G, (TopRep.resolutionX W.coind₁ m).V)) x)) =
        (F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) x -
          (F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) t +
          (TopRep.d W.coind₁ m).hom
              (((F : C(G, (TopRep.resolutionX W.coind₁ (m + 1)).V)) t :
                C(G, (TopRep.resolutionX W.coind₁ m).V)) x)
      abel
    rw [h1, map_add, map_sub, shapTau_const, shapTau_coind₁Map_d W m, shapTau_succ_apply]
    abel

/-- **`shapTau` is `G`-equivariant.** -/
theorem shapTau_ρ : ∀ (k : ℕ) (g : G) (F : (TopRep.resolutionX W.coind₁ (k + 1)).V),
    shapTau W k ((TopRep.resolutionX W.coind₁ (k + 1)).ρ g F) =
      (TopRep.resolutionX W.coind₁ k).ρ g (shapTau W k F)
  | 0, g, F => by
    ext t
    rfl
  | k + 1, g, F => by
    refine ContinuousMap.ext fun x => ?_
    rw [shapTau_succ_apply]
    have h : shapFlip (((TopRep.resolutionX W.coind₁ (k + 2)).ρ g F :
        (TopRep.resolutionX W.coind₁ (k + 2)).V) :
          C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) x =
        (TopRep.resolutionX W.coind₁ (k + 1)).ρ g
          (shapFlip (F : C(G, C(G, (TopRep.resolutionX W.coind₁ k).V))) (g⁻¹ * x)) := by
      refine ContinuousMap.ext fun t => ?_
      rfl
    rw [h, shapTau_ρ k]
    rfl

/-- **Shapiro vanishing** (PROVED): for a compact group `G` and a discrete `W`, the coinduced
representation `W.coind₁` has `H^{n+1}_cts(G, W.coind₁) = 0`. -/
theorem subsingleton_continuousCohomology_coind₁ (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) W.coind₁) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : continuousCohomology (n + 1) W.coind₁, c = 0 by rw [h a, h b]
  intro c
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective _ _ c
  refine ((TopRep.homogeneousCochains W.coind₁).homologyπ_eq_zero_iff (n + 1)
    (m := n) (by simp)).2 ?_
  set F := (TopRep.homogeneousCochains W.coind₁).iCycles (n + 1) z with hF
  have hFinv : ∀ g : G, (TopRep.resolutionX W.coind₁ (n + 2)).ρ g F.1 = F.1 :=
    fun g => F.2 g
  have hdF : (TopRep.d W.coind₁ (n + 2)).hom F.1 = 0 := by
    have h := (TopRep.homogeneousCochains W.coind₁).d_iCycles_apply (n := n + 1) (n + 2) z
    have h2 := TopRep.homogeneousCochains.d_apply W.coind₁ (n + 1) F
    rw [← hF] at h
    rw [h] at h2
    exact h2.symm
  let w : (TopRep.homogeneousCochains W.coind₁).X n :=
    ⟨shapTau W (n + 1) F.1, fun g => (shapTau_ρ W (n + 1) g F.1).symm.trans
      (congrArg (shapTau W (n + 1)) (hFinv g))⟩
  refine ⟨w, (TopRep.homogeneousCochains W.coind₁).iCycles_injective (n + 1) ?_⟩
  rw [HomologicalComplex.iCycles_toCycles_apply, ← hF]
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  have h := shapTau_d_add_d_shapTau W (n + 1) F.1
  rw [hdF, map_zero, zero_add] at h
  exact h

end Shapiro

end ZInQ.Manuscript.RC.Even.AppE
