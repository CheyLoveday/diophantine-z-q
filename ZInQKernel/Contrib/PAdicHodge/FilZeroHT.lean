import ZInQKernel.Contrib.PAdicHodge.HodgeTateHom
import ZInQKernel.Contrib.PAdicHodge.DeRhamFil

/-!
# `dim Fil⁰ D_dR(V)` from the Hodge–Tate data in `Hom` form

For a finite-dimensional de Rham representation `V` of `G_K` and a family
`φ : Fin (dim V) → Hom_{ℚ_p}(V, ℂ_p)` with `φ k ∈ homHT V (deg k)`, `K`-independent inside each
degree:

* `Xinv V j = (ℂ_p(j) ⊗ V)^{G_K}`;
* `span_eq_top_of_HT`: the `φ k` span `Hom_{ℚ_p}(V, ℂ_p)` over `ℂ_p`;
* `finrank_Xinv_le`: `dim_{ℚ_p} (ℂ_p(j) ⊗ V)^{G_K} ≤ [K : ℚ_p] · #{k | deg k = -j}` (pairing with
  the `φ k`, Tate and Ax–Sen–Tate);
* `finrank_Fil_le_succ`: `dim Filʲ ≤ dim Filʲ⁺¹ + dim (ℂ_p(j) ⊗ V)^{G_K}` (`grD`, under `hgal`);
* **`finrank_Fil0_of_HT`**: if all degrees lie in `{0, 1}`, then `Fil¹ D_dR(V) = 0` and
  `dim_{ℚ_p} Fil⁰ D_dR(V) = [K : ℚ_p] · #{k | deg k = 0}`.

For `V₂(E)` over `ℚ₂` (`K = ⊥`), with one nonzero `φ` in each of the degrees `0` and `1`, this gives
`dim Fil⁰ D_dR(V₂ E) = 1`.

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

variable (V) in
/-- `(ℂ_p(j) ⊗ V)^{G_K}`. -/
def Xinv (j : ℤ) : Submodule ℚ_[p] (ℂ_[p] ⊗[ℚ_[p]] V) where
  carrier := {x | ∀ g, cpTensorAct V j g x = x}
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

theorem kToCp_injective :
    Function.Injective (fun k : K => ((k : PadicAlgCl p) : ℂ_[p])) := fun _ _ h =>
  Subtype.ext (UniformSpace.Completion.coe_injective (PadicAlgCl p) h)

/-- **The `φ k` span `Hom_{ℚ_p}(V, ℂ_p)` over `ℂ_p`** (PROVED: they are `ℂ_p`-independent and
`dim V` many). -/
theorem span_eq_top_of_HT [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]
    (deg : Fin (Module.finrank ℚ_[p] V) → ℤ) (φ : Fin (Module.finrank ℚ_[p] V) → V →ₗ[ℚ_[p]] ℂ_[p])
    (hφ : ∀ k, φ k ∈ homHT V (deg k))
    (hd : ∀ (s : Finset (Fin (Module.finrank ℚ_[p] V))) (c : Fin (Module.finrank ℚ_[p] V) → K),
      (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
        ∑ j ∈ s, ((c j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 → ∀ j ∈ s, c j = 0) :
    Submodule.span ℂ_[p] (Set.range φ) = ⊤ := by
  let bV := Module.finBasis ℚ_[p] V
  let e : (Fin (Module.finrank ℚ_[p] V) → ℂ_[p]) ≃ₗ[ℂ_[p]] (V →ₗ[ℚ_[p]] ℂ_[p]) := bV.constr ℂ_[p]
  have hfd : FiniteDimensional ℂ_[p] (V →ₗ[ℚ_[p]] ℂ_[p]) := e.finiteDimensional
  have hrank : Module.finrank ℂ_[p] (V →ₗ[ℚ_[p]] ℂ_[p]) = Module.finrank ℚ_[p] V := by
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact (linearIndependent_hom_of_twists deg φ hφ hd).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, hrank])

/-- **`dim_{ℚ_p} (ℂ_p(j) ⊗ V)^{G_K} ≤ [K : ℚ_p] · #{k | deg k = -j}`** (PROVED). -/
theorem finrank_Xinv_le [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] {n : ℕ}
    (deg : Fin n → ℤ) (φ : Fin n → V →ₗ[ℚ_[p]] ℂ_[p]) (hφ : ∀ k, φ k ∈ homHT V (deg k))
    (hspan : Submodule.span ℂ_[p] (Set.range φ) = ⊤) (j : ℤ) :
    Module.Finite ℚ_[p] (Xinv V j) ∧ Module.finrank ℚ_[p] (Xinv V j) ≤
      Module.finrank ℚ_[p] K * Fintype.card {k : Fin n // deg k = -j} := by
  classical
  have hex : ∀ (x : Xinv V j) (k : {k : Fin n // deg k = -j}),
      ∃ y : K, ((y : PadicAlgCl p) : ℂ_[p]) = evalPair (φ k) (x : ℂ_[p] ⊗[ℚ_[p]] V) :=
    fun x k => exists_evalPair_eq (by have h := hφ k.1; rwa [k.2] at h) x.2
  choose Ψ hΨ using hex
  let Ψl : Xinv V j →ₗ[ℚ_[p]] ({k : Fin n // deg k = -j} → K) :=
    { toFun := Ψ
      map_add' := fun x y => funext fun k => kToCp_injective (by
        change ((Ψ (x + y) k : PadicAlgCl p) : ℂ_[p]) = ((Ψ x k + Ψ y k : K) : PadicAlgCl p)
        rw [hΨ, IntermediateField.coe_add, UniformSpace.Completion.coe_add, hΨ, hΨ,
          Submodule.coe_add, map_add])
      map_smul' := fun c x => funext fun k => kToCp_injective (by
        change ((Ψ (c • x) k : PadicAlgCl p) : ℂ_[p]) = ((c • Ψ x k : K) : PadicAlgCl p)
        rw [hΨ, IntermediateField.coe_smul, PadicComplex.coe_eq,
          show (algebraMap (PadicAlgCl p) ℂ_[p]) (c • ((Ψ x k : K) : PadicAlgCl p)) =
            c • algebraMap (PadicAlgCl p) ℂ_[p] ((Ψ x k : K) : PadicAlgCl p) by
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def],
          ← PadicComplex.coe_eq, hΨ, Submodule.coe_smul, map_smul]) }
  have hinj : Function.Injective Ψl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    refine eq_zero_of_evalPair φ hspan _ fun k => ?_
    by_cases hk : deg k = -j
    · have h1 := hΨ x ⟨k, hk⟩
      have h2 := congrFun hx ⟨k, hk⟩
      change Ψ x ⟨k, hk⟩ = 0 at h2
      rw [← h1, h2]
      rfl
    · exact evalPair_eq_zero_of_ne (hφ k) x.2 (fun h => hk (by omega))
  have hfin : Module.Finite ℚ_[p] ({k : Fin n // deg k = -j} → K) := inferInstance
  refine ⟨Module.Finite.of_injective Ψl hinj, ?_⟩
  calc Module.finrank ℚ_[p] (Xinv V j)
      ≤ Module.finrank ℚ_[p] ({k : Fin n // deg k = -j} → K) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank ℚ_[p] K * Fintype.card {k : Fin n // deg k = -j} := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]


/-- `Filⁱ D_dR(V)` is finite-dimensional (PROVED, from `finrank_DdR_le`). -/
theorem Fil_finite [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V]
    (i : ℤ) : Module.Finite ℚ_[p] (Fil V i) := by
  have : Module.Finite ℚ_[p] (DdR V) := (finrank_DdR_le hK (V := V)).1
  exact @FiniteDimensional.finiteDimensional_submodule ℚ_[p] (DdR V) _ _ _ this (Fil V i)

/-- **`dim Filʲ ≤ dim Filʲ⁺¹ + dim (ℂ_p(j) ⊗ V)^{G_K}`** (PROVED, from `grD` under `hgal`). -/
theorem finrank_Fil_le_succ [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) (hgal : TGalois p)
    [FiniteDimensional ℚ_[p] V] (hX : ∀ j, Module.Finite ℚ_[p] (Xinv V j)) (j : ℤ) :
    Module.finrank ℚ_[p] (Fil V j) ≤
      Module.finrank ℚ_[p] (Fil V (j + 1)) + Module.finrank ℚ_[p] (Xinv V j) := by
  have hfj := Fil_finite hK (V := V) j
  have hfj1 := Fil_finite hK (V := V) (j + 1)
  have hX' := hX j
  let f : Fil V j →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] V := grD j
  have hrn := @LinearMap.finrank_range_add_finrank_ker ℚ_[p] (Fil V j) _ _ _
    (@Submodule.addCommGroup ℚ_[p] (DdR V) _ (Submodule.addCommGroup _) _ (Fil V j)) _
    (ℂ_[p] ⊗[ℚ_[p]] V) _ _ hfj f
  have hrange : Module.finrank ℚ_[p] (LinearMap.range f) ≤ Module.finrank ℚ_[p] (Xinv V j) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩ g
    exact cpTensorAct_grD hgal j g x
  let ι : LinearMap.ker f →ₗ[ℚ_[p]] Fil V (j + 1) :=
    LinearMap.codRestrict (Fil V (j + 1)) ((Fil V j).subtype ∘ₗ (LinearMap.ker f).subtype)
      (fun x => (grD_eq_zero_iff j (x : Fil V j)).mp x.2)
  have hι : Function.Injective ι := by
    intro x y hxy
    have h := congrArg (fun z : Fil V (j + 1) => (z : DdR V)) hxy
    exact (LinearMap.ker f).injective_subtype ((Fil V j).injective_subtype h)
  have hker : Module.finrank ℚ_[p] (LinearMap.ker f) ≤ Module.finrank ℚ_[p] (Fil V (j + 1)) :=
    LinearMap.finrank_le_finrank_of_injective hι
  omega


/-- `Filʲ ⊆ Filⁱ` gives `dim Filʲ ≤ dim Filⁱ` (PROVED). -/
theorem finrank_Fil_anti [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    [FiniteDimensional ℚ_[p] V] {i j : ℤ} (hij : i ≤ j) :
    Module.finrank ℚ_[p] (Fil V j) ≤ Module.finrank ℚ_[p] (Fil V i) := by
  have := Fil_finite hK (V := V) i
  exact Submodule.finrank_mono (Fil_antitone V hij)

/-- **`Fil¹ D_dR(V) = 0` and `dim_{ℚ_p} Fil⁰ D_dR(V) = [K : ℚ_p] · #{k | deg k = 0}`** for a de Rham
`V` with Hodge–Tate data in degrees `{0, 1}` (PROVED from `hK` (`B_dR^{G_K} = K`), `hgal`
(`σ t = χ(σ) t`), de Rhamness, and the family `φ`). -/
theorem finrank_Fil0_of_HT [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) (hgal : TGalois p)
    [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V)
    (deg : Fin (Module.finrank ℚ_[p] V) → ℤ) (φ : Fin (Module.finrank ℚ_[p] V) → V →ₗ[ℚ_[p]] ℂ_[p])
    (hφ : ∀ k, φ k ∈ homHT V (deg k))
    (hd : ∀ (s : Finset (Fin (Module.finrank ℚ_[p] V))) (c : Fin (Module.finrank ℚ_[p] V) → K),
      (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
        ∑ j ∈ s, ((c j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 → ∀ j ∈ s, c j = 0)
    (hdeg : ∀ k, deg k = 0 ∨ deg k = 1) :
    Fil V 1 = ⊥ ∧ Module.finrank ℚ_[p] (Fil V 0) =
      Module.finrank ℚ_[p] K * Fintype.card {k // deg k = 0} := by
  classical
  have hspan := span_eq_top_of_HT deg φ hφ hd
  have hX := fun j => (finrank_Xinv_le deg φ hφ hspan j).1
  have hXle := fun j => (finrank_Xinv_le deg φ hφ hspan j).2
  have hstep := finrank_Fil_le_succ hK hgal hX
  have hX0 : ∀ j : ℤ, j ≠ 0 → j ≠ -1 → Module.finrank ℚ_[p] (Xinv V j) = 0 := by
    intro j hj0 hj1
    have hc : Fintype.card {k // deg k = -j} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun k => ?_⟩
      rcases hdeg k.1 with h | h <;> have := k.2 <;> omega
    have := hXle j
    rw [hc, mul_zero] at this
    omega
  -- `Fil¹ = 0`
  obtain ⟨N, hN⟩ := exists_Fil_eq_bot hK (V := V) (filBSeparated_proof p)
  have hup : ∀ t : ℕ, Module.finrank ℚ_[p] (Fil V 1) ≤ Module.finrank ℚ_[p] (Fil V (1 + t)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := hstep (1 + t)
      rw [hX0 (1 + t) (by omega) (by omega), add_zero] at h
      exact ih.trans (h.trans (congrArg (fun i : ℤ => Module.finrank ℚ_[p] (Fil V i))
        (by push_cast; ring)).le)
  have hfin1 := Fil_finite hK (V := V) 1
  have hz1 : Module.finrank ℚ_[p] (Fil V 1) = 0 := by
    have h1 := hup N
    have h2 := finrank_Fil_anti hK (V := V) (i := (N : ℤ)) (j := 1 + N) (by omega)
    rw [hN, finrank_bot] at h2
    omega
  have hbot : Fil V 1 = ⊥ :=
    (@Submodule.finrank_eq_zero ℚ_[p] (DdR V) _ (Submodule.addCommGroup _) _ _ _ _ (Fil V 1)
      hfin1).mp hz1
  refine ⟨hbot, le_antisymm ?_ ?_⟩
  · -- upper bound
    have h := hstep 0
    have hx := hXle 0
    rw [zero_add, hz1, zero_add] at h
    rw [neg_zero] at hx
    exact h.trans hx
  · -- lower bound
    obtain ⟨M, hM⟩ := exists_Fil_eq_top hK (V := V) (filBExhaustive_proof p)
    have hdown : ∀ t : ℕ, Module.finrank ℚ_[p] (Fil V (-1 - t)) ≤
        Module.finrank ℚ_[p] (Fil V (-1)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h := hstep (-1 - (t + 1 : ℕ))
        rw [hX0 _ (by omega) (by omega), add_zero] at h
        exact h.trans ((congrArg (fun i : ℤ => Module.finrank ℚ_[p] (Fil V i))
          (by push_cast; ring)).le.trans ih)
    have htop : Module.finrank ℚ_[p] (Fil V (-(M : ℤ))) =
        Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V := by
      rw [hM, finrank_top]
      exact hV
    have h1 : Module.finrank ℚ_[p] (Fil V (-(M : ℤ))) ≤ Module.finrank ℚ_[p] (Fil V (-1)) :=
      (finrank_Fil_anti hK (V := V) (i := -1 - (M : ℤ)) (j := -(M : ℤ)) (by omega)).trans
        (hdown M)
    have h2 := hstep (-1)
    have hx := hXle (-1)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h2
    have hcard1 : Fintype.card {k // deg k = -(-1 : ℤ)} = Fintype.card {k // deg k = 1} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun k => by rw [neg_neg])
    have hsplit : Fintype.card {k // deg k = 0} + Fintype.card {k // deg k = 1} =
        Module.finrank ℚ_[p] V := by
      have h3 : Fintype.card {k // deg k = 1} = Fintype.card {k // ¬ deg k = 0} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun k => by
          rcases hdeg k with h | h <;> simp [h])
      rw [h3, Fintype.card_subtype_compl, Fintype.card_fin]
      have := Fintype.card_subtype_le (fun k : Fin (Module.finrank ℚ_[p] V) => deg k = 0)
      rw [Fintype.card_fin] at this
      omega
    rw [hcard1] at hx
    have hmul : Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V =
        Module.finrank ℚ_[p] K * Fintype.card {k // deg k = 0} +
          Module.finrank ℚ_[p] K * Fintype.card {k // deg k = 1} := by
      rw [← mul_add, hsplit]
    omega


/-- **The `V₂(E)` case**: a two-dimensional de Rham `V` with nonzero `φ₀ ∈ homHT V 0` and
`φ₁ ∈ homHT V 1` has `Fil¹ D_dR(V) = 0` and `dim_{ℚ_p} Fil⁰ D_dR(V) = [K : ℚ_p]` (PROVED). -/
theorem finrank_Fil0_of_HT_two [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) (hgal : TGalois p)
    [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (hdim : Module.finrank ℚ_[p] V = 2)
    {φ₀ φ₁ : V →ₗ[ℚ_[p]] ℂ_[p]} (h₀ : φ₀ ∈ homHT V 0) (h₁ : φ₁ ∈ homHT V 1) (hφ₀ : φ₀ ≠ 0)
    (hφ₁ : φ₁ ≠ 0) :
    Fil V 1 = ⊥ ∧ Module.finrank ℚ_[p] (Fil V 0) = Module.finrank ℚ_[p] K := by
  classical
  let e := finCongr hdim
  let deg : Fin (Module.finrank ℚ_[p] V) → ℤ := fun k => if e k = 0 then 0 else 1
  let φ : Fin (Module.finrank ℚ_[p] V) → V →ₗ[ℚ_[p]] ℂ_[p] := fun k => if e k = 0 then φ₀ else φ₁
  have hφ : ∀ k, φ k ∈ homHT V (deg k) := fun k => by
    by_cases hk : e k = 0
    · simp only [φ, deg, hk, ↓reduceIte]; exact h₀
    · simp only [φ, deg, hk, ↓reduceIte]; exact h₁
  have hne : ∀ k, φ k ≠ 0 := fun k => by
    by_cases hk : e k = 0
    · simp only [φ, hk, ↓reduceIte]; exact hφ₀
    · simp only [φ, hk, ↓reduceIte]; exact hφ₁
  have hinj : ∀ k k', deg k = deg k' → k = k' := by
    intro k k' h
    apply e.injective
    have h2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := fun m => by
      rcases m with ⟨m, hm⟩
      interval_cases m <;> simp
    rcases h2 (e k) with h3 | h3 <;> rcases h2 (e k') with h4 | h4
    · rw [h3, h4]
    · simp [deg, h3, h4] at h
    · simp [deg, h3, h4] at h
    · rw [h3, h4]
  have hd : ∀ (s : Finset (Fin (Module.finrank ℚ_[p] V))) (c : Fin (Module.finrank ℚ_[p] V) → K),
      (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
        ∑ j ∈ s, ((c j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 → ∀ j ∈ s, c j = 0 := by
    intro s c hs hsum j hj
    have hsing : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun j' hj' => hinj j' j (hs j' hj' j hj)⟩
    rw [hsing, Finset.sum_singleton] at hsum
    rcases smul_eq_zero.mp hsum with h | h
    · exact kToCp_injective (h.trans (by simp))
    · exact absurd h (hne j)
  have hdeg : ∀ k, deg k = 0 ∨ deg k = 1 := fun k => by
    by_cases hk : e k = 0 <;> simp [deg, hk]
  obtain ⟨hbot, hfin⟩ := finrank_Fil0_of_HT hK hgal hV deg φ hφ hd hdeg
  refine ⟨hbot, hfin.trans ?_⟩
  have hc : Fintype.card {k // deg k = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨e.symm 0, by simp [deg]⟩, fun k => Subtype.ext ?_⟩
    have := k.2
    by_cases hk : e k.1 = 0
    · exact (e.symm_apply_apply k.1).symm.trans (by rw [hk])
    · simp [deg, hk] at this
  rw [hc, mul_one]

end ZInQ.Contrib.PAdicHodge
