import ZInQKernel.Contrib.PAdicHodge.HodgeTate

/-!
# Hodge–Tate spaces in `Hom` form, and the pairing with `(ℂ_p(j) ⊗ V)^{G_K}`

* `homHT V i`: the `G_K`-equivariant `ℚ_p`-linear maps `V → ℂ_p(i)`,
  `{φ | φ(g v) = χ(g)ⁱ g(φ v)}` (Fontaine's `Hom_{ℤ_p[G]}(T_p, ℂ(i))`, main's `htSpaceOver` shape);
* `linearIndependent_hom_of_twists`: elements of the `homHT V i` with no `K`-linear relations
  inside each degree are `ℂ_p`-linearly independent in `Hom_{ℚ_p}(V, ℂ_p)` (Tate's theorems);
* `evalPair φ : ℂ_p ⊗ V →ₗ[ℚ_p] ℂ_p`, `c ⊗ v ↦ c φ(v)`, with `evalPair_cpTensorAct`: for
  `φ ∈ homHT V i`, pairing intertwines `cpTensorAct j` with the twist `i + j`; hence for
  invariant `x`, `evalPair φ x ∈ ℂ_p(i+j)^{G_K}` (`evalPair_eq_zero_of_ne`, `exists_evalPair_eq`);
* `eq_zero_of_evalPair`: `x ∈ ℂ_p ⊗ V` is `0` if `evalPair φ x = 0` for all `φ` in a family that
  spans `Hom_{ℚ_p}(V, ℂ_p)` over `ℂ_p`.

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
/-- **`Hom_{G_K}(V, ℂ_p(i))`**: `{φ : V →ₗ[ℚ_p] ℂ_p | φ(g v) = χ(g)ⁱ g(φ v)}`. -/
def homHT (i : ℤ) : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] ℂ_[p]) where
  carrier := {φ | ∀ (g : GK p K) (v : V), φ (V.ρ g v) = cycPow p g i • cpAct p g (φ v)}
  add_mem' {φ ψ} hφ hψ g v := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ, hψ, map_add, smul_add]
  zero_mem' g v := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  smul_mem' c φ hφ g v := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ, Algebra.smul_def c (φ v), map_mul,
      cpAct_algebraMap, ← Algebra.smul_def, smul_comm]

theorem mem_homHT {i : ℤ} {φ : V →ₗ[ℚ_[p]] ℂ_[p]} :
    φ ∈ homHT V i ↔ ∀ (g : GK p K) (v : V), φ (V.ρ g v) = cycPow p g i • cpAct p g (φ v) :=
  Iff.rfl

theorem rho_inv_apply (g : GK p K) (v : V) : V.ρ g (V.ρ g⁻¹ v) = v :=
  Representation.self_inv_apply V.ρ.toRepresentation g v

/-- **Hodge–Tate independence, `Hom` form** (PROVED from Tate's theorems): elements
`φⱼ ∈ homHT V (deg j)` with no `K`-linear relations inside each degree are `ℂ_p`-linearly
independent in `Hom_{ℚ_p}(V, ℂ_p)`. -/
theorem linearIndependent_hom_of_twists [FiniteDimensional ℚ_[p] K] {ι : Type*} (deg : ι → ℤ)
    (φ : ι → V →ₗ[ℚ_[p]] ℂ_[p]) (hφ : ∀ j, φ j ∈ homHT V (deg j))
    (hd : ∀ (s : Finset ι) (k : ι → K), (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
      ∑ j ∈ s, ((k j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 → ∀ j ∈ s, k j = 0) :
    LinearIndependent ℂ_[p] φ := by
  classical
  rw [linearIndependent_iff']
  suffices H : ∀ (n : ℕ) (s : Finset ι), s.card ≤ n → ∀ c : ι → ℂ_[p],
      ∑ j ∈ s, c j • φ j = 0 → ∀ j ∈ s, c j = 0 from
    fun s c hc => H _ s le_rfl c hc
  intro n
  induction n with
  | zero =>
    intro s hs c _ j hj
    rw [Nat.le_zero, Finset.card_eq_zero] at hs
    subst hs
    exact absurd hj (Finset.notMem_empty j)
  | succ n ih =>
    intro s hs c hc j₀ hj₀
    by_contra hne
    set c' : ι → ℂ_[p] := fun j => (c j₀)⁻¹ * c j with hc'
    have hc'0 : ∑ j ∈ s, c' j • φ j = 0 := by
      simp only [hc', mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have hc'1 : c' j₀ = 1 := inv_mul_cancel₀ hne
    have hinv : ∀ g : GK p K, ∀ j ∈ s,
        cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) = c' j := by
      intro g
      have h1 : ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j)) •
          φ j = 0 := by
        ext v
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        have hv := congrArg (fun ψ : V →ₗ[ℚ_[p]] ℂ_[p] => ψ (V.ρ g⁻¹ v)) hc'0
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hv
        have hv' := congrArg (fun z => cycPow p (g : GQp p) (deg j₀) • cpAct p (g : GQp p) z) hv
        simp only [map_sum, map_zero, smul_zero, Finset.smul_sum] at hv'
        rw [← hv']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hφv := (hφ j) g (V.ρ g⁻¹ v)
        rw [rho_inv_apply] at hφv
        rw [LinearMap.smul_apply, hφv, smul_eq_mul, smul_eq_mul, map_mul]
        rw [show deg j₀ = (deg j₀ - deg j) + deg j by ring, cycPow_add]
        simp only [Algebra.smul_def, map_mul, hc']
        ring_nf
      have hσ : ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) -
          c' j) • φ j = 0 := by
        calc ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) -
              c' j) • φ j
            = ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j)) •
                φ j - ∑ j ∈ s, c' j • φ j := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => sub_smul _ _ _
          _ = 0 := by rw [h1, hc'0, sub_zero]
      have hz : (cycPow p (g : GQp p) (deg j₀ - deg j₀) • cpAct p (g : GQp p) (c' j₀) -
          c' j₀) • φ j₀ = 0 := by
        rw [hc'1, map_one, sub_self, cycPow, zpow_zero]
        simp
      rw [← Finset.sum_erase s hz] at hσ
      have hcard : (s.erase j₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hj₀]
        omega
      have h2 := ih (s.erase j₀) hcard _ hσ
      intro j hj
      by_cases hjj : j = j₀
      · subst hjj
        rw [hc'1, map_one, sub_self, cycPow, zpow_zero]
        simp
      · exact sub_eq_zero.mp (h2 j (Finset.mem_erase.mpr ⟨hjj, hj⟩))
    have hzero : ∀ j ∈ s, deg j ≠ deg j₀ → c' j = 0 := fun j hj hdeg =>
      ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof p K (deg j₀ - deg j)
        (sub_ne_zero.mpr (Ne.symm hdeg)) (c' j) fun σ hσ => hinv ⟨σ, hσ⟩ j hj
    have hK : ∀ j ∈ s, deg j = deg j₀ → ∃ k : K, ((k : PadicAlgCl p) : ℂ_[p]) = c' j := by
      intro j hj hdeg
      obtain ⟨y, hy⟩ := ZInQ.Contrib.CloudB3W11.axSenTate_proof p K (c' j) fun σ hσ => by
        have := hinv ⟨σ, hσ⟩ j hj
        rwa [hdeg, sub_self, cycPow, zpow_zero, Units.val_one, PadicInt.coe_one, one_smul]
          at this
      exact ⟨y, hy.symm⟩
    choose! k hk using hK
    set s' := s.filter fun j => deg j = deg j₀
    have hsum : ∑ j ∈ s', ((k j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 := by
      rw [← hc'0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs with h
      · rw [hk j hj h]
      · rw [hzero j hj h, zero_smul]
    have hk0 := hd s' k (fun j hj j' hj' => by
      rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]) hsum j₀
      (Finset.mem_filter.mpr ⟨hj₀, rfl⟩)
    have h01 : (0 : ℂ_[p]) = 1 := by
      rw [← hc'1, ← hk j₀ hj₀ rfl, hk0]
      simp
    exact zero_ne_one h01


/-- The pairing `ℂ_p ⊗ V → ℂ_p`, `c ⊗ v ↦ c · φ(v)`. -/
def evalPair (φ : V →ₗ[ℚ_[p]] ℂ_[p]) : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] ℂ_[p] :=
  TensorProduct.lift (LinearMap.mk₂ ℚ_[p] (fun c v => c * φ v)
    (fun c c' v => add_mul c c' (φ v))
    (fun a c v => by rw [smul_mul_assoc])
    (fun c v v' => by rw [map_add, mul_add])
    (fun a c v => by rw [map_smul, mul_smul_comm]))

theorem evalPair_tmul (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (c : ℂ_[p]) (v : V) :
    evalPair φ (c ⊗ₜ v) = c * φ v :=
  rfl

/-- `evalPair` is `ℂ_p`-linear in `φ` (PROVED). -/
theorem evalPair_smul (a : ℂ_[p]) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (x : ℂ_[p] ⊗[ℚ_[p]] V) :
    evalPair (a • φ) x = a * evalPair φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rw [evalPair_tmul, evalPair_tmul, LinearMap.smul_apply, smul_eq_mul]; ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem evalPair_zero : evalPair (0 : V →ₗ[ℚ_[p]] ℂ_[p]) = 0 := by
  ext c v
  change c * (0 : V →ₗ[ℚ_[p]] ℂ_[p]) v = 0
  rw [LinearMap.zero_apply, mul_zero]

theorem evalPair_add (φ ψ : V →ₗ[ℚ_[p]] ℂ_[p]) (x : ℂ_[p] ⊗[ℚ_[p]] V) :
    evalPair (φ + ψ) x = evalPair φ x + evalPair ψ x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rw [evalPair_tmul, evalPair_tmul, evalPair_tmul, LinearMap.add_apply, mul_add]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ring

/-- **Pairing is equivariant**: for `φ ∈ homHT V i`,
`evalPair φ (cpTensorAct j g y) = χ(g)^{i+j} g(evalPair φ y)` (PROVED). -/
theorem evalPair_cpTensorAct {i : ℤ} {φ : V →ₗ[ℚ_[p]] ℂ_[p]} (hφ : φ ∈ homHT V i) (j : ℤ)
    (g : GK p K) (y : ℂ_[p] ⊗[ℚ_[p]] V) :
    evalPair φ (cpTensorAct V j g y) = cpTwist (i + j) (g : GQp p) (evalPair φ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c v =>
    change evalPair φ (cpTwist j (g : GQp p) c ⊗ₜ V.ρ g v) = _
    rw [evalPair_tmul, evalPair_tmul, hφ g v, cpTwist_apply, cpTwist_apply, add_comm i j,
      cycPow_add]
    simp only [Algebra.smul_def, map_mul]
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, map_add (evalPair φ) x y]

/-- For invariant `x ∈ (ℂ_p(j) ⊗ V)^{G_K}` and `φ ∈ homHT V i` with `i + j ≠ 0`, the pairing
vanishes (PROVED: Tate's `ℂ_p(i+j)^{G_K} = 0`). -/
theorem evalPair_eq_zero_of_ne [FiniteDimensional ℚ_[p] K] {i j : ℤ} {φ : V →ₗ[ℚ_[p]] ℂ_[p]}
    (hφ : φ ∈ homHT V i) {x : ℂ_[p] ⊗[ℚ_[p]] V} (hx : ∀ g, cpTensorAct V j g x = x)
    (hij : i + j ≠ 0) : evalPair φ x = 0 :=
  ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof p K (i + j) hij _ fun σ hσ => by
    have h := evalPair_cpTensorAct hφ j ⟨σ, hσ⟩ x
    rw [hx] at h
    exact h.symm

/-- For invariant `x ∈ (ℂ_p(j) ⊗ V)^{G_K}` and `φ ∈ homHT V (-j)`, the pairing lies in `K`
(PROVED: Ax–Sen–Tate). -/
theorem exists_evalPair_eq [FiniteDimensional ℚ_[p] K] {j : ℤ} {φ : V →ₗ[ℚ_[p]] ℂ_[p]}
    (hφ : φ ∈ homHT V (-j)) {x : ℂ_[p] ⊗[ℚ_[p]] V} (hx : ∀ g, cpTensorAct V j g x = x) :
    ∃ k : K, ((k : PadicAlgCl p) : ℂ_[p]) = evalPair φ x := by
  obtain ⟨y, hy⟩ := ZInQ.Contrib.CloudB3W11.axSenTate_proof p K (evalPair φ x) fun σ hσ => by
    have h := evalPair_cpTensorAct hφ j ⟨σ, hσ⟩ x
    rw [hx, neg_add_cancel, cpTwist_apply, cycPow, zpow_zero, Units.val_one, PadicInt.coe_one,
      one_smul] at h
    exact h.symm
  exact ⟨y, hy.symm⟩

/-- Coordinates in a `ℚ_p`-basis of `V` are pairings with the dual basis (PROVED). -/
theorem repr_eq_evalPair {ι : Type*} (bV : Module.Basis ι ℚ_[p] V) (m : ι)
    (x : ℂ_[p] ⊗[ℚ_[p]] V) :
    (Algebra.TensorProduct.basis ℂ_[p] bV).repr x m =
      evalPair ((Algebra.linearMap ℚ_[p] ℂ_[p]).comp (bV.coord m)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      evalPair_tmul, LinearMap.comp_apply, Module.Basis.coord_apply, smul_eq_mul]
    rfl
  | add y z hy hz => rw [map_add, Finsupp.add_apply, map_add, hy, hz]

/-- **`x ∈ ℂ_p ⊗ V` is determined by its pairings** with a family spanning `Hom_{ℚ_p}(V, ℂ_p)`
over `ℂ_p` (PROVED). -/
theorem eq_zero_of_evalPair [FiniteDimensional ℚ_[p] V] {ι : Type*} (φ : ι → V →ₗ[ℚ_[p]] ℂ_[p])
    (hspan : Submodule.span ℂ_[p] (Set.range φ) = ⊤) (x : ℂ_[p] ⊗[ℚ_[p]] V)
    (hx : ∀ j, evalPair (φ j) x = 0) : x = 0 := by
  have hall : ∀ ψ : V →ₗ[ℚ_[p]] ℂ_[p], evalPair ψ x = 0 := by
    intro ψ
    have hψ : ψ ∈ Submodule.span ℂ_[p] (Set.range φ) := hspan ▸ Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem ψ h =>
      obtain ⟨j, rfl⟩ := h
      exact hx j
    | zero => rw [evalPair_zero, LinearMap.zero_apply]
    | add ψ ψ' _ _ h h' => rw [evalPair_add, h, h', add_zero]
    | smul a ψ _ h => rw [evalPair_smul, h, mul_zero]
  let bV := Module.finBasis ℚ_[p] V
  apply (Algebra.TensorProduct.basis ℂ_[p] bV).repr.injective
  rw [map_zero]
  ext m
  rw [Finsupp.zero_apply, repr_eq_evalPair bV m x]
  exact hall _

end ZInQ.Contrib.PAdicHodge
