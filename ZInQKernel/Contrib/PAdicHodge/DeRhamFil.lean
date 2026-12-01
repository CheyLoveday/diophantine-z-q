import ZInQKernel.Contrib.PAdicHodge.DeRham
import ZInQKernel.Contrib.PAdicHodge.TFacts

/-!
# The filtration of `D_dR(V)` is finite (for finite-dimensional `V`)

From the swap-point facts `FilBExhaustive` / `FilBSeparated` (`B_dR = ⋃ t^{-n} B_dR⁺`,
`⋂ tⁿ B_dR⁺ = 0`), for a finite-dimensional topological representation `V` of `G_K`:

* `exists_mem_range_FilB`: every element of `B_dR ⊗ V` lies in the image of some `t^{-n} B_dR⁺ ⊗ V`;
* **`exists_Fil_eq_top`**: `Fil^{-N} D_dR(V) = D_dR(V)` for some `N`;
* `eq_zero_of_mem_iInf_Fil`: `⋂ₙ Filⁿ D_dR(V) = 0`;
* **`exists_Fil_eq_bot`**: `Fil^N D_dR(V) = 0` for some `N`.

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

/-- The image of `Filⁱ B_dR ⊗ V` in `B_dR ⊗ V`. -/
abbrev rangeFilB (V : TopRep.{u} ℚ_[p] (GK p K)) (i : ℤ) :
    Submodule ℚ_[p] (BdR p ⊗[ℚ_[p]] V) :=
  LinearMap.range (TensorProduct.map (FilB p i).subtype (LinearMap.id : V →ₗ[ℚ_[p]] V))

theorem rangeFilB_antitone (V : TopRep.{u} ℚ_[p] (GK p K)) : Antitone (rangeFilB V) := by
  intro i j hij x ⟨y, hy⟩
  refine ⟨TensorProduct.map (Submodule.inclusion (FilB_antitone p hij)) LinearMap.id y, ?_⟩
  rw [← hy, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

theorem mem_Fil_iff (i : ℤ) (d : DdR V) : d ∈ Fil V i ↔ (d : BdR p ⊗[ℚ_[p]] V) ∈ rangeFilB V i :=
  Iff.rfl

/-- Every element of `B_dR ⊗ V` lies in some `t^{-n} B_dR⁺ ⊗ V` (PROVED from `FilBExhaustive`). -/
theorem exists_mem_range_FilB (hE : FilBExhaustive p) (x : BdR p ⊗[ℚ_[p]] V) :
    ∃ n : ℕ, x ∈ rangeFilB V (-(n : ℤ)) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    obtain ⟨n, hn⟩ := hE b
    exact ⟨n, ⟨(⟨b, hn⟩ : FilB p (-(n : ℤ))) ⊗ₜ v, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m, Submodule.add_mem _ ?_ ?_⟩
    · exact rangeFilB_antitone V (by push_cast; omega) hn
    · exact rangeFilB_antitone V (by push_cast; omega) hm

/-- **The filtration of `D_dR(V)` is exhaustive** (PROVED from `FilBExhaustive`). -/
theorem exists_Fil_eq_top [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V]
    (hE : FilBExhaustive p) : ∃ N : ℕ, Fil V (-(N : ℤ)) = ⊤ := by
  have hfin : Module.Finite ℚ_[p] (DdR V) := (finrank_DdR_le hK (V := V)).1
  have : Module.Free ℚ_[p] (DdR V) := Module.Free.of_divisionRing ℚ_[p] (DdR V)
  let b := Module.finBasis ℚ_[p] (DdR V)
  choose n hn using fun j => exists_mem_range_FilB hE ((b j : DdR V) : BdR p ⊗[ℚ_[p]] V)
  refine ⟨Finset.univ.sup n, eq_top_iff.mpr ?_⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact rangeFilB_antitone V (by
    have := Finset.le_sup (f := n) (Finset.mem_univ j)
    omega) (hn j)

/-- The coordinates (in a `ℚ_p`-basis of `V`) of an element of `Filⁱ B_dR ⊗ V` lie in `Filⁱ B_dR`
(PROVED). -/
theorem repr_mem_FilB {ι : Type*} (bV : Module.Basis ι ℚ_[p] V) (i : ℤ) {x : BdR p ⊗[ℚ_[p]] V}
    (hx : x ∈ rangeFilB V i) (j : ι) :
    (Algebra.TensorProduct.basis (BdR p) bV).repr x j ∈ FilB p i := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul f v =>
    rw [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, mul_comm, ← Algebra.smul_def]
    exact (FilB p i).smul_mem _ f.2
  | add y z hy hz => rw [map_add, map_add, Finsupp.add_apply]; exact (FilB p i).add_mem hy hz

/-- **`⋂ₙ Filⁿ D_dR(V) = 0`** (PROVED from `FilBSeparated`). -/
theorem eq_zero_of_mem_iInf_Fil [FiniteDimensional ℚ_[p] V] (hS : FilBSeparated p) (d : DdR V)
    (hd : ∀ n : ℕ, d ∈ Fil V (n : ℤ)) : d = 0 := by
  let bV := Module.finBasis ℚ_[p] V
  have h0 : (Algebra.TensorProduct.basis (BdR p) bV).repr (d : BdR p ⊗[ℚ_[p]] V) = 0 := by
    ext j
    exact hS _ fun n => repr_mem_FilB bV (n : ℤ) (hd n) j
  have h1 : (d : BdR p ⊗[ℚ_[p]] V) = 0 :=
    (Algebra.TensorProduct.basis (BdR p) bV).repr.injective (h0.trans (map_zero _).symm)
  exact Subtype.ext h1

/-- **The filtration of `D_dR(V)` is separated: `Fil^N D_dR(V) = 0` for some `N`** (PROVED from
`FilBSeparated`: the decreasing chain of subspaces of the finite-dimensional `D_dR(V)` stabilizes
at its intersection). -/
theorem exists_Fil_eq_bot [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V]
    (hS : FilBSeparated p) : ∃ N : ℕ, Fil V (N : ℤ) = ⊥ := by
  have hfin : Module.Finite ℚ_[p] (DdR V) := (finrank_DdR_le hK (V := V)).1
  have : IsArtinian ℚ_[p] (DdR V) := @isArtinian_of_fg_of_artinian' ℚ_[p] (DdR V) _ _ _ _ hfin
  let f : ℕ →o (Submodule ℚ_[p] (DdR V))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (Fil V (n : ℤ)), fun m n h =>
      Fil_antitone V (by exact_mod_cast h)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨N, eq_bot_iff.mpr fun d hd => ?_⟩
  rw [Submodule.mem_bot]
  apply eq_zero_of_mem_iInf_Fil hS d
  intro n
  rcases le_total n N with h | h
  · exact Fil_antitone V (by exact_mod_cast h) hd
  · have heq : Fil V (N : ℤ) = Fil V (n : ℤ) := congrArg OrderDual.ofDual (hN n h)
    rw [← heq]
    exact hd

end ZInQ.Contrib.PAdicHodge
