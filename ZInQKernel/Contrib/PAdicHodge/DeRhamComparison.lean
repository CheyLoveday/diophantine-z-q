import ZInQKernel.Contrib.PAdicHodge.DeRham

/-!
# The de Rham comparison (part 1): a `K`-basis of `D_dR(V)` is a `B_dR`-basis of `B_dR ⊗ V`

For a de Rham representation `V` of `G_K` (PK-0's `IsDeRham`, `dim_{ℚ_p} D_dR(V) = [K:ℚ_p] dim V`),
under the swap-point proposition `BdRInvK p K` (`B_dR^{G_K} = K`):

* `finrankK_DdRK_eq_of_isDeRham`: `dim_K D_dR(V) = dim_{ℚ_p} V`;
* **`exists_bdR_basis_of_isDeRham`**: there are `d₁, …, d_n ∈ D_dR(V)`, `n = dim V`, forming a
  `B_dR`-basis of `B_dR ⊗_{ℚ_p} V` (linearly independent and spanning); any `K`-basis of `D_dR(V)`
  does (`bdR_basis_of_K_basis`). This is the comparison isomorphism
  `B_dR ⊗_K D_dR(V) ≅ B_dR ⊗_{ℚ_p} V` in basis form.

Local instances: none (the field structure of `B_dR` is passed explicitly where needed).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {V : TopRep.{u} ℚ_[p] (GK p K)}

variable (p) in
/-- `B_dR` as a field (main's `isField_BDeRham`); a definition, passed explicitly. -/
abbrev bdRField : Field (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).toField

/-- For de Rham `V`, `dim_K D_dR(V) = dim_{ℚ_p} V` (PROVED). -/
theorem finrankK_DdRK_eq_of_isDeRham (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V]
    (hV : IsDeRham V) :
    @Module.finrank K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) =
      Module.finrank ℚ_[p] V := by
  let := DdR.moduleK V
  have := DdR.isScalarTower V
  have hfin : Module.Finite K (DdR V) := (DdRK.finite_and_finrank_le hK (V := V)).1
  have : Module.Free K (DdR V) := Module.Free.of_divisionRing K (DdR V)
  have h1 := Module.finrank_mul_finrank ℚ_[p] K (DdR V)
  have hK : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have h2 : Module.finrank ℚ_[p] K * Module.finrank K (DdR V) =
      Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V := h1.trans hV
  exact Nat.eq_of_mul_eq_mul_left hK h2

/-- **A `K`-basis of `D_dR(V)` is a `B_dR`-basis of `B_dR ⊗ V`** for de Rham `V` (PROVED): it is
`B_dR`-linearly independent (`linearIndependent_bdR_of_embK`) and has `dim V` elements. -/
theorem bdR_basis_of_K_basis (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V)
    {n : ℕ}
    (b : @Module.Basis (Fin n) K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V)) :
    LinearIndependent (BdR p) (fun i => ((b i : DdRK V) : BdR p ⊗[ℚ_[p]] V)) ∧
      Submodule.span (BdR p) (Set.range fun i => ((b i : DdRK V) : BdR p ⊗[ℚ_[p]] V)) = ⊤ := by
  let d : Fin n → DdR V := fun i => ⟨((b i : DdRK V) : BdR p ⊗[ℚ_[p]] V), (b i).2⟩
  have hli : LinearIndependent (BdR p) (fun i => ((d i : DdR V) : BdR p ⊗[ℚ_[p]] V)) :=
    linearIndependent_bdR_of_embK hK d
      (DdRK.noRel_of_linearIndependent _ (@Module.Basis.linearIndependent (Fin n) K (DdRK V) _
        (DdRK.addCommMonoid V) (DdRK.module V) b))
  refine ⟨hli, ?_⟩
  have : Nontrivial (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).nontrivial
  have hn : n = Module.finrank ℚ_[p] V := by
    rw [← finrankK_DdRK_eq_of_isDeRham hK hV,
      @Module.finrank_eq_card_basis K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) _ _ _ b,
      Fintype.card_fin]
  let hmod : Module (BdR p) (BdR p ⊗[ℚ_[p]] V) := inferInstance
  have hcard : Fintype.card (Fin n) =
      @Module.finrank (BdR p) (BdR p ⊗[ℚ_[p]] V) (bdRField p).toSemiring _ hmod := by
    rw [Fintype.card_fin, hn]
    exact (Module.finrank_baseChange (R := BdR p) (S := ℚ_[p]) (M' := V)).symm
  have hfd : @Module.Finite (BdR p) (BdR p ⊗[ℚ_[p]] V) (bdRField p).toSemiring _ hmod :=
    Module.Finite.base_change ℚ_[p] (BdR p) V
  exact @LinearIndependent.span_eq_top_of_card_eq_finrank' (BdR p) (BdR p ⊗[ℚ_[p]] V)
    (bdRField p).toDivisionRing _ hmod (Fin n) _ hfd _ hli hcard

/-- **The comparison isomorphism in basis form** (PROVED): for de Rham `V` there are
`d₁, …, d_n ∈ D_dR(V)`, `n = dim V`, forming a `B_dR`-basis of `B_dR ⊗_{ℚ_p} V`. -/
theorem exists_bdR_basis_of_isDeRham (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V]
    (hV : IsDeRham V) :
    ∃ d : Fin (Module.finrank ℚ_[p] V) → DdR V,
      LinearIndependent (BdR p) (fun i => ((d i : DdR V) : BdR p ⊗[ℚ_[p]] V)) ∧
        Submodule.span (BdR p) (Set.range fun i => ((d i : DdR V) : BdR p ⊗[ℚ_[p]] V)) = ⊤ := by
  have hfin := (DdRK.finite_and_finrank_le hK (V := V)).1
  have hfree : @Module.Free K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) :=
    @Module.Free.of_divisionRing K (DdRK V) _ (DdRK.addCommGroup V) (DdRK.module V)
  let b := @Module.finBasisOfFinrankEq K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) hfree
    _ hfin _ (finrankK_DdRK_eq_of_isDeRham hK hV)
  exact ⟨fun i => ⟨((b i : DdRK V) : BdR p ⊗[ℚ_[p]] V), (b i).2⟩, bdR_basis_of_K_basis hK hV b⟩

end ZInQ.Contrib.PAdicHodge
