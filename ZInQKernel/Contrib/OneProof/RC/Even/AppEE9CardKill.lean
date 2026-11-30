import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9RealVanish

/-! # Positive-degree continuous cohomology of a finite group is killed by its order

For a finite topological group `G` and `X : TopRep k G`, `#G • H^n_cts(G, X) = 0` for `n ≥ 1`
(`card_smul_continuousCohomology_eq_zero`). This is the unnormalized form of the averaging argument
of `AppEE9RealVanish`: with `s f = ∑_h f h`, `d ∘ s + s ∘ d = #G • id` (`sumAvg_spec`), so `#G` times a
cocycle of positive degree is a coboundary. At the real place (`#H = 2`) this gives the hypothesis
of `exists_posLift_two` (`two_smul_resCohomology_eq_zero`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.Even.AppE

section Sum

variable {k : Type*} [CommRing k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype G]

/-- **The unnormalized contraction identity** `d_m (s f) + s (d_{m+1} f) = #G • f`. -/
theorem sumAvg_spec (X : TopRep k G) (m : ℕ) (f : TopRep.resolutionX X (m + 1)) :
    (TopRep.d X m).hom (resAvg 1 X m f) + resAvg 1 X (m + 1) ((TopRep.d X (m + 1)).hom f) =
      (Fintype.card G : k) • f := by
  unfold resAvg
  rw [Finset.sum_congr rfl (fun x _ => realVanish_d_succ_apply X m f x), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, map_smul, map_sum, smul_sub, add_sub_cancel, one_smul,
    Nat.cast_smul_eq_nsmul k]

end Sum

section Kill

variable {k : Type} [CommRing k] [TopologicalSpace k] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype G]

/-- **`#G` kills positive-degree homology of the homogeneous cochains.** -/
theorem card_smul_homology_cochainsN_eq_zero (X : TopRep k G) (j : ℕ)
    (y : (cochainsN X).homology (j + 1)) : (Fintype.card G : k) • y = 0 := by
  have hπ : Function.Surjective ((cochainsN X).homologyπ (j + 1)).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨c, rfl⟩ := hπ y
  set z : (cochainsN X).X (j + 1) := ((cochainsN X).iCycles (j + 1)).hom c with hz
  have hcyc : ((cochainsN X).d (j + 1) (j + 2)).hom z = 0 := by
    rw [hz, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  have hz' : (TopRep.d X (j + 2)).hom (cochVal X z) = 0 := by
    rw [← cochVal_d, hcyc]
    rfl
  set w : (cochainsN X).X j := cochMk X (resAvg 1 X (j + 1) (cochVal X z))
    (avg_mem_invariants _ X (j + 1) _ (cochVal_mem X z)) with hw
  have hdw : ((cochainsN X).d j (j + 1)).hom w = (Fintype.card G : k) • z := by
    apply Subtype.ext
    change cochVal X (((cochainsN X).d j (j + 1)).hom w) = cochVal X ((Fintype.card G : k) • z)
    rw [cochVal_d]
    have h := sumAvg_spec X (j + 1) (cochVal X z)
    rw [hz'] at h
    have h0 : resAvg (1 : k) X (j + 1 + 1) 0 = 0 := by simp [resAvg]
    rw [h0, add_zero] at h
    exact h
  have hc : (Fintype.card G : k) • c = ((cochainsN X).toCycles j (j + 1)).hom w := by
    apply (ModuleCat.mono_iff_injective ((cochainsN X).iCycles (j + 1))).mp inferInstance
    rw [map_smul, ← hz, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hdw]
  rw [← map_smul, hc, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  rfl

/-- **`#G • H^{j+1}_cts(G, X) = 0`.** -/
theorem card_smul_continuousCohomology_eq_zero (X : TopRep k G) (j : ℕ)
    (y : (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology (j + 1) X)) :
    (Fintype.card G : k) • y = 0 := by
  have e := cochainsNHomologyIso X (j + 1)
  rw [← (show (e.hom.hom (e.inv.hom y)) = y from by
    rw [← ConcreteCategory.comp_apply, e.inv_hom_id]; rfl), ← map_smul,
    card_smul_homology_cochainsN_eq_zero, map_zero]

omit [Fintype G] in
/-- **At a subgroup of order `2`**: `2 • H^{j+1}_cts(H, X) = 0`. -/
theorem two_smul_resCohomology_eq_zero (X : TopRep k G) (H : Subgroup G) [Fintype H]
    (hH : Fintype.card H = 2) (j : ℕ)
    (y : (forget₂ (TopModuleCat k) (ModuleCat k)).obj
      (continuousCohomology (j + 1) (TopRep.res (subgroupInclusion H : H →* G) X))) :
    (2 : k) • y = 0 := by
  have h := card_smul_continuousCohomology_eq_zero (TopRep.res (subgroupInclusion H : H →* G) X) j y
  rw [hH] at h
  exact_mod_cast h

end Kill

end ZInQ.Manuscript.RC.Even.AppE
