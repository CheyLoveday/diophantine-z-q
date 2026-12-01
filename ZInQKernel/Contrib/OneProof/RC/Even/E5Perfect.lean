import ZInQKernel.Contrib.OneProof.RC.Even.E5WayOut
import ZInQKernel.Contrib.OneProof.RC.Even.E5GaussTwoTerm

/-!
# E5 at a fixed level: the minimal two-term model (PROVED)

`exists_twoTerm_model`: let `R` be a Noetherian local ring with residue field `k`, and `K` a cochain
complex of `R`-modules with

* (a) flat terms (`hflat`);
* (b) finitely generated cohomology (`hfin`);
* (c) a uniform bound: for some `N`, `H^i(K ⊗ M) = 0` for all `i > N` and all finite `M`
  (`hbound`);
* (d) `H^i(K ⊗ k) = 0` for `i ∉ {1, 2}` (`hres`).

Then `twoTermComplex D ⟶ K` is a quasi-isomorphism for a matrix `D` with entries in the maximal
ideal (degrees `1 → 2`).

Inputs, for the positive complex `posC` at a finite level: (a), (b) and the identification
`C(G, T ⊗ M) = C(G, T) ⊗ M` behind (c) come from E4; the bound in (c) is E6; (d) is E7 at level
zero together with E6.

Proof: the minimal resolution `P ⟶ K` (`exists_minimal_resolution`, using (b) and (c) at `M = R`);
the way-out argument (`tcxMap_quasiIso`, using (a) and (c)) makes `P ⊗ k ⟶ K ⊗ k` a
quasi-isomorphism; `P ⊗ k` has zero differentials (minimality), so `P^i ⊗ k = H^i(K ⊗ k) = 0` for
`i ∉ {1, 2}` by (d), and `P^i = 0` there (Nakayama); `exists_twoTerm_homotopyEquiv` then gives
`twoTermComplex D ≃ P`.

No local instances.
-/

noncomputable section

open CategoryTheory MonoidalCategory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section Package

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- The residue field as an `R`-module. -/
abbrev resMod (R : Type) [CommRing R] [IsLocalRing R] : ModuleCat.{0} R :=
  ModuleCat.of R (IsLocalRing.ResidueField R)

/-- `P ⊗ k` has zero differentials for a minimal complex `P`. -/
theorem tcx_res_d_eq_zero {P : CochainComplex (ModuleCat.{0} R) ℤ} (hmin : IsMinimalCx P)
    (n m : ℤ) : (tcx P (resMod R)).d n m = 0 := by
  by_cases hnm : n + 1 = m
  · subst hnm
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x c => ?_)
    change (P.d n (n + 1)).hom x ⊗ₜ[R] c = 0
    have key : ∀ y ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R (P.X (n + 1))),
        (y ⊗ₜ[R] c : TensorProduct R (P.X (n + 1)) (IsLocalRing.ResidueField R)) = 0 := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y z hy hz => ?_)
      · rw [TensorProduct.smul_tmul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
          (IsLocalRing.residue_eq_zero_iff a).2 ha, zero_mul, TensorProduct.tmul_zero]
      · rw [TensorProduct.add_tmul, hy, hz, add_zero]
    exact key _ (hmin n x)
  · exact (tcx P (resMod R)).shape n m hnm

/-- Nakayama, right-handed: a finite free module `M` with `M ⊗ k = 0` is zero. -/
theorem subsingleton_of_tensor_res (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (h : Subsingleton (TensorProduct R M (IsLocalRing.ResidueField R))) :
    Subsingleton M := by
  have h' : Subsingleton (TensorProduct R (IsLocalRing.ResidueField R) M) :=
    (TensorProduct.comm R M (IsLocalRing.ResidueField R)).symm.toEquiv.subsingleton
  have h0 : Module.finrank R M = 0 := by
    have h1 : Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) M) = Module.finrank R M :=
      Module.finrank_baseChange
    rw [← h1]
    exact Module.finrank_zero_of_subsingleton
  have he : IsEmpty (Module.Free.ChooseBasisIndex R M) := by
    rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex, h0]
  exact (Module.Free.chooseBasis R M).repr.toEquiv.subsingleton

variable [IsNoetherianRing R]

/-- **E5 at a fixed level: the minimal two-term model** (PROVED). -/
theorem exists_twoTerm_model (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hflat : ∀ n, Module.Flat R (K.X n)) (hfin : ∀ i, Module.Finite R (K.homology i)) (N : ℤ)
    (hbound : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx K M).homology i))
    (hres : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → Subsingleton ((tcx K (resMod R)).homology i)) :
    ∃ (n₁ n₂ : ℕ) (D : Matrix (Fin n₂) (Fin n₁) R) (g : twoTermComplex D ⟶ K),
      QuasiIso g ∧ D.map (IsLocalRing.residue R) = 0 := by
  -- `H^i(K) = 0` above `N`, from (c) at `M = R`
  have hN : ∀ i, N < i → Subsingleton (K.homology i) := by
    intro i hi
    have h := hbound (ModuleCat.of R R) inferInstance i hi
    let e := (NatIso.mapHomologicalComplex (rightUnitorNatIso (ModuleCat.{0} R))
      (ComplexShape.up ℤ)).app K
    have e' := (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) i).mapIso e
    exact @Equiv.subsingleton _ _ e'.toLinearEquiv.symm.toEquiv h
  obtain ⟨P, f, hPfree, hPfin, hPtop, hPmin, hf⟩ := exists_minimal_resolution K hfin N hN
  have hPflat : ∀ n, Module.Flat R (P.X n) := fun n => by
    have := hPfree n
    infer_instance
  -- the way-out argument
  have hPb : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx P M).homology i) := by
    intro M _ i hi
    refine subsingleton_homology_of_X i ?_
    have := hPtop i hi
    change Subsingleton (TensorProduct R (P.X i) M)
    infer_instance
  have hk : Module.Finite R (resMod R) := by
    change Module.Finite R (R ⧸ IsLocalRing.maximalIdeal R)
    infer_instance
  have hq := tcxMap_quasiIso f hPflat hflat N hPb hbound (resMod R) hk
  -- `P` vanishes outside degrees `1` and `2`
  have hPX : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → Subsingleton (P.X i) := by
    intro i h1 h2
    have hK := hres i h1 h2
    have hb := bijAt_of_quasiIso (tcxMap f (resMod R)) i
    have hH : Subsingleton ((tcx P (resMod R)).homology i) :=
      (Equiv.ofBijective _ hb).subsingleton
    let L := tcx P (resMod R)
    let e : L.homology i ≅ L.X i :=
      (L.isoHomologyπ (i - 1) i (by simp) (tcx_res_d_eq_zero hPmin _ _)).symm ≪≫
        L.iCyclesIso i (i + 1) (by simp) (tcx_res_d_eq_zero hPmin _ _)
    have hX : Subsingleton (TensorProduct R (P.X i) (IsLocalRing.ResidueField R)) :=
      e.toLinearEquiv.symm.toEquiv.subsingleton
    have := hPfree i
    have := hPfin i
    exact subsingleton_of_tensor_res (P.X i) hX
  -- the two-term normalization
  have hresP : ∀ i : ℤ, i ≠ 1 → i ≠ 2 →
      Subsingleton ((residualComplex (IsLocalRing.residue R) P).homology i) := by
    intro i h1 h2
    refine subsingleton_homology_of_X i ?_
    have := hPX i h1 h2
    exact baseChange_subsingleton (IsLocalRing.residue R) (P.X i)
  obtain ⟨n₁, n₂, D, ⟨h⟩, hD⟩ := exists_twoTerm_homotopyEquiv P hPfree hPfin
    ⟨1, 2, fun i hi => hPX i (by omega) (by omega)⟩ hresP
  exact ⟨n₁, n₂, D, h.hom ≫ f, quasiIso_comp _ _, hD⟩

end Package

end ZInQ.Manuscript.RC.Even.E5
