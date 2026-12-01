import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE5Wire
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerExtra
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainBaseChange
import ZInQKernel.Contrib.OneProof.RC.Even.E5CompatSystem

/-!
# Appendix E: compatible minimal two-term models along the coefficient tower

For tower data `D : PosTowerData S nb` (tex 6836–6864 (K1)), the positive complexes
`K_k = posC S R_k M_k` carry compatible minimal two-term models with a matrix over `Λ[G]`:
`exists_tower_twoTerm_models` (PROVED) applies lane (a)'s compatible-models theorem
`E5.exists_compatible_twoTerm_models` and `E5.exists_limit_matrix`, with
* the level transitions `towBeta D k : R_k ⊗ K_{k+1} ⟶ K_k`, isomorphisms of complexes
  (`isIso_towBeta`, from the coefficient base change `R_k ⊗ M_{k+1} ≅ M_k`);
* flat terms, finite cohomology, the bound `N = 3` (NSW (8.6.10)(ii)) and the residual vanishing at
  every level (`posC_tcx_bound`, `posC_tcx_res`);
* `Λ[G] ≅ lim_k R_k` (`towLamLimEquiv`), so compatible matrices come from one matrix over `Λ[G]`.

The inputs that remain explicit: the NSW leaf, `2 ∈ S`, integral finiteness of `H¹`, `H²` of
`G_S` with coefficients `M_k` (supplied by 2.13(a) and the printed 2.9 leaf), and the residual
vanishing outside degrees one and two for `M_k ⊗ k` (supplied by E7.2 with the identification
`M_k ⊗ k ≅ 𝔽₂²`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZInQ.Contrib.GaloisPT

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology tensorDistribMulAction
  tensorSMulCommClass tensorContinuousSMul

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

attribute [local instance] scalarsAlong_smulCommClass

section Generic

variable {S : Finset ℕ} {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
  [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M]

omit [IsLocalRing R] in
/-- **The uniform bound `N = 3`** for the positive complex (PROVED): the tensor identification and
NSW (8.6.10)(ii). -/
theorem posC_tcx_bound (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) (N' : ModuleCat.{0} R) [Module.Finite R N']
    (i : ℤ) (hi : 3 < i) : Subsingleton ((E5.tcx (posC S R M) N').homology i) := by
  have hH := isClosed_hrealS S
  have := finite_tensor (R := R) (M := M) (N := N')
  have := tensorContinuousSMulGroup (R := R) (G := GS S) (M := M) N'
  obtain ⟨e⟩ := nonempty_posComplex_tensor_iso N' (HrealS S) hH M
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q : ℤ) := ⟨i.toNat, by omega⟩
  have hz := isZero_homology_posC_of_four_le (S := S) (R := R) (M := TensorProduct R M N') hN hS
    (two_pow_smul_tensor N' hM) (q := q) (by omega)
  exact ModuleCat.subsingleton_of_isZero
    (hz.of_iso ((HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso e))

omit [Finite R] [Finite M] in
/-- **The residual vanishing** for the positive complex (PROVED), from the vanishing for the
coefficient `M ⊗ k`. -/
theorem posC_tcx_res (hresZ : ∀ i : ℤ, i ≠ 1 → i ≠ 2 →
      IsZero ((posC S R (TensorProduct R M (IsLocalRing.ResidueField R))).homology i))
    (i : ℤ) (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    Subsingleton ((E5.tcx (posC S R M) (E5.resMod R)).homology i) := by
  obtain ⟨e⟩ := nonempty_posComplex_tensor_iso (E5.resMod R) (HrealS S) (isClosed_hrealS S) M
  exact ModuleCat.subsingleton_of_isZero
    ((hresZ i hi1 hi2).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso e))

end Generic

section Tower

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- The base change of a free module is spanned by `s ⊗ b_i` (PROVED). -/
theorem surjective_scalarsAlong_basis {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R)
    {M' : Type} [AddCommGroup M'] [Module R' M'] {ι : Type} [Fintype ι]
    (b : Module.Basis ι R' M') :
    Function.Surjective fun s : ι → R => ∑ i, scalarsAlongOf ρ (s i) ⊗ₜ[R'] b i := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    refine ⟨fun i => ρ (b.repr m i) * (show R from s), ?_⟩
    conv_rhs => rw [← b.sum_repr m]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul]
    rfl
  | add x y hx hy =>
    obtain ⟨sx, rfl⟩ := hx
    obtain ⟨sy, rfl⟩ := hy
    refine ⟨sx + sy, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact TensorProduct.add_tmul _ _ _

/-- The coefficient base change `R_k ⊗_{R_{k+1}} M_{k+1} → M_k`, `s ⊗ m ↦ s • μ m`, is bijective
(PROVED): it is onto since `μ` is, and both sides have at most `|R_k|²` elements. -/
theorem baseChangeCoeff_towMu_bijective (k : ℕ) :
    Function.Bijective (baseChangeCoeff (towRho nb k) (towM D (k + 1)) (towM D k) (towMu D k)
      (towMu_smul D k)) := by
  set φ := baseChangeCoeff (towRho nb k) (towM D (k + 1)) (towM D k) (towMu D k) (towMu_smul D k)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := towMu_surjective D k y
    refine ⟨scalarsAlongOf (towRho nb k) 1 ⊗ₜ x, ?_⟩
    rw [baseChangeCoeff_tmul, one_smul]
  -- the source is spanned by `s ⊗ b_i` for the basis `b` of `M_{k+1}`
  have hF := surjective_scalarsAlong_basis (towRho nb k) (towBasis D (k + 1))
  set F := fun s : Fin 2 → towR nb k => ∑ i, scalarsAlongOf (towRho nb k) (s i) ⊗ₜ[towR nb (k + 1)]
    towBasis D (k + 1) i
  have hfinS : Finite (TensorProduct (towR nb (k + 1)) (ScalarsAlong (towRho nb k))
      (towM D (k + 1))) := Finite.of_surjective F hF
  have hcard : Nat.card (TensorProduct (towR nb (k + 1)) (ScalarsAlong (towRho nb k))
      (towM D (k + 1))) ≤ Nat.card (towM D k) := by
    calc Nat.card (TensorProduct (towR nb (k + 1)) (ScalarsAlong (towRho nb k)) (towM D (k + 1)))
        ≤ Nat.card (Fin 2 → towR nb k) := Nat.card_le_card_of_surjective F hF
      _ = Nat.card (towM D k) := Nat.card_congr (towBasis D k).equivFun.symm.toEquiv
  exact hsurj.bijective_of_nat_card_le hcard

/-- **The level transition** `R_k ⊗ K_{k+1} ⟶ K_k` of the positive complexes along the tower. -/
noncomputable def towBeta (k : ℕ) :
    baseChangeComplex (towRho nb k) (posC S (towR nb (k + 1)) (towM D (k + 1))) ⟶
      posC S (towR nb k) (towM D k) :=
  posComplexBaseChangeHom (towRho nb k) (towM D (k + 1)) (towM D k) (towMu D k) (towMu_smul D k)
    (towMu_gsmul D k) (HrealS S) (isClosed_hrealS S)

/-- The level transitions are isomorphisms of complexes (PROVED). -/
theorem isIso_towBeta (k : ℕ) : IsIso (towBeta D k) :=
  isIso_posComplexBaseChangeHom (towRho nb k) (towM D (k + 1)) (towM D k) (towMu D k)
    (towMu_smul D k) (towMu_gsmul D k) (HrealS S) (isClosed_hrealS S)
    (baseChangeCoeff_towMu_bijective D k)

theorem quasiIso_towBeta (k : ℕ) : QuasiIso (towBeta D k) := by
  have := isIso_towBeta D k
  infer_instance

/-- **Compatible minimal two-term models along the tower, with a matrix over `Λ[G]`** (PROVED). -/
theorem exists_tower_twoTerm_models (hN : NSW8610ii S) (hS : 2 ∈ S)
    (h1 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)))))
    (h2 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)))))
    (hresZ : ∀ k (i : ℤ), i ≠ 1 → i ≠ 2 → IsZero ((posC S (towR nb k)
      (TensorProduct (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k)))).homology i)) :
    ∃ (n₁ n₂ : ℕ) (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
      (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
      (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)),
      (∀ k, QuasiIso (g k)) ∧ (∀ k, (Dk k).map (IsLocalRing.residue (towR nb k)) = 0) ∧
      (∀ k, DA.map (towLam nb k) = Dk k) ∧
      ∃ hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k, ∀ k i,
        HomologicalComplex.homologyMap (E5.transfer (towRho nb k) (towBeta D k) (Dk (k + 1))
          (g (k + 1))) i =
        HomologicalComplex.homologyMap
          (E5.matHom (bcMat (towRho nb k) (Dk (k + 1))) (Dk k) 1 1
            (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k) i := by
  have hNoeth : ∀ k, IsNoetherianRing (towR nb k) := fun k => isNoetherianRing_towR nb k
  have hqis : ∀ k, QuasiIso (towBeta D k) := quasiIso_towBeta D
  have hflat : ∀ k n, Module.Flat (towR nb k) ((posC S (towR nb k) (towM D k)).X n) :=
    fun k n => by
      have := free_towM D k
      exact flat_posComplex_X (HrealS S) (isClosed_hrealS S) (towM D k) n
  have hM : ∀ k, ∃ j : ℕ, ∀ m : towM D k, (2 ^ j : ℕ) • m = 0 :=
    fun k => ⟨k + 1, towM_two_pow_smul D k⟩
  have hfin : ∀ k i, Module.Finite (towR nb k) ((posC S (towR nb k) (towM D k)).homology i) :=
    fun k i => finite_homology_posC_of_int hN hS (hM k) (h1 k) (h2 k) i
  have hbound : ∀ k (M' : ModuleCat.{0} (towR nb k)), Module.Finite (towR nb k) M' → ∀ i,
      (3 : ℤ) < i → Subsingleton ((E5.tcx (posC S (towR nb k) (towM D k)) M').homology i) :=
    fun k M' hM' i hi => posC_tcx_bound hN hS (hM k) M' i hi
  have hres : ∀ k (i : ℤ), i ≠ 1 → i ≠ 2 →
      Subsingleton ((E5.tcx (posC S (towR nb k) (towM D k)) (E5.resMod (towR nb k))).homology i) :=
    fun k i hi1 hi2 => posC_tcx_res (hresZ k) i hi1 hi2
  obtain ⟨n₁, n₂, Dk, g, hg, hres0, hmap, hcompat⟩ :=
    E5.exists_compatible_twoTerm_models (R := fun k => towR nb k) (towRho nb)
      (towRho_surjective nb) (fun k => posC S (towR nb k) (towM D k)) (towBeta D) hflat hfin 3
      hbound hres
  have hlim : ∀ x : ∀ k, towR nb k, (∀ k, towRho nb k (x (k + 1)) = x k) →
      ∃ a : Outer.LamGroupRing nb, ∀ k, towLam nb k a = x k := by
    intro x hx
    refine ⟨(towLamLimEquiv nb).symm ⟨x, hx⟩, fun k => ?_⟩
    rw [← towLamLimEquiv_apply, RingEquiv.apply_symm_apply]
  obtain ⟨DA, hDA⟩ := E5.exists_limit_matrix (towRho nb) (towLam nb) hlim Dk hmap
  exact ⟨n₁, n₂, DA, Dk, g, hg, hres0, hDA, hmap, hcompat⟩

/-- **Compatible minimal models along the tower, up to homotopy** (PROVED, edition 2): as
`exists_tower_twoTerm_models`, with each transfer chain-homotopic to `matHom … 1 1 ≫ g_k`, so the
compatibility survives non-flat base change. -/
theorem exists_tower_twoTerm_models_htpy (hN : NSW8610ii S) (hS : 2 ∈ S)
    (h1 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)))))
    (h2 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)))))
    (hresZ : ∀ k (i : ℤ), i ≠ 1 → i ≠ 2 → IsZero ((posC S (towR nb k)
      (TensorProduct (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k)))).homology i)) :
    ∃ (n₁ n₂ : ℕ) (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
      (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
      (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)),
      (∀ k, QuasiIso (g k)) ∧ (∀ k, (Dk k).map (IsLocalRing.residue (towR nb k)) = 0) ∧
      (∀ k, DA.map (towLam nb k) = Dk k) ∧
      ∃ hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k,
        (∀ k, Nonempty (Homotopy (E5.transfer (towRho nb k) (towBeta D k) (Dk (k + 1)) (g (k + 1)))
          (E5.matHom (bcMat (towRho nb k) (Dk (k + 1))) (Dk k) 1 1
            (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k))) ∧
        ∀ k i,
          HomologicalComplex.homologyMap (E5.transfer (towRho nb k) (towBeta D k) (Dk (k + 1))
            (g (k + 1))) i =
          HomologicalComplex.homologyMap
            (E5.matHom (bcMat (towRho nb k) (Dk (k + 1))) (Dk k) 1 1
              (by rw [hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ g k) i := by
  have hNoeth : ∀ k, IsNoetherianRing (towR nb k) := fun k => isNoetherianRing_towR nb k
  have hqis : ∀ k, QuasiIso (towBeta D k) := quasiIso_towBeta D
  have hflat : ∀ k n, Module.Flat (towR nb k) ((posC S (towR nb k) (towM D k)).X n) :=
    fun k n => by
      have := free_towM D k
      exact flat_posComplex_X (HrealS S) (isClosed_hrealS S) (towM D k) n
  have hM : ∀ k, ∃ j : ℕ, ∀ m : towM D k, (2 ^ j : ℕ) • m = 0 :=
    fun k => ⟨k + 1, towM_two_pow_smul D k⟩
  have hfin : ∀ k i, Module.Finite (towR nb k) ((posC S (towR nb k) (towM D k)).homology i) :=
    fun k i => finite_homology_posC_of_int hN hS (hM k) (h1 k) (h2 k) i
  have hbound : ∀ k (M' : ModuleCat.{0} (towR nb k)), Module.Finite (towR nb k) M' → ∀ i,
      (3 : ℤ) < i → Subsingleton ((E5.tcx (posC S (towR nb k) (towM D k)) M').homology i) :=
    fun k M' hM' i hi => posC_tcx_bound hN hS (hM k) M' i hi
  have hres : ∀ k (i : ℤ), i ≠ 1 → i ≠ 2 →
      Subsingleton ((E5.tcx (posC S (towR nb k) (towM D k)) (E5.resMod (towR nb k))).homology i) :=
    fun k i hi1 hi2 => posC_tcx_res (hresZ k) i hi1 hi2
  obtain ⟨n₁, n₂, Dk, g, hg, hres0, hmap, hhtpy, hcompat⟩ :=
    E5.exists_compatible_twoTerm_models_htpy (R := fun k => towR nb k) (towRho nb)
      (towRho_surjective nb) (fun k => posC S (towR nb k) (towM D k)) (towBeta D) hflat hfin 3
      hbound hres
  have hlim : ∀ x : ∀ k, towR nb k, (∀ k, towRho nb k (x (k + 1)) = x k) →
      ∃ a : Outer.LamGroupRing nb, ∀ k, towLam nb k a = x k := by
    intro x hx
    refine ⟨(towLamLimEquiv nb).symm ⟨x, hx⟩, fun k => ?_⟩
    rw [← towLamLimEquiv_apply, RingEquiv.apply_symm_apply]
  obtain ⟨DA, hDA⟩ := E5.exists_limit_matrix (towRho nb) (towLam nb) hlim Dk hmap
  exact ⟨n₁, n₂, DA, Dk, g, hg, hres0, hDA, hmap, hhtpy, hcompat⟩

end Tower

end ZInQ.Manuscript.RC.Even.AppE

end
