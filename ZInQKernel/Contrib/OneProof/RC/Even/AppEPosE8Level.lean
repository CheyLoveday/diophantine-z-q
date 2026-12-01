import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE5Tower
import ZInQKernel.Contrib.OneProof.RC.Even.E5BaseChange

/-!
# Appendix E: the level-`n` specialization of a two-term model of the positive complex

For a minimal two-term model `g : twoTermComplex D ⟶ posC S R M` over a finite local ring `R` and a
finite `R`-algebra `f : R →+* S'`, the cohomology of the base-changed model `twoTermComplex (D ⊗ S')`
is the cohomology of the positive complex with coefficients `M ⊗_R S'`, as groups
(`nonempty_homology_twoTerm_baseChange`, PROVED): base change of the quasi-isomorphism to the
finite ring `S'` (lane (a)'s `E5.quasiIso_baseChange`), restriction of scalars, and the tensor
identification `posC ⊗ N ≅ posC (M ⊗ N)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZInQ.Contrib.GaloisPT

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology tensorDistribMulAction
  tensorSMulCommClass tensorContinuousSMul

/-- The cohomology of a complex of `S'`-modules, viewed over `R` by restriction of scalars, is the
same group. -/
def homologyRestrictScalarsAddEquiv {R S' : Type} [CommRing R] [CommRing S'] (f : R →+* S')
    (E : CochainComplex (ModuleCat.{0} S') ℤ) (i : ℤ) :
    (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj E).homology i ≃+
      E.homology i :=
  ((E.sc i).mapHomologyIso (ModuleCat.restrictScalars f)).toLinearEquiv.toAddEquiv

section TwoTermCard

variable {S' : Type} [CommRing S']

/-- **`H²(Q)` (the homology object) is `Z²/im d̄`** (PROVED). -/
def homologyTwoEquivDbar (Q : CochainComplex (ModuleCat.{0} S') ℤ) :
    Q.homology 2 ≃ₗ[S'] (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) :=
  ((Q.homologyIsoSc' 1 2 3 (by rw [CochainComplex.prev]; norm_num)
    (by rw [CochainComplex.next]; norm_num)) ≪≫
      (Q.sc' 1 2 3).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨Submodule.Quotient.mk x, ?_⟩
        apply Subtype.ext
        rw [twoTermDbar_mk]
        rfl
      · rintro ⟨q, rfl⟩
        induction q using Submodule.Quotient.induction_on with
        | H x =>
        refine ⟨x, ?_⟩
        apply Subtype.ext
        rw [twoTermDbar_mk]
        rfl))

/-- `|H²(twoTermComplex A)| = |coker A|` (PROVED). -/
theorem card_homology_two_twoTerm {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    (A : Matrix ι₂ ι₁ S') :
    Nat.card ((twoTermComplex A).homology 2) =
      Nat.card ((ι₂ → S') ⧸ LinearMap.range A.mulVecLin) := by
  obtain ⟨e⟩ := nonempty_coker_equiv_H2 A (𝟙 (twoTermComplex A)) inferInstance
  exact Nat.card_congr ((homologyTwoEquivDbar _).toEquiv.trans e.symm.toEquiv)

/-- `|H¹(twoTermComplex A)| = |ker A|` (PROVED). -/
theorem card_homology_one_twoTerm {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    (A : Matrix ι₂ ι₁ S') :
    Nat.card ((twoTermComplex A).homology 1) = Nat.card (LinearMap.ker A.mulVecLin) := by
  have hb := bijective_twoTermH1ClassMap A (𝟙 (twoTermComplex A)) inferInstance
  exact Nat.card_congr ((twoTermHomologyOneEquiv _).toEquiv.trans (Equiv.ofBijective _ hb).symm)

end TwoTermCard

section Level

variable {S : Finset ℕ} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite R]
  [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M] [Module.Flat R M]

omit [IsLocalRing R] [IsNoetherianRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R] in
/-- The tensored two-term complex vanishes above degree two (PROVED). -/
theorem twoTerm_tcx_bound {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R) (N' : ModuleCat.{0} R)
    (i : ℤ) (hi : 2 < i) : Subsingleton ((E5.tcx (twoTermComplex D) N').homology i) := by
  have hX : IsZero ((twoTermComplex D).X i) := E5.tt_isZero D i (by omega) (by omega)
  have hX' : IsZero ((E5.tcx (twoTermComplex D) N').X i) := (tensorRight N').map_isZero hX
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ hX')

omit [IsLocalRing R] in
/-- **The cohomology of the specialized model** (PROVED): for a quasi-isomorphism
`g : twoTermComplex D ⟶ posC S R M` and a finite `R`-algebra `f : R →+* S'`,
`H^i(twoTermComplex (D ⊗ S')) ≃ H^i(posC S R (M ⊗_R S'))` as groups. -/
theorem nonempty_homology_twoTerm_baseChange (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R) (g : twoTermComplex D ⟶ posC S R M) [QuasiIso g]
    {S' : Type} [CommRing S'] (f : R →+* S') (hf : Module.Finite R (E5.resS f)) (i : ℤ) :
    Nonempty ((twoTermComplex (bcMat f D)).homology i ≃+
      (posC S R (TensorProduct R M (E5.resS f))).homology i) := by
  have hH := isClosed_hrealS S
  have hP : ∀ n, Module.Flat R ((twoTermComplex D).X n) := fun n => by
    have := E5.twoTerm_free D n
    infer_instance
  have hK : ∀ n, Module.Flat R ((posC S R M).X n) := fun n =>
    flat_posComplex_X (HrealS S) hH M n
  have hPb : ∀ M' : ModuleCat.{0} R, Module.Finite R M' → ∀ i, (3 : ℤ) < i →
      Subsingleton ((E5.tcx (twoTermComplex D) M').homology i) :=
    fun M' _ i hi => twoTerm_tcx_bound D M' i (by omega)
  have hKb : ∀ M' : ModuleCat.{0} R, Module.Finite R M' → ∀ i, (3 : ℤ) < i →
      Subsingleton ((E5.tcx (posC S R M) M').homology i) :=
    fun M' _ i hi => posC_tcx_bound hN hS hM M' i hi
  have hq := E5.quasiIso_baseChange f g hP hK 3 hPb hKb hf
  have hiso : IsIso (HomologicalComplex.homologyMap
      (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).mp inferInstance
  have hbc := isIso_bcTwoTermHom f D
  let e1 := (HomologicalComplex.homologyFunctor _ _ i).mapIso (asIso (bcTwoTermHom f D))
  let e2 := asIso (HomologicalComplex.homologyMap
      (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) i)
  let e3 := (homologyRestrictScalarsAddEquiv f (baseChangeComplex f (posC S R M)) i).symm
  let e4 := (HomologicalComplex.homologyFunctor _ _ i).mapIso (E5.resExtCxIso f (posC S R M))
  obtain ⟨e5c⟩ := nonempty_posComplex_tensor_iso (E5.resS f) (HrealS S) hH M
  let e5 := (HomologicalComplex.homologyFunctor _ _ i).mapIso e5c
  exact ⟨e1.toLinearEquiv.toAddEquiv.trans (e2.toLinearEquiv.toAddEquiv.trans
    (e3.trans (e4.toLinearEquiv.toAddEquiv.trans e5.toLinearEquiv.toAddEquiv)))⟩

end Level

end ZInQ.Manuscript.RC.Even.AppE

end
