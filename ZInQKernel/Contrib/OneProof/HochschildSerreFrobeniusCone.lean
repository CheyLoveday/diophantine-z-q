module

public import ZInQKernel.Contrib.OneProof.ProcyclicTwoTerm
public import ZInQKernel.Contrib.OneProof.HochschildSerreInflationCone

/-! # The local cone of Hochschild–Serre inflation has the shape `[W →(F-1) W]`

Let `D` be a topological group, `I` a normal subgroup and suppose the quotient
`Q = D ⧸ I` carries an element `F` with `HasDivisibleCyclicQuotients F` (for
`Q ≅ Gal(κˢ/κ)` with `κ` finite, the Frobenius). Let `M` be a discrete `D`-module and
`W := H¹(I, M)` (`subgroupCoh I 1 M`, a discrete `Q`-module). This is the shape of the
odd-place local cone `[W_q →(1 - σ_q⁻¹ Fr) W_q]` in degrees `(1, 2)` of the manuscript's
(K16).

Hypotheses (all explicit):
* `hI : ∀ q ≥ 2, IsZero (H^q(I, M))` (the hypothesis of `h2EdgeIso`);
* `hW : IsTorsionDisc W` and `hMI : IsTorsionDisc M^I` (both hold when `n • 𝟙 M = 0`,
  see `isTorsionDisc_subgroupCoh_of_nsmul` and `isTorsionDisc_invariants_of_nsmul`).

Results, for the cone of the chosen Hochschild–Serre inflation chain map
`hsInflationChainMap I M` (edition 1 of the Hochschild–Serre package, whose maps are
fixed only up to the recorded isomorphisms; all statements here are isomorphism and
vanishing statements, hence independent of that choice):
* `hsConeH1FrobIso : H¹(Cone(infl)) ≅ ker(F - 1 : W → W)`;
* `hsConeH2FrobIso : H²(Cone(infl)) ≅ coker(F - 1 : W → W)`;
* `hsCone_homology_isZero : H^q(Cone(infl)) = 0` for `q ∉ {1, 2}`;
* `h2FrobCokerIso : H²(D, M) ≅ coker(F - 1 : W → W)` (and `h2FrobQuotIso` with
  `W ⧸ (F - 1)W`), from an edge isomorphism `h2EdgeIso'` needing the vanishing of
  `H²(Q, M^I)` and `H³(Q, M^I)` only (supplied by the procyclic vanishing theorem
  `groupCoh_isZero_of_torsion`); `h2EdgeIso'_eq` identifies it with `h2EdgeIso` when the
  latter's hypothesis `hQ` is available, and `h2EdgeFrobCokerIso` uses `h2EdgeIso` itself;
* `hsCone_H2_frob_compat`: the canonical `H²(L) ≅ H²(Cone(infl))` followed by
  `hsConeH2FrobIso` equals `H²(L) ≅ H²(D, M)` followed by `h2FrobCokerIso`.

References: Serre, *Galois Cohomology*, I.2.6(b) and II.3; Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, I.1.7, II.4 and II.6 (unramified cohomology); Milne,
*Arithmetic Duality Theorems*, I.1.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre

namespace ZInQ.Contrib.ProcyclicCohomology

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
  (M : DiscMod D) {F : D ⧸ I} (hF : HasDivisibleCyclicQuotients F)

section Edge

variable (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M))
  (hMI : IsTorsionDisc ((invariantsFunctor I).obj M))

include hF hMI in
lemma hsTriangle_obj₁_H2_isZero :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 2).obj (hsTriangle I M).obj₁) :=
  IsZero.of_iso (groupCoh_isZero_of_torsion hF _ hMI 2 le_rfl) (hsIso₁ I M 2)

include hF hMI in
lemma hsTriangle_obj₁_H3_isZero :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 3).obj (hsTriangle I M).obj₁) :=
  IsZero.of_iso (groupCoh_isZero_of_torsion hF _ hMI 3 (by lia)) (hsIso₁ I M 3)

/-- The edge isomorphism `H²(D, M) ≅ H¹(D ⧸ I, H¹(I, M))`, needing only
`H²(D ⧸ I, M^I) = H³(D ⧸ I, M^I) = 0` (here from the procyclic vanishing theorem). -/
def h2EdgeIso' : groupCoh D 2 M ≅ groupCoh (D ⧸ I) 1 (subgroupCoh I 1 M) :=
  (hsIso₂ I M 2).symm ≪≫
    @asIso _ _ _ _ ((homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂)
      (isIso_H2_lowTruncF_mor₂ _ _ (hsTriangle_obj₁_H2_isZero I M hF hMI)
        (hsTriangle_obj₁_H3_isZero I M hF hMI)) ≪≫
    hsIso₃ I M hI 2 1 (by lia)

lemma h2EdgeIso'_hom :
    (h2EdgeIso' I M hF hI hMI).hom = (hsIso₂ I M 2).inv ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂ ≫
        (hsIso₃ I M hI 2 1 (by lia)).hom := rfl

/-- `h2EdgeIso'` is the edge isomorphism `h2EdgeIso` whenever the hypothesis of the
latter is available. -/
lemma h2EdgeIso'_eq (hQ : ∀ (N : DiscMod (D ⧸ I)) (q : ℤ), 2 ≤ q → IsZero (groupCoh (D ⧸ I) q N)) :
    h2EdgeIso' I M hF hI hMI = h2EdgeIso I M hI hQ := by
  ext
  rw [h2EdgeIso'_hom, h2EdgeIso_hom]

variable (hW : IsTorsionDisc (subgroupCoh I 1 M))

/-- **`H²(D, M) ≅ coker(F - 1 : W → W)`**, `W = H¹(I, M)`. -/
def h2FrobCokerIso : groupCoh D 2 M ≅ cokernel ((frobSub (D ⧸ I) F).app (subgroupCoh I 1 M)) :=
  h2EdgeIso' I M hF hI hMI ≪≫ groupCohOneFrobIso hF _ hW

/-- **`H²(D, M) ≅ W ⧸ (F - 1)W`**, `W = H¹(I, M)`. -/
def h2FrobQuotIso : groupCoh D 2 M ≅ AddCommGrpCat.of ((subgroupCoh I 1 M).obj.V ⧸
    AddMonoidHom.range ((frobSub (D ⧸ I) F).app (subgroupCoh I 1 M)).hom) :=
  h2EdgeIso' I M hF hI hMI ≪≫ groupCohOneQuotIso hF _ hW

include hF hI hW in
/-- Under the literal hypotheses of `h2EdgeIso`, the same statement through `h2EdgeIso`. -/
def h2EdgeFrobCokerIso
    (hQ : ∀ (N : DiscMod (D ⧸ I)) (q : ℤ), 2 ≤ q → IsZero (groupCoh (D ⧸ I) q N)) :
    groupCoh D 2 M ≅ cokernel ((frobSub (D ⧸ I) F).app (subgroupCoh I 1 M)) :=
  h2EdgeIso I M hI hQ ≪≫ groupCohOneFrobIso hF _ hW

end Edge

section Cone

variable (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M))
  (hW : IsTorsionDisc (subgroupCoh I 1 M))

/-- **`H²(Cone(infl)) ≅ coker(F - 1 : W → W)`** for the cone of Hochschild–Serre
inflation. -/
def hsConeH2FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 2).obj
        (ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M)).obj₃ ≅
      cokernel ((frobSub (D ⧸ I) F).app (subgroupCoh I 1 M)) :=
  hsConeH2Iso I M hI ≪≫ groupCohOneFrobIso hF _ hW

/-- **`H¹(Cone(infl)) ≅ ker(F - 1 : W → W)`** for the cone of Hochschild–Serre
inflation. -/
def hsConeH1FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 1).obj
        (ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M)).obj₃ ≅
      kernel ((frobSub (D ⧸ I) F).app (subgroupCoh I 1 M)) :=
  (homologyFunctor AddCommGrpCat.{u} 1).mapIso (Triangle.π₃.mapIso (hsConeTriangleIso I M)) ≪≫
    hsIso₃ I M hI 1 0 (by lia) ≪≫ groupCohZeroFrobIso hF _ hW

include hF hI hW in
/-- **The cone is concentrated in degrees `1` and `2`.** -/
theorem hsCone_homology_isZero (q : ℤ) (hq : q ≠ 1 ∧ q ≠ 2) :
    IsZero ((homologyFunctor AddCommGrpCat.{u} q).obj
      (ZInQ.Manuscript.RC.KatoSupport.localInflationTriangle (hsInflationChainMap I M)).obj₃) := by
  refine IsZero.of_iso ?_ ((homologyFunctor AddCommGrpCat.{u} q).mapIso
    (Triangle.π₃.mapIso (hsConeTriangleIso I M)) ≪≫ hsIso₃ I M hI q (q - 1) (by lia))
  by_cases h : q ≤ 0
  · exact groupCoh_isZero_of_neg _ _ _ (by lia)
  · exact groupCoh_isZero_of_torsion hF _ hW _ (by lia)

variable (hMI : IsTorsionDisc ((invariantsFunctor I).obj M))

include hF hMI in
lemma hsInflationSource_H2_isZero' :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 2).obj (Q.obj (hsInflationModel I M).A)) :=
  IsZero.of_iso (groupCoh_isZero_of_torsion hF _ hMI 2 le_rfl) (hsInflationSourceIso I M 2)

include hF hMI in
lemma hsInflationSource_H3_isZero' :
    IsZero ((homologyFunctor AddCommGrpCat.{u} 3).obj (Q.obj (hsInflationModel I M).A)) :=
  IsZero.of_iso (groupCoh_isZero_of_torsion hF _ hMI 3 (by lia)) (hsInflationSourceIso I M 3)

/-- **Compatibility with the integration interface.** The canonical
`H²(L) ≅ H²(Cone(infl))` of `H2LocalInflationIso`, followed by `hsConeH2FrobIso`, is
`H²(L) ≅ H²(D, M)` followed by `h2FrobCokerIso`. -/
theorem hsCone_H2_frob_compat :
    (ZInQ.Manuscript.RC.KatoSupport.H2LocalInflationIso (hsInflationChainMap I M)
        (hsInflationSource_H2_isZero' I M hF hMI) (hsInflationSource_H3_isZero' I M hF hMI)).hom ≫
        (hsConeH2FrobIso I M hF hI hW).hom =
      (hsInflationTargetIso I M 2).hom ≫ (h2FrobCokerIso I M hF hI hMI hW).hom := by
  have key : (ZInQ.Manuscript.RC.KatoSupport.H2LocalInflationIso (hsInflationChainMap I M)
        (hsInflationSource_H2_isZero' I M hF hMI) (hsInflationSource_H3_isZero' I M hF hMI)).hom ≫
        (hsConeH2Iso I M hI).hom =
      (hsInflationTargetIso I M 2).hom ≫ (h2EdgeIso' I M hF hI hMI).hom := by
    rw [ZInQ.Manuscript.RC.KatoSupport.H2LocalInflationIso_hom, h2EdgeIso'_hom]
    have h : Q.map (CochainComplex.mappingCone.inr (hsInflationChainMap I M)) ≫
        (hsConeTriangleIso I M).hom.hom₃ =
          (hsInflationModel I M).isoL.hom ≫ (hsTriangle I M).mor₂ := by
      have := (hsConeTriangleIso I M).hom.comm₂
      rw [hsConeTriangleIso_hom₂] at this
      exact this
    change (homologyFunctor AddCommGrpCat.{u} 2).map
        (Q.map (CochainComplex.mappingCone.inr (hsInflationChainMap I M))) ≫
        (homologyFunctor AddCommGrpCat.{u} 2).map (hsConeTriangleIso I M).hom.hom₃ ≫
          (hsIso₃ I M hI 2 1 (by lia)).hom =
      ((homologyFunctor AddCommGrpCat.{u} 2).map (hsInflationModel I M).isoL.hom ≫
        (hsIso₂ I M 2).hom) ≫ (hsIso₂ I M 2).inv ≫
          (homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂ ≫
            (hsIso₃ I M hI 2 1 (by lia)).hom
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, ← h]
    exact ((homologyFunctor AddCommGrpCat.{u} 2).map_comp_assoc _ _ _).symm
  simp only [hsConeH2FrobIso, h2FrobCokerIso, Iso.trans_hom]
  rw [reassoc_of% key]
  exact Category.assoc _ _ _

end Cone

section Nsmul

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
lemma discMod_nsmul_apply {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : DiscMod G} (f : X ⟶ Y) (n : ℕ) (x : X.obj.V) :
    (n • f).hom.hom.hom x = n • f.hom.hom.hom x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul, DiscMod.add_apply, ih, succ_nsmul]

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- If `n • x = 0` for all `x` (some `n > 0`), the discrete module is torsion. -/
lemma isTorsionDisc_of_nsmul_id {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : DiscMod G) (n : ℕ) (hn : 0 < n) (h : n • 𝟙 X = 0) :
    IsTorsionDisc X := fun x => by
  refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, hn, ?_⟩
  have := discMod_nsmul_apply (𝟙 X) n x
  rw [h] at this
  exact this.symm

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- `n • 𝟙 M = 0` gives `n • 𝟙 M^I = 0`. -/
lemma isTorsionDisc_invariants_of_nsmul (n : ℕ) (hn : 0 < n) (h : n • 𝟙 M = 0) :
    IsTorsionDisc ((invariantsFunctor I).obj M) := by
  refine isTorsionDisc_of_nsmul_id _ n hn ?_
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- `n • 𝟙 M = 0` gives `n • 𝟙 H^q(I, M) = 0`. -/
lemma isTorsionDisc_subgroupCoh_of_nsmul (q : ℤ) (n : ℕ) (hn : 0 < n) (h : n • 𝟙 M = 0) :
    IsTorsionDisc (subgroupCoh I q M) := by
  refine isTorsionDisc_of_nsmul_id _ n hn ?_
  rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
    ← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
    ← Functor.map_nsmul, ← Functor.map_nsmul, ← Functor.map_nsmul, h, Functor.map_zero,
    Functor.map_zero, Functor.map_zero, Functor.map_zero]

end Nsmul

end ZInQ.Contrib.ProcyclicCohomology
