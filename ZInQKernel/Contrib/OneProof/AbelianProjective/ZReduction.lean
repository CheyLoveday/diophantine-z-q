import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces
import ZInQKernel.Contrib.OneProof.AbelianProjective.Utils

/-!
# Reduction to affine opens whose ring of sections is a domain

This file proves `ZProp`: finite sets in affines for the total space of the universal false
elliptic curve follow from the same property over the affine opens of the moduli scheme whose
ring of sections is a domain.

The local rings of the moduli scheme `X` are regular (`x1_isRegularLocalRing_stalk`). `X` is
noetherian, so the connected component of each point is open (and closed), and a connected open
subscheme with regular local rings is integral.

Let `F` be a finite set of points of the total space. Its image meets finitely many connected
components of `X`. Inside one component `C`, the image points lie in a single affine open `W ⊆ C`:
the inclusion of `C` is a closed immersion and `X` has finite sets in affines. The ring of
sections of `W` is a domain because `C` is integral. The hypothesis then gives an affine open of
the total space, lying over `W`, that contains the points of `F` over `C`. These affine opens lie
over pairwise disjoint components, so their union is affine.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open Y3QuotientDescent (FiniteSetsInAffines)

namespace Y3Buzzard.AbProj

/-! ## 1. The moduli scheme: noetherian, connected components -/

/-- The moduli scheme of `B1′` is noetherian: it is of finite type and proper over the noetherian
affine scheme `Spec ℤ[1/30]`. -/
theorem isNoetherian_X1 (hB1 : BuzzardThm21Cor23V15') : IsNoetherian (X1 hB1) := by
  have := SmoothNormal.smooth_leafD hB1
  have : IsProper (leafD hB1).X.hom :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hB1))).1
  have : IsLocallyNoetherian (X1 hB1) := LocallyOfFiniteType.isLocallyNoetherian (leafD hB1).X.hom
  have : CompactSpace (X1 hB1) := QuasiCompact.compactSpace_of_compactSpace (leafD hB1).X.hom
  exact ⟨⟩

/-- The connected component of a point of the moduli scheme, as an open set: connected components
of a noetherian space are open. -/
def compOpen (hB1 : BuzzardThm21Cor23V15') (y : X1 hB1) : (X1 hB1).Opens :=
  ⟨connectedComponent y, by
    have := isNoetherian_X1 hB1
    exact AVGlue.isOpen_connectedComponent_of_noetherian y⟩

/-- The connected component of a point of the moduli scheme is an integral open subscheme. -/
theorem isIntegral_compOpen (hB1 : BuzzardThm21Cor23V15') (y : X1 hB1) :
    IsIntegral (compOpen hB1 y).toScheme := by
  have := isNoetherian_X1 hB1
  have : ConnectedSpace (compOpen hB1 y).toScheme :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : ∀ x : (compOpen hB1 y).toScheme,
      IsRegularLocalRing ((compOpen hB1 y).toScheme.presheaf.stalk x) := fun x =>
    (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
      (compOpen hB1 y).ι x).1 (x1_isRegularLocalRing_stalk hB1 _)
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk _

/-! ## 2. Affine opens inside open subschemes -/

/-- The image of an open of the open subscheme `V` lies in `V`. -/
theorem image_ι_le {Y : Scheme.{0}} (V : Y.Opens) (W : V.toScheme.Opens) : V.ι ''ᵁ W ≤ V := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

/-- A finite set of points inside an open `V` lies in the image of an affine open of the open
subscheme `V`, if every finite set of points of `V` lies in an affine open of `V`. -/
theorem exists_isAffineOpen_image_of_subset {Y : Scheme.{0}} (V : Y.Opens)
    (hV : FiniteSetsInAffines V.toScheme) {F : Set Y} (hF : F.Finite) (hFV : F ⊆ V) :
    ∃ W : V.toScheme.Opens, IsAffineOpen W ∧ F ⊆ V.ι ''ᵁ W := by
  obtain ⟨W, hW, hsub⟩ := hV (V.ι ⁻¹' F) (hF.preimage V.ι.isOpenEmbedding.injective.injOn)
  refine ⟨W, hW, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact hFV hx
  exact ⟨z, hsub hx, rfl⟩

/-! ## 3. One connected component -/

/-- Finitely many points of the total space lying over the connected component of a point `y` of
the moduli scheme lie in an affine open lying over that component. -/
theorem exists_isAffineOpen_over_comp (hB1 : BuzzardThm21Cor23V15')
    (h : ∀ (U : (X1 hB1).Opens), IsAffineOpen U → IsDomain Γ(X1 hB1, U) →
      FiniteSetsInAffines ((leafD hB1).A.F.hom ⁻¹ᵁ U).toScheme)
    (y : X1 hB1) {F : Set (leafD hB1).A.F.left} (hF : F.Finite)
    (hFy : ∀ x ∈ F, (leafD hB1).A.F.hom x ∈ connectedComponent y) :
    ∃ P : (leafD hB1).A.F.left.Opens, IsAffineOpen P ∧
      (∀ x ∈ P, (leafD hB1).A.F.hom x ∈ connectedComponent y) ∧ F ⊆ P := by
  have := isIntegral_compOpen hB1 y
  have : IsClosedImmersion (compOpen hB1 y).ι := IsClosedImmersion.iff_isPreimmersion.2
    ⟨inferInstance, by
      rw [Scheme.Opens.range_ι]
      exact isClosed_connectedComponent⟩
  have hCfsa : FiniteSetsInAffines (compOpen hB1 y).toScheme :=
    ProjGlue.finiteSetsInAffines_of_isClosedImmersion (compOpen hB1 y).ι (fsa_X1 hB1)
  obtain ⟨W, hW, hsub⟩ := exists_isAffineOpen_image_of_subset (compOpen hB1 y) hCfsa
    ((hF.image fun x => (leafD hB1).A.F.hom x).insert y) (by
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact mem_connectedComponent
      · exact hFy x hx)
  obtain ⟨z, hz, -⟩ := hsub (Set.mem_insert y _)
  have : IsDomain Γ((compOpen hB1 y).toScheme, W) :=
    @IsIntegral.component_integral _ (isIntegral_compOpen hB1 y) W ⟨⟨z, hz⟩⟩
  have hdom : IsDomain Γ(X1 hB1, (compOpen hB1 y).ι ''ᵁ W) :=
    MulEquiv.isDomain Γ((compOpen hB1 y).toScheme, W)
      ((compOpen hB1 y).ι.appIso W).commRingCatIsoToRingEquiv.toMulEquiv
  obtain ⟨P, hP, hFP⟩ := exists_isAffineOpen_image_of_subset
    ((leafD hB1).A.F.hom ⁻¹ᵁ ((compOpen hB1 y).ι ''ᵁ W))
    (h _ (hW.image_of_isOpenImmersion _) hdom) hF
    (fun x hx => hsub (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
  exact ⟨_, hP.image_of_isOpenImmersion _,
    fun x hx => image_ι_le (compOpen hB1 y) W (image_ι_le _ P hx), hFP⟩

/-! ## 4. `ZProp` -/

/-- `ZProp` holds: finite sets in affines for the total space follow from the same property over
the affine opens of the moduli scheme whose ring of sections is a domain. -/
theorem zProp : ZProp := by
  intro hB1 h F hF
  let S : Set (X1 hB1) := (fun x => (leafD hB1).A.F.hom x) '' F
  let σ := ↥(connectedComponent '' S)
  have : Finite σ := ((hF.image _).image _).to_subtype
  have key : ∀ i : σ, ∃ P : (leafD hB1).A.F.left.Opens, IsAffineOpen P ∧
      (∀ x ∈ P, (leafD hB1).A.F.hom x ∈ (i : Set (X1 hB1))) ∧
      {x | x ∈ F ∧ (leafD hB1).A.F.hom x ∈ (i : Set (X1 hB1))} ⊆ P := by
    rintro ⟨_, y, -, rfl⟩
    exact exists_isAffineOpen_over_comp hB1 h y (hF.subset fun x hx => hx.1) fun x hx => hx.2
  choose P hPaff hPsub hPcov using key
  refine ⟨⨆ i, P i, IsAffineOpen.iSup_of_disjoint hPaff ?_, fun x hx => ?_⟩
  · intro i j hij
    obtain ⟨yi, -, hi⟩ := i.2
    obtain ⟨yj, -, hj⟩ := j.2
    have hne : connectedComponent yi ≠ connectedComponent yj := by
      rw [hi, hj]
      exact fun he => hij (Subtype.ext he)
    change Disjoint (P i) (P j)
    refine disjoint_iff.2 (eq_bot_iff.2 ?_)
    intro x hx
    rw [TopologicalSpace.Opens.mem_inf] at hx
    have h1 := hPsub i x hx.1
    have h2 := hPsub j x hx.2
    rw [← hi] at h1
    rw [← hj] at h2
    exact (Set.disjoint_left.1 (connectedComponent_disjoint hne) h1 h2).elim
  · exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨_, _, ⟨x, hx, rfl⟩, rfl⟩, hPcov _ ⟨hx, mem_connectedComponent⟩⟩

/-- `Y3RouteA.Y3FullThreeRepZ30` from seven printed inputs and the lane propositions `D1`–`G`
(`ZProp` is proved), without `EGAIV17_5_7` and without `RaynaudLNM119Normal`. -/
theorem y3FullThreeRepZ30_of_printed_abproj_z (hL : XDV15.BuzzardXDV15Lit)
    (hM3 : MilneProp207 3) (hR : MilneRem84) (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts)
    (hB4 : ZeroPreservingIsHomLN) (hD1 : D1Prop) (hD2 : D2Prop) (hD3 : D3Prop) (hC1 : C1Prop)
    (hC2 : C2Prop) (hC3 : C3Prop) (hG : GProp) (hM5 : MilneProp207 5) :
    Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_printed_abproj hL hM3 hR hBz hMl hB4 zProp hD1 hD2 hD3 hC1 hC2 hC3 hG hM5

end Y3Buzzard.AbProj
