import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces
import ZInQKernel.Contrib.OneProof.AbelianProjective.Utils

/-!
# The third step of the chain: local relative ampleness

`C3Prop` says: if the fibre condition holds at `p` and some power `L ^ (3 (d + 1))` has a
projective presentation over a basic open `D(g)` containing `p`, then some power of `L` has an
affine frame cover over a basic open containing `p`.

Proof. Let `φ : T_g ⟶ ℙᴺ` be the map of the presentation.
* Base change of the presentation to the geometric point over `p` gives a presentation of a power
  of the fibre of `L`; by the fibre condition its map to projective space is finite. Hence every
  fibre of `φ` over a point of `ℙᴺ` lying over `p` is finite, and `φ` is quasi-finite at every point
  of `T_g` over `p`.
* The quasi-finite locus of `φ` is open (Zariski's main theorem), and `T_g ⟶ D(g)` is proper, so
  there is a basic open `D(h) ∋ p` inside `D(g)` over which `φ` is quasi-finite. Over `D(h)` the
  map `φ` is proper and quasi-finite, hence finite, hence affine; so the preimages of the standard
  charts over `D(h)` are affine.
* The sections of the presentation, restricted to `T_h`, are frames exactly on these preimages
  (the ratio identity of the presentation shows that a section is a frame only inside its chart).
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace Y3Buzzard.AbProj

/-! ## 1. Generalities -/

section Generalities

/-- A pullback square through a monomorphism. -/
theorem isPullback_of_comp_mono {C : Type*} [Category C] {P X X₀ Y Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {ι : X ⟶ X₀} {f : X₀ ⟶ Z} {g : Y ⟶ Z} [Mono ι]
    (h : IsPullback (fst ≫ ι) snd f g) : IsPullback fst snd (ι ≫ f) g := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd (by simpa using h.w)) ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => h.lift (s.fst ≫ ι) s.snd (by simpa using s.condition)) ?_ ?_ ?_
  · intro s
    rw [← cancel_mono ι, Category.assoc, h.lift_fst]
  · intro s
    exact h.lift_snd _ _ _
  · intro s m h₁ h₂
    apply h.hom_ext
    · rw [h.lift_fst, ← Category.assoc, h₁]
    · rw [h.lift_snd, h₂]

/-- Points of a pullback square of schemes over compatible points. -/
theorem exists_preimage_of_isPullback {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y) (hxy : f x = g y) :
    ∃ z : P, fst z = x ∧ snd z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hz₁]
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, hz₂]

/-- Affine frame covers transport along isomorphisms of sheaves of modules. -/
theorem affineFrameCover_of_iso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M')
    (h : AffineFrameCover M) : AffineFrameCover M' := by
  obtain ⟨N, σ, V, hV, hσ⟩ := h
  refine ⟨N, fun i => e.hom.app ⊤ (σ i), V, hV, fun i => ⟨(hσ i).1, (hσ i).2.1.map_iso e, ?_⟩⟩
  intro W hW
  apply (hσ i).2.2 W
  have hx : e.inv.app ⊤ (e.hom.app ⊤ (σ i)) = σ i := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app]
    rfl
  have := hW.map_iso e.symm
  rwa [Iso.symm_hom, hx] at this

end Generalities

/-! ## 2. Frame loci of a projective presentation -/

section FrameLoci

variable {R : Type} [CommRing R]

/-- On the chart `D₊(X j)`, the ratio `X i / X j` is invertible only on `D₊(X i)`. -/
theorem basicOpen_ratio_le (N : ℕ) (i j : Fin (N + 1)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).basicOpen
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (MvPolynomial.X j) (ProjSpace.ratio R N j i)) ≤
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) := by
  intro y hy
  have hyj : y ∈ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos).opensRange := by
    rw [Proj.opensRange_awayι]
    exact (Scheme.basicOpen_le _ _) hy
  obtain ⟨z, rfl⟩ := hyj
  have hz : z ∈ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos ⁻¹ᵁ
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).basicOpen
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
            (MvPolynomial.X j) (ProjSpace.ratio R N j i)) := hy
  rw [Scheme.preimage_basicOpen] at hz
  have key : (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv (ProjSpace.ratio R N j i)) =
      (Spec _).basicOpen ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos).app _
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
            (MvPolynomial.X j) (ProjSpace.ratio R N j i))) := by
    rw [← Proj.awayToSection_awayι_appLE _ (ProjSpace.X_mem_one R N j) one_pos,
      ConcreteCategory.comp_apply, Scheme.Hom.appLE, ConcreteCategory.comp_apply,
      Scheme.basicOpen_res, top_inf_eq]
  rw [← key, basicOpen_eq_of_affine] at hz
  show z ∈ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) (ProjSpace.X_mem_one R N j) one_pos ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)
  rw [Proj.awayι_preimage_basicOpen _ (ProjSpace.X_mem_one R N j) one_pos
    (ProjSpace.X_mem_one R N i) one_pos]
  convert hz using 2
  simp [HomogeneousLocalization.Away.isLocalizationElem, ProjSpace.ratio]

/-- A section of a presentation is a frame only inside its chart. -/
theorem le_pullbackChart_of_isFrameOn {X : Scheme.{0}} {M : X.Modules}
    {f : X ⟶ Spec (CommRingCat.of R)} {N : ℕ} (P : M.ProjPresentation f N) (i : Fin (N + 1))
    {U : X.Opens} (hU : Scheme.Modules.IsFrameOn (P.σ i) U) :
    U ≤ ProjSpace.pullbackChart P.toProj i := by
  intro x hxU
  have hx : x ∈ P.toProj ⁻¹ᵁ (⨆ j : Fin (N + 1), Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)) := by
    rw [iSup_basicOpen_X_eq_top R N]
    trivial
  rw [Scheme.Hom.preimage_iSup] at hx
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  have hWC : U ⊓ P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) ≤ P.toProj ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) :=
    inf_le_right
  have hfj := P.frame j _ hWC
  have hfi := hU.bijective le_top (inf_le_left : U ⊓ P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) ≤ U)
  have hrW := Scheme.Modules.presheaf_map_homOfLE_eq_smul le_top hWC (P.app_ratio_smul j i).symm
  obtain ⟨b, hb⟩ := hfi.2 (M.presheaf.map (homOfLE (le_top : U ⊓ P.toProj ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) ≤ ⊤)).op (P.σ j))
  have hba : b * X.presheaf.map (homOfLE hWC).op (P.toProj.app _
      (Proj.awayToSection _ _ (ProjSpace.ratio R N j i))) = 1 := by
    apply hfj.1
    simp only [one_smul, mul_smul]
    rw [← hrW]
    exact hb
  have hunit : IsUnit (X.presheaf.map (homOfLE hWC).op (P.toProj.app _
      (Proj.awayToSection _ _ (ProjSpace.ratio R N j i)))) :=
    isUnit_iff_exists_inv'.2 ⟨b, hba⟩
  have hxW : x ∈ U ⊓ P.toProj ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) := ⟨hxU, hj⟩
  rw [← Scheme.basicOpen_of_isUnit X hunit, Scheme.basicOpen_res] at hxW
  have hxb := hxW.2
  rw [← Scheme.preimage_basicOpen] at hxb
  exact basicOpen_ratio_le N i j hxb

end FrameLoci

/-! ## 3. The fibre over `p` -/

section Fibre

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- The geometric point over `p` maps to `p`. -/
theorem specMap_geomField_apply (p : PrimeSpectrum R) (z : PrimeSpectrum (geomField p)) :
    Spec.map (CommRingCat.ofHom (algebraMap R (geomField p))) z = p := by
  refine (Spec.map_apply (CommRingCat.ofHom (algebraMap R (geomField p))) z).trans ?_
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (algebraMap R (geomField p)) z.asIdeal = p.asIdeal
  rw [Ideal.eq_bot_of_prime z.asIdeal, ← RingHom.ker_eq_comap_bot,
    IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (geomField p),
    RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField (geomField p)).injective,
    Ideal.ker_algebraMap_residueField]

variable {p : PrimeSpectrum R} {g : R} (hg : g ∉ p.asIdeal)
include hg

theorem range_bcFst_subset :
    Set.range (bcFst f (geomField p)) ⊆ Set.range (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  show f (bcFst f (geomField p) z) ∈ PrimeSpectrum.basicOpen g
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have e := specMap_geomField_apply p (bcSnd f (geomField p) z)
  have hp : p ∈ PrimeSpectrum.basicOpen g := hg
  rw [← e] at hp
  exact hp

/-- The base change to the geometric point over `p`, as a scheme over `T_g`. -/
def bcLift : bc f (geomField p) ⟶ TV f (PrimeSpectrum.basicOpen g) :=
  IsOpenImmersion.lift (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι (bcFst f (geomField p))
    (range_bcFst_subset f hg)

theorem bcLift_ι : bcLift f hg ≫ (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι = bcFst f (geomField p) :=
  IsOpenImmersion.lift_fac _ _ _

theorem isPullback_bcLift : IsPullback (bcLift f hg) (bcSnd f (geomField p))
    (fV f (PrimeSpectrum.basicOpen g))
    (Spec.map (CommRingCat.ofHom (algebraMap R (geomField p)))) := by
  apply isPullback_of_comp_mono
  rw [bcLift_ι]
  exact IsPullback.of_hasPullback f _

/-- The pullback of a power of `L` to the base change, as a power of the pullback of `L`. -/
def bcModIso (L : T.Modules) (n : ℕ) :
    (Scheme.Modules.pullback (bcLift f hg)).obj
        (resMod f (PrimeSpectrum.basicOpen g) (L.tensorPowFLT n)) ≅
      (bcMod f (geomField p) L).tensorPowFLT n :=
  (Scheme.Modules.pullbackComp (bcLift f hg) (f ⁻¹ᵁ PrimeSpectrum.basicOpen g).ι).app _ ≪≫
    (Scheme.Modules.pullbackCongr (bcLift_ι f hg)).app _ ≪≫
      pullbackTensorPowFLTIso (bcFst f (geomField p)) L n

variable {f}

/-- Under the fibre condition, the fibres of a presentation over `D(g)` above points over `p` are
finite. -/
theorem finite_preimage_singleton_of_fibreCond {L : T.Modules} (hFC : FibreCond f L p) {d N : ℕ}
    (P : (resMod f (PrimeSpectrum.basicOpen g) (L.tensorPowFLT (3 * (d + 1)))).ProjPresentation
      (fV f (PrimeSpectrum.basicOpen g)) N)
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hy : ProjSpace.π R N y = p) :
    (P.toProj ⁻¹' {y}).Finite := by
  obtain ⟨P', -, hcomm, hsq⟩ :=
    Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (isPullback_bcLift f hg) P
  have hfin : IsFinite P'.toProj := hFC.2 d N (ProjPresentation.ofIso (bcModIso f hg L _) P')
  rcases (P.toProj ⁻¹' {y}).eq_empty_or_nonempty with hne | ⟨x₀, hx₀⟩
  · rw [hne]
    exact Set.finite_empty
  have hx₀' : P.toProj x₀ = y := hx₀
  have h₁ := congrArg (fun φ => φ x₀) P.toProj_π
  simp only [Scheme.Hom.comp_apply] at h₁
  have hx₀p : fV f (PrimeSpectrum.basicOpen g) x₀ =
      Spec.map (CommRingCat.ofHom (algebraMap R (geomField p)))
        (IsLocalRing.closedPoint (geomField p)) :=
    h₁.symm.trans ((congrArg (ProjSpace.π R N) hx₀').trans
      (hy.trans (specMap_geomField_apply p _).symm))
  obtain ⟨z₀, hz₀, -⟩ := exists_preimage_of_isPullback (isPullback_bcLift f hg) x₀ _ hx₀p
  have hy' : ProjSpace.map R (geomField p) N (P'.toProj z₀) = y := by
    have h₂ := congrArg (fun φ => φ z₀) hcomm
    simp only [Scheme.Hom.comp_apply] at h₂
    exact h₂.trans ((congrArg P.toProj hz₀).trans hx₀')
  refine ((P'.toProj.finite_preimage_singleton (P'.toProj z₀)).image (bcLift f hg)).subset ?_
  intro x hx
  have hx' : P.toProj x = y := hx
  obtain ⟨z, hz₁, hz₂⟩ := exists_preimage_of_isPullback hsq x (P'.toProj z₀) (hx'.trans hy'.symm)
  exact ⟨z, hz₂, hz₁⟩

/-- Under the fibre condition, a presentation over `D(g)` is quasi-finite at every point over
`p`. -/
theorem quasiFiniteAt_of_fibreCond [IsProper f] {L : T.Modules} (hFC : FibreCond f L p) {d N : ℕ}
    (P : (resMod f (PrimeSpectrum.basicOpen g) (L.tensorPowFLT (3 * (d + 1)))).ProjPresentation
      (fV f (PrimeSpectrum.basicOpen g)) N)
    (x : TV f (PrimeSpectrum.basicOpen g)) (hx : fV f (PrimeSpectrum.basicOpen g) x = p) :
    P.toProj.QuasiFiniteAt x := by
  have : LocallyOfFiniteType (P.toProj ≫ ProjSpace.π R N) := by
    rw [P.toProj_π]
    infer_instance
  have : LocallyOfFiniteType P.toProj := locallyOfFiniteType_of_comp P.toProj (ProjSpace.π R N)
  have h₁ := congrArg (fun φ => φ x) P.toProj_π
  simp only [Scheme.Hom.comp_apply] at h₁
  have hfin := finite_preimage_singleton_of_fibreCond hg hFC P (P.toProj x) (h₁.trans hx)
  have : Finite (P.toProj.fiber (P.toProj x)) :=
    (P.toProj.fiberHomeo (P.toProj x)).finite_iff.mpr hfin.to_subtype
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

end Fibre

/-! ## 4. Finiteness over a basic open -/

section Finiteness

/-- Opens over a composite. -/
theorem preimage_inf_preimage {X Y S : Scheme.{0}} (φ : X ⟶ Y) (π : Y ⟶ S) (q : X ⟶ S)
    (hφ : φ ≫ π = q) (W : S.Opens) (A : Y.Opens) :
    q ⁻¹ᵁ W ⊓ φ ⁻¹ᵁ A = φ ⁻¹ᵁ (A ⊓ π ⁻¹ᵁ W) := by
  subst hφ
  ext x
  exact and_comm

/-- Preimages of affine opens under a map that is affine over an open containing them. -/
theorem isAffineOpen_preimage_of_isAffineHom_restrict {X Y : Scheme.{0}} (φ : X ⟶ Y)
    (V : Y.Opens) [IsAffineHom (φ ∣_ V)] {A : Y.Opens} (hA : IsAffineOpen A) (hAV : A ≤ V) :
    IsAffineOpen (φ ⁻¹ᵁ A) := by
  have hA' : IsAffineOpen (V.ι ⁻¹ᵁ A) :=
    hA.preimage_of_isOpenImmersion V.ι (by rwa [Scheme.Opens.opensRange_ι])
  have hB := (hA'.preimage (φ ∣_ V)).image_of_isOpenImmersion (φ ⁻¹ᵁ V).ι
  have e1 : (φ ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ A) = (φ ⁻¹ᵁ V).ι ⁻¹ᵁ (φ ⁻¹ᵁ A) := by
    rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
  rw [e1, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (Scheme.Hom.preimage_mono _ hAV)] at hB
  exact hB

/-- The restriction of an open immersion to an open inside its range is an isomorphism. -/
theorem isIso_morphismRestrict_ι {X : Scheme.{0}} (U W : X.Opens) (hWU : W ≤ U) :
    IsIso (U.ι ∣_ W) := by
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.mpr fun y _ => ?_)
  obtain ⟨x, hx⟩ : y.1 ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hWU y.2
  have hxW : x ∈ U.ι ⁻¹ᵁ W := by
    show U.ι x ∈ W
    rw [hx]
    exact y.2
  refine ⟨⟨x, hxW⟩, ?_⟩
  apply Subtype.ext
  have h := congrArg (fun φ => φ (⟨x, hxW⟩ : U.ι ⁻¹ᵁ W)) (morphismRestrict_ι U.ι W)
  simp only at h
  exact h.trans hx

/-- Restrictions over an open of a composite with a separated map. -/
theorem isProper_morphismRestrict_of_comp {X Y S : Scheme.{0}} (a : X ⟶ Y) (π : Y ⟶ S)
    (q : X ⟶ S) (h : a ≫ π = q) (W : S.Opens) (hq : IsProper (q ∣_ W))
    (hπ : IsSeparated (π ∣_ W)) : IsProper (a ∣_ (π ⁻¹ᵁ W)) := by
  subst h
  rw [morphismRestrict_comp] at hq
  exact @IsProper.of_comp _ _ _ (a ∣_ (π ⁻¹ᵁ W)) (π ∣_ W) hq hπ

/-- A proper map restricted to an open subscheme containing the preimage of `W`. -/
theorem isProper_morphismRestrict_ι_comp {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f]
    (U' : X.Opens) (W : S.Opens) (hW : f ⁻¹ᵁ W ≤ U') : IsProper ((U'.ι ≫ f) ∣_ W) := by
  rw [morphismRestrict_comp]
  have : IsIso (U'.ι ∣_ (f ⁻¹ᵁ W)) := isIso_morphismRestrict_ι _ _ hW
  have : IsProper (f ∣_ W) := IsZariskiLocalAtTarget.restrict ‹_› W
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper (U'.ι ∣_ (f ⁻¹ᵁ W))
    (f ∣_ W)).mpr ‹_›

/-- Basic opens of `Spec R` are affine. -/
theorem isAffineOpen_basicOpen_spec {R : Type} [CommRing R] (h : R) :
    IsAffineOpen (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen h) := by
  have hD := (isAffineOpen_top (Spec (CommRingCat.of R))).basicOpen ((Scheme.ΓSpecIso _).inv h)
  rwa [basicOpen_eq_of_affine] at hD

variable {R : Type} [CommRing R] {T : Scheme.{0}} {f : T ⟶ Spec (CommRingCat.of R)} [IsProper f]

/-- A basic open around `p` inside an open `U` over which a presentation over `U` is
quasi-finite, given quasi-finiteness at the points over `p`. -/
theorem exists_basicOpen_quasiFiniteAt {M : T.Modules} {p : PrimeSpectrum R} {N : ℕ}
    {U : (Spec (CommRingCat.of R)).Opens} (hpU : p ∈ U)
    (P : (resMod f U M).ProjPresentation (fV f U) N)
    (hqf : ∀ x : TV f U, fV f U x = p → P.toProj.QuasiFiniteAt x) :
    ∃ h : R, h ∉ p.asIdeal ∧ (PrimeSpectrum.basicOpen h : (Spec (CommRingCat.of R)).Opens) ≤ U ∧
      ∀ x : TV f U, fV f U x ∈ PrimeSpectrum.basicOpen h → P.toProj.QuasiFiniteAt x := by
  have : LocallyOfFiniteType (P.toProj ≫ ProjSpace.π R N) := by
    rw [P.toProj_π]
    infer_instance
  have : LocallyOfFiniteType P.toProj := locallyOfFiniteType_of_comp P.toProj (ProjSpace.π R N)
  have : IsProper (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› _
  have hC : IsClosed {x : TV f U | ¬ P.toProj.QuasiFiniteAt x} :=
    P.toProj.isOpen_quasiFiniteAt.isClosed_compl
  have hO := U.ι.isOpenEmbedding.isOpenMap _ ((f ∣_ U).isClosedMap _ hC).isOpen_compl
  have hι : ∀ x : TV f U, U.ι ((f ∣_ U) x) = fV f U x := fun x => by
    have h := congrArg (fun φ => φ x) (morphismRestrict_ι f U)
    simp only [Scheme.Hom.comp_apply] at h
    exact h
  have hpO : p ∈ U.ι '' ((f ∣_ U) '' {x : TV f U | ¬ P.toProj.QuasiFiniteAt x})ᶜ := by
    refine ⟨⟨p, hpU⟩, ?_, rfl⟩
    rintro ⟨x, hx, hxp⟩
    exact hx (hqf x ((hι x).symm.trans (congrArg U.ι hxp)))
  obtain ⟨_, ⟨h, rfl⟩, hph, hhO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpO hO
  refine ⟨h, hph, fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨w, -, rfl⟩ := hhO hq
    exact w.2
  · by_contra hnx
    obtain ⟨w, hw, hwx⟩ := hhO hx
    exact hw ⟨x, hnx, U.ι.isOpenEmbedding.injective ((hι x).trans hwx.symm)⟩

/-- Over an open `W ≤ U` where the presentation is quasi-finite, its map is finite. -/
theorem isFinite_morphismRestrict {M : T.Modules} {N : ℕ} {U : (Spec (CommRingCat.of R)).Opens}
    (P : (resMod f U M).ProjPresentation (fV f U) N) {W : (Spec (CommRingCat.of R)).Opens}
    (hWU : W ≤ U) (hqf : ∀ x : TV f U, fV f U x ∈ W → P.toProj.QuasiFiniteAt x) :
    IsFinite (P.toProj ∣_ (ProjSpace.π R N ⁻¹ᵁ W)) := by
  have : LocallyOfFiniteType (P.toProj ≫ ProjSpace.π R N) := by
    rw [P.toProj_π]
    infer_instance
  have : LocallyOfFiniteType P.toProj := locallyOfFiniteType_of_comp P.toProj (ProjSpace.π R N)
  have : LocallyQuasiFinite (P.toProj ∣_ (ProjSpace.π R N ⁻¹ᵁ W)) := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    refine top_le_iff.mp fun x _ => ?_
    have hx : P.toProj.QuasiFiniteAt ((P.toProj ⁻¹ᵁ ProjSpace.π R N ⁻¹ᵁ W).ι x) := by
      apply hqf
      have h := congrArg (fun φ => φ ((P.toProj ⁻¹ᵁ ProjSpace.π R N ⁻¹ᵁ W).ι x)) P.toProj_π
      simp only [Scheme.Hom.comp_apply] at h
      show f ((f ⁻¹ᵁ U).ι ((P.toProj ⁻¹ᵁ ProjSpace.π R N ⁻¹ᵁ W).ι x)) ∈ W
      rw [← h]
      exact x.2
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at hx
    exact hx
  have : IsProper (P.toProj ∣_ (ProjSpace.π R N ⁻¹ᵁ W)) := by
    have : IsSeparated (ProjSpace.π R N ∣_ W) :=
      IsZariskiLocalAtTarget.restrict (ProjSpace.isProper_π R N).toIsSeparated W
    have : IsProper ((fV f U) ∣_ W) :=
      isProper_morphismRestrict_ι_comp f (f ⁻¹ᵁ U) W (Scheme.Hom.preimage_mono f hWU)
    exact isProper_morphismRestrict_of_comp P.toProj (ProjSpace.π R N) (fV f U) P.toProj_π W
      ‹_› ‹_›
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

omit [IsProper f] in
/-- The charts of the presentation over an affine open where its map is finite are affine. -/
theorem isAffineOpen_preimage_chart {M : T.Modules} {N : ℕ} {U : (Spec (CommRingCat.of R)).Opens}
    (P : (resMod f U M).ProjPresentation (fV f U) N) {W : (Spec (CommRingCat.of R)).Opens}
    (hW : IsAffineOpen W) (hfin : IsFinite (P.toProj ∣_ (ProjSpace.π R N ⁻¹ᵁ W)))
    (i : Fin (N + 1)) :
    IsAffineOpen (P.toProj ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i) ⊓ ProjSpace.π R N ⁻¹ᵁ W)) := by
  refine isAffineOpen_preimage_of_isAffineHom_restrict P.toProj _ ?_ inf_le_right
  have hXi := isAffineOpen_basicOpen_X R N i
  have : IsAffine (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i)) := hXi
  have := isAffineHom_of_isAffine ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule
    (Fin (N + 1)) R) (MvPolynomial.X i)).ι ≫ ProjSpace.π R N)
  have H := (hW.preimage ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X i)).ι ≫ ProjSpace.π R N)).image_of_isOpenImmersion
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)).ι
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at H
  exact H

end Finiteness

/-! ## 5. The affine frame cover over a smaller basic open -/

section Cover

variable {R : Type} [CommRing R] {T : Scheme.{0}} {f : T ⟶ Spec (CommRingCat.of R)}

/-- A presentation over `U` whose charts over `W ≤ U` are affine restricts to an affine frame
cover over `W`. -/
theorem affineFrameCover_of_presentation {M : T.Modules} (hM : M.IsInvertible) {N : ℕ}
    {U W : (Spec (CommRingCat.of R)).Opens} (hWU : W ≤ U)
    (P : (resMod f U M).ProjPresentation (fV f U) N)
    (hA : ∀ i, IsAffineOpen (P.toProj ⁻¹ᵁ (Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) ⊓
        ProjSpace.π R N ⁻¹ᵁ W))) :
    AffineFrameCover (resMod f W M) := by
  have hle : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := Scheme.Hom.preimage_mono f hWU
  have hj : T.homOfLE hle ≫ (f ⁻¹ᵁ U).ι = (f ⁻¹ᵁ W).ι := Scheme.homOfLE_ι _ _
  have hMU : (resMod f U M).IsInvertible :=
    Scheme.Modules.IsInvertible.pullback (f ⁻¹ᵁ U).ι hM
  refine affineFrameCover_of_iso ((Scheme.Modules.pullbackComp (T.homOfLE hle)
    (f ⁻¹ᵁ U).ι).app M ≪≫ (Scheme.Modules.pullbackCongr hj).app M) ?_
  have hcov : ⨆ i, ProjSpace.pullbackChart P.toProj i = ⊤ := by
    show ⨆ i, P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i) = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen_X_eq_top]
    rfl
  refine ⟨N, fun i => ((Scheme.Modules.pullbackPushforwardAdjunction (T.homOfLE hle)).unit.app
      (resMod f U M)).app ⊤ (P.σ i),
    fun i => T.homOfLE hle ⁻¹ᵁ ProjSpace.pullbackChart P.toProj i, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [← Scheme.Hom.preimage_iSup, hcov]
    rfl
  · refine (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (T.homOfLE hle)).mp ?_
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.opensRange_homOfLE]
    have := hA i
    rw [← preimage_inf_preimage P.toProj (ProjSpace.π R N) (fV f U) P.toProj_π W] at this
    exact this
  · exact fun W' _ hW' => Scheme.Modules.bijective_smul_unit_app_of_bijective_smul
      (T.homOfLE hle) _ (P.σ i) (P.frame i) W' hW'
  · intro W' hW' z hz
    obtain ⟨V, hjV, hV⟩ := Scheme.Modules.exists_frame_of_frame_pullback (T.homOfLE hle) _ hMU
      (P.σ i) z ⟨W', hz, fun V hV => hW' le_top hV⟩
    exact le_pullbackChart_of_isFrameOn P i (fun V' _ hV' => hV V' hV') hjV

/-- `C3` for a proper scheme over `Spec R`. -/
theorem locRelAmple_of_c2Out [IsProper f] (L : T.Modules) (hL : L.IsInvertible)
    (p : PrimeSpectrum R) (hFC : FibreCond f L p) (hC2 : C2Out f L p) : LocRelAmple f L p := by
  obtain ⟨d, g, hg, N, ⟨P⟩⟩ := hC2
  obtain ⟨h, hh, hhg, hqf⟩ := exists_basicOpen_quasiFiniteAt (U := PrimeSpectrum.basicOpen g) hg P
    (fun x hx => quasiFiniteAt_of_fibreCond hg hFC P x hx)
  have hfin := isFinite_morphismRestrict P hhg hqf
  exact ⟨3 * d + 2, h, hh, affineFrameCover_of_presentation (hL.tensorPowFLT _) hhg P
    (fun i => isAffineOpen_preimage_chart P (isAffineOpen_basicOpen_spec h) hfin i)⟩

end Cover

/-- **C3**: the fibre condition and a presentation over a basic open around `p` give local
relative ampleness at `p`. -/
theorem c3Prop_holds : C3Prop := by
  intro hB1 U hU _ L hL p hFC hC2
  have := (BU hB1 hU).proper
  exact locRelAmple_of_c2Out L hL p hFC hC2

end Y3Buzzard.AbProj
