import ZInQKernel.Contrib.OneProof.AbelianProjective.Interfaces

/-!
# `D2`: the invertible sheaves of a `D1` package have sections on every fibre

Let `R = Γ(X, U)` be a domain, `f : T ⟶ Spec R` the restriction `BU` of the universal family, and
`P` a `D1Package`. For each `i` and every prime `p` of `R`, the fibre of `P.L i` at `p` has a
nonzero global section, that is `1 ≤ h0 f (P.L i) p`.

* By semicontinuity the set of primes `p` with `1 ≤ h0 f (P.L i) p` is closed. Every prime is a
  specialization of the generic point `(0)`, so it suffices to treat `(0)`.
* Flat morphisms lift generalizations, so `(0)` is the image of a point of the nonempty open
  `P.W i`.
* The canonical section of `P.L i` is a frame on `P.W i`, the complement of the support of its zero
  scheme. Its pullback to the generic fibre is a frame on the preimage of `P.W i`, which is
  nonempty, so the pulled-back section is nonzero.
* The generic fibre is proper over the residue field, so its global sections form a
  finite-dimensional vector space (finiteness of Čech cohomology); a nonzero section gives
  `1 ≤ h0`.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace Y3Buzzard.AbProj

namespace D2

section General

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- The structure map of `Spec` of the residue field at `p` sends the closed point to `p`. -/
theorem specMap_residueField_closedPoint (p : PrimeSpectrum R) :
    (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField).base
      (IsLocalRing.closedPoint p.asIdeal.ResidueField) = p := by
  apply PrimeSpectrum.ext
  show Ideal.comap (algebraMap R p.asIdeal.ResidueField)
    (IsLocalRing.maximalIdeal p.asIdeal.ResidueField) = p.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
    Ideal.ker_algebraMap_residueField]

/-- In a domain, the zero ideal specializes to every prime. -/
theorem bot_specializes [IsDomain R] (p : PrimeSpectrum R) :
    (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ⤳ p :=
  (PrimeSpectrum.le_iff_specializes _ p).1 ((PrimeSpectrum.asIdeal_le_asIdeal _ p).1 bot_le)

/-- Over a noetherian domain, semicontinuity reduces `1 ≤ h0` at every prime to the generic
point. -/
theorem one_le_h0_of_bot [IsDomain R] [IsNoetherianRing R] [IsProper f] [Flat f]
    (M : T.Modules) (hM : M.IsInvertible) (h : 1 ≤ h0 f M ⟨⊥, inferInstance⟩)
    (p : PrimeSpectrum R) : 1 ≤ h0 f M p :=
  (bot_specializes p).mem_closed (isClosed_setOf_le_h0 f M hM 1) h

/-- For `f` flat and `R` a domain, every nonempty open of `T` contains a point over the generic
point. -/
theorem exists_mem_map_eq_bot [IsDomain R] [Flat f] (W : T.Opens) (hW : (W : Set T).Nonempty) :
    ∃ x ∈ W, f.base x = ⟨⊥, inferInstance⟩ := by
  obtain ⟨w, hw⟩ := hW
  obtain ⟨x, hxw, hx⟩ := Flat.generalizingMap f (bot_specializes (f.base w))
  exact ⟨x, hxw.mem_open W.isOpen hw, hx⟩

/-- A global section that is a frame on `V` pulls back to a nonzero global section as soon as the
preimage of `V` is nonempty. -/
theorem unit_app_ne_zero {X X' : Scheme.{0}} (p : X' ⟶ X) (M : X.Modules)
    (σ : M.presheaf.obj (Opposite.op ⊤)) {V : X.Opens} (hσ : Scheme.Modules.IsFrameOn σ V)
    (y : X') (hy : p.base y ∈ V) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) ⊤ σ ≠
      0 := by
  intro h0
  have hbij := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul p M σ
    (fun W hW => hσ le_top hW) ((TopologicalSpace.Opens.map p.base).obj V) le_rfl
  have : Nonempty ((TopologicalSpace.Opens.map p.base).obj V) := ⟨⟨y, hy⟩⟩
  have := Scheme.component_nontrivial X' ((TopologicalSpace.Opens.map p.base).obj V)
  refine one_ne_zero (hbij.1 ?_)
  simp only [h0]
  rw [one_smul, zero_smul]
  exact map_zero _

/-- Global sections of an invertible sheaf on a scheme proper over a field are
finite-dimensional. -/
theorem finite_sections {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
    [IsProper π] (M : X.Modules) (hM : M.IsInvertible) :
    @Module.Finite K (M.presheaf.obj (Opposite.op ⊤)) _ _
      (Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤) := by
  let inst := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M ⊤
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let 𝒦 := P2MW.S_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField.P2mSemicontH0.coverOfCompact
    X
  have := ((OModulePresheaf.cechFinite_iff _ 𝒦).1
    (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial π M hM.exists_trivialization 𝒦)).1
  exact Module.Finite.equiv
    (P2MW.S_AlgebraicGeometry_Scheme_Modules_isClosed_setOf_le_finrank_sections_pullback_residueField.P2mSemicontH0.H0Equiv
      π M 𝒦)

/-- If a global section of an invertible sheaf is a frame on an open containing a point over `p`,
then `1 ≤ h0` at `p`. -/
theorem one_le_h0_of_mem [IsProper f] (L : T.Modules) (hL : L.IsInvertible)
    (σ : L.presheaf.obj (Opposite.op ⊤)) {W : T.Opens} (hσ : Scheme.Modules.IsFrameOn σ W)
    (p : PrimeSpectrum R) (x : T) (hxW : x ∈ W) (hx : f.base x = p) : 1 ≤ h0 f L p := by
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField) x
    (IsLocalRing.closedPoint _) (hx.trans (specMap_residueField_closedPoint p).symm)
  have hτ := unit_app_ne_zero (bcFst f p.asIdeal.ResidueField) L σ hσ y
    (show (bcFst f p.asIdeal.ResidueField).base y ∈ W from hy.symm ▸ hxW)
  let inst := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (bcSnd f p.asIdeal.ResidueField)
    (bcMod f p.asIdeal.ResidueField L) ⊤
  have := finite_sections (bcSnd f p.asIdeal.ResidueField) (bcMod f p.asIdeal.ResidueField L)
    (hL.pullback _)
  have hpos : 0 < Module.finrank p.asIdeal.ResidueField
      ((bcMod f p.asIdeal.ResidueField L).presheaf.obj (Opposite.op ⊤)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hτ⟩
  exact Nat.one_le_iff_ne_zero.2 hpos.ne'

/-- An invertible sheaf with a section whose zero scheme has support the complement of a nonempty
open has `1 ≤ h0` at every prime, for `f` proper and flat over a noetherian domain. -/
theorem one_le_h0_of_support_eq [IsDomain R] [IsNoetherianRing R] [IsProper f] [Flat f]
    (L : T.Modules) (hL : L.IsInvertible) (s : 𝟙_ T.Modules ⟶ L) (W : T.Opens)
    (hW : (W : Set T).Nonempty)
    (hs : ((Scheme.Modules.zeroSchemeIdeal s).support : Set T) = (W : Set T)ᶜ)
    (p : PrimeSpectrum R) : 1 ≤ h0 f L p := by
  refine one_le_h0_of_bot f L hL ?_ p
  obtain ⟨x, hxW, hx⟩ := exists_mem_map_eq_bot f W hW
  exact one_le_h0_of_mem f L hL _
    (hL.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal s W
      (by rw [hs]; exact disjoint_compl_right)) _ x hxW hx

end General

end D2

/-- `D2`: for every affine open `U` of the moduli scheme with `Γ(X, U)` a domain, every invertible
sheaf of a `D1` package has a nonzero section on every fibre. -/
theorem d2Prop_holds : D2Prop := by
  intro hB1 U hU hdom P i p
  have : IsLocallyNoetherian (X1 hB1) := by
    have := SmoothNormal.smooth_leafD hB1
    exact LocallyOfFiniteType.isLocallyNoetherian (leafD hB1).X.hom
  have : IsNoetherianRing Γ(X1 hB1, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := (BU hB1 hU).proper
  have : Flat (BU hB1 hU).F.hom := by
    have := (BU hB1 hU).smooth
    have := SmoothOfRelativeDimension.smooth 2 (BU hB1 hU).F.hom
    infer_instance
  exact D2.one_le_h0_of_support_eq (BU hB1 hU).F.hom (P.L i) (P.isInvertible i) (P.s i) (P.W i)
    (P.nonempty i) (P.support_eq i) p

end Y3Buzzard.AbProj
