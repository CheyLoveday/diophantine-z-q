import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohNat

/-!
# The Ext ↔ continuous cohomology isomorphism is an isomorphism of δ-functors (PROVED)

For a compact group `G` (no total disconnectedness needed):

* `extContEquiv r N : Ext^r_{DiscMod G}(ℤ, N) ≃+ contH r N`: the dimension-shifting isomorphism of
  `AppEContCohNat`, now as a definition (recursion on `r`; degree zero `extContH0AddEquiv`, degree
  `r + 1` the unique iso with `e ∘ δ_Ext = δ_cts ∘ e` along `injSES N`);
* `extContEquiv_naturality`: natural in `N`;
* **`extContEquiv_δ`**: for EVERY short exact sequence `S` of discrete modules and every
  `h : q + 1 = r`, `e (ξ.comp hS.extClass h) = δ_S (e ξ)`, with `δ_S` Mathlib's homology-sequence
  connecting map of `contSC_shortExact hS`. The `Ext` side uses the composition order of
  `GSData.coneB` (`x.comp extClass h`). Proof: map `S` to `injSES S.X₁` (identity on `S.X₁`, the
  middle map by injectivity of `I(S.X₁)`, the induced map on cokernels), then δ-naturality on both
  sides and naturality of `e`;
* `contCohδ`, `extContCohEquiv`, `milneADTExtContCoh_delta`: the same on `continuousCohomology`
  (through `contHomologyIso`), with lane (c)'s naturality conjunct verbatim.

No local instances.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.Even.AppE

section Delta

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [HasExt.{w} (DiscMod G)]

/-- Natural families of isomorphisms in degree `r`. -/
abbrev ExtContNatFam (r : ℕ) :=
  {e : ∀ N : DiscMod G, Ext.{w} (trivialZDisc G) N r ≃+ contH r N //
    ∀ {N N' : DiscMod G} (f : N ⟶ N') (ξ : Ext.{w} (trivialZDisc G) N r),
      e N' (extTm (trivialZDisc G) r f ξ) = contHm r f (e N ξ)}

theorem extContNatFam_ker (r : ℕ) (e : ExtContNatFam.{w} (G := G) r) (N : DiscMod G)
    (t : Ext.{w} (trivialZDisc G) (cokernel (Injective.ι N)) r) :
    extδ (trivialZDisc G) r N t = 0 ↔ contδ r N (e.1 (cokernel (Injective.ι N)) t) = 0 := by
  rw [extδ_eq_zero_iff, contδ_eq_zero_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨e.1 (Injective.under N) s, (e.2 (cokernel.π (Injective.ι N)) s).symm⟩
  · rintro ⟨h, hh⟩
    obtain ⟨s, rfl⟩ := (e.1 (Injective.under N)).surjective h
    refine ⟨s, (e.1 (cokernel (Injective.ι N))).injective ?_⟩
    rw [e.2, hh]

/-- One dimension-shifting step. -/
def extContNatFamNext (r : ℕ) (e : ExtContNatFam.{w} (G := G) r) :
    ExtContNatFam.{w} (G := G) (r + 1) :=
  ⟨fun N => addEquivOfSurjective (extδ (trivialZDisc G) r N) (extδ_surjective _ r N)
      (contδ r N) (contδ_surjective r N) (e.1 (cokernel (Injective.ι N)))
      (extContNatFam_ker r e N), fun {N N'} f t => by
    obtain ⟨t, rfl⟩ := extδ_surjective (trivialZDisc G) r N t
    rw [← extδ_naturality, addEquivOfSurjective_apply, addEquivOfSurjective_apply, e.2,
      contδ_naturality]⟩

/-- The natural families in all degrees. -/
def extContNatSeq : ∀ r : ℕ, ExtContNatFam.{w} (G := G) r
  | 0 => ⟨fun N => extContH0AddEquiv.{w} N, fun f ξ => extContH0AddEquiv_naturality f ξ⟩
  | r + 1 => extContNatFamNext r (extContNatSeq r)

/-- **The chosen isomorphism** `Ext^r(ℤ, N) ≃+ contH r N`. -/
def extContEquiv (r : ℕ) (N : DiscMod G) : Ext.{w} (trivialZDisc G) N r ≃+ contH r N :=
  (extContNatSeq.{w} r).1 N

theorem extContEquiv_naturality (r : ℕ) {N N' : DiscMod G} (f : N ⟶ N')
    (ξ : Ext.{w} (trivialZDisc G) N r) :
    extContEquiv.{w} r N' (extTm (trivialZDisc G) r f ξ) = contHm r f (extContEquiv.{w} r N ξ) :=
  (extContNatSeq.{w} r).2 f ξ

theorem extContEquiv_extδ (r : ℕ) (N : DiscMod G)
    (t : Ext.{w} (trivialZDisc G) (cokernel (Injective.ι N)) r) :
    extContEquiv.{w} (r + 1) N (extδ (trivialZDisc G) r N t) =
      contδ r N (extContEquiv.{w} r (cokernel (Injective.ι N)) t) :=
  addEquivOfSurjective_apply _ _ _ _ _ (extContNatFam_ker r (extContNatSeq.{w} r) N) t

omit [CompactSpace G] [HasExt.{w} (DiscMod G)] in
theorem contCochainsMap_id (X : TopRep.{u} ℤ G) : contCochainsMap (𝟙 X) = 𝟙 _ := by
  change ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex _).map
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (𝟙 X)) = _
  rw [ContinuousCohomology.cochainsMap_id, CategoryTheory.Functor.map_id]

omit [CompactSpace G] [HasExt.{w} (DiscMod G)] in
theorem contHm_id (r : ℕ) (N : DiscMod G) (x : contH r N) : contHm r (𝟙 N) x = x := by
  rw [contHm_apply, CategoryTheory.Functor.map_id, contCochainsMap_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- **δ-compatibility for an arbitrary short exact sequence** (PROVED). -/
theorem extContEquiv_δ {S : ShortComplex (DiscMod G)} (hS : S.ShortExact) (q r : ℕ)
    (h : q + 1 = r) (ξ : Ext.{w} (trivialZDisc G) S.X₃ q) :
    extContEquiv.{w} r S.X₁ (ξ.comp hS.extClass h) =
      ((contSC_shortExact hS).δ q r h).hom (extContEquiv.{w} q S.X₃ ξ) := by
  subst h
  have := hS.mono_f
  let τ₂ : S.X₂ ⟶ Injective.under S.X₁ := Injective.factorThru (Injective.ι S.X₁) S.f
  have hτ₂ : S.f ≫ τ₂ = Injective.ι S.X₁ := Injective.comp_factorThru _ _
  obtain ⟨τ₃, hτ₃⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel
    (τ₂ ≫ cokernel.π (Injective.ι S.X₁)) (by rw [← Category.assoc, hτ₂, cokernel.condition])
  let φ : S ⟶ injSES S.X₁ :=
    { τ₁ := 𝟙 _
      τ₂ := τ₂
      τ₃ := τ₃
      comm₁₂ := by simp [hτ₂]
      comm₂₃ := hτ₃.symm }
  have hE : ξ.comp hS.extClass rfl =
      extδ (trivialZDisc G) q S.X₁ (extTm (trivialZDisc G) q τ₃ ξ) := by
    rw [extδ_apply, extTm_apply, Ext.comp_assoc_of_second_deg_zero]
    have hn := hS.extClass_naturality (injSES_shortExact S.X₁) φ
    change hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) _ = (Ext.mk₀ τ₃).comp _ _ at hn
    rw [← hn, Ext.comp_mk₀_id]
  have hC : ∀ x, contδ q S.X₁ (contHm q τ₃ x) = ((contSC_shortExact hS).δ q (q + 1) rfl).hom x :=
    fun x => by
      have hn := (ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality
        (contSCMap φ) (contSC_shortExact hS) (contSC_shortExact (injSES_shortExact S.X₁)) q
        (q + 1) rfl) x).symm
      exact hn.trans (contHm_id (q + 1) S.X₁ _)
  rw [hE, extContEquiv_extδ, extContEquiv_naturality, hC]
  rfl

/-- **The connecting map on continuous cohomology** of a short exact sequence of discrete modules:
Mathlib's homology-sequence `δ` of `contSC_shortExact hS`, through `contHomologyIso`. -/
def contCohδ {S : ShortComplex (DiscMod G)} (hS : S.ShortExact) (q r : ℕ) (h : q + 1 = r) :
    continuousCohomology q ((discModToTopRep G).obj S.X₃) →+
      continuousCohomology r ((discModToTopRep G).obj S.X₁) :=
  ((contHomologyIso ((discModToTopRep G).obj S.X₃) q).inv ≫ (contSC_shortExact hS).δ q r h ≫
    (contHomologyIso ((discModToTopRep G).obj S.X₁) r).hom).hom.toAddMonoidHom

/-- The chosen isomorphism, with values in `continuousCohomology`. -/
def extContCohEquiv (N : DiscMod G) (r : ℕ) :
    Ext.{w} (trivialZDisc G) N r ≃+ continuousCohomology r ((discModToTopRep G).obj N) :=
  (extContEquiv.{w} r N).trans
    (contHomologyIso ((discModToTopRep G).obj N) r).toLinearEquiv.toAddEquiv

theorem extContCohEquiv_naturality {N N' : DiscMod G} (f : N ⟶ N') (r : ℕ)
    (ξ : Ext.{w} (trivialZDisc G) N r) :
    extContCohEquiv.{w} N' r (ξ.comp (Ext.mk₀ f) (add_zero r)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) r
        (extContCohEquiv.{w} N r ξ) := by
  change (contHomologyIso _ r).hom (extContEquiv.{w} r _ (extTm (trivialZDisc G) r f ξ)) = _
  rw [extContEquiv_naturality]
  exact contHomologyIso_naturality_apply ((discModToTopRep G).map f) r (extContEquiv.{w} r _ ξ)

theorem extContCohEquiv_δ {S : ShortComplex (DiscMod G)} (hS : S.ShortExact) (q r : ℕ)
    (h : q + 1 = r) (ξ : Ext.{w} (trivialZDisc G) S.X₃ q) :
    extContCohEquiv.{w} S.X₁ r (ξ.comp hS.extClass h) =
      contCohδ hS q r h (extContCohEquiv.{w} S.X₃ q ξ) := by
  change (contHomologyIso _ r).hom (extContEquiv.{w} r S.X₁ (ξ.comp hS.extClass h)) =
    (contHomologyIso _ r).hom (((contSC_shortExact hS).δ q r h).hom
      ((contHomologyIso _ q).inv ((contHomologyIso _ q).hom (extContEquiv.{w} q S.X₃ ξ))))
  rw [extContEquiv_δ, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

/-- **Milne's isomorphism as an isomorphism of δ-functors** (PROVED): natural (lane (c)'s
`MilneADTExtContCohNat` conjunct verbatim) and compatible with the connecting maps of every short
exact sequence of discrete modules. -/
theorem milneADTExtContCoh_delta :
    ∃ e : ∀ (N : DiscMod G) (r : ℕ),
        Ext.{w} (trivialZDisc G) N r ≃+ continuousCohomology r ((discModToTopRep G).obj N),
      (∀ {N N' : DiscMod G} (f : N ⟶ N') (r : ℕ) (ξ : Ext.{w} (trivialZDisc G) N r),
        e N' r (ξ.comp (Ext.mk₀ f) (add_zero r)) =
          ContinuousCohomology.map (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) r
            (e N r ξ)) ∧
      ∀ {S : ShortComplex (DiscMod G)} (hS : S.ShortExact) (q r : ℕ) (h : q + 1 = r)
        (ξ : Ext.{w} (trivialZDisc G) S.X₃ q),
        e S.X₁ r (ξ.comp hS.extClass h) = contCohδ hS q r h (e S.X₃ q ξ) :=
  ⟨fun N r => extContCohEquiv.{w} N r, fun f r ξ => extContCohEquiv_naturality f r ξ,
    fun hS q r h ξ => extContCohEquiv_δ hS q r h ξ⟩

end Delta

end ZInQ.Manuscript.RC.Even.AppE
