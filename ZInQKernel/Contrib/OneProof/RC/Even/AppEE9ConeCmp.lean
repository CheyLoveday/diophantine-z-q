import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Shapiro
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-! # The positive complex of a finite subgroup and the coinduction quotient

For a profinite `G`, a finite subgroup `H` and a discrete `G`-module `A`, put
`Coind A = Coind_H^G(res A)` (`coindFin`), `Q(A) = Coind A / A` (`coindQuot`, the six-term lane's
`Q`), and `C⁺(A) = posComplex A H`, the fibre of the restriction `C^•(G, A) ⟶ C^•(H, A)`.

PROVED:
* `quasiIso_mappingCone_map_of_quasiIso` (generic): for `u ≫ s = r` with `s` a quasi-isomorphism, the
  induced map of mapping cones `cone(u) ⟶ cone(r)` is a quasi-isomorphism (the triangulated five lemma
  in the derived category);
* `shortExact_extend` (generic): extending a short exact sequence of `ℕ`-indexed cochain complexes to
  `ℤ` keeps it short exact;
* the square `u ≫ Sh = res` (`unit ≫ Sh = res`, by the triangle identity of `res ⊣ Coind`) and the
  quasi-isomorphism `Sh` (Shapiro, `shapH_bijective`);
* **`posCoindIso A q : H^q(C^•(G, Q(A))) ≅ H^{q+1}(C⁺(A))`**, through
  `cone(C(G,A) → C(G,Coind A)) → C(G, Q(A))` (Mathlib's `descShortComplex`, a quasi-isomorphism) and
  `cone(u) → cone(res)`.
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.AppE

section Generic

variable {C : Type*} [Category C] [Abelian C]

/-- **The map of mapping cones induced by `u ≫ s = r` with `s` a quasi-isomorphism is a
quasi-isomorphism.** -/
theorem quasiIso_mappingCone_map_of_quasiIso {K L P : CochainComplex C ℤ} (u : K ⟶ L) (r : K ⟶ P)
    (s : L ⟶ P) (h : u ≫ s = 𝟙 K ≫ r) (hs : QuasiIso s) :
    QuasiIso (CochainComplex.mappingCone.map u r (𝟙 K) s h) := by
  let _iD : HasDerivedCategory C := HasDerivedCategory.standard C
  let φ := DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap u r (𝟙 K) s h)
  have h₁ : IsIso φ.hom₁ := by
    change IsIso (DerivedCategory.Q.map (𝟙 K))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have h₂ : IsIso φ.hom₂ := by
    change IsIso (DerivedCategory.Q.map s)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso C s).2 hs
  have h₃ := Pretriangulated.isIso₃_of_isIso₁₂ φ
    (DerivedCategory.mappingCone_triangle_distinguished u)
    (DerivedCategory.mappingCone_triangle_distinguished r) h₁ h₂
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso C _).1 h₃

theorem extendMap_comp_zero (S : ShortComplex (CochainComplex C ℕ)) :
    HomologicalComplex.extendMap S.f ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap S.g ComplexShape.embeddingUpNat = 0 := by
  rw [← HomologicalComplex.extendMap_comp, S.zero]
  exact HomologicalComplex.extendMap_zero _ _ _

/-- A short complex of `ℕ`-indexed cochain complexes, extended to `ℤ`. -/
abbrev extendSC (S : ShortComplex (CochainComplex C ℕ)) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (HomologicalComplex.extendMap S.f ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap S.g ComplexShape.embeddingUpNat) (extendMap_comp_zero S)

/-- **Extending a short exact sequence of `ℕ`-indexed cochain complexes to `ℤ`.** -/
theorem shortExact_extend {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    (extendSC S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun j => ?_
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    have hSn := hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) n)
    refine ShortComplex.shortExact_of_iso ?_ hSn
    refine ShortComplex.isoMk (S.X₁.extendXIso _ hn).symm (S.X₂.extendXIso _ hn).symm
      (S.X₃.extendXIso _ hn).symm ?_ ?_
    · simp [HomologicalComplex.extendMap_f _ _ hn]
    · simp [HomologicalComplex.extendMap_f _ _ hn]
  · simp only [not_exists] at hj
    have h1 := S.X₁.isZero_extend_X ComplexShape.embeddingUpNat j hj
    have h2 := S.X₂.isZero_extend_X ComplexShape.embeddingUpNat j hj
    have h3 := S.X₃.isZero_extend_X ComplexShape.embeddingUpNat j hj
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h2)
      (Mono.mk fun _ _ _ => h1.eq_of_tgt _ _) (Epi.mk fun _ _ _ => h3.eq_of_src _ _)

end Generic

section Specific

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
  (A : DiscMod G)

/-- `res A`, a discrete `H`-module. -/
abbrev resA : DiscMod H := (pullbackDisc (subgroupIncl H)).obj A

/-- The unit `C(G, A) ⟶ C(G, Coind A)` on `ℤ`-indexed cochains. -/
def posUnitZ : cochainsZ ((discModToTopRep G).obj A) ⟶
    cochainsZ ((discModToTopRep G).obj ((coindFin H).obj (resA H A))) :=
  cochainsZMap (ContinuousMonoidHom.id G) ((discModToTopRep G).map (coindUnit H A))

/-- Shapiro `C(G, Coind A) ⟶ C(H, A)` on `ℤ`-indexed cochains. -/
def posShZ : cochainsZ ((discModToTopRep G).obj ((coindFin H).obj (resA H A))) ⟶
    cochainsZ ((discModToTopRep H).obj (resA H A)) :=
  cochainsZMap (subgroupIncl H) (shapTop H (resA H A))

/-- Restriction `C(G, A) ⟶ C(H, res A)` (`resMap`, with target spelled through `discModToTopRep H`). -/
def resMapD (A : DiscMod G) :
    cochainsZ ((discModToTopRep G).obj A) ⟶ cochainsZ ((discModToTopRep H).obj (resA H A)) :=
  cochainsZMap (subgroupIncl H) (𝟙 (TopRep.res (subgroupIncl H : H →* G) ((discModToTopRep G).obj A)))

theorem resMapD_eq (A : DiscMod G) : resMapD H A = resMap ((discModToTopRep G).obj A) H := rfl

/-- The triangle identity of `res ⊣ Coind`, as maps of topological representations. -/
theorem res_unit_comp_shapTop :
    (TopRep.resFunctor (subgroupIncl H : H →* G)).map ((discModToTopRep G).map (coindUnit H A)) ≫
      shapTop H (resA H A) = 𝟙 _ := by
  have h := (coindFinAdj H).left_triangle_components A
  have h2 := congrArg (fun f => (discModToTopRep H).map f) h
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h2
  exact h2

theorem unit_shap_resolution : ∀ (i : ℕ)
    (F : (TopRep.resolutionX ((discModToTopRep G).obj A) i).V),
    (ContinuousCohomology.resolutionMap (subgroupIncl H) (shapTop H (resA H A)) i).hom
        ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
          ((discModToTopRep G).map (coindUnit H A)) i).hom F) =
      (ContinuousCohomology.resolutionMap (subgroupIncl H)
        (𝟙 (TopRep.res (subgroupIncl H : H →* G) ((discModToTopRep G).obj A))) i).hom F
  | 0, F => by
    exact congrArg (fun f => f.hom F) (res_unit_comp_shapTop H A)
  | i + 1, F => by
    ext x
    exact unit_shap_resolution i _

/-- **The square** `unit ≫ Sh = res`. -/
theorem posUnitZ_comp_posShZ :
    posUnitZ H A ≫ posShZ H A = 𝟙 _ ≫ resMapD H A := by
  rw [Category.id_comp]
  dsimp only [posUnitZ, posShZ, resMapD, cochainsZMap]
  rw [← HomologicalComplex.extendMap_comp]
  congr 1
  ext i v
  apply Subtype.ext
  exact unit_shap_resolution H A (i + 1) v.1

/-- The projection `C(G, Coind A) ⟶ C(G, Q(A))` on `ℤ`-indexed cochains. -/
def posQuotZ : cochainsZ ((discModToTopRep G).obj ((coindFin H).obj (resA H A))) ⟶
    cochainsZ ((discModToTopRep G).obj (coindQuot H A)) :=
  cochainsZMap (ContinuousMonoidHom.id G) ((discModToTopRep G).map (coindQuotπ H A))

/-- The unit sequence `C(G, A) → C(G, Coind A) → C(G, Q(A))` on `ℤ`-indexed cochains. -/
abbrev posSESZ : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ) :=
  extendSC (contSC (coindSESObj H A))

theorem posSESZ_f : (posSESZ H A).f = posUnitZ H A := rfl

theorem posSESZ_g : (posSESZ H A).g = posQuotZ H A := rfl

end Specific

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H] (A : DiscMod G)

omit [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
/-- The unit sequence on `ℤ`-indexed cochains is short exact. -/
theorem posSESZ_shortExact : (posSESZ H A).ShortExact :=
  shortExact_extend (contSC_shortExact (coindSESObj_shortExact H A))

/-- `IsIso` of a morphism between zero objects. -/
theorem isIso_of_isZero_both {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    (hX : IsZero X) (hY : IsZero Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

/-- **Shapiro on `ℤ`-indexed cochains is a quasi-isomorphism.** -/
theorem quasiIso_posShZ : QuasiIso (posShZ H A) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rcases lt_or_ge j 0 with hj | hj
  · exact isIso_of_isZero_both _ (isZero_homology_cochainsZ_of_neg _ hj)
      (isZero_homology_cochainsZ_of_neg _ hj)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hn : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
    have h := HomologicalComplex.extendHomologyIso_hom_naturality (shapCochains H (resA H A))
      ComplexShape.embeddingUpNat hn
    have hb : IsIso (shapH H n (resA H A)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (shapH_bijective H n (resA H A))
    have he : HomologicalComplex.homologyMap (posShZ H A) n =
        (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat hn).hom ≫
          shapH H n (resA H A) ≫
            (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat hn).inv := by
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [he]
    infer_instance

/-- The map of mapping cones `cone(unit) ⟶ cone(res)` over `(𝟙, Sh)`. -/
def posConeMap : CochainComplex.mappingCone (posUnitZ H A) ⟶
    CochainComplex.mappingCone (resMapD H A) :=
  CochainComplex.mappingCone.map (posUnitZ H A) (resMapD H A) (𝟙 _)
    (posShZ H A) (posUnitZ_comp_posShZ H A)

theorem quasiIso_posConeMap : QuasiIso (posConeMap H A) := by
  exact quasiIso_mappingCone_map_of_quasiIso _ _ _ _ (quasiIso_posShZ H A)

/-- `cone(unit) ⟶ C(G, Q(A))` (Mathlib's `descShortComplex`, spelled through `posUnitZ`). -/
def posConeDesc : CochainComplex.mappingCone (posUnitZ H A) ⟶
    cochainsZ ((discModToTopRep G).obj (coindQuot H A)) :=
  CochainComplex.mappingCone.desc (posUnitZ H A) 0 (posQuotZ H A) (by
    rw [show posUnitZ H A ≫ posQuotZ H A = 0 from (posSESZ H A).zero]
    simp)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
theorem posConeDesc_eq : posConeDesc H A = CochainComplex.mappingCone.descShortComplex (posSESZ H A) :=
  rfl

omit [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
theorem quasiIso_posConeDesc : QuasiIso (posConeDesc H A) := by
  rw [posConeDesc_eq]
  exact CochainComplex.mappingCone.quasiIso_descShortComplex (posSESZ_shortExact H A)

/-- **`H^q(C(G, Q(A))) ≅ H^{q+1}(C⁺(A))`** for every `q : ℤ`. -/
def posCoindIso (q : ℤ) :
    (cochainsZ ((discModToTopRep G).obj (coindQuot H A))).homology q ≅
      (mapFiber (resMapD H A)).homology (q + 1) :=
  have := quasiIso_posConeMap H A
  have := quasiIso_posConeDesc H A
  (asIso (HomologicalComplex.homologyMap (posConeDesc H A) q)).symm ≪≫
    asIso (HomologicalComplex.homologyMap (posConeMap H A) q) ≪≫
      (mapFiberHomologyIso (resMapD H A) (q + 1) q rfl).symm

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
/-- The positive complex is the fibre of `resMapD` (by definition). -/
theorem posComplex_eq_mapFiber :
    posComplex ((discModToTopRep G).obj A) H = mapFiber (resMapD H A) := rfl

theorem posCoindIso_hom (q : ℤ) :
    have := quasiIso_posConeDesc H A
    have := quasiIso_posConeMap H A
    (posCoindIso H A q).hom = inv (HomologicalComplex.homologyMap (posConeDesc H A) q) ≫
      HomologicalComplex.homologyMap (posConeMap H A) q ≫
        (mapFiberHomologyIso (resMapD H A) (q + 1) q rfl).inv :=
  rfl

end Compact


end ZInQ.Manuscript.RC.Even.AppE
