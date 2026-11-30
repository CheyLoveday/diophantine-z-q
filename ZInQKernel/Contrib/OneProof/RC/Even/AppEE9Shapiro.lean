import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohNat
import ZInQKernel.Contrib.OneProof.CoindFiniteSubgroup

/-! # Shapiro's lemma for a finite subgroup, on continuous cochains

Let `G` be a profinite group, `H ≤ G` a finite subgroup and `M` a discrete `H`-module. The
coinduced discrete `G`-module `Coind_H^G M = coindFin H M` (the world's `CoindFiniteSubgroup`:
`H`-equivariant locally constant `f : G → M`, `G` acting by right translation) satisfies
`H^r_cts(G, Coind_H^G M) ≅ H^r_cts(H, M)` for every `r`, through the **cochain map**

  `Sh_M = cochainsMap (subgroupIncl H) (ev₁) : C^•(G, Coind M) ⟶ C^•(H, M)`

(restriction to `H` followed by evaluation at `1`, the counit of `res ⊣ Coind`).

PROVED:
* `shapCochains`, `shapCochains_naturality` (natural in `M`), `shapSC` (on short complexes);
* `shapHomology_bijective_zero`: degree `0`, `(Coind M)^G ≅ M^H` (`f ↦ f 1`, inverse `m ↦ const m`);
* **`shapHomology_bijective`**: `H^r(Sh_M)` is bijective for all `r` and `M`, by induction on `r`
  along `0 → M → I(M) → K(M) → 0` (`I(M)` injective in `DiscMod H`): `Coind` is exact
  (`coindFin_exact`) and preserves injectives (right adjoint of the exact restriction), continuous
  cohomology of injectives vanishes in positive degrees (lane (a)'s
  `subsingleton_contH_of_injective`, for `G` and for the finite, hence compact, `H`), and `Sh`
  commutes with the connecting maps (`HomologySequence.δ_naturality` along `shapSC`).

No section of `G → H\G` is used.
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.AppE

section Def

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- The counit `res (Coind M) ⟶ M` (evaluation at `1`) as a map of topological representations. -/
def shapTop (M : DiscMod H) :
    TopRep.res (subgroupIncl H : H →* G) ((discModToTopRep G).obj ((coindFin H).obj M)) ⟶
      (discModToTopRep H).obj M :=
  (discModToTopRep H).map ((coindFinAdj H).counit.app M)

/-- **The Shapiro cochain map** `C^•(G, Coind M) ⟶ C^•(H, M)`. -/
def shapCochains (M : DiscMod H) :
    contCochains ((discModToTopRep G).obj ((coindFin H).obj M)) ⟶
      contCochains ((discModToTopRep H).obj M) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).map
    (ContinuousCohomology.cochainsMap (subgroupIncl H) (shapTop H M))

theorem shap_resolution_nat {M M' : DiscMod H} (f : M ⟶ M') : ∀ (i : ℕ)
    (F : (TopRep.resolutionX ((discModToTopRep G).obj ((coindFin H).obj M)) i).V),
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id H) ((discModToTopRep H).map f) i).hom
        ((ContinuousCohomology.resolutionMap (subgroupIncl H) (shapTop H M) i).hom F) =
      (ContinuousCohomology.resolutionMap (subgroupIncl H) (shapTop H M') i).hom
        ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
          ((discModToTopRep G).map ((coindFin H).map f)) i).hom F)
  | 0, _ => rfl
  | i + 1, _ => by
    ext x
    exact shap_resolution_nat f i _

/-- `Sh` is natural in `M`. -/
theorem shapCochains_naturality {M M' : DiscMod H} (f : M ⟶ M') :
    shapCochains H M ≫ contCochainsMap ((discModToTopRep H).map f) =
      contCochainsMap ((discModToTopRep G).map ((coindFin H).map f)) ≫ shapCochains H M' := by
  ext i v
  apply Subtype.ext
  exact shap_resolution_nat H f (i + 1) v.1

/-- `Sh` on the cochain short complexes of a short complex of discrete `H`-modules. -/
def shapSC (S : ShortComplex (DiscMod H)) : contSC (S.map (coindFin H)) ⟶ contSC S where
  τ₁ := shapCochains H S.X₁
  τ₂ := shapCochains H S.X₂
  τ₃ := shapCochains H S.X₃
  comm₁₂ := shapCochains_naturality H S.f
  comm₂₃ := shapCochains_naturality H S.g

/-- `H^r(Sh_M)`. -/
abbrev shapH (r : ℕ) (M : DiscMod H) : contH r ((coindFin H).obj M) ⟶ contH r M :=
  HomologicalComplex.homologyMap (shapCochains H M) r

/-- `H^r` of cochains is continuous cohomology, compatibly with `Sh` and `ContinuousCohomology.map`. -/
theorem shapH_comp_iso (r : ℕ) (M : DiscMod H) :
    shapH H r M ≫ (contHomologyIso ((discModToTopRep H).obj M) r).hom =
      (contHomologyIso ((discModToTopRep G).obj ((coindFin H).obj M)) r).hom ≫
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
          (ContinuousCohomology.map (subgroupIncl H) (shapTop H M) r) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ r).map
      (ContinuousCohomology.cochainsMap (subgroupIncl H) (shapTop H M)))
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))

end Def

section Zero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

theorem shapTop_apply (M : DiscMod H) (v : ((discModToTopRep G).obj ((coindFin H).obj M)).V) :
    (shapTop H M).hom v = (v : ((coindFin H).obj M).obj.V).1 1 := by
  exact coindFinAdj_counit_app_apply H M v

theorem coindRho_apply (M : DiscMod H) (g : G) (v : ((discModToTopRep G).obj ((coindFin H).obj M)).V) (x : G) :
    (((discModToTopRep G).obj ((coindFin H).obj M)).ρ g v : ((coindFin H).obj M).obj.V).1 x =
      (v : ((coindFin H).obj M).obj.V).1 (x * g) :=
  coindFin_obj_rho_apply H M g v x

theorem shap_invariants_bijective (M : DiscMod H) :
    Function.Bijective (TopRep.invariantsResMap (subgroupIncl H : H →* G) (shapTop H M)) := by
  constructor
  · intro u v huv
    have h1 : (u : ((discModToTopRep G).obj ((coindFin H).obj M)).V) = v := by
      have hh : (shapTop H M).hom (u : ((discModToTopRep G).obj ((coindFin H).obj M)).V) =
          (shapTop H M).hom (v : ((discModToTopRep G).obj ((coindFin H).obj M)).V) :=
        congrArg Subtype.val huv
      rw [shapTop_apply, shapTop_apply] at hh
      apply Subtype.ext
      funext g
      have hu := congrArg (fun w : ((discModToTopRep G).obj ((coindFin H).obj M)).V =>
        (w : ((coindFin H).obj M).obj.V).1 1) (u.2 g)
      have hv := congrArg (fun w : ((discModToTopRep G).obj ((coindFin H).obj M)).V =>
        (w : ((coindFin H).obj M).obj.V).1 1) (v.2 g)
      simp only [coindRho_apply, one_mul] at hu hv
      exact hu.trans (hh.trans hv.symm)
    exact Subtype.ext h1
  · intro m
    let m0 : M.obj.V := (m : ((discModToTopRep H).obj M).V)
    have hm : ∀ h : H, (M.obj.ρ h).asHom.hom m0 = m0 := fun h => m.2 h
    have hstab : rightStab (fun _ : G => m0) = Set.univ :=
      Set.eq_univ_of_forall fun _ _ => rfl
    let f : coindFinSubgroup H M.obj := ⟨fun _ => m0, fun h _ => (hm h).symm, by
        rw [hstab]
        exact Filter.univ_mem⟩
    refine ⟨⟨(f : ((discModToTopRep G).obj ((coindFin H).obj M)).V), fun g => ?_⟩, ?_⟩
    · apply Subtype.ext
      funext x
      exact coindRho_apply H M g f x
    · apply Subtype.ext
      exact shapTop_apply H M f
/-- `f` is bijective when it is conjugate to a bijection by isomorphisms (in a concrete category). -/
theorem bijective_of_comm_iso {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {A B A' B' : C} (f : A ⟶ B)
    (g : A' ⟶ B') (e₁ : A ≅ A') (e₂ : B ≅ B') (h : f ≫ e₂.hom = e₁.hom ≫ g)
    (hg : Function.Bijective g) : Function.Bijective f := by
  have hc : ∀ x, e₂.hom (f x) = g (e₁.hom x) := fun x => by
    have := ConcreteCategory.congr_hom h x
    simpa only [ConcreteCategory.comp_apply] using this
  constructor
  · intro x y hxy
    have := congrArg e₂.hom hxy
    rw [hc, hc] at this
    have h2 := congrArg e₁.inv (hg.1 this)
    rwa [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at h2
  · intro w
    obtain ⟨v, hv⟩ := hg.2 (e₂.hom w)
    refine ⟨e₁.inv v, ?_⟩
    have h3 := congrArg e₂.inv ((hc (e₁.inv v)).trans (by rw [Iso.inv_hom_id_apply, hv]))
    rwa [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at h3

/-- **Degree zero**: `H⁰(Sh_M)` is bijective. -/
theorem shapH_bijective_zero (M : DiscMod H) : Function.Bijective (shapH H 0 M) := by
  have hb : Function.Bijective (ContinuousCohomology.map (subgroupIncl H) (shapTop H M) 0) :=
    bijective_of_comm_iso _ _ _ _
      (TauCeti.ContinuousCohomology.map_comp_zeroIso_hom (subgroupIncl H) (shapTop H M))
      (shap_invariants_bijective H M)
  exact bijective_of_comm_iso _ _ _ _ (shapH_comp_iso H 0 M) hb

end Zero

section Step

/-- **The dimension-shifting step** on abelian groups: `s_C` is bijective. -/
theorem bijective_step {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (pG : A →+ B) (δG : B →+ C)
    (pH : A' →+ B') (δH : B' →+ C') (sA : A →+ A') (sB : B →+ B') (sC : C →+ C')
    (hA : Function.Bijective sA) (hB : Function.Bijective sB) (hδG : Function.Surjective δG)
    (hδH : Function.Surjective δH) (hkH : ∀ b, δH b = 0 → ∃ a, pH a = b)
    (hcG : ∀ a, δG (pG a) = 0) (c₁ : ∀ a, sB (pG a) = pH (sA a)) (c₂ : ∀ b, sC (δG b) = δH (sB b)) :
    Function.Bijective sC := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := hδG x
    rw [c₂] at hx
    obtain ⟨a', ha'⟩ := hkH _ hx
    obtain ⟨a, rfl⟩ := hA.2 a'
    rw [← c₁] at ha'
    rw [← hB.1 ha', hcG]
  · intro y
    obtain ⟨b', rfl⟩ := hδH y
    obtain ⟨b, rfl⟩ := hB.2 b'
    exact ⟨δG b, c₂ b⟩

end Step

section Induction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
/-- `Coind` of an injective discrete `H`-module is injective. -/
theorem injective_coindFin (I : DiscMod H) [Injective I] : Injective ((coindFin H).obj I) :=
  Injective.injective_of_adjoint (coindFinAdj H) I

/-- **Shapiro on continuous cochains**: `H^r(Sh_M)` is bijective for all `r` and `M`. -/
theorem shapH_bijective : ∀ (r : ℕ) (M : DiscMod H), Function.Bijective (shapH H r M)
  | 0, M => shapH_bijective_zero H M
  | r + 1, M => by
    have ih := shapH_bijective r
    let S := injSES M
    have hS : S.ShortExact := injSES_shortExact M
    have hSG : (S.map (coindFin H)).ShortExact := hS.map_of_exact (coindFin H)
    have hcS := contSC_shortExact hS
    have hcSG := contSC_shortExact hSG
    have hnat := HomologicalComplex.HomologySequence.δ_naturality (shapSC H S) hcSG hcS r (r + 1) rfl
    have hIG : Injective ((coindFin H).obj (Injective.under M)) := injective_coindFin H _
    have hvG := subsingleton_contH_of_injective ((coindFin H).obj (Injective.under M)) r
    have hvH := subsingleton_contH_of_injective (Injective.under M) r
    have exG₁ := (ShortComplex.moduleCat_exact_iff _).1 (hcSG.homology_exact₁ r (r + 1) rfl)
    have exH₁ := (ShortComplex.moduleCat_exact_iff _).1 (hcS.homology_exact₁ r (r + 1) rfl)
    have exH₃ := (ShortComplex.moduleCat_exact_iff _).1 (hcS.homology_exact₃ r (r + 1) rfl)
    refine bijective_step
      (HomologicalComplex.homologyMap (contSC (S.map (coindFin H))).g r).hom.toAddMonoidHom
      (hcSG.δ r (r + 1) rfl).hom.toAddMonoidHom
      (HomologicalComplex.homologyMap (contSC S).g r).hom.toAddMonoidHom
      (hcS.δ r (r + 1) rfl).hom.toAddMonoidHom
      (shapH H r S.X₂).hom.toAddMonoidHom (shapH H r S.X₃).hom.toAddMonoidHom
      (shapH H (r + 1) M).hom.toAddMonoidHom (ih S.X₂) (ih S.X₃) ?_ ?_ ?_ ?_ ?_ ?_
    · intro y
      exact exG₁ y (@Subsingleton.elim _ hvG _ _)
    · intro y
      exact exH₁ y (@Subsingleton.elim _ hvH _ _)
    · intro b hb
      exact exH₃ b hb
    · intro a
      exact ConcreteCategory.congr_hom (hcSG.comp_δ r (r + 1) rfl) a
    · intro a
      have heq : HomologicalComplex.homologyMap (contSC (S.map (coindFin H))).g r ≫ shapH H r S.X₃ =
          shapH H r S.X₂ ≫ HomologicalComplex.homologyMap (contSC S).g r := by
        change _ ≫ HomologicalComplex.homologyMap (shapSC H S).τ₃ r =
          HomologicalComplex.homologyMap (shapSC H S).τ₂ r ≫ _
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          (shapSC H S).comm₂₃]
      exact ConcreteCategory.congr_hom heq a
    · intro b
      have := ConcreteCategory.congr_hom hnat b
      simp only [ConcreteCategory.comp_apply] at this
      exact this

end Induction

end ZInQ.Manuscript.RC.Even.AppE
