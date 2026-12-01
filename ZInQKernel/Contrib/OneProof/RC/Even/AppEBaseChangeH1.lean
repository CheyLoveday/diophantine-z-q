import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermReduction

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): base change of degree-one cohomology

Generic tools for the native common model (`AppECommonModelNative.lean`). Degree-one cohomology is
taken concretely as `ker d̄ ⊆ P¹/B¹` (`twoTermDbar`, `AppETwoTermReduction.lean`). Everything is
PROVED.

* `twoTermH1Map`: the map on `H¹` induced by semilinear maps of the terms in degrees `0, 1, 2` that
  commute with the differentials.
* `bcUnitMap`, `bcTermMap`: `m ↦ 1 ⊗ m : M → S ⊗ M` and `s ⊗ m ↦ g s ⊗ m : S ⊗ M → S' ⊗ M`
  (when `g ∘ f = f'`), semilinear. The second is built by adjunction from the first.
  `bcTermMap_bcUnitMap`, `bcTermMap_map`: composition, and compatibility with the differentials.
* `bcUnitH1`, `bcTermH1`, `bcTermH1_bcUnitH1`: the base-change maps on `H¹` and their
  functoriality.
* `twoTermHomologyOneEquiv`: the homology object `H¹(Q)` is `ker d̄`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory
open scoped ChangeOfRings

section H1Map

variable {S S' : Type} [CommRing S] [CommRing S'] {σ : S →+* S'}
  {Q : CochainComplex (ModuleCat.{0} S) ℤ} {Q' : CochainComplex (ModuleCat.{0} S') ℤ}

/-- The map induced on `H¹ = ker d̄ ⊆ Q¹/B¹` by `σ`-semilinear maps of the terms in degrees
`0, 1, 2` that commute with the differentials. -/
def twoTermH1Map (u0 : Q.X 0 →ₛₗ[σ] Q'.X 0) (u1 : Q.X 1 →ₛₗ[σ] Q'.X 1)
    (u2 : Q.X 2 →ₛₗ[σ] Q'.X 2) (h01 : ∀ y, u1 ((Q.d 0 1).hom y) = (Q'.d 0 1).hom (u0 y))
    (h12 : ∀ x, u2 ((Q.d 1 2).hom x) = (Q'.d 1 2).hom (u1 x)) :
    LinearMap.ker (twoTermDbar Q) →ₛₗ[σ] LinearMap.ker (twoTermDbar Q') :=
  ((twoTermB1 Q).mapQ (twoTermB1 Q') u1 (by
    rintro _ ⟨y, rfl⟩
    exact ⟨u0 y, (h01 y).symm⟩)).restrict (fun q hq => by
    induction q using Submodule.Quotient.induction_on with
    | H z =>
    rw [LinearMap.mem_ker] at hq ⊢
    rw [Submodule.mapQ_apply]
    apply Subtype.ext
    rw [twoTermDbar_mk, ← h12]
    have hz : (Q.d 1 2).hom z = 0 := by
      have := congrArg Subtype.val hq
      rwa [twoTermDbar_mk] at this
    rw [hz, map_zero]
    rfl)

theorem twoTermH1Map_coe_mk (u0 : Q.X 0 →ₛₗ[σ] Q'.X 0) (u1 : Q.X 1 →ₛₗ[σ] Q'.X 1)
    (u2 : Q.X 2 →ₛₗ[σ] Q'.X 2) (h01 : ∀ y, u1 ((Q.d 0 1).hom y) = (Q'.d 0 1).hom (u0 y))
    (h12 : ∀ x, u2 ((Q.d 1 2).hom x) = (Q'.d 1 2).hom (u1 x)) (z : Q.X 1)
    (hz : Submodule.Quotient.mk z ∈ LinearMap.ker (twoTermDbar Q)) :
    ((twoTermH1Map u0 u1 u2 h01 h12 ⟨Submodule.Quotient.mk z, hz⟩ :
      LinearMap.ker (twoTermDbar Q')) : Q'.X 1 ⧸ twoTermB1 Q') = Submodule.Quotient.mk (u1 z) :=
  rfl

end H1Map

section BaseChangeTerms

variable {Rb S S' : Type} [CommRing Rb] [CommRing S] [CommRing S']

/-- `m ↦ 1 ⊗ m : M → S ⊗ M`, semilinear over `f` (the unit of extension of scalars). -/
def bcUnitMap (f : Rb →+* S) (M : ModuleCat.{0} Rb) :
    M →ₛₗ[f] (ModuleCat.extendScalars f).obj M where
  toFun := (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M)).hom
  map_add' := (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M)).hom.map_add
  map_smul' := (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f (X := M)).hom.map_smul

theorem bcUnitMap_apply (f : Rb →+* S) (M : ModuleCat.{0} Rb) (m : M) :
    bcUnitMap f M m = (1 : S) ⊗ₜ[Rb,f] m :=
  rfl

/-- `m ↦ 1 ⊗ m : M → S' ⊗ M`, as an `Rb`-linear map into `S' ⊗ M` viewed over `S` (along `g`) and
then over `Rb` (along `f`), when `g ∘ f = f'`. -/
def bcUnitHom (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (M : ModuleCat.{0} Rb) :
    M ⟶ (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars f').obj M)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars f').obj M)))
    { toFun := fun m => bcUnitMap f' M m
      map_add' := fun m m' => (bcUnitMap f' M).map_add m m'
      map_smul' := fun r m => by
        change bcUnitMap f' M (r • m) = g (f r) • bcUnitMap f' M m
        rw [(bcUnitMap f' M).map_smulₛₗ, ← hg]
        rfl }

/-- `s ⊗ m ↦ g s ⊗ m : S ⊗ M → S' ⊗ M` over `S`, when `g ∘ f = f'` (by adjunction from
`bcUnitHom`). -/
def bcTermHom (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (M : ModuleCat.{0} Rb) :
    (ModuleCat.extendScalars f).obj M ⟶
      (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars f').obj M) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f (bcUnitHom f f' g hg M)

/-- `s ⊗ m ↦ g s ⊗ m : S ⊗ M → S' ⊗ M`, semilinear over `g`, when `g ∘ f = f'`. -/
def bcTermMap (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (M : ModuleCat.{0} Rb) :
    (ModuleCat.extendScalars f).obj M →ₛₗ[g] (ModuleCat.extendScalars f').obj M where
  toFun := (bcTermHom f f' g hg M).hom
  map_add' := (bcTermHom f f' g hg M).hom.map_add
  map_smul' := (bcTermHom f f' g hg M).hom.map_smul

theorem bcTermMap_bcUnitMap (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S')
    (hg : g.comp f = f') (M : ModuleCat.{0} Rb) (m : M) :
    bcTermMap f f' g hg M (bcUnitMap f M m) = bcUnitMap f' M m :=
  congrArg (fun φ => φ.hom m)
    ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv f).apply_symm_apply (bcUnitHom f f' g hg M))

theorem bcTermHom_naturality (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S')
    (hg : g.comp f = f') {M M' : ModuleCat.{0} Rb} (l : M ⟶ M') :
    (ModuleCat.extendScalars f).map l ≫ bcTermHom f f' g hg M' =
      bcTermHom f f' g hg M ≫ (ModuleCat.restrictScalars g).map ((ModuleCat.extendScalars f').map l) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change bcTermMap f f' g hg M' (bcUnitMap f M' (l.hom m)) =
    ((ModuleCat.extendScalars f').map l).hom (bcTermMap f f' g hg M (bcUnitMap f M m))
  rw [bcTermMap_bcUnitMap, bcTermMap_bcUnitMap]
  rfl

theorem bcTermMap_map (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    {M M' : ModuleCat.{0} Rb} (l : M ⟶ M') (t : (ModuleCat.extendScalars f).obj M) :
    bcTermMap f f' g hg M' (((ModuleCat.extendScalars f).map l).hom t) =
      ((ModuleCat.extendScalars f').map l).hom (bcTermMap f f' g hg M t) :=
  congrArg (fun φ => φ.hom t) (bcTermHom_naturality f f' g hg l)

end BaseChangeTerms

section BaseChangeH1

variable {Rb S S' : Type} [CommRing Rb] [CommRing S] [CommRing S']

/-- **`H¹(P) → H¹(P ⊗ S)`** along `f : Rb → S` (on `ker d̄`). -/
def bcUnitH1 (f : Rb →+* S) (P : CochainComplex (ModuleCat.{0} Rb) ℤ) :
    LinearMap.ker (twoTermDbar P) →ₛₗ[f] LinearMap.ker (twoTermDbar (baseChangeComplex f P)) :=
  twoTermH1Map (bcUnitMap f (P.X 0)) (bcUnitMap f (P.X 1)) (bcUnitMap f (P.X 2)) (fun _ => rfl)
    (fun _ => rfl)

/-- **`H¹(P ⊗ S) → H¹(P ⊗ S')`** along `g : S → S'` with `g ∘ f = f'` (on `ker d̄`). -/
def bcTermH1 (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (P : CochainComplex (ModuleCat.{0} Rb) ℤ) :
    LinearMap.ker (twoTermDbar (baseChangeComplex f P)) →ₛₗ[g]
      LinearMap.ker (twoTermDbar (baseChangeComplex f' P)) :=
  twoTermH1Map (bcTermMap f f' g hg (P.X 0)) (bcTermMap f f' g hg (P.X 1))
    (bcTermMap f f' g hg (P.X 2)) (fun y => bcTermMap_map f f' g hg (P.d 0 1) y)
    (fun x => bcTermMap_map f f' g hg (P.d 1 2) x)

/-- **Functoriality of the base change on `H¹`** (PROVED): `H¹(P) → H¹(P ⊗ S) → H¹(P ⊗ S')` is
`H¹(P) → H¹(P ⊗ S')` when `g ∘ f = f'`. -/
theorem bcTermH1_bcUnitH1 (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (P : CochainComplex (ModuleCat.{0} Rb) ℤ) (a : LinearMap.ker (twoTermDbar P)) :
    bcTermH1 f f' g hg P (bcUnitH1 f P a) = bcUnitH1 f' P a := by
  obtain ⟨q, hq⟩ := a
  induction q using Submodule.Quotient.induction_on with
  | H z =>
  apply Subtype.ext
  change Submodule.Quotient.mk (bcTermMap f f' g hg (P.X 1) (bcUnitMap f (P.X 1) z)) =
    Submodule.Quotient.mk (bcUnitMap f' (P.X 1) z)
  rw [bcTermMap_bcUnitMap]

end BaseChangeH1

section HomologyOne

variable {S : Type} [CommRing S]

/-- Degree-one cycles to `ker d̄ ⊆ Q¹/B¹`. -/
def twoTermCyclesToH1 (Q : CochainComplex (ModuleCat.{0} S) ℤ) :
    LinearMap.ker (Q.sc' 0 1 2).g.hom →ₗ[S] LinearMap.ker (twoTermDbar Q) :=
  LinearMap.codRestrict _ ((twoTermB1 Q).mkQ ∘ₗ (LinearMap.ker (Q.sc' 0 1 2).g.hom).subtype)
    (fun z => by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, twoTermDbar_mk]
      exact z.2)

/-- **The concrete homology `ker d¹ / im d⁰` is `ker d̄`** (PROVED). -/
def twoTermH1OfHomology (Q : CochainComplex (ModuleCat.{0} S) ℤ) :
    (LinearMap.ker (Q.sc' 0 1 2).g.hom ⧸ LinearMap.range (Q.sc' 0 1 2).moduleCatToCycles) ≃ₗ[S]
      LinearMap.ker (twoTermDbar Q) :=
  LinearEquiv.ofBijective ((LinearMap.range (Q.sc' 0 1 2).moduleCatToCycles).liftQ
    (twoTermCyclesToH1 Q) (by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Submodule.Quotient.mk ((Q.d 0 1).hom y) = (0 : Q.X 1 ⧸ twoTermB1 Q)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩)) ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H z =>
      rw [LinearMap.mem_ker, Submodule.liftQ_apply] at hq
      have h1 : Submodule.Quotient.mk (show Q.X 1 from z.1) = (0 : Q.X 1 ⧸ twoTermB1 Q) :=
        congrArg Subtype.val hq
      rw [Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨y, hy⟩ := h1
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, Subtype.ext hy⟩, by
      rintro ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with
      | H x =>
      have hx : (Q.d 1 2).hom x = 0 := by
        have := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
        rwa [twoTermDbar_mk] at this
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩⟩

/-- **`H¹(Q)` (the homology object) is `ker d̄`** (PROVED). -/
def twoTermHomologyOneEquiv (Q : CochainComplex (ModuleCat.{0} S) ℤ) :
    Q.homology 1 ≃ₗ[S] LinearMap.ker (twoTermDbar Q) :=
  ((Q.homologyIsoSc' 0 1 2 (by rw [CochainComplex.prev]; norm_num)
    (by rw [CochainComplex.next]; norm_num)) ≪≫
      (Q.sc' 0 1 2).moduleCatHomologyIso).toLinearEquiv.trans (twoTermH1OfHomology Q)

end HomologyOne




end ZInQ.Manuscript.RC.Even.AppE
