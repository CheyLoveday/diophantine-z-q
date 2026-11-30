import ZInQKernel.Contrib.OneProof.RC.Even.E5MinimalRes
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The way-out argument (E5, generic algebra: step (B))

`tcxMap_quasiIso` (PROVED; Gabber's way-out argument, as in Nekovář's proof of 4.2.9): let
`φ : P ⟶ K` be a quasi-isomorphism of complexes of flat modules over a Noetherian ring `R` with a
uniform bound `N`: `H^i(P ⊗ M) = H^i(K ⊗ M) = 0` for `i > N` and every finite `M`. Then `φ ⊗ M` is a
quasi-isomorphism for every finite `M`.

* `tcx K M`, `tcxMap`, `tcxMapM`: termwise tensor products (Mathlib's monoidal structure);
* `tcxSC_shortExact`: a flat complex tensored with a short exact sequence of modules is short exact;
* `les_ex1/2/3`, `les_z1/2/3`, `les_nat_map`, `les_nat_δ`: the long exact cohomology sequence on
  elements, and its naturality in `φ`;
* `four_surj`, `four_inj`: the two halves of the four lemma for modules;
* `bijAt_unit` (`M = R`), `bijAt_free` (`M = R^r`, by `0 → R → R^{r+1} → R^r → 0`), and the
  descending induction on the degree with `0 → ker → R^r → M → 0`.

No local instances.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace ZInQ.Manuscript.RC.Even.E5

section Chase

variable {S : Type*} [Ring S] {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 : Type*} [AddCommGroup A0]
  [AddCommGroup A1] [AddCommGroup A2] [AddCommGroup A3] [AddCommGroup A4] [AddCommGroup B0]
  [AddCommGroup B1] [AddCommGroup B2] [AddCommGroup B3] [AddCommGroup B4] [Module S A0]
  [Module S A1] [Module S A2] [Module S A3] [Module S A4] [Module S B0] [Module S B1]
  [Module S B2] [Module S B3] [Module S B4]

/-- **Four lemma, surjective half.** -/
theorem four_surj (a : A1 →ₗ[S] A2) (b : A2 →ₗ[S] A3) (c : A3 →ₗ[S] A4) (a' : B1 →ₗ[S] B2)
    (b' : B2 →ₗ[S] B3)
    (c' : B3 →ₗ[S] B4) (v1 : A1 →ₗ[S] B1) (v2 : A2 →ₗ[S] B2) (v3 : A3 →ₗ[S] B3) (v4 : A4 →ₗ[S] B4)
    (h12 : ∀ x, v2 (a x) = a' (v1 x)) (h23 : ∀ x, v3 (b x) = b' (v2 x))
    (h34 : ∀ x, v4 (c x) = c' (v3 x)) (ex3 : ∀ x, c x = 0 → ∃ y, b y = x)
    (ex2' : ∀ x, b' x = 0 → ∃ y, a' y = x) (zc' : ∀ x, c' (b' x) = 0)
    (s1 : Function.Surjective v1) (s3 : Function.Surjective v3) (i4 : Function.Injective v4) :
    Function.Surjective v2 := by
  intro h
  obtain ⟨a3, ha3⟩ := s3 (b' h)
  have hc : c a3 = 0 := by
    apply i4
    rw [h34, ha3, zc', map_zero]
  obtain ⟨a2, rfl⟩ := ex3 a3 hc
  obtain ⟨y1, hy1⟩ := ex2' (h - v2 a2) (by rw [map_sub, ← h23, ha3, sub_self])
  obtain ⟨x1, rfl⟩ := s1 y1
  refine ⟨a2 + a x1, ?_⟩
  rw [map_add, h12, hy1, add_sub_cancel]

/-- **Four lemma, injective half.** -/
theorem four_inj (z : A0 →ₗ[S] A1) (a : A1 →ₗ[S] A2) (b : A2 →ₗ[S] A3) (z' : B0 →ₗ[S] B1)
    (a' : B1 →ₗ[S] B2)
    (b' : B2 →ₗ[S] B3) (v0 : A0 →ₗ[S] B0) (v1 : A1 →ₗ[S] B1) (v2 : A2 →ₗ[S] B2) (v3 : A3 →ₗ[S] B3)
    (h01 : ∀ x, v1 (z x) = z' (v0 x)) (h12 : ∀ x, v2 (a x) = a' (v1 x))
    (h23 : ∀ x, v3 (b x) = b' (v2 x)) (ex2 : ∀ x, b x = 0 → ∃ y, a y = x)
    (ex1' : ∀ x, a' x = 0 → ∃ y, z' y = x) (za : ∀ x, a (z x) = 0)
    (s0 : Function.Surjective v0) (i1 : Function.Injective v1) (i3 : Function.Injective v3) :
    Function.Injective v2 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hb : b x = 0 := i3 (by rw [h23, hx, map_zero, map_zero])
  obtain ⟨y, rfl⟩ := ex2 x hb
  obtain ⟨w', hw'⟩ := ex1' (v1 y) (by rw [← h12, hx])
  obtain ⟨w, rfl⟩ := s0 w'
  have : y = z w := i1 (by rw [h01, hw'])
  rw [this, za]

end Chase

section Tensor

variable {R : Type} [CommRing R]

/-- `K ⊗ M`, termwise. -/
abbrev tcx (K : CochainComplex (ModuleCat.{0} R) ℤ) (M : ModuleCat.{0} R) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  ((tensorRight M).mapHomologicalComplex _).obj K

/-- `φ ⊗ M`. -/
abbrev tcxMap {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K) (M : ModuleCat.{0} R) :
    tcx P M ⟶ tcx K M :=
  ((tensorRight M).mapHomologicalComplex _).map φ

/-- `K ⊗ g`. -/
abbrev tcxMapM (K : CochainComplex (ModuleCat.{0} R) ℤ) {M M' : ModuleCat.{0} R} (g : M ⟶ M') :
    tcx K M ⟶ tcx K M' :=
  (NatTrans.mapHomologicalComplex ((tensoringRight _).map g) _).app K

theorem tcxMapM_f (K : CochainComplex (ModuleCat.{0} R) ℤ) {M M' : ModuleCat.{0} R} (g : M ⟶ M')
    (n : ℤ) : ((tcxMapM K g).f n).hom = LinearMap.lTensor (K.X n) g.hom := rfl

theorem tcxMap_tcxMapM {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K)
    {M M' : ModuleCat.{0} R} (g : M ⟶ M') :
    tcxMap φ M ≫ tcxMapM K g = tcxMapM P g ≫ tcxMap φ M' :=
  (NatTrans.mapHomologicalComplex ((tensoringRight _).map g) _).naturality φ

theorem tcxMapM_comp (K : CochainComplex (ModuleCat.{0} R) ℤ) {M M' M'' : ModuleCat.{0} R}
    (g : M ⟶ M') (g' : M' ⟶ M'') : tcxMapM K g ≫ tcxMapM K g' = tcxMapM K (g ≫ g') := by
  ext n : 1
  apply ModuleCat.hom_ext
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, tcxMapM_f, tcxMapM_f, tcxMapM_f,
    ModuleCat.hom_comp, LinearMap.lTensor_comp]

theorem tcxMapM_zero (K : CochainComplex (ModuleCat.{0} R) ℤ) {M M' : ModuleCat.{0} R} :
    tcxMapM K (0 : M ⟶ M') = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  rw [tcxMapM_f, ModuleCat.hom_zero, LinearMap.lTensor_zero]
  rfl

/-- The short complex `K ⊗ S`. -/
def tcxSC (K : CochainComplex (ModuleCat.{0} R) ℤ) (S : ShortComplex (ModuleCat.{0} R)) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (tcxMapM K S.f) (tcxMapM K S.g) (by rw [tcxMapM_comp, S.zero, tcxMapM_zero])

/-- **Tensoring a flat complex with a short exact sequence** gives a short exact sequence. -/
theorem tcxSC_shortExact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, Module.Flat R (K.X n)) {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) :
    (tcxSC K S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have h1 := hS.moduleCat_injective_f
  have h2 := hS.moduleCat_surjective_g
  have h3 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · exact lTensor_exact (K.X n) h3 h2
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ h1
  · exact LinearMap.lTensor_surjective _ h2

/-- `φ ⊗ S`, a morphism of short complexes. -/
def tcxSCMap {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K)
    (S : ShortComplex (ModuleCat.{0} R)) : tcxSC P S ⟶ tcxSC K S where
  τ₁ := tcxMap φ S.X₁
  τ₂ := tcxMap φ S.X₂
  τ₃ := tcxMap φ S.X₃
  comm₁₂ := tcxMap_tcxMapM φ S.f
  comm₂₃ := tcxMap_tcxMapM φ S.g

end Tensor

section LES

variable {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ)
  (hK : ∀ n, Module.Flat R (K.X n)) {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
include hK hS

/-- Exactness at `H^i(K ⊗ S.X₃)`. -/
theorem les_ex3 (i : ℤ) (x : (tcx K S.X₃).homology i)
    (hx : ((tcxSC_shortExact K hK hS).δ i (i + 1) rfl).hom x = 0) :
    ∃ y, (HomologicalComplex.homologyMap (tcxMapM K S.g) i).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((tcxSC_shortExact K hK hS).homology_exact₃ i (i + 1) rfl)
    x hx

/-- Exactness at `H^i(K ⊗ S.X₂)`. -/
theorem les_ex2 (i : ℤ) (x : (tcx K S.X₂).homology i)
    (hx : (HomologicalComplex.homologyMap (tcxMapM K S.g) i).hom x = 0) :
    ∃ y, (HomologicalComplex.homologyMap (tcxMapM K S.f) i).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((tcxSC_shortExact K hK hS).homology_exact₂ i) x hx

/-- Exactness at `H^{i+1}(K ⊗ S.X₁)`. -/
theorem les_ex1 (i : ℤ) (x : (tcx K S.X₁).homology (i + 1))
    (hx : (HomologicalComplex.homologyMap (tcxMapM K S.f) (i + 1)).hom x = 0) :
    ∃ y, ((tcxSC_shortExact K hK hS).δ i (i + 1) rfl).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((tcxSC_shortExact K hK hS).homology_exact₁ i (i + 1) rfl)
    x hx

omit hK hS in
theorem les_z1 (i : ℤ) (x : (tcx K S.X₁).homology i) :
    (HomologicalComplex.homologyMap (tcxMapM K S.g) i).hom
      ((HomologicalComplex.homologyMap (tcxMapM K S.f) i).hom x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp]
  have h : tcxMapM K S.f ≫ tcxMapM K S.g = 0 := (tcxSC K S).zero
  rw [h, HomologicalComplex.homologyMap_zero]
  rfl

theorem les_z2 (i : ℤ) (x : (tcx K S.X₂).homology i) :
    ((tcxSC_shortExact K hK hS).δ i (i + 1) rfl).hom
      ((HomologicalComplex.homologyMap (tcxMapM K S.g) i).hom x) = 0 := by
  exact (ConcreteCategory.congr_hom ((tcxSC_shortExact K hK hS).comp_δ i (i + 1) rfl) x).trans rfl

theorem les_z3 (i : ℤ) (x : (tcx K S.X₃).homology i) :
    (HomologicalComplex.homologyMap (tcxMapM K S.f) (i + 1)).hom
      (((tcxSC_shortExact K hK hS).δ i (i + 1) rfl).hom x) = 0 := by
  exact (ConcreteCategory.congr_hom ((tcxSC_shortExact K hK hS).δ_comp i (i + 1) rfl) x).trans rfl

end LES

section LESNat

variable {R : Type} [CommRing R] {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K)

theorem les_nat_map {M M' : ModuleCat.{0} R} (g : M ⟶ M') (i : ℤ) (x : (tcx P M).homology i) :
    (HomologicalComplex.homologyMap (tcxMap φ M') i).hom
      ((HomologicalComplex.homologyMap (tcxMapM P g) i).hom x) =
    (HomologicalComplex.homologyMap (tcxMapM K g) i).hom
      ((HomologicalComplex.homologyMap (tcxMap φ M) i).hom x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    tcxMap_tcxMapM]

theorem les_nat_δ (hP : ∀ n, Module.Flat R (P.X n)) (hK : ∀ n, Module.Flat R (K.X n))
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℤ)
    (x : (tcx P S.X₃).homology i) :
    (HomologicalComplex.homologyMap (tcxMap φ S.X₁) (i + 1)).hom
      (((tcxSC_shortExact P hP hS).δ i (i + 1) rfl).hom x) =
    ((tcxSC_shortExact K hK hS).δ i (i + 1) rfl).hom
      ((HomologicalComplex.homologyMap (tcxMap φ S.X₃) i).hom x) := by
  exact ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality
    (tcxSCMap φ S) (tcxSC_shortExact P hP hS) (tcxSC_shortExact K hK hS) i (i + 1) rfl) x

variable (hP : ∀ n, Module.Flat R (P.X n)) (hK : ∀ n, Module.Flat R (K.X n))
  {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
include hP hK hS

/-- `H^i(φ ⊗ S.X₃)` is surjective. -/
theorem step_surj (i : ℤ) (hF : Function.Surjective
      (HomologicalComplex.homologyMap (tcxMap φ S.X₂) i).hom)
    (hM' : Function.Surjective (HomologicalComplex.homologyMap (tcxMap φ S.X₁) (i + 1)).hom)
    (hF' : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₂) (i + 1)).hom) :
    Function.Surjective (HomologicalComplex.homologyMap (tcxMap φ S.X₃) i).hom :=
  four_surj (S := R) _ _ _ _ _ _ _ _ _ _ (les_nat_map φ S.g i) (les_nat_δ φ hP hK hS i)
    (les_nat_map φ S.f (i + 1)) (les_ex1 P hP hS i) (les_ex3 K hK hS i) (les_z3 K hK hS i)
    hF hM' hF'

/-- `H^i(φ ⊗ S.X₃)` is injective. -/
theorem step_inj (i : ℤ) (hM' : Function.Surjective
      (HomologicalComplex.homologyMap (tcxMap φ S.X₁) i).hom)
    (hF : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₂) i).hom)
    (hM'1 : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₁) (i + 1)).hom) :
    Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₃) i).hom :=
  four_inj (S := R) _ _ _ _ _ _ _ _ _ _ (les_nat_map φ S.f i) (les_nat_map φ S.g i)
    (les_nat_δ φ hP hK hS i) (les_ex3 P hP hS i) (les_ex2 K hK hS i) (les_z1 P i) hM' hF hM'1

/-- `H^i(φ ⊗ S.X₂)` is surjective (five lemma, first half). -/
theorem step_mid_surj (i : ℤ) (hM' : Function.Surjective
      (HomologicalComplex.homologyMap (tcxMap φ S.X₁) i).hom)
    (hM : Function.Surjective (HomologicalComplex.homologyMap (tcxMap φ S.X₃) i).hom)
    (hM'1 : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₁) (i + 1)).hom) :
    Function.Surjective (HomologicalComplex.homologyMap (tcxMap φ S.X₂) i).hom :=
  four_surj (S := R) _ _ _ _ _ _ _ _ _ _ (les_nat_map φ S.f i) (les_nat_map φ S.g i)
    (les_nat_δ φ hP hK hS i) (les_ex3 P hP hS i) (les_ex2 K hK hS i) (les_z2 K hK hS i)
    hM' hM hM'1

/-- `H^{j+1}(φ ⊗ S.X₂)` is injective (five lemma, second half). -/
theorem step_mid_inj (j : ℤ) (hM : Function.Surjective
      (HomologicalComplex.homologyMap (tcxMap φ S.X₃) j).hom)
    (hM' : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₁) (j + 1)).hom)
    (hM1 : Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₃) (j + 1)).hom) :
    Function.Injective (HomologicalComplex.homologyMap (tcxMap φ S.X₂) (j + 1)).hom :=
  four_inj (S := R) _ _ _ _ _ _ _ _ _ _ (les_nat_δ φ hP hK hS j) (les_nat_map φ S.f (j + 1))
    (les_nat_map φ S.g (j + 1)) (les_ex2 P hP hS (j + 1)) (les_ex1 K hK hS j) (les_z3 P hP hS j)
    hM hM' hM1

end LESNat


section WayOut

variable {R : Type} [CommRing R] {P K : CochainComplex (ModuleCat.{0} R) ℤ} (φ : P ⟶ K)

/-- Bijectivity of `H^i(φ ⊗ M)`. -/
abbrev BijAt (M : ModuleCat.{0} R) (i : ℤ) : Prop :=
  Function.Bijective (HomologicalComplex.homologyMap (tcxMap φ M) i).hom

theorem bijAt_of_quasiIso {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) [QuasiIso f]
    (i : ℤ) : Function.Bijective (HomologicalComplex.homologyMap f i).hom := by
  have := (quasiIsoAt_iff_isIso_homologyMap f i).1 inferInstance
  exact ConcreteCategory.bijective_of_isIso _

/-- The unit: `φ ⊗ R` is `φ`. -/
theorem bijAt_unit [QuasiIso φ] (i : ℤ) : BijAt φ (ModuleCat.of R R) i := by
  let e := NatIso.mapHomologicalComplex (rightUnitorNatIso (ModuleCat.{0} R)) (ComplexShape.up ℤ)
  have hnat : tcxMap φ (ModuleCat.of R R) = (e.app P).hom ≫ φ ≫ (e.app K).inv := by
    have h := e.hom.naturality φ
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h
  have : QuasiIso (tcxMap φ (ModuleCat.of R R)) := by
    rw [hnat]
    have h1 : QuasiIso (e.app P).hom := inferInstance
    have h2 : QuasiIso (e.app K).inv := inferInstance
    have h3 : QuasiIso (φ ≫ (e.app K).inv) := quasiIso_comp _ _
    exact quasiIso_comp _ _
  exact bijAt_of_quasiIso _ i

theorem tcxMapM_id (X : CochainComplex (ModuleCat.{0} R) ℤ) (M : ModuleCat.{0} R) :
    tcxMapM X (𝟙 M) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  rw [tcxMapM_f, ModuleCat.hom_id, LinearMap.lTensor_id]
  rfl

/-- `K ⊗ e` for an isomorphism `e`. -/
def tcxIso (X : CochainComplex (ModuleCat.{0} R) ℤ) {M M' : ModuleCat.{0} R} (e : M ≅ M') :
    tcx X M ≅ tcx X M' where
  hom := tcxMapM X e.hom
  inv := tcxMapM X e.inv
  hom_inv_id := by rw [tcxMapM_comp, e.hom_inv_id, tcxMapM_id]
  inv_hom_id := by rw [tcxMapM_comp, e.inv_hom_id, tcxMapM_id]

/-- Bijectivity transports along isomorphisms of the coefficient module. -/
theorem bijAt_of_iso {M M' : ModuleCat.{0} R} (e : M ≅ M') (i : ℤ) (h : BijAt φ M i) :
    BijAt φ M' i := by
  have hP := bijAt_of_quasiIso (tcxIso P e).hom i
  have hK := bijAt_of_quasiIso (tcxIso K e).hom i
  have hcomm : ∀ x, (HomologicalComplex.homologyMap (tcxMap φ M') i).hom
      ((HomologicalComplex.homologyMap (tcxMapM P e.hom) i).hom x) =
      (HomologicalComplex.homologyMap (tcxMapM K e.hom) i).hom
        ((HomologicalComplex.homologyMap (tcxMap φ M) i).hom x) := les_nat_map φ e.hom i
  let eP := Equiv.ofBijective _ hP
  have : (HomologicalComplex.homologyMap (tcxMap φ M') i).hom =
      (HomologicalComplex.homologyMap (tcxMapM K e.hom) i).hom ∘
        (HomologicalComplex.homologyMap (tcxMap φ M) i).hom ∘ eP.symm := by
    funext y
    obtain ⟨x, rfl⟩ := eP.surjective y
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact hcomm x
  rw [BijAt, this]
  exact hK.comp (h.comp eP.symm.bijective)

theorem subsingleton_homology_of_X {X : CochainComplex (ModuleCat.{0} R) ℤ} (i : ℤ)
    (h : Subsingleton (X.X i)) : Subsingleton (X.homology i) := by
  have e := (homologyIsoH X (i - 1) i (i + 1) (by omega) rfl).toLinearEquiv
  refine e.toEquiv.subsingleton_congr.2 ?_
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | H a => induction b using Submodule.Quotient.induction_on with
    | H b => exact congrArg _ (Subtype.ext (Subsingleton.elim (α := X.X i) _ _))

theorem bijAt_of_subsingleton_homology {M : ModuleCat.{0} R} {i : ℤ}
    (h1 : Subsingleton ((tcx P M).homology i)) (h2 : Subsingleton ((tcx K M).homology i)) :
    BijAt φ M i :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem bijAt_of_subsingleton {M : ModuleCat.{0} R} [Subsingleton M] (i : ℤ) : BijAt φ M i := by
  refine bijAt_of_subsingleton_homology φ (subsingleton_homology_of_X i ?_)
    (subsingleton_homology_of_X i ?_)
  · change Subsingleton (TensorProduct R (P.X i) M)
    infer_instance
  · change Subsingleton (TensorProduct R (K.X i) M)
    infer_instance

variable (R) in
/-- The short exact sequence `0 → R → R^{r+1} → R^r → 0`. -/
def freeSC (r : ℕ) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin (r + 1) => R) 0) :
      ModuleCat.of R R ⟶ ModuleCat.of R (Fin (r + 1) → R))
    (ModuleCat.ofHom (LinearMap.funLeft R R (Fin.succ : Fin r → Fin (r + 1)))) (by
      refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun i => ?_)
      change Pi.single (M := fun _ : Fin (r + 1) => R) 0 a (Fin.succ i) = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) a)

theorem freeSC_shortExact (r : ℕ) : (freeSC R r).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro v
    change v ∘ Fin.succ = 0 ↔ _
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      change Pi.single 0 (v 0) = v
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
        exact (congrFun hv j).symm
    · rintro ⟨a, rfl⟩
      funext j
      change Pi.single (M := fun _ : Fin (r + 1) => R) 0 a (Fin.succ j) = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) a
  · change Function.Injective (Pi.single (M := fun _ : Fin (r + 1) => R) 0)
    exact Pi.single_injective 0
  · intro w
    refine ⟨(Fin.cons 0 w : Fin (r + 1) → R), funext fun j => ?_⟩
    change (Fin.cons 0 w : Fin (r + 1) → R) (Fin.succ j) = w j
    exact Fin.cons_succ _ _ _

variable (hP : ∀ n, Module.Flat R (P.X n)) (hK : ∀ n, Module.Flat R (K.X n))
include hP hK

theorem bijAt_free [QuasiIso φ] : ∀ (r : ℕ) (i : ℤ), BijAt φ (ModuleCat.of R (Fin r → R)) i
  | 0, i => bijAt_of_subsingleton φ i
  | r + 1, i => by
    have hS := freeSC_shortExact (R := R) r
    refine ⟨?_, ?_⟩
    · have h := step_mid_inj φ hP hK hS (i - 1) (bijAt_free r (i - 1)).2
        (bijAt_unit φ (i - 1 + 1)).1 (bijAt_free r (i - 1 + 1)).1
      rwa [sub_add_cancel] at h
    · exact step_mid_surj φ hP hK hS i (bijAt_unit φ i).2 (bijAt_free r i).2
        (bijAt_unit φ (i + 1)).1

/-- **The way-out argument** (Gabber; as in Nekovář's proof of 4.2.9, PROVED). Let `φ : P ⟶ K` be a
quasi-isomorphism of complexes of flat modules over a Noetherian ring such that, for some `N`,
`H^i(P ⊗ M)` and `H^i(K ⊗ M)` vanish for all `i > N` and all finite `M`. Then `φ ⊗ M` is a
quasi-isomorphism for every finite `M`. -/
theorem tcxMap_quasiIso [IsNoetherianRing R] [QuasiIso φ] (N : ℤ)
    (hPb : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx P M).homology i))
    (hKb : ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, N < i →
      Subsingleton ((tcx K M).homology i))
    (M : ModuleCat.{0} R) (hM : Module.Finite R M) : QuasiIso (tcxMap φ M) := by
  have key : ∀ j : ℕ, ∀ i : ℤ, N + 1 - j ≤ i → ∀ M : ModuleCat.{0} R, Module.Finite R M →
      BijAt φ M i := by
    intro j
    induction j with
    | zero =>
      intro i hi M hM
      exact bijAt_of_subsingleton_homology φ (hPb M hM i (by omega)) (hKb M hM i (by omega))
    | succ j ih =>
      intro i hi
      by_cases h : N + 1 - j ≤ i
      · exact ih i h
      have ih1 := ih (i + 1) (by omega)
      have hsurj : ∀ M : ModuleCat.{0} R, Module.Finite R M →
          Function.Surjective (HomologicalComplex.homologyMap (tcxMap φ M) i).hom := by
        intro M hM
        obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' R M
        let S : ShortComplex (ModuleCat.{0} R) :=
          ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker g).subtype :
              ModuleCat.of R (LinearMap.ker g) ⟶ ModuleCat.of R (Fin r → R))
            (ModuleCat.ofHom g : ModuleCat.of R (Fin r → R) ⟶ M) (by ext x; exact x.2)
        have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
          (LinearMap.exact_subtype_ker_map g) Subtype.val_injective hg
        exact step_surj φ hP hK hS i (bijAt_free φ hP hK r i).2
          (ih1 (ModuleCat.of R (LinearMap.ker g)) inferInstance).2 (bijAt_free φ hP hK r (i + 1)).1
      intro M hM
      refine ⟨?_, hsurj M hM⟩
      obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' R M
      let S : ShortComplex (ModuleCat.{0} R) :=
        ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker g).subtype :
            ModuleCat.of R (LinearMap.ker g) ⟶ ModuleCat.of R (Fin r → R))
          (ModuleCat.ofHom g : ModuleCat.of R (Fin r → R) ⟶ M) (by ext x; exact x.2)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
        (LinearMap.exact_subtype_ker_map g) Subtype.val_injective hg
      exact step_inj φ hP hK hS i (hsurj (ModuleCat.of R (LinearMap.ker g)) inferInstance)
        (bijAt_free φ hP hK r i).1 (ih1 (ModuleCat.of R (LinearMap.ker g)) inferInstance).1
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_⟩
  exact (ConcreteCategory.isIso_iff_bijective _).2 (key (N + 1 - i).toNat i (by omega) M hM)

end WayOut

end ZInQ.Manuscript.RC.Even.E5
