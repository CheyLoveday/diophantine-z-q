import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Strict henselization of a local ring

Let `(A, 𝔪, κ)` be a local ring and `K` a field with an `A`-algebra structure factoring through
`κ` (for the main results, `K` is a separable closure of `κ`).

A *pointed étale neighbourhood* is an étale `A`-algebra `B` together with an `A`-algebra map
`B → K`.  Such a map is the same as a prime `𝔮 = ker` lying over `𝔪` together with a
`κ`-embedding `κ(𝔮) → K`, i.e. a triple `(B, 𝔮, φ)` as in Stacks, Lemma 10.155.11 (tag 04GW)
and the proof of Lemma 10.155.2 (section 10.155, tag 0BSK).

To obtain a small category we only use algebras of the form `A[X₁, …, Xₙ] ⧸ I`; every étale
algebra is isomorphic to one of these (`exists_iso`), so nothing is lost.

The strict henselization is the colimit over this filtered category (Stacks, Definition 10.155.3,
tag 04GQ).
-/

universe u

open CategoryTheory Limits IsLocalRing
open scoped TensorProduct Polynomial

noncomputable section

namespace StrictHenselization

variable (A : Type u) [CommRing A] (K : Type u) [Field K] [Algebra A K]

/-- A pointed étale neighbourhood: an étale `A`-algebra presented as a quotient of a polynomial
ring in finitely many variables, together with an `A`-algebra map to `K`. -/
structure Nbhd where
  /-- number of variables -/
  n : ℕ
  /-- the ideal of relations -/
  I : Ideal (MvPolynomial (Fin n) A)
  /-- étaleness -/
  etale : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ I)
  /-- the geometric point -/
  pt : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] K

namespace Nbhd

variable {A K}

/-- The underlying ring of a pointed étale neighbourhood. -/
abbrev Ring (X : Nbhd A K) : Type u := MvPolynomial (Fin X.n) A ⧸ X.I

instance (X : Nbhd A K) : Algebra.Etale A X.Ring := X.etale

/-- Morphisms: `A`-algebra maps compatible with the points. -/
abbrev Hom (X Y : Nbhd A K) : Type u := { f : X.Ring →ₐ[A] Y.Ring // Y.pt.comp f = X.pt }

instance : Category (Nbhd A K) where
  Hom := Hom
  id X := ⟨AlgHom.id A X.Ring, by ext; rfl⟩
  comp f g := ⟨g.1.comp f.1, by rw [← AlgHom.comp_assoc, g.2, f.2]⟩

@[ext]
lemma hom_ext {X Y : Nbhd A K} {f g : X ⟶ Y} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (AlgHom.ext h)

@[simp] lemma id_val (X : Nbhd A K) : (𝟙 X : X ⟶ X).1 = AlgHom.id A X.Ring := rfl

@[simp] lemma comp_val {X Y Z : Nbhd A K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = g.1.comp f.1 := rfl

lemma pt_comp {X Y : Nbhd A K} (f : X ⟶ Y) (x : X.Ring) : Y.pt (f.1 x) = X.pt x :=
  congrArg (fun φ : X.Ring →ₐ[A] K => φ x) f.2

/-- Every étale algebra with a point is isomorphic to a small one. -/
lemma exists_iso (S : Type u) [CommRing S] [Algebra A S] [Algebra.Etale A S] (α : S →ₐ[A] K) :
    ∃ (X : Nbhd A K) (e : S ≃ₐ[A] X.Ring), X.pt.comp e.toAlgHom = α := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A S)
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  exact ⟨⟨n, RingHom.ker f, Algebra.Etale.of_equiv e.symm, α.comp e.toAlgHom⟩, e.symm,
    by ext s; simp⟩

/-- A neighbourhood receiving a map from a given one, built from an arbitrary étale algebra. -/
lemma exists_hom_of (X : Nbhd A K) (S : Type u) [CommRing S] [Algebra A S] [Algebra.Etale A S]
    (α : S →ₐ[A] K) (g : X.Ring →ₐ[A] S) (hg : α.comp g = X.pt) :
    ∃ (Y : Nbhd A K) (f : X ⟶ Y) (e : S ≃ₐ[A] Y.Ring), f.1 = e.toAlgHom.comp g ∧
      Y.pt.comp e.toAlgHom = α := by
  obtain ⟨Y, e, he⟩ := exists_iso S α
  refine ⟨Y, ⟨e.toAlgHom.comp g, by rw [← AlgHom.comp_assoc, he, hg]⟩, e, rfl, he⟩

/-- Inverting an element whose value at the point is nonzero (a Zariski neighbourhood of the
point). -/
lemma exists_isUnit (X : Nbhd A K) (b : X.Ring) (hb : X.pt b ≠ 0) :
    ∃ (Y : Nbhd A K) (f : X ⟶ Y), IsUnit (f.1 b) := by
  have hu : ∀ y : Submonoid.powers b, IsUnit (X.pt y) := by
    rintro ⟨y, n, rfl⟩
    simpa using (IsUnit.mk0 _ hb).pow n
  let α : Localization.Away b →ₐ[A] K := IsLocalization.liftAlgHom (f := X.pt) hu
  have hα : α.comp (IsScalarTower.toAlgHom A X.Ring (Localization.Away b)) = X.pt := by
    ext x
    simp [α, IsLocalization.lift_eq]
  obtain ⟨Y, f, e, hf, -⟩ := exists_hom_of X (Localization.Away b) α _ hα
  refine ⟨Y, f, ?_⟩
  rw [hf]
  exact (IsLocalization.Away.algebraMap_isUnit b).map e.toAlgHom

lemma pt_comp_lmul (X : Nbhd A K) :
    Algebra.TensorProduct.productMap X.pt X.pt =
      X.pt.comp (Algebra.TensorProduct.lmul' A (S := X.Ring)) := by
  ext x <;> simp

instance isFiltered : IsFiltered (Nbhd A K) where
  nonempty := ⟨(exists_iso A (Algebra.ofId A K)).choose⟩
  cocone_objs X Y := by
    have : Algebra.Etale A (X.Ring ⊗[A] Y.Ring) := Algebra.Etale.comp A X.Ring _
    let α := Algebra.TensorProduct.productMap X.pt Y.pt
    obtain ⟨Z, e, he⟩ := exists_iso (X.Ring ⊗[A] Y.Ring) α
    refine ⟨Z, ⟨e.toAlgHom.comp Algebra.TensorProduct.includeLeft, ?_⟩,
      ⟨e.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_⟩, trivial⟩
    · rw [← AlgHom.comp_assoc, he]; ext; simp [α]
    · rw [← AlgHom.comp_assoc, he]; ext; simp [α]
  cocone_maps X Y f g := by
    let t := Algebra.FormallyUnramified.elem A X.Ring
    let φ := Algebra.TensorProduct.productMap f.1 g.1
    have hφ : Y.pt.comp φ = X.pt.comp (Algebra.TensorProduct.lmul' A (S := X.Ring)) := by
      rw [← pt_comp_lmul]
      ext x <;> simp [φ, pt_comp]
    have h1 : Y.pt (φ t) = 1 := by
      have := congrArg (fun ψ : X.Ring ⊗[A] X.Ring →ₐ[A] K => ψ t) hφ
      simp only [AlgHom.comp_apply] at this
      rw [this, Algebra.FormallyUnramified.lmul_elem, map_one]
    obtain ⟨Z, h, hu⟩ := exists_isUnit Y (φ t) (by rw [h1]; exact one_ne_zero)
    refine ⟨Z, h, ?_⟩
    ext x
    have h0 := congrArg (fun z => h.1 (φ z))
      (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) x)
    simp only [map_mul, map_sub, map_zero, φ, Algebra.TensorProduct.productMap_apply_tmul,
      map_one, one_mul, mul_one] at h0
    have := (hu.mul_left_eq_zero).mp h0
    simp only [comp_val, AlgHom.comp_apply]
    exact (sub_eq_zero.mp this).symm

/-- The diagram of rings indexed by pointed étale neighbourhoods. -/
@[simps]
def diagram : Nbhd A K ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of X.Ring
  map f := CommRingCat.ofHom f.1.toRingHom

/-- The initial-type neighbourhood `A` itself. -/
def base : Nbhd A K := (exists_iso A (Algebra.ofId A K)).choose

lemma exists_toBase : Nonempty (A ≃ₐ[A] (base : Nbhd A K).Ring) :=
  ⟨(exists_iso A (Algebra.ofId A K)).choose_spec.choose⟩

lemma base_eq_algebraMap (b : (base : Nbhd A K).Ring) :
    ∃ a : A, algebraMap A _ a = b := by
  obtain ⟨e⟩ := (exists_toBase : Nonempty (A ≃ₐ[A] (base : Nbhd A K).Ring))
  exact ⟨e.symm b, by simpa using (e.commutes (e.symm b)).symm⟩

/-- The structure morphism from the base neighbourhood. -/
def fromBase (X : Nbhd A K) : (base : Nbhd A K) ⟶ X := by
  refine ⟨?_, ?_⟩
  · obtain e := (exists_iso A (Algebra.ofId A K)).choose_spec.choose
    exact (Algebra.ofId A X.Ring).comp e.symm.toAlgHom
  · ext b
    obtain ⟨a, rfl⟩ := base_eq_algebraMap (K := K) b
    simp only [AlgHom.commutes]

/-- Adjoining a simple root (standard étale extension, cf. the proof of Stacks Lemma 10.155.1):
given a monic `f` over a neighbourhood and a simple root `θ ∈ K` of its image, there is a
larger neighbourhood containing a root of `f` lying over `θ`. -/
lemma exists_root (X : Nbhd A K) (f : X.Ring[X]) (hf : f.Monic) (θ : K)
    (h0 : (f.map X.pt.toRingHom).eval θ = 0)
    (h1 : (f.derivative.map X.pt.toRingHom).eval θ ≠ 0) :
    ∃ (Y : Nbhd A K) (h : X ⟶ Y) (y : Y.Ring),
      (f.map h.1.toRingHom).eval y = 0 ∧ Y.pt y = θ := by
  let P : StandardEtalePair X.Ring :=
    { f := f, monic_f := hf, g := f.derivative, cond := ⟨1, 0, 1, by ring⟩ }
  let _ : Algebra A P.Ring := ((algebraMap X.Ring P.Ring).comp (algebraMap A X.Ring)).toAlgebra
  have : IsScalarTower A X.Ring P.Ring :=
    (IsScalarTower.of_algebraMap_eq (R := A) (S := X.Ring) (A := P.Ring) (fun _ => rfl) :)
  have : Algebra.Etale A P.Ring := Algebra.Etale.comp A X.Ring P.Ring
  let _ : Algebra X.Ring K := X.pt.toRingHom.toAlgebra
  have hm : P.HasMap θ := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact h0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact IsUnit.mk0 _ h1
  let L := P.lift θ hm
  let α : P.Ring →ₐ[A] K :=
    { L.toRingHom with
      commutes' := fun a => by
        change L (algebraMap X.Ring P.Ring (algebraMap A X.Ring a)) = _
        rw [L.commutes]
        exact X.pt.commutes a }
  let g : X.Ring →ₐ[A] P.Ring := IsScalarTower.toAlgHom A X.Ring P.Ring
  have hg : α.comp g = X.pt := by
    ext x
    change L (algebraMap X.Ring P.Ring x) = X.pt x
    rw [L.commutes]
    rfl
  obtain ⟨Y, h, e, hh, he⟩ := exists_hom_of X P.Ring α g hg
  refine ⟨Y, h, e P.X, ?_, ?_⟩
  · have hX := P.hasMap_X.1
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hX
    have : h.1.toRingHom = e.toAlgHom.toRingHom.comp (algebraMap X.Ring P.Ring) := by
      rw [hh]; rfl
    rw [this, ← Polynomial.map_map]
    change Polynomial.eval (e.toAlgHom.toRingHom P.X)
      (Polynomial.map e.toAlgHom.toRingHom (Polynomial.map (algebraMap X.Ring P.Ring) f)) = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact (congrArg _ hX).trans (map_zero _)
  · have := congrArg (fun φ : P.Ring →ₐ[A] K => φ P.X) he
    simp only [AlgHom.comp_apply] at this
    change Y.pt (e.toAlgHom P.X) = θ
    rw [this]
    exact P.lift_X θ hm

end Nbhd

open Nbhd

end StrictHenselization

open StrictHenselization

/-- The strict henselization of the local ring `A` with respect to `K`, a separable closure of
the residue field (Stacks, Definition 10.155.3, tag 04GQ; Lemma 10.155.11, tag 04GW):
the colimit of the pointed étale neighbourhoods. -/
def StrictHenselization (A : Type u) [CommRing A] (K : Type u) [Field K] [Algebra A K] :
    Type u :=
  (colimit (Nbhd.diagram (A := A) (K := K)) : CommRingCat.{u})

namespace StrictHenselization

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K]

instance : CommRing (StrictHenselization A K) :=
  inferInstanceAs (CommRing (colimit (Nbhd.diagram (A := A) (K := K)) : CommRingCat.{u}))

/-- The canonical map from a neighbourhood. -/
def ι (X : Nbhd A K) : X.Ring →+* StrictHenselization A K :=
  (colimit.ι (Nbhd.diagram (A := A) (K := K)) X).hom

lemma ι_comp {X Y : Nbhd A K} (f : X ⟶ Y) (x : X.Ring) : ι Y (f.1 x) = ι X x := by
  have := colimit.w (Nbhd.diagram (A := A) (K := K)) f
  exact congrArg (fun φ => φ.hom x) this

lemma ι_comp' {X Y : Nbhd A K} (f : X ⟶ Y) : (ι Y).comp f.1.toRingHom = ι X :=
  RingHom.ext (ι_comp f)

lemma exists_rep (x : StrictHenselization A K) : ∃ (X : Nbhd A K) (b : X.Ring), ι X b = x :=
  Concrete.colimit_exists_rep (Nbhd.diagram (A := A) (K := K)) x

lemma ι_eq_iff {X Y : Nbhd A K} (a : X.Ring) (b : Y.Ring) :
    ι X a = ι Y b ↔ ∃ (Z : Nbhd A K) (f : X ⟶ Z) (g : Y ⟶ Z), f.1 a = g.1 b :=
  Concrete.colimit_rep_eq_iff_exists (Nbhd.diagram (A := A) (K := K)) a b

instance : Algebra A (StrictHenselization A K) :=
  ((ι Nbhd.base).comp (algebraMap A Nbhd.base.Ring)).toAlgebra

lemma ι_algebraMap (X : Nbhd A K) (a : A) :
    ι X (algebraMap A X.Ring a) = algebraMap A (StrictHenselization A K) a := by
  change _ = ι Nbhd.base (algebraMap A _ a)
  rw [← ι_comp (Nbhd.fromBase X), AlgHom.commutes]

/-- The canonical map from a neighbourhood, as an algebra map. -/
def ιₐ (X : Nbhd A K) : X.Ring →ₐ[A] StrictHenselization A K :=
  { ι X with commutes' := ι_algebraMap X }

@[simp] lemma ιₐ_apply (X : Nbhd A K) (x : X.Ring) : ιₐ X x = ι X x := rfl

/-- The cocone given by the points. -/
def ptCocone : Cocone (Nbhd.diagram (A := A) (K := K)) where
  pt := CommRingCat.of K
  ι :=
    { app X := CommRingCat.ofHom X.pt.toRingHom
      naturality X Y f := by
        ext x
        exact Nbhd.pt_comp f x }

/-- The geometric point of the strict henselization; its kernel is the maximal ideal. -/
def toK : StrictHenselization A K →+* K :=
  (colimit.desc (Nbhd.diagram (A := A) (K := K)) ptCocone).hom

@[simp] lemma toK_ι (X : Nbhd A K) (b : X.Ring) : toK (ι X b) = X.pt b := by
  have := colimit.ι_desc (ptCocone (A := A) (K := K)) X
  exact congrArg (fun φ => φ.hom b) this

lemma toK_algebraMap (a : A) : toK (algebraMap A (StrictHenselization A K) a) = algebraMap A K a := by
  rw [← ι_algebraMap Nbhd.base, toK_ι, AlgHom.commutes]

/-- The geometric point as an algebra map. -/
def toKₐ : StrictHenselization A K →ₐ[A] K :=
  { toK with commutes' := toK_algebraMap }

lemma isUnit_of_toK_ne_zero {x : StrictHenselization A K} (hx : toK x ≠ 0) : IsUnit x := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  rw [toK_ι] at hx
  obtain ⟨Y, f, hu⟩ := Nbhd.exists_isUnit X b hx
  rw [← ι_comp f]
  exact hu.map _

lemma toK_ne_zero_of_isUnit {x : StrictHenselization A K} (hx : IsUnit x) : toK x ≠ 0 :=
  (hx.map toK).ne_zero

lemma isUnit_iff_toK_ne_zero (x : StrictHenselization A K) : IsUnit x ↔ toK x ≠ 0 :=
  ⟨toK_ne_zero_of_isUnit, isUnit_of_toK_ne_zero⟩

instance : Nontrivial (StrictHenselization A K) := toK.domain_nontrivial

/-- Stacks 0BSK (Lemma 10.155.2): the strict henselization is a local ring. -/
instance isLocalRing : IsLocalRing (StrictHenselization A K) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : toK x = 0
  · right
    apply isUnit_of_toK_ne_zero
    simp [hx]
  · exact Or.inl (isUnit_of_toK_ne_zero hx)

lemma mem_maximalIdeal_iff (x : StrictHenselization A K) :
    x ∈ maximalIdeal (StrictHenselization A K) ↔ toK x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_toK_ne_zero, not_not]

lemma maximalIdeal_eq_ker : maximalIdeal (StrictHenselization A K) = RingHom.ker toK := by
  ext x
  rw [mem_maximalIdeal_iff, RingHom.mem_ker]

lemma isUnit_ι_iff (X : Nbhd A K) (b : X.Ring) : IsUnit (ι X b) ↔ X.pt b ≠ 0 := by
  rw [isUnit_iff_toK_ne_zero, toK_ι]


/-! ### Lifting finitely many data to a single neighbourhood -/

lemma exists_rep_pair (x y : StrictHenselization A K) :
    ∃ (X : Nbhd A K) (a b : X.Ring), ι X a = x ∧ ι X b = y := by
  obtain ⟨X₁, a, rfl⟩ := exists_rep x
  obtain ⟨X₂, b, rfl⟩ := exists_rep y
  exact ⟨IsFiltered.max X₁ X₂, (IsFiltered.leftToMax X₁ X₂).1 a,
    (IsFiltered.rightToMax X₁ X₂).1 b, ι_comp _ _, ι_comp _ _⟩

lemma exists_poly_rep (p : (StrictHenselization A K)[X]) :
    ∃ (X : Nbhd A K) (q : X.Ring[X]), q.map (ι X) = p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨X₁, q₁, rfl⟩ := h₁
    obtain ⟨X₂, q₂, rfl⟩ := h₂
    refine ⟨IsFiltered.max X₁ X₂, q₁.map (IsFiltered.leftToMax X₁ X₂).1.toRingHom +
      q₂.map (IsFiltered.rightToMax X₁ X₂).1.toRingHom, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, ι_comp', ι_comp']
  | monomial n c =>
    obtain ⟨X, b, rfl⟩ := exists_rep c
    exact ⟨X, Polynomial.monomial n b, by simp⟩

lemma exists_monic_rep (p : (StrictHenselization A K)[X]) (hp : p.Monic) :
    ∃ (X : Nbhd A K) (q : X.Ring[X]), q.Monic ∧ q.map (ι X) = p := by
  obtain ⟨X, q, hq⟩ := exists_poly_rep p
  refine ⟨X, Polynomial.X ^ p.natDegree +
    ∑ i : Fin p.natDegree, Polynomial.C (q.coeff i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  · conv_rhs => rw [hp.as_sum, ← Fin.sum_univ_eq_sum_range]
    simp [Polynomial.map_sum, ← hq, Polynomial.coeff_map]

lemma eval_ι {X : Nbhd A K} (q : X.Ring[X]) (b : X.Ring) :
    (q.map (ι X)).eval (ι X b) = ι X (q.eval b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- Every element of `K` that is a simple root of (the image of) a monic polynomial over a
neighbourhood is hit. -/
lemma exists_ι_root (X : Nbhd A K) (f : X.Ring[X]) (hf : f.Monic) (θ : K)
    (h0 : (f.map X.pt.toRingHom).eval θ = 0)
    (h1 : (f.derivative.map X.pt.toRingHom).eval θ ≠ 0) :
    ∃ x : StrictHenselization A K, (f.map (ι X)).eval x = 0 ∧ toK x = θ := by
  obtain ⟨Y, h, y, hy, hθ⟩ := Nbhd.exists_root X f hf θ h0 h1
  refine ⟨ι Y y, ?_, by rw [toK_ι, hθ]⟩
  have : f.map (ι X) = (f.map h.1.toRingHom).map (ι Y) := by rw [Polynomial.map_map, ι_comp']
  rw [this, eval_ι, hy, map_zero]

/-! ### Residue field -/

section ResidueField

variable [IsLocalRing A] [Algebra (ResidueField A) K] [IsScalarTower A (ResidueField A) K]

lemma algebraMap_eq_comp :
    algebraMap A K = (algebraMap (ResidueField A) K).comp (algebraMap A (ResidueField A)) :=
  IsScalarTower.algebraMap_eq _ _ _

/-- The point of a neighbourhood determines a prime lying over the closed point of `A`
(the `𝔮` of the triple `(B, 𝔮, φ)` in Stacks 04GW). -/
lemma comap_ker_pt (X : Nbhd A K) :
    (RingHom.ker X.pt).comap (algebraMap A X.Ring) = maximalIdeal A := by
  ext a
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, algebraMap_eq_comp,
    RingHom.comp_apply, map_eq_zero_iff _ (algebraMap (ResidueField A) K).injective]
  exact IsLocalRing.residue_eq_zero_iff a

/-- Stacks 0BSK (Lemma 10.155.2): `A → A^{sh}` is a local homomorphism. -/
instance isLocalHom_algebraMap : IsLocalHom (algebraMap A (StrictHenselization A K)) := by
  refine ⟨fun a ha => ?_⟩
  have h := toK_ne_zero_of_isUnit ha
  rw [toK_algebraMap, algebraMap_eq_comp, RingHom.comp_apply] at h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  intro h'
  apply h
  change algebraMap (ResidueField A) K (IsLocalRing.residue A a) = 0
  rw [h', map_zero]

variable [IsSepClosure (ResidueField A) K]

/-- Stacks 0BSK (Lemma 10.155.2): the geometric point of `A^{sh}` is surjective, since every
element of `κˢ` is a simple root of a separable polynomial lifted to `A`. -/
lemma toK_surjective : Function.Surjective (toK : StrictHenselization A K →+* K) := by
  intro θ
  have hsep : Algebra.IsSeparable (ResidueField A) K := IsSepClosure.separable
  let p := minpoly (ResidueField A) θ
  have hpm : p.Monic := minpoly.monic (Algebra.IsSeparable.isIntegral _ θ)
  have hps : p.Separable := Algebra.IsSeparable.isSeparable _ θ
  obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (algebraMap A (ResidueField A))
      (IsLocalRing.residue_surjective) p) hpm
  let X : Nbhd A K := Nbhd.base
  have hcomp : X.pt.toRingHom.comp (algebraMap A X.Ring) =
      (algebraMap (ResidueField A) K).comp (algebraMap A (ResidueField A)) := by
    rw [← algebraMap_eq_comp]
    exact X.pt.comp_algebraMap
  obtain ⟨x, -, hx⟩ := exists_ι_root X (q.map (algebraMap A X.Ring)) (hqm.map _) θ
    (by
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hqp, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      exact minpoly.aeval _ θ)
    (by
      rw [Polynomial.derivative_map, Polynomial.map_map, hcomp, ← Polynomial.map_map,
        ← Polynomial.derivative_map, hqp, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hps.aeval_derivative_ne_zero (minpoly.aeval _ θ))
  exact ⟨x, hx⟩

/-- Stacks 0BSK (Lemma 10.155.2): the residue field of `A^{sh}` is `K = κˢ`. -/
def residueFieldEquiv : ResidueField (StrictHenselization A K) ≃+* K :=
  (Ideal.quotEquivOfEq maximalIdeal_eq_ker).trans
    (RingHom.quotientKerEquivOfSurjective toK_surjective)

@[simp] lemma residueFieldEquiv_residue (x : StrictHenselization A K) :
    residueFieldEquiv (IsLocalRing.residue _ x) = toK x := rfl

/-- The residue field isomorphism is compatible with the embeddings of `κ`. -/
lemma residueFieldEquiv_algebraMap (a : ResidueField A) :
    residueFieldEquiv (algebraMap (ResidueField A) (ResidueField (StrictHenselization A K)) a) =
      algebraMap (ResidueField A) K a := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [IsLocalRing.ResidueField.algebraMap_residue, residueFieldEquiv_residue, toK_algebraMap,
    algebraMap_eq_comp]
  rfl

/-- The residue field isomorphism as an isomorphism of `κ`-algebras. -/
def residueFieldAlgEquiv :
    ResidueField (StrictHenselization A K) ≃ₐ[ResidueField A] K :=
  AlgEquiv.ofRingEquiv (f := residueFieldEquiv) residueFieldEquiv_algebraMap

/-- The residue field of `A^{sh}` is separably closed. -/
instance isSepClosed_residueField : IsSepClosed (ResidueField (StrictHenselization A K)) := by
  have hK : IsSepClosed K := IsSepClosure.sep_closed (ResidueField A)
  refine IsSepClosed.of_exists_root _ fun p _ hirr hsep => ?_
  have hdeg : (p.map (residueFieldEquiv (A := A) (K := K)).toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsSepClosed.exists_root (p.map (residueFieldEquiv (A := A) (K := K)).toRingHom) hdeg
    (hsep.map)
  refine ⟨residueFieldEquiv.symm z, ?_⟩
  apply residueFieldEquiv.injective
  rw [map_zero, ← hz, Polynomial.eval_map]
  have := Polynomial.eval₂_at_apply (p := p) (residueFieldEquiv (A := A) (K := K)).toRingHom
    (residueFieldEquiv.symm z)
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
  simpa using this.symm

end ResidueField

end StrictHenselization
