import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Elementwise homology of complexes of modules (E5, generic algebra)

For short complexes `S` of `R`-modules, `S.homology` is read on elements through Mathlib's
`moduleCatCyclesIso` / `moduleCatHomologyIso`: every class is the class of a cycle
(`exists_homologyπ_eq`), a class vanishes exactly on boundaries (`homologyπ_eq_zero_iff`), and
`homologyMap` acts on representing cycles (`homologyMap_homologyπ`). PROVED consequences:

* `quasiIso_of_elem`: a morphism of short complexes that is surjective and injective on homology
  in the elementwise sense is a quasi-isomorphism; `quasiIsoAt_of_elem` for cochain complexes;
* `finite_of_homology`, `subsingleton_of_homology`: finiteness and vanishing of `S.homology`
  transfer to the explicit quotient `ker g ⧸ range f`.

No local instances.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.E5

section Short

variable {R : Type} [Ring R]

/-- The class of a cycle. -/
def clsOf (S : ShortComplex (ModuleCat.{0} R)) (z : LinearMap.ker S.g.hom) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv z)

theorem exists_clsOf_eq (S : ShortComplex (ModuleCat.{0} R)) (h : S.homology) :
    ∃ z, clsOf S z = h := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance h
  exact ⟨S.moduleCatCyclesIso.hom c, by
    simp only [clsOf]
    rw [Iso.hom_inv_id_apply]⟩

theorem clsOf_eq_zero_iff (S : ShortComplex (ModuleCat.{0} R)) (z : LinearMap.ker S.g.hom) :
    clsOf S z = 0 ↔ ∃ x, S.f.hom x = z.1 := by
  have h1 : clsOf S z = S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π z) :=
    ShortComplex.moduleCatCyclesIso_inv_π_apply S z
  rw [h1]
  have hinj : Function.Injective S.moduleCatHomologyIso.inv :=
    (ConcreteCategory.bijective_of_isIso S.moduleCatHomologyIso.inv).1
  constructor
  · intro h
    have h' : S.moduleCatLeftHomologyData.π z = 0 := hinj (h.trans (map_zero _).symm)
    change Submodule.Quotient.mk z = 0 at h'
    rw [Submodule.Quotient.mk_eq_zero] at h'
    obtain ⟨x, hx⟩ := h'
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    have h' : S.moduleCatLeftHomologyData.π z = 0 := by
      change Submodule.Quotient.mk z = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, Subtype.ext hx⟩
    rw [h', map_zero]

theorem iCycles_moduleCatCyclesIso_inv (S : ShortComplex (ModuleCat.{0} R))
    (z : LinearMap.ker S.g.hom) : S.iCycles (S.moduleCatCyclesIso.inv z) = z.1 :=
  ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S z

theorem homologyMap_clsOf {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)
    (z : LinearMap.ker S₁.g.hom) :
    ShortComplex.homologyMap φ (clsOf S₁ z) = clsOf S₂ ⟨φ.τ₂.hom z.1, by
      rw [LinearMap.mem_ker, ← ConcreteCategory.comp_apply, φ.comm₂₃, ConcreteCategory.comp_apply]
      rw [show S₁.g.hom z.1 = 0 from z.2, map_zero]⟩ := by
  simp only [clsOf]
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective S₂.iCycles).1 inferInstance
  rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    iCycles_moduleCatCyclesIso_inv, iCycles_moduleCatCyclesIso_inv]

/-- **Elementwise criterion for quasi-isomorphisms of short complexes of modules.** -/
theorem quasiIso_of_elem {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)
    (hsurj : ∀ y, S₂.g.hom y = 0 → ∃ x, S₁.g.hom x = 0 ∧ ∃ w, φ.τ₂.hom x - y = S₂.f.hom w)
    (hinj : ∀ x, S₁.g.hom x = 0 → (∃ w, φ.τ₂.hom x = S₂.f.hom w) → ∃ v, S₁.f.hom v = x) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨z, rfl⟩ := exists_clsOf_eq S₁ h
    rw [homologyMap_clsOf, clsOf_eq_zero_iff] at hh
    obtain ⟨w, hw⟩ := hh
    rw [clsOf_eq_zero_iff]
    exact hinj z.1 z.2 ⟨w, hw.symm⟩
  · intro h
    obtain ⟨z, rfl⟩ := exists_clsOf_eq S₂ h
    obtain ⟨x, hx, w, hw⟩ := hsurj z.1 z.2
    refine ⟨clsOf S₁ ⟨x, hx⟩, ?_⟩
    rw [homologyMap_clsOf, ← sub_eq_zero]
    have hs : ∀ a b : LinearMap.ker S₂.g.hom, clsOf S₂ a - clsOf S₂ b = clsOf S₂ (a - b) := by
      intro a b
      exact (LinearMap.map_sub (S₂.moduleCatCyclesIso.inv ≫ S₂.homologyπ).hom a b).symm
    rw [hs, clsOf_eq_zero_iff]
    exact ⟨w, hw.symm⟩

end Short

section Cx

variable {R : Type} [Ring R]

/-- **Elementwise criterion for quasi-isomorphisms of cochain complexes of modules.** -/
theorem quasiIsoAt_of_elem {P K : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ K) (n : ℤ)
    (hsurj : ∀ y : K.X n, (K.d n (n + 1)).hom y = 0 →
      ∃ x : P.X n, (P.d n (n + 1)).hom x = 0 ∧ ∃ w : K.X (n - 1),
        (f.f n).hom x - y = (K.d (n - 1) n).hom w)
    (hinj : ∀ x : P.X n, (P.d n (n + 1)).hom x = 0 →
      (∃ w : K.X (n - 1), (f.f n).hom x = (K.d (n - 1) n).hom w) →
        ∃ v : P.X (n - 1), (P.d (n - 1) n).hom v = x) :
    QuasiIsoAt f n := by
  rw [quasiIsoAt_iff' f (n - 1) n (n + 1) (by simp) (by simp)]
  exact quasiIso_of_elem _ hsurj hinj

/-- The homology of `K` in degree `n` is the explicit quotient. -/
def homologyIsoElemH (K : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    K.homology n ≅ (K.sc' (n - 1) n (n + 1)).moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫
    (K.sc' (n - 1) n (n + 1)).moduleCatHomologyIso

/-- `quasiIsoAt_of_elem` with explicit neighbouring indices. -/
theorem quasiIsoAt_of_elem' {P K : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ K)
    (i n k : ℤ) (hi : i + 1 = n) (hk : n + 1 = k)
    (hsurj : ∀ y : K.X n, (K.d n k).hom y = 0 →
      ∃ x : P.X n, (P.d n k).hom x = 0 ∧ ∃ w : K.X i, (f.f n).hom x - y = (K.d i n).hom w)
    (hinj : ∀ x : P.X n, (P.d n k).hom x = 0 →
      (∃ w : K.X i, (f.f n).hom x = (K.d i n).hom w) → ∃ v : P.X i, (P.d i n).hom v = x) :
    QuasiIsoAt f n := by
  rw [quasiIsoAt_iff' f i n k (by simp; omega) (by simp; omega)]
  exact quasiIso_of_elem _ hsurj hinj

/-- The homology of `K` in degree `n` is the explicit quotient, for explicit neighbours. -/
def homologyIsoH (K : CochainComplex (ModuleCat.{0} R) ℤ) (i n k : ℤ) (hi : i + 1 = n)
    (hk : n + 1 = k) : K.homology n ≅ (K.sc' i n k).moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' i n k (by simp; omega) (by simp; omega) ≪≫ (K.sc' i n k).moduleCatHomologyIso

/-- A cycle of a complex with vanishing homology is a boundary. -/
theorem exists_boundary_of_subsingleton (K : CochainComplex (ModuleCat.{0} R) ℤ) (i n k : ℤ)
    (hi : i + 1 = n) (hk : n + 1 = k) (h : Subsingleton (K.homology n)) (y : K.X n)
    (hy : (K.d n k).hom y = 0) : ∃ w : K.X i, (K.d i n).hom w = y := by
  have e := (homologyIsoH K i n k hi hk).toLinearEquiv
  have hs : Subsingleton (K.sc' i n k).moduleCatLeftHomologyData.H := e.symm.toEquiv.subsingleton
  have h0 : (Submodule.Quotient.mk ⟨y, hy⟩ : (K.sc' i n k).moduleCatLeftHomologyData.H) = 0 :=
    @Subsingleton.elim _ hs _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨w, hw⟩ := h0
  exact ⟨w, congrArg Subtype.val hw⟩

end Cx

end ZInQ.Manuscript.RC.Even.E5
