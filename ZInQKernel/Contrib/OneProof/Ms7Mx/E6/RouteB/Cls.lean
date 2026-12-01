import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.PoitouTate
import ZInQKernel.Contrib.TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Route B: classes of cocycles in the `ℤ`-indexed reading of a complex

For a complex `C : GCx R` (terms `C.X n`, differentials `C.d n (n + 1)`), the cohomology used by
the Poitou–Tate row is that of `C.toCC`. Here, for a cocycle `x` (with `C.d i (i + 1) x = 0`),
its class `gcls C i x hx` in `C.toCC.homology i`, and:

* `gcls_surjective`: every class is the class of a cocycle;
* `gcls_eq_zero_iff`: the class vanishes iff the cocycle is a coboundary;
* `gcls_add`, `gcls_smul`, `gcls_zero`: linearity;
* `gcls_map`: compatibility with the map induced by a morphism `φ : GHom C D`.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {R : Type} [CommRing R]

/-- The differentials of the `ℤ`-indexed reading. Kind: PROVED. -/
theorem gcx_toCC_d (C : GCx R) (i j : ℤ) (h : i + 1 = j) (x : C.X i) :
    (C.toCC.d i j).hom x = C.d i j h x := by
  change (if h' : i + 1 = j then ModuleCat.ofHom (C.d i j h') else 0).hom x = _
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- The cycle of a cocycle. -/
noncomputable def gcyc (C : GCx R) (i : ℤ) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0) :
    C.toCC.cycles i :=
  (C.toCC.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X i) x)) (i + 1)
    (by simp) (by
      ext
      change (C.toCC.d i (i + 1)).hom (LinearMap.toSpanSingleton R (C.X i) x 1) = 0
      rw [gcx_toCC_d C i (i + 1) rfl, LinearMap.toSpanSingleton_apply, one_smul]
      exact hx)).hom 1

theorem iCycles_gcyc (C : GCx R) (i : ℤ) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0) :
    (C.toCC.iCycles i).hom (gcyc C i x hx) = x := by
  have e := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : R)) (C.toCC.liftCycles_i
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X i) x)) (i + 1) (by simp) (by
      ext
      change (C.toCC.d i (i + 1)).hom (LinearMap.toSpanSingleton R (C.X i) x 1) = 0
      rw [gcx_toCC_d C i (i + 1) rfl, LinearMap.toSpanSingleton_apply, one_smul]
      exact hx))
  exact e.trans (one_smul R x)

theorem iCycles_injective (C : GCx R) (i : ℤ) : Function.Injective (C.toCC.iCycles i).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem iCycles_d (C : GCx R) (i : ℤ) (w : C.toCC.cycles i) :
    C.d i (i + 1) rfl ((C.toCC.iCycles i).hom w) = 0 := by
  have e := congrArg (fun f => (ModuleCat.Hom.hom f) w) (C.toCC.iCycles_d i (i + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at e
  exact (gcx_toCC_d C i (i + 1) rfl _).symm.trans e

theorem gcyc_iCycles (C : GCx R) (i : ℤ) (w : C.toCC.cycles i) :
    gcyc C i ((C.toCC.iCycles i).hom w) (iCycles_d C i w) = w :=
  iCycles_injective C i (iCycles_gcyc C i _ _)

/-- **The class of a cocycle.** -/
noncomputable def gcls (C : GCx R) (i : ℤ) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0) :
    C.toCC.homology i :=
  (C.toCC.homologyπ i).hom (gcyc C i x hx)

/-- Every class is the class of a cocycle. Kind: PROVED. -/
theorem gcls_surjective (C : GCx R) (i : ℤ) (z : C.toCC.homology i) :
    ∃ (x : C.X i) (hx : C.d i (i + 1) rfl x = 0), gcls C i x hx = z := by
  obtain ⟨w, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective C.toCC i z
  refine ⟨_, iCycles_d C i w, ?_⟩
  show (C.toCC.homologyπ i).hom (gcyc C i _ (iCycles_d C i w)) = _
  rw [gcyc_iCycles]

/-- The class of a cocycle vanishes iff it is a coboundary. Kind: PROVED. -/
theorem gcls_eq_zero_iff (C : GCx R) (i : ℤ) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0) :
    gcls C i x hx = 0 ↔ ∃ y : C.X (i - 1), C.d (i - 1) i (by ring) y = x := by
  show (C.toCC.homologyπ i).hom (gcyc C i x hx) = 0 ↔ _
  rw [HomologicalComplex.moduleCat_homologyπ_eq_zero_iff C.toCC (m := i - 1) (by simp)]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrArg (fun f => (ModuleCat.Hom.hom f) y) (C.toCC.toCycles_i (i - 1) i)
    exact ⟨y, (gcx_toCC_d C (i - 1) i (by ring) y).symm.trans
      (e.symm.trans ((congrArg (C.toCC.iCycles i).hom hy).trans (iCycles_gcyc C i x hx)))⟩
  · rintro ⟨y, hy⟩
    have e := congrArg (fun f => (ModuleCat.Hom.hom f) y) (C.toCC.toCycles_i (i - 1) i)
    exact ⟨y, iCycles_injective C i (e.trans ((gcx_toCC_d C (i - 1) i (by ring) y).trans
      (hy.trans (iCycles_gcyc C i x hx).symm)))⟩

theorem gcyc_add (C : GCx R) (i : ℤ) (x y : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hy : C.d i (i + 1) rfl y = 0) (hxy : C.d i (i + 1) rfl (x + y) = 0) :
    gcyc C i (x + y) hxy = gcyc C i x hx + gcyc C i y hy :=
  iCycles_injective C i (by rw [map_add, iCycles_gcyc, iCycles_gcyc, iCycles_gcyc]; rfl)

theorem gcyc_smul (C : GCx R) (i : ℤ) (r : R) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hrx : C.d i (i + 1) rfl (r • x) = 0) : gcyc C i (r • x) hrx = r • gcyc C i x hx :=
  iCycles_injective C i (by rw [map_smul, iCycles_gcyc, iCycles_gcyc]; rfl)

/-- Additivity of classes. Kind: PROVED. -/
theorem gcls_add (C : GCx R) (i : ℤ) (x y : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hy : C.d i (i + 1) rfl y = 0) (hxy : C.d i (i + 1) rfl (x + y) = 0) :
    gcls C i (x + y) hxy = gcls C i x hx + gcls C i y hy := by
  show (C.toCC.homologyπ i).hom _ = (C.toCC.homologyπ i).hom _ + (C.toCC.homologyπ i).hom _
  rw [gcyc_add C i x y hx hy hxy, map_add]

/-- Linearity of classes. Kind: PROVED. -/
theorem gcls_smul (C : GCx R) (i : ℤ) (r : R) (x : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hrx : C.d i (i + 1) rfl (r • x) = 0) : gcls C i (r • x) hrx = r • gcls C i x hx := by
  show (C.toCC.homologyπ i).hom _ = r • (C.toCC.homologyπ i).hom _
  rw [gcyc_smul C i r x hx hrx, map_smul]

/-- The class of zero. Kind: PROVED. -/
theorem gcls_zero (C : GCx R) (i : ℤ) (h0 : C.d i (i + 1) rfl 0 = 0) : gcls C i 0 h0 = 0 := by
  have h : gcyc C i 0 h0 = 0 := iCycles_injective C i (by rw [iCycles_gcyc, map_zero]; rfl)
  show (C.toCC.homologyπ i).hom (gcyc C i 0 h0) = 0
  rw [h, map_zero]

/-- Classes of cohomologous cocycles agree. Kind: PROVED. -/
theorem gcls_eq_of_sub (C : GCx R) (i : ℤ) (x y : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hy : C.d i (i + 1) rfl y = 0) (c : C.X (i - 1)) (hc : C.d (i - 1) i (by ring) c = x - y) :
    gcls C i x hx = gcls C i y hy := by
  have hxy : C.d i (i + 1) rfl (x - y) = 0 := by rw [map_sub, hx, hy, sub_zero]
  have h0 : gcls C i (x - y) hxy = 0 := (gcls_eq_zero_iff C i _ hxy).2 ⟨c, hc⟩
  have e := gcls_add C i (x - y) y hxy hy (by rw [sub_add_cancel]; exact hx)
  rw [h0, zero_add] at e
  rw [← e]
  congr 1
  exact (sub_add_cancel x y).symm

/-- Subtractivity of classes. Kind: PROVED. -/
theorem gcls_sub (C : GCx R) (i : ℤ) (x y : C.X i) (hx : C.d i (i + 1) rfl x = 0)
    (hy : C.d i (i + 1) rfl y = 0) (hxy : C.d i (i + 1) rfl (x - y) = 0) :
    gcls C i (x - y) hxy = gcls C i x hx - gcls C i y hy := by
  have e := gcls_add C i (x - y) y hxy hy (by rw [sub_add_cancel]; exact hx)
  have e2 : gcls C i (x - y + y) (by rw [sub_add_cancel]; exact hx) = gcls C i x hx := by
    congr 1
    exact sub_add_cancel x y
  rw [e2] at e
  exact eq_sub_of_add_eq e.symm

/-- **Naturality of classes**: the map induced by `φ : GHom C D` sends the class of `x` to the
class of `φ x`. Kind: PROVED. -/
theorem gcls_map {C D : GCx R} (φ : GHom C D) (i : ℤ) (x : C.X i)
    (hx : C.d i (i + 1) rfl x = 0) (hφx : D.d i (i + 1) rfl (φ.f i i rfl x) = 0) :
    (HomologicalComplex.homologyMap (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC φ) i).hom
      (gcls C i x hx) = gcls D i (φ.f i i rfl x) hφx := by
  have e1 := congrArg (fun f => (ModuleCat.Hom.hom f) (gcyc C i x hx))
    (HomologicalComplex.homologyπ_naturality
      (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC φ) i)
  have e2 : (HomologicalComplex.cyclesMap
      (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC φ) i).hom (gcyc C i x hx) =
      gcyc D i (φ.f i i rfl x) hφx := by
    apply iCycles_injective D i
    have e3 := congrArg (fun f => (ModuleCat.Hom.hom f) (gcyc C i x hx))
      (HomologicalComplex.cyclesMap_i (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC φ) i)
    exact e3.trans ((congrArg (φ.f i i rfl) (iCycles_gcyc C i x hx)).trans
      (iCycles_gcyc D i _ hφx).symm)
  exact e1.trans ((congrArg (D.toCC.homologyπ i).hom e2))

end ZInQ.Contrib.OneProof.Ms7Mx.E6
