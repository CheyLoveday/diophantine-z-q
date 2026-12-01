import ZInQKernel.Contrib.OneProof.MsAppEPerfect.PositivePerfect
import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelLimit

/-!
# Cohomology of a graded complex as `ker d / im d`, naturally

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426): the comparison of
the finite free models with the positive complexes is made on cocycles and coboundaries
(`IsQIso` of the tree is the elementwise statement). The tree's `H^q(C⁺)` (`posTowerH`) is the
Mathlib homology of the associated cochain complex; this file identifies it with the explicit
subquotient `ker d^q / im d^{q−1}`, naturally in chain maps:

* `homSubquot X q : H^q(X) ≃ₗ ker d^q / im d^{q−1}`, for a graded complex `X` (`GCx`);
* `homSubquot_π` — the class of a cycle goes to the class of its underlying cocycle;
* `sqMap φ q` — the map of subquotients induced by a chain map; `homSubquot_natural`;
* `compatEquiv` — levelwise additive isomorphisms commuting with transitions induce an additive
  isomorphism of the groups of compatible families; `shiftEquiv` — dropping the first index of an
  inverse system does not change its compatible families.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Manuscript.RC.Limits

/-! ### The subquotient description of the cohomology of a graded complex -/

section Bridge

variable {S : Type} [CommRing S] (X : GCx S) (q : ℤ)

theorem toCC_d_hom (i j : ℤ) (h : i + 1 = j) : (X.toCC.d i j).hom = X.d i j h := by
  subst h
  show (if h' : i + 1 = i + 1 then ModuleCat.ofHom (X.d i (i + 1) h') else 0).hom = _
  split
  · rfl
  · exact absurd rfl ‹_›

theorem ker_sc_g :
    LinearMap.ker (X.toCC.sc q).g.hom = LinearMap.ker (X.d q (q + 1) rfl) := by
  change LinearMap.ker (X.toCC.d q ((ComplexShape.up ℤ).next q)).hom = _
  rw [CochainComplex.next, toCC_d_hom X q (q + 1) rfl]
  rfl

theorem range_sc_f :
    LinearMap.range (X.toCC.sc q).f.hom = LinearMap.range (X.d (q - 1) q (by omega)) := by
  change LinearMap.range (X.toCC.d ((ComplexShape.up ℤ).prev q) q).hom = _
  rw [CochainComplex.prev, toCC_d_hom X (q - 1) q (by omega)]
  rfl

/-- The kernel of `d^q` of the Mathlib short complex is the kernel of `d^q`. -/
def kerEquiv : LinearMap.ker (X.toCC.sc q).g.hom ≃ₗ[S] LinearMap.ker (X.d q (q + 1) rfl) :=
  LinearEquiv.ofEq _ _ (ker_sc_g X q)

theorem map_range_toCycles :
    (LinearMap.range (X.toCC.sc q).moduleCatToCycles).map (kerEquiv X q).toLinearMap =
      (LinearMap.range (X.d (q - 1) q (by omega))).comap
        (LinearMap.ker (X.d q (q + 1) rfl)).subtype := by
  ext ⟨z, hz⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨w, ⟨y, rfl⟩, hw⟩
    rw [← range_sc_f X q]
    have := congrArg Subtype.val hw
    exact ⟨y, this⟩
  · intro h
    rw [← range_sc_f X q] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨(X.toCC.sc q).moduleCatToCycles y, ⟨y, rfl⟩, Subtype.ext hy⟩

/-- **`H^q(X) ≃ ker d^q / im d^{q−1}`.** -/
def homSubquot : (X.toCC.homology q) ≃ₗ[S]
    subquotientOf (X.d (q - 1) q (by omega)) (X.d q (q + 1) rfl) :=
  ((X.toCC.sc q).moduleCatHomologyIso.toLinearEquiv).trans
    (Submodule.Quotient.equiv _ _ (kerEquiv X q) (map_range_toCycles X q))

theorem iCycles_mem (c : X.toCC.cycles q) :
    (X.toCC.iCycles q).hom c ∈ LinearMap.ker (X.d q (q + 1) rfl) := by
  rw [← ker_sc_g]
  exact ((X.toCC.sc q).moduleCatCyclesIso.hom.hom c).2

/-- The class of a cycle is the class of its underlying cocycle. PROVED. -/
theorem homSubquot_π (c : X.toCC.cycles q) :
    homSubquot X q ((X.toCC.homologyπ q).hom c) =
      Submodule.Quotient.mk ⟨(X.toCC.iCycles q).hom c, iCycles_mem X q c⟩ := by
  have h1 := ShortComplex.π_moduleCatCyclesIso_hom_apply (X.toCC.sc q) c
  have h2 := ShortComplex.moduleCatCyclesIso_hom_i_apply (X.toCC.sc q) c
  change Submodule.Quotient.equiv _ _ (kerEquiv X q) (map_range_toCycles X q)
    ((X.toCC.sc q).moduleCatHomologyIso.hom.hom ((X.toCC.sc q).homologyπ.hom c)) = _
  rw [h1]
  change Submodule.Quotient.equiv _ _ (kerEquiv X q) (map_range_toCycles X q)
    (Submodule.Quotient.mk ((X.toCC.sc q).moduleCatCyclesIso.hom.hom c)) = _
  exact congrArg Submodule.Quotient.mk (Subtype.ext h2)

variable {X} {Y : GCx S} (φ : GHom X Y)

theorem map_mem_ker_d {z} (hz : z ∈ LinearMap.ker (X.d q (q + 1) rfl)) :
    φ.f q q rfl z ∈ LinearMap.ker (Y.d q (q + 1) rfl) := by
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← φ.comm q (q + 1) q (q + 1) rfl rfl rfl rfl z, hz, map_zero]

/-- The cocycle map of a chain map. -/
def kerMapG : LinearMap.ker (X.d q (q + 1) rfl) →ₗ[S] LinearMap.ker (Y.d q (q + 1) rfl) :=
  (φ.f q q rfl).restrict fun _ hz => map_mem_ker_d q φ hz

/-- **The map of subquotients induced by a chain map.** -/
def sqMap : subquotientOf (X.d (q - 1) q (by omega)) (X.d q (q + 1) rfl) →ₗ[S]
    subquotientOf (Y.d (q - 1) q (by omega)) (Y.d q (q + 1) rfl) :=
  Submodule.mapQ _ _ (kerMapG q φ) (by
    rintro ⟨z, hz⟩ ⟨y, hy⟩
    refine ⟨φ.f (q - 1) (q - 1) rfl y, ?_⟩
    change Y.d (q - 1) q _ (φ.f (q - 1) (q - 1) rfl y) = φ.f q q rfl z
    rw [← φ.comm (q - 1) q (q - 1) q rfl (by omega) (by omega) rfl y]
    exact congrArg _ hy)

theorem sqMap_mk (z : LinearMap.ker (X.d q (q + 1) rfl)) :
    sqMap q φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (kerMapG q φ z) :=
  rfl

/-- **Naturality of `homSubquot`.** PROVED. -/
theorem homSubquot_natural (h : X.toCC.homology q) :
    homSubquot Y q ((HomologicalComplex.homologyMap (GHom.toCC φ) q).hom h) =
      sqMap q φ (homSubquot X q h) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (X.toCC.homologyπ q)).1 inferInstance h
  have hn := congrArg (fun f => ModuleCat.Hom.hom f c)
    (HomologicalComplex.homologyπ_naturality (GHom.toCC φ) q)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hn
  change homSubquot Y q ((HomologicalComplex.homologyMap (GHom.toCC φ) q).hom
    ((X.toCC.homologyπ q).hom c)) = sqMap q φ (homSubquot X q ((X.toCC.homologyπ q).hom c))
  rw [hn, homSubquot_π, homSubquot_π, sqMap_mk]
  congr 1
  refine Subtype.ext ?_
  have hi := congrArg (fun f => ModuleCat.Hom.hom f c)
    (HomologicalComplex.cyclesMap_i (GHom.toCC φ) q)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hi
  exact hi

end Bridge

/-! ### Compatible families -/

section Compat

variable {X Y : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  (tX : ∀ n, X (n + 1) →+ X n) (tY : ∀ n, Y (n + 1) →+ Y n)

variable {tX tY}

/-- **Levelwise isomorphisms commuting with the transitions identify the compatible families.** -/
def compatEquiv (e : ∀ n, X n ≃+ Y n) (he : ∀ n x, tY n (e (n + 1) x) = e n (tX n x)) :
    compatFam tX ≃+ compatFam tY where
  toFun c := ⟨fun n => e n (c.1 n), fun n => by rw [he, c.2 n]⟩
  invFun c := ⟨fun n => (e n).symm (c.1 n), fun n => by
    apply (e n).injective
    rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, c.2 n]⟩
  left_inv c := Subtype.ext (funext fun n => (e n).symm_apply_apply _)
  right_inv c := Subtype.ext (funext fun n => (e n).apply_symm_apply _)
  map_add' c d := Subtype.ext (funext fun n => map_add (e n) _ _)

variable (tX)

/-- **Dropping the first term of an inverse system does not change its compatible families.** -/
def shiftEquiv : compatFam tX ≃+ compatFam (X := fun n => X (n + 1)) (fun n => tX (n + 1)) where
  toFun c := ⟨fun n => c.1 (n + 1), fun n => c.2 (n + 1)⟩
  invFun c := ⟨fun n => Nat.casesOn n (tX 0 (c.1 0)) fun m => c.1 m, fun n => by
    rcases n with _ | n
    · rfl
    · exact c.2 n⟩
  left_inv c := Subtype.ext (funext fun n => by
    rcases n with _ | n
    · exact c.2 0
    · rfl)
  right_inv c := Subtype.ext (funext fun n => rfl)
  map_add' c d := Subtype.ext (funext fun n => rfl)

end Compat

end ZInQ.Manuscript.Ms2AppE.CentralModel
