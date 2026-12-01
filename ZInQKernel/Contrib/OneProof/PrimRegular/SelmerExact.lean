import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Selmer
import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel

/-!
# Cohomology of Selmer complexes from exactness of the global and local complexes

Generic tools for computing the cohomology of `selCx D` (the cone `Cone(G ⊕ U → L)[−1]` with
`d(a, u, x) = (da, du, res a − ι u − dx)`) degree by degree, in the subquotient form
`ker d / im d` used by the field-splitting models (`subquotientOf`):

* `subquotientOf_subsingleton`, `subquotientOf_finrank_eq_one`: criteria for a subquotient
  `ker g / im f` to vanish, or to be one-dimensional over a field (through a functional `φ` on
  `ker g` that kills `im f` and detects `im f` inside `ker g`);
* `selD_exists_of_snd_eq_zero`: a Selmer cocycle `(a, 0, x)` in degree `j` is a coboundary as soon
  as the global complex is exact in degree `j` and the local complex is exact in degree `j − 1`;
* `natCx_exact`, `piCx_exact`: exactness transfers to the extension by zero of an `ℕ`-indexed
  complex (in positive degrees) and to products of complexes.

Kinds: all declarations are PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

universe u

/-! ### Subquotients -/

section Subquotient

variable {k V W Z : Type*}

/-- `ker g / im f = 0` as soon as every element of `ker g` lies in `im f`. Kind: PROVED. -/
theorem subquotientOf_subsingleton [Ring k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup Z] [Module k Z] (f : V →ₗ[k] W) (g : W →ₗ[k] Z)
    (h : ∀ z, g z = 0 → ∃ y, f y = z) : Subsingleton (subquotientOf f g) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro z _
  exact h z z.2

/-- **A one-dimensional subquotient**: if a functional `φ` on `W` kills `im f`, every element of
`ker g` killed by `φ` lies in `im f`, and some element of `ker g` is not killed by `φ`, then
`ker g / im f ≅ k`. Kind: PROVED. -/
def subquotientOfEquivOfFunctional [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup Z] [Module k Z] (f : V →ₗ[k] W) (g : W →ₗ[k] Z) (φ : W →ₗ[k] k)
    (h1 : ∀ y, φ (f y) = 0) (h2 : ∀ z, g z = 0 → φ z = 0 → ∃ y, f y = z)
    (h3 : ∃ z, g z = 0 ∧ φ z ≠ 0) : subquotientOf f g ≃ₗ[k] k := by
  refine LinearEquiv.ofBijective
    (((LinearMap.range f).comap (LinearMap.ker g).subtype).liftQ
      (φ ∘ₗ (LinearMap.ker g).subtype) ?_) ⟨?_, ?_⟩
  · rintro z ⟨y, hy⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [← hy]
    exact h1 y
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      rw [LinearMap.mem_ker, Submodule.liftQ_apply, LinearMap.comp_apply] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact h2 z z.2 hq
  · obtain ⟨z, hz, hφ⟩ := h3
    intro t
    refine ⟨Submodule.Quotient.mk ((t / φ z) • (⟨z, hz⟩ : LinearMap.ker g)), ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, map_smul, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ t hφ

/-- The one-dimensional criterion, as finite-dimensionality and `finrank = 1`. Kind: PROVED. -/
theorem subquotientOf_finrank_eq_one [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup Z] [Module k Z] (f : V →ₗ[k] W) (g : W →ₗ[k] Z) (φ : W →ₗ[k] k)
    (h1 : ∀ y, φ (f y) = 0) (h2 : ∀ z, g z = 0 → φ z = 0 → ∃ y, f y = z)
    (h3 : ∃ z, g z = 0 ∧ φ z ≠ 0) :
    FiniteDimensional k (subquotientOf f g) ∧ Module.finrank k (subquotientOf f g) = 1 := by
  have e := subquotientOfEquivOfFunctional f g φ h1 h2 h3
  exact ⟨LinearEquiv.finiteDimensional e.symm, e.finrank_eq.trans (Module.finrank_self k)⟩

end Subquotient

/-! ### Selmer cocycles with vanishing local-condition component -/

section Sel

variable {S : Type u} [CommRing S]

/-- **A Selmer cocycle `(a, 0, x)` in degree `j` is a coboundary** when the global complex is
exact in degree `j` and the local complex is exact in degree `j − 1`: with `a = da'` and
`res a' − x = dw`, `(a, 0, x) = d(a', 0, w)`. Kind: PROVED. -/
theorem selD_exists_of_snd_eq_zero (D : SelData S) (j : ℤ)
    (hG : ∀ a : D.G.X j, D.G.d j (j + 1) rfl a = 0 →
      ∃ a' : D.G.X (j - 1), D.G.d (j - 1) j (by omega) a' = a)
    (hL : ∀ (t : ℤ) (ht : j - 1 + 1 = t) (x : D.L.X (j - 1)), D.L.d (j - 1) t ht x = 0 →
      ∃ w : D.L.X (j - 1 - 1), D.L.d (j - 1 - 1) (j - 1) (by omega) w = x)
    (z : selT D j) (hz : selD D j (j + 1) rfl z = 0) (hu : z.2.1 = 0) :
    ∃ y : selT D (j - 1), selD D (j - 1) j (by omega) y = z := by
  obtain ⟨a, u, x⟩ := z
  simp only at hu
  subst hu
  have h1 : D.G.d j (j + 1) rfl a = 0 := congrArg Prod.fst hz
  have h3 : D.res.f j (j + 1 - 1) (by omega) a - D.ι.f j (j + 1 - 1) (by omega) 0 -
      D.L.d (j - 1) (j + 1 - 1) (by omega) x = 0 := congrArg (fun c => c.2.2) hz
  obtain ⟨a', rfl⟩ := hG a h1
  have hc := D.res.comm (j - 1) j (j - 1) (j + 1 - 1) rfl (by omega) (by omega) (by omega) a'
  rw [hc, map_zero, sub_zero, ← map_sub] at h3
  obtain ⟨w, hw⟩ := hL (j + 1 - 1) (by omega) _ h3
  refine ⟨(a', 0, w), Prod.ext rfl (Prod.ext (map_zero _) ?_)⟩
  change D.res.f (j - 1) (j - 1) _ a' - D.ι.f (j - 1) (j - 1) _ 0 -
    D.L.d (j - 1 - 1) (j - 1) _ w = x
  rw [hw, map_zero]
  abel

end Sel

/-! ### Exactness of extensions by zero and of products -/

section Exact

variable {k : Type u} [CommRing k]

/-- **Exactness of the extension by zero in positive degrees**, from exactness of the `ℕ`-indexed
complex in positive degrees. Kind: PROVED. -/
theorem natCx_exact {K : CochainComplex (ModuleCat.{u} k) ℕ}
    (hK : ∀ (p : ℕ) (z : K.X (p + 1)), (K.d (p + 1) (p + 2)).hom z = 0 →
      ∃ y : K.X p, (K.d p (p + 1)).hom y = z)
    (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l) (hj : 0 < j) (z : (natCx K).X j)
    (hz : (natCx K).d j l hjl z = 0) : ∃ y : (natCx K).X i, (natCx K).d i j hij y = z := by
  rcases i with p | p
  · rcases j with q | q
    · rcases l with r | r
      · have e1 : (p : ℤ) + 1 = (q : ℤ) := hij
        have e2 : (q : ℤ) + 1 = (r : ℤ) := hjl
        obtain rfl : q = p + 1 := by omega
        obtain rfl : r = p + 2 := by omega
        exact hK p z hz
      · exact absurd hjl (ofNat_add_one_ne_negSucc _ _)
    · exact absurd hij (ofNat_add_one_ne_negSucc _ _)
  · have := Int.negSucc_lt_zero p
    omega

/-- **Exactness of a product of complexes**, degreewise from exactness of the factors. Kind:
PROVED. -/
theorem piCx_exact {ι : Type u} (A : ι → GCx k) (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l)
    (hA : ∀ v (z : (A v).X j), (A v).d j l hjl z = 0 → ∃ y : (A v).X i, (A v).d i j hij y = z)
    (z : (piCx A).X j) (hz : (piCx A).d j l hjl z = 0) :
    ∃ y : (piCx A).X i, (piCx A).d i j hij y = z := by
  have hz' : ∀ v, (A v).d j l hjl (z v) = 0 := fun v => by
    rw [← piCx_d_apply]
    exact congrArg (fun c => c v) hz
  choose y hy using fun v => hA v (z v) (hz' v)
  refine ⟨(y : (piCx A).X i), funext fun v => ?_⟩
  exact (piCx_d_apply A i j hij y v).trans (hy v)

end Exact

end ZInQ.Manuscript.RC.PrimRegular
