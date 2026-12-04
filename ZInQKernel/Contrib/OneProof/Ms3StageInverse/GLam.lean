import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin

/-!
# Maps of complexes invertible up to a scalar on cohomology

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342).

For the repo's complexes (`GCx`) and chain maps (`GHom`), `GLamQI f μ D` says that in every
degree of `D` the kernel and the cokernel of the map on cohomology are killed by `μ`, stated on
cocycles. It is stable under composition (the scalars multiply), and it holds with `μ = 1` for a
family of isomorphisms commuting with the differentials and for the projection of a retract.

* `gcomp` (definition): the composite of two chain maps;
* `GLamQI` (definition), `GLamQI.comp` (PROVED);
* `ofEquivFamily` (definition), `gLamQI_ofEquivFamily` (PROVED);
* `gLamQI_retract` (PROVED): the projection of a strong deformation retract.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {S : Type} [CommRing S]

/-- **The composite of two chain maps** of the repo's complexes. Definition. -/
def gcomp {E F H : GCx S} (g : GHom F H) (f : GHom E F) : GHom E H where
  f i j h := (g.f i j h).comp (f.f i i rfl)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    simp only [LinearMap.comp_apply]
    rw [f.comm i i₁ i i₁ rfl h₁ h₁ rfl x, g.comm i i₁ i i₁ rfl h₁ h₂ rfl]

theorem gcomp_f {E F H : GCx S} (g : GHom F H) (f : GHom E F) (n : ℤ) (x : E.X n) :
    (gcomp g f).f n n rfl x = g.f n n rfl (f.f n n rfl x) :=
  rfl

/-- **A chain map invertible up to `μ` on cohomology in the degrees `D`**: on cocycles, the
kernel and the cokernel of the map on cohomology are killed by `μ`. Definition. -/
structure GLamQI {E F : GCx S} (f : GHom E F) (μ : S) (D : Set ℤ) : Prop where
  ker : ∀ j ∈ D, ∀ (i : ℤ) (hij : i + 1 = j) (x : E.X j), E.d j (j + 1) rfl x = 0 →
    ∀ y : F.X i, f.f j j rfl x = F.d i j hij y → ∃ x' : E.X i, E.d i j hij x' = μ • x
  coker : ∀ j ∈ D, ∀ (i : ℤ) (hij : i + 1 = j) (y : F.X j), F.d j (j + 1) rfl y = 0 →
    ∃ x : E.X j, E.d j (j + 1) rfl x = 0 ∧ ∃ y' : F.X i, μ • y = f.f j j rfl x + F.d i j hij y'

/-- **Composition**: the scalars multiply. PROVED. -/
theorem GLamQI.comp {E F H : GCx S} {g : GHom F H} {f : GHom E F} {μ ν : S} {D : Set ℤ}
    (hg : GLamQI g ν D) (hf : GLamQI f μ D) : GLamQI (gcomp g f) (μ * ν) D where
  ker j hj i hij x hx y hy := by
    have hfx : F.d j (j + 1) rfl (f.f j j rfl x) = 0 := by
      rw [← f.comm j (j + 1) j (j + 1) rfl rfl rfl rfl x, hx, map_zero]
    obtain ⟨y', hy'⟩ := hg.ker j hj i hij (f.f j j rfl x) hfx y hy
    have hνx : E.d j (j + 1) rfl (ν • x) = 0 := by rw [map_smul, hx, smul_zero]
    have hfνx : f.f j j rfl (ν • x) = F.d i j hij y' := by rw [map_smul, hy']
    obtain ⟨x', hx'⟩ := hf.ker j hj i hij (ν • x) hνx y' hfνx
    exact ⟨x', by rw [hx', smul_smul]⟩
  coker j hj i hij z hz := by
    obtain ⟨y, hy, z', hz'⟩ := hg.coker j hj i hij z hz
    obtain ⟨x, hx, y', hy'⟩ := hf.coker j hj i hij y hy
    refine ⟨x, hx, g.f i i rfl y' + μ • z', ?_⟩
    have e1 : g.f j j rfl (F.d i j hij y') = H.d i j hij (g.f i i rfl y') :=
      g.comm i j i j rfl hij hij rfl y'
    rw [mul_smul, hz', smul_add, ← map_smul, hy', map_add, e1, map_add (H.d i j hij), map_smul,
      gcomp_f]
    abel

/-- **A chain map from a family of isomorphisms** commuting with the differentials.
Definition. -/
def ofEquivFamily {X Y : GCx S} (e : ∀ n, X.X n ≃ₗ[S] Y.X n)
    (he : ∀ (a b : ℤ) (h : a + 1 = b) (y : X.X a), Y.d a b h (e a y) = e b (X.d a b h y)) :
    GHom X Y where
  f i j h := h ▸ (e i).toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact (he i i₁ h₁ x).symm

theorem ofEquivFamily_f {X Y : GCx S} (e : ∀ n, X.X n ≃ₗ[S] Y.X n)
    (he : ∀ (a b : ℤ) (h : a + 1 = b) (y : X.X a), Y.d a b h (e a y) = e b (X.d a b h y))
    (n : ℤ) (x : X.X n) : (ofEquivFamily e he).f n n rfl x = e n x :=
  rfl

/-- **A family of isomorphisms is invertible on cohomology.** PROVED. -/
theorem gLamQI_ofEquivFamily {X Y : GCx S} (e : ∀ n, X.X n ≃ₗ[S] Y.X n)
    (he : ∀ (a b : ℤ) (h : a + 1 = b) (y : X.X a), Y.d a b h (e a y) = e b (X.d a b h y))
    (D : Set ℤ) : GLamQI (ofEquivFamily e he) 1 D where
  ker j _ i hij x _ y hy := by
    refine ⟨(e i).symm y, ?_⟩
    apply (e j).injective
    rw [← he i j hij, LinearEquiv.apply_symm_apply, one_smul]
    exact hy.symm
  coker j _ i hij y hy := by
    refine ⟨(e j).symm y, ?_, 0, ?_⟩
    · apply (e (j + 1)).injective
      rw [← he j (j + 1) rfl, LinearEquiv.apply_symm_apply, hy, map_zero]
    · rw [map_zero, add_zero, one_smul, ofEquivFamily_f, LinearEquiv.apply_symm_apply]

/-- **The projection of a strong deformation retract is invertible on cohomology.** PROVED. -/
theorem gLamQI_retract {X Y : GCx S} (R : ZInQ.Manuscript.RC.Limits.GRetract X Y)
    (D : Set ℤ) : GLamQI R.p 1 D where
  ker j _ i hij x hx y hy := by
    obtain rfl : i = j - 1 := by omega
    have hh := R.homotopy j x
    have e1 : R.i.f j j rfl (Y.d (j - 1) j hij y) =
        X.d (j - 1) j hij (R.i.f (j - 1) (j - 1) rfl y) :=
      R.i.comm (j - 1) j (j - 1) j rfl hij hij rfl y
    have e2 : X.d j (j + 1) (by omega) x = 0 := hx
    rw [hy, e1, e2, map_zero, add_zero] at hh
    refine ⟨R.i.f (j - 1) (j - 1) rfl y + R.h j (j - 1) (by omega) x, ?_⟩
    rw [map_add, ← hh, one_smul]
    abel
  coker j _ i hij y hy := by
    refine ⟨R.i.f j j rfl y, ?_, 0, ?_⟩
    · rw [← R.i.comm j (j + 1) j (j + 1) rfl rfl rfl rfl y, hy, map_zero]
    · rw [map_zero, add_zero, one_smul, R.p_i]

end ZInQ.Contrib.OneProof.Ms3StageInverse
