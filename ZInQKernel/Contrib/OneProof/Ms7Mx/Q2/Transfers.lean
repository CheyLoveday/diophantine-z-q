import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageIota
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TateFacts

/-!
# Q2′, part 16: transfer of cohomology bounds along chain maps (piece CP4b1)

The stage cones of Lemma 8.8 are cones of the composite `p ∘ ιₛ ∘ (j ⊗ 1)` on the block model.
The bound on the cohomology of `ιₛ` passes to the composite once the outer maps are isomorphisms
on cohomology.

* `ghom_comm` (PROVED): the chain-map identity of a `GHom` in the form used below.
* `GHomBound.comp_iso`, `GHomBound.iso_comp` (PROVED): composing a map bounded by `μ` with a
  cohomology isomorphism (bound `1`) on either side keeps the bound `μ`.
* `ghomBound_of_bijective` (PROVED): a degreewise bijective chain map is a cohomology isomorphism.
* `GRetract.p_bound` (PROVED): the projection of a strong deformation retract is a cohomology
  isomorphism.
* `blockGHom` (definition), `blockGHom_bound` (PROVED): the identification of the block model of
  the mapped matrices with the base change of the block model, a cohomology isomorphism.
* `toCC_d_apply`, `ghomBound_of_quasiIso` (PROVED): a quasi-isomorphism (`QuasiIso` of
  `GHom.toCC`) is a cohomology isomorphism in the elementwise form, via the refinement criteria
  for the maps on homology.
* `TwoTorsionFree` (definition), `rz_tmul_surj`, `rz_tmul_eq_zero_iff`, **`bcHom_bound`**
  (PROVED): base change to `ℤ₂/2^s` of a cohomology isomorphism between complexes without
  `2`-torsion is a cohomology isomorphism.
* `blockComplex_twoTorsionFree`, `piCx_twoTorsionFree`, `twoTorsionFree_of_injective`,
  `natCx_contCochains_twoTorsionFree`, `selCx_twoTorsionFree`, `tateKummerSelCx_twoTorsionFree`
  (PROVED): the block model and `C_K` have no `2`-torsion.
* **`kummerModelHom_bc_bound`** (PROVED): `j ⊗ 1 : M_K ⊗ ℤ/2^s → C_K ⊗ ℤ/2^s` is a cohomology
  isomorphism (from `kummerModelHom_quasiIso`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open scoped TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcBlock blockEquiv blockEquiv_comm)

section Comp

variable {R : Type} [CommRing R] {A B C : GCx R}

/-- The chain-map identity `f (d x) = d (f x)`. PROVED. -/
theorem ghom_comm (f : GHom A B) (i j : ℤ) (h : i + 1 = j) (x : A.X i) :
    f.f j j rfl (A.d i j h x) = B.d i j h (f.f i i rfl x) :=
  f.comm i j i j rfl h h rfl x

/-- **Postcomposition with a cohomology isomorphism keeps the bound.** PROVED. -/
theorem GHomBound.comp_iso {f : GHom A B} {g : GHom B C} {μ : R} (hf : GHomBound f μ)
    (hg : GHomBound g 1) : GHomBound (ghomComp f g) μ := by
  refine ⟨fun i j h x hx hz => ?_, fun i j h z hz => ?_⟩
  · obtain ⟨z, hz⟩ := hz
    have hfx : B.d j (j + 1) rfl (f.f j j rfl x) = 0 := by
      rw [← ghom_comm f j (j + 1) rfl x, hx, map_zero]
    obtain ⟨y, hy⟩ := hg.1 i j h (f.f j j rfl x) hfx ⟨z, hz⟩
    rw [one_smul] at hy
    exact hf.1 i j h x hx ⟨y, hy.symm⟩
  · obtain ⟨y, w, hy, hyw⟩ := hg.2 i j h z hz
    rw [one_smul] at hyw
    obtain ⟨x, y'', hx, hxy⟩ := hf.2 i j h y hy
    refine ⟨x, g.f i i rfl y'' + μ • w, hx, ?_⟩
    have e := congrArg (g.f j j rfl) hxy
    rw [map_add, map_smul] at e
    rw [ghomComp_apply', map_add, map_smul, ← ghom_comm g i j h y'', ← hyw, smul_add, ← e]
    abel

/-- **Precomposition with a cohomology isomorphism keeps the bound.** PROVED. -/
theorem GHomBound.iso_comp {g : GHom A B} {f : GHom B C} {μ : R} (hg : GHomBound g 1)
    (hf : GHomBound f μ) : GHomBound (ghomComp g f) μ := by
  refine ⟨fun i j h a ha hz => ?_, fun i j h z hz => ?_⟩
  · obtain ⟨z, hz⟩ := hz
    have hga : B.d j (j + 1) rfl (g.f j j rfl a) = 0 := by
      rw [← ghom_comm g j (j + 1) rfl a, ha, map_zero]
    obtain ⟨b, hb⟩ := hf.1 i j h (g.f j j rfl a) hga ⟨z, hz⟩
    have hμa : A.d j (j + 1) rfl (μ • a) = 0 := by rw [map_smul, ha, smul_zero]
    obtain ⟨a', ha'⟩ := hg.1 i j h (μ • a) hμa ⟨b, by rw [map_smul, hb]⟩
    exact ⟨a', by rw [ha', one_smul]⟩
  · obtain ⟨b, y', hb, hby⟩ := hf.2 i j h z hz
    obtain ⟨a, c, ha, hac⟩ := hg.2 i j h b hb
    rw [one_smul] at hac
    refine ⟨a, f.f i i rfl c + y', ha, ?_⟩
    rw [ghomComp_apply', map_add, ← ghom_comm f i j h c, ← hby, ← hac, map_add]
    abel

/-- **A degreewise bijective chain map is a cohomology isomorphism.** PROVED. -/
theorem ghomBound_of_bijective (f : GHom A B) (hf : ∀ n, Function.Bijective (f.f n n rfl)) :
    GHomBound f 1 := by
  refine ⟨fun i j h x hx hz => ?_, fun i j h y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hz
    refine ⟨(ghomInv f hf).f i i rfl y, ?_⟩
    apply (hf j).1
    rw [ghom_comm f i j h, ghomInv_apply, one_smul, hy]
  · refine ⟨(ghomInv f hf).f j j rfl y, 0, ?_, ?_⟩
    · apply (hf (j + 1)).1
      rw [ghom_comm f j (j + 1) rfl, ghomInv_apply, hy, map_zero]
    · rw [ghomInv_apply, map_zero, add_zero, one_smul]

/-- **The projection of a strong deformation retract is a cohomology isomorphism.** PROVED. -/
theorem GRetract.p_bound {X Y : GCx R} (Rt : GRetract X Y) : GHomBound Rt.p 1 := by
  refine ⟨fun i j h x hx hz => ?_, fun i j h y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hz
    obtain rfl : i = j - 1 := by omega
    have e := Rt.homotopy j x
    rw [hx, map_zero, add_zero, hy, ghom_comm Rt.i (j - 1) j h y] at e
    refine ⟨Rt.i.f (j - 1) (j - 1) rfl y + Rt.h j (j - 1) (by omega) x, ?_⟩
    rw [map_add, one_smul, ← e]
    abel
  · refine ⟨Rt.i.f j j rfl y, 0, ?_, ?_⟩
    · rw [← ghom_comm Rt.i j (j + 1) rfl y, hy, map_zero]
    · rw [Rt.p_i, map_zero, add_zero, one_smul]

end Comp

/-! ### The block model of the mapped matrices -/

section Block

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

/-- **The identification of the block model of the mapped matrices with the base change of the
block model** as a chain map. Definition. -/
def blockGHom (D : BlockComplex A) :
    GHom (bcBlock (algebraMap A B) D).toGCx (bcCx B D.toGCx) where
  f i j h := h ▸ (blockEquiv B D i).toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact (blockEquiv_comm D _ _ h₁ x).symm

/-- **The identification is a cohomology isomorphism.** PROVED. -/
theorem blockGHom_bound (D : BlockComplex A) : GHomBound (blockGHom B D) 1 :=
  ghomBound_of_bijective _ fun n => (blockEquiv B D n).bijective

end Block

/-! ### Quasi-isomorphisms are cohomology isomorphisms -/

section QIso

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)

variable {R : Type} [CommRing R] {A B : GCx R}

/-- The differential of `GCx.toCC`. PROVED. -/
theorem toCC_d_apply (A : GCx R) (i j : ℤ) (h : i + 1 = j) (x : A.X i) :
    (A.toCC.d i j).hom x = A.d i j h x := by
  show (if h' : i + 1 = j then ModuleCat.ofHom (A.d i j h') else 0).hom x = A.d i j h x
  split
  · rfl
  · exact absurd h ‹_›

/-- **A quasi-isomorphism is an isomorphism on cohomology** in the elementwise form `GHomBound`
(over any ring, via the refinement criteria for the homology maps). PROVED. -/
theorem ghomBound_of_quasiIso (f : GHom A B) (hf : QuasiIso (GHom.toCC f)) : GHomBound f 1 := by
  have key : ∀ j : ℤ, IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (j - 1) j
        (j + 1)).map (GHom.toCC f))) := fun j =>
    (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff' (GHom.toCC f) (j - 1) j (j + 1)
      (by simp) (by simp)).mp ((quasiIso_iff _).mp hf j))
  refine ⟨fun i j h x hx hy => ?_, fun i j h y hy => ?_⟩
  · obtain rfl : i = j - 1 := by omega
    obtain ⟨y, hy⟩ := hy
    have hmono : Mono (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (j - 1) j
          (j + 1)).map (GHom.toCC f))) := by
      have := key j
      infer_instance
    obtain ⟨A', π, hπ, x₁, hx₁⟩ := (ShortComplex.mono_homologyMap_iff_up_to_refinements _).mp
      hmono (ModuleCat.ofHom (LinearMap.toSpanSingleton R (A.X j) x))
      (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change (A.toCC.d j (j + 1)).hom ((1 : R) • x) = 0
        rw [one_smul, toCC_d_apply A j (j + 1) rfl, hx]
        rfl)))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R (B.X (j - 1)) y))
      (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change f.f j j rfl ((1 : R) • x) = (B.toCC.d (j - 1) j).hom ((1 : R) • y)
        rw [one_smul, one_smul, toCC_d_apply B (j - 1) j h, hy])))
    obtain ⟨a', ha'⟩ := (ModuleCat.epi_iff_surjective π).mp hπ 1
    have ha'' : π.hom a' = 1 := ha'
    refine ⟨x₁.hom a', ?_⟩
    have e := congrArg (fun φ : A' ⟶ A.X j => φ.hom a') hx₁
    change π.hom a' • x = ((A.toCC.d (j - 1) j).hom (x₁.hom a') : A.X j) at e
    exact (toCC_d_apply A (j - 1) j h (x₁.hom a')).symm.trans (e.symm.trans (by rw [ha'']))
  · obtain rfl : i = j - 1 := by omega
    have hepi : Epi (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (j - 1) j
          (j + 1)).map (GHom.toCC f))) := by
      have := key j
      infer_instance
    obtain ⟨A', π, hπ, x₂, hx₂, y₁, hxy⟩ :=
      (ShortComplex.epi_homologyMap_iff_up_to_refinements _).mp
      hepi (ModuleCat.ofHom (LinearMap.toSpanSingleton R (B.X j) y))
      (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change (B.toCC.d j (j + 1)).hom ((1 : R) • y) = 0
        rw [one_smul, toCC_d_apply B j (j + 1) rfl, hy]
        rfl)))
    obtain ⟨a', ha'⟩ := (ModuleCat.epi_iff_surjective π).mp hπ 1
    have ha'' : π.hom a' = 1 := ha'
    refine ⟨x₂.hom a', y₁.hom a', ?_, ?_⟩
    · have e := congrArg (fun φ : A' ⟶ A.X (j + 1) => φ.hom a') hx₂
      change (A.toCC.d j (j + 1)).hom (x₂.hom a') = 0 at e
      exact (toCC_d_apply A j (j + 1) rfl (x₂.hom a')).symm.trans e
    · have e := congrArg (fun φ : A' ⟶ B.X j => φ.hom a') hxy
      change π.hom a' • y = f.f j j rfl (x₂.hom a') +
        (show B.X j from (B.toCC.d (j - 1) j).hom (y₁.hom a')) at e
      exact (congrArg (f.f j j rfl (x₂.hom a') + ·)
        (toCC_d_apply B (j - 1) j h (y₁.hom a')).symm).trans (e.symm.trans (by rw [ha'']))

end QIso

/-! ### Base change modulo `2^s` of a cohomology isomorphism of torsion-free complexes -/

section ModTwo

open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz bcHom bcHom_f)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)

/-- **No `2`-torsion in any degree.** Definition. -/
def TwoTorsionFree (A : GCx ℤ_[2]) : Prop :=
  ∀ (n : ℤ) (x : A.X n), (2 : ℤ_[2]) • x = 0 → x = 0

theorem TwoTorsionFree.pow {A : GCx ℤ_[2]} (hA : TwoTorsionFree A) (s : ℕ) (n : ℤ) (x : A.X n)
    (h : (2 : ℤ_[2]) ^ s • x = 0) : x = 0 :=
  two_pow_smul_eq_zero (hA n) s x h

variable (s : ℕ)

/-- Every element of `Rz s ⊗ M` is `1 ⊗ m`. PROVED. -/
theorem rz_tmul_surj {M : Type} [AddCommGroup M] [Module ℤ_[2] M] (z : Rz s ⊗[ℤ_[2]] M) :
    ∃ m : M, z = (1 : Rz s) ⊗ₜ m := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨c • m, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', (TensorProduct.tmul_add _ _ _).symm⟩

/-- `1 ⊗ m = 0` in `Rz s ⊗ M` iff `m ∈ 2^s M`. PROVED. -/
theorem rz_tmul_eq_zero_iff {M : Type} [AddCommGroup M] [Module ℤ_[2] M] (m : M) :
    (1 : Rz s) ⊗ₜ[ℤ_[2]] m = 0 ↔ ∃ m' : M, m = (2 : ℤ_[2]) ^ s • m' := by
  constructor
  · intro h
    have h1 := congrArg (TensorProduct.quotTensorEquivQuotSMul M (twoAdicStage s)) h
    rw [map_zero, show (1 : Rz s) = Ideal.Quotient.mk (twoAdicStage s) 1 from rfl,
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
      Submodule.Quotient.mk_eq_zero, twoAdicStage, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨m', -, hm'⟩ := h1
    exact ⟨m', hm'.symm⟩
  · rintro ⟨m', rfl⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap ℤ_[2] (Rz s) ((2 : ℤ_[2]) ^ s) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl), TensorProduct.zero_tmul]

/-- **Base change modulo `2^s` of a cohomology isomorphism of complexes without `2`-torsion is a
cohomology isomorphism.** PROVED. -/
theorem bcHom_bound {A C : GCx ℤ_[2]} (j : GHom A C) (hj : GHomBound j 1)
    (hA : TwoTorsionFree A) (hC : TwoTorsionFree C) : GHomBound (bcHom (Rz s) j) 1 := by
  have f1 : ∀ (n : ℤ) (x : A.X n), (bcHom (Rz s) j).f n n rfl
      ((1 : Rz s) ⊗ₜ x : (ZInQ.Contrib.OneProof.MsHeegnerStages.bcCx (Rz s) A).X n) =
      ((1 : Rz s) ⊗ₜ j.f n n rfl x : (ZInQ.Contrib.OneProof.MsHeegnerStages.bcCx (Rz s) C).X n) :=
    fun n x => rfl
  have z0 : ∀ {X : GCx ℤ_[2]} (n : ℤ) (u : X.X n),
      (1 : Rz s) ⊗ₜ[ℤ_[2]] ((2 : ℤ_[2]) ^ s • u) = 0 := fun n u =>
    (rz_tmul_eq_zero_iff s _).mpr ⟨u, rfl⟩
  refine ⟨fun i k h b hb hc => ?_, fun i k h y hy => ?_⟩
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨x, rfl⟩ := rz_tmul_surj s (M := A.X k) b
    obtain ⟨y, rfl⟩ := rz_tmul_surj s (M := C.X i) c
    change (1 : Rz s) ⊗ₜ A.d k (k + 1) rfl x = 0 at hb
    obtain ⟨a, ha⟩ := (rz_tmul_eq_zero_iff s _).mp hb
    rw [f1] at hc
    change (1 : Rz s) ⊗ₜ j.f k k rfl x = (1 : Rz s) ⊗ₜ C.d i k h y at hc
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub] at hc
    obtain ⟨c₁, hc₁⟩ := (rz_tmul_eq_zero_iff s _).mp hc
    have hda : A.d (k + 1) (k + 1 + 1) rfl a = 0 := hA.pow s _ _ (by
      rw [← map_smul, ← ha, A.d_d])
    have hja : j.f (k + 1) (k + 1) rfl a = C.d k (k + 1) rfl c₁ := by
      apply sub_eq_zero.mp
      apply hC.pow s
      rw [smul_sub, ← map_smul, ← map_smul, ← ha, ← hc₁, ghom_comm j k (k + 1) rfl x, map_sub,
        C.d_d, sub_zero, sub_self]
    obtain ⟨a', ha'⟩ := hj.1 k (k + 1) rfl a hda ⟨c₁, hja⟩
    rw [one_smul] at ha'
    have hc₂ : C.d k (k + 1) rfl (c₁ - j.f k k rfl a') = 0 := by
      rw [map_sub, ← ghom_comm j k (k + 1) rfl a', ha', hja, sub_self]
    obtain ⟨b₂, e, hb₂, hbe⟩ := hj.2 i k h (c₁ - j.f k k rfl a') hc₂
    rw [one_smul] at hbe
    have hx₂ : A.d k (k + 1) rfl (x - (2 : ℤ_[2]) ^ s • (a' + b₂)) = 0 := by
      rw [map_sub, map_smul, map_add, ha', hb₂, add_zero, ha, sub_self]
    obtain ⟨z, hz⟩ := hj.1 i k h (x - (2 : ℤ_[2]) ^ s • (a' + b₂)) hx₂
      ⟨y + (2 : ℤ_[2]) ^ s • e, by
        have hjx : j.f k k rfl x = C.d i k h y + (2 : ℤ_[2]) ^ s • c₁ := by
          rw [← hc₁]
          abel
        have hde : C.d i k h e = c₁ - j.f k k rfl a' - j.f k k rfl b₂ := by
          rw [← hbe]
          abel
        rw [map_sub, map_smul, map_add, map_add, map_smul, hjx, hde]
        simp only [smul_sub, smul_add]
        abel⟩
    rw [one_smul] at hz
    refine ⟨(1 : Rz s) ⊗ₜ z, ?_⟩
    have key : (1 : Rz s) ⊗ₜ[ℤ_[2]] A.d i k h z = (1 : Rz s) ⊗ₜ[ℤ_[2]] x := by
      rw [hz, TensorProduct.tmul_sub, z0, sub_zero]
    exact key.trans (one_smul (Rz s) _).symm
  · obtain ⟨yt, rfl⟩ := rz_tmul_surj s (M := C.X k) y
    change (1 : Rz s) ⊗ₜ C.d k (k + 1) rfl yt = 0 at hy
    obtain ⟨w, hw⟩ := (rz_tmul_eq_zero_iff s _).mp hy
    have hdw : C.d (k + 1) (k + 1 + 1) rfl w = 0 := hC.pow s _ _ (by
      rw [← map_smul, ← hw, C.d_d])
    obtain ⟨u, v, hu, huv⟩ := hj.2 k (k + 1) rfl w hdw
    rw [one_smul] at huv
    have hu2 : A.d (k + 1) (k + 1 + 1) rfl ((2 : ℤ_[2]) ^ s • u) = 0 := by
      rw [map_smul, hu, smul_zero]
    obtain ⟨x₀, hx₀⟩ := hj.1 k (k + 1) rfl ((2 : ℤ_[2]) ^ s • u) hu2
      ⟨yt - (2 : ℤ_[2]) ^ s • v, by
        rw [map_sub, map_smul, map_smul, hw, ← huv, smul_add]
        abel⟩
    rw [one_smul] at hx₀
    have hy'' : C.d k (k + 1) rfl (yt - (2 : ℤ_[2]) ^ s • v - j.f k k rfl x₀) = 0 := by
      rw [map_sub, map_sub, map_smul, ← ghom_comm j k (k + 1) rfl x₀, hx₀, map_smul, hw, ← huv,
        smul_add]
      abel
    obtain ⟨x₃, e₃, hx₃, hxe⟩ := hj.2 i k h _ hy''
    rw [one_smul] at hxe
    refine ⟨(1 : Rz s) ⊗ₜ (x₃ + x₀), (1 : Rz s) ⊗ₜ e₃, ?_, ?_⟩
    · change (1 : Rz s) ⊗ₜ A.d k (k + 1) rfl (x₃ + x₀) = 0
      rw [map_add, hx₃, zero_add, hx₀, z0]
    · have key : (1 : Rz s) ⊗ₜ[ℤ_[2]] j.f k k rfl (x₃ + x₀) +
          (1 : Rz s) ⊗ₜ[ℤ_[2]] C.d i k h e₃ = (1 : Rz s) ⊗ₜ[ℤ_[2]] yt := by
        rw [← TensorProduct.tmul_add, map_add, add_right_comm, hxe,
          show yt - (2 : ℤ_[2]) ^ s • v - j.f k k rfl x₀ + j.f k k rfl x₀ =
            yt - (2 : ℤ_[2]) ^ s • v by abel, TensorProduct.tmul_sub, z0, sub_zero]
      exact key.trans (one_smul (Rz s) _).symm

/-- A block complex over `ℤ₂` has no `2`-torsion. PROVED. -/
theorem blockComplex_twoTorsionFree (D : BlockComplex ℤ_[2]) : TwoTorsionFree D.toGCx := by
  intro n x hx
  funext a
  have h := congrFun hx a
  change (2 : ℤ_[2]) * x a = 0 at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- A product of complexes without `2`-torsion has no `2`-torsion. PROVED. -/
theorem piCx_twoTorsionFree {ι : Type} {A : ι → GCx ℤ_[2]} (hA : ∀ v, TwoTorsionFree (A v)) :
    TwoTorsionFree (ZInQ.Manuscript.RC.SelmerComplex.piCx A) := by
  intro n x hx
  funext v
  exact hA v n (x v) (congrFun hx v)

/-- A complex with a degreewise injective chain map into a complex without `2`-torsion has no
`2`-torsion. PROVED. -/
theorem twoTorsionFree_of_injective {U L : GCx ℤ_[2]} (ι : GHom U L)
    (hι : ∀ n, Function.Injective (ι.f n n rfl)) (hL : TwoTorsionFree L) : TwoTorsionFree U := by
  intro n x hx
  apply hι n
  rw [map_zero]
  exact hL n _ (by rw [← map_smul, hx, map_zero])

/-- Continuous cochains with values in a module without `2`-torsion have no `2`-torsion.
PROVED. -/
theorem natCx_contCochains_twoTorsionFree {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction G M]
    [SMulCommClass G ℤ_[2] M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul G M]
    (hM : ∀ m : M, (2 : ℤ_[2]) • m = 0 → m = 0) :
    TwoTorsionFree (ZInQ.Manuscript.RC.SelmerComplex.natCx
      (ZInQ.Manuscript.RC.SelmerComplex.contCochains ℤ_[2] G M)) := by
  intro n x hx
  match n with
  | Int.ofNat m =>
    apply Subtype.ext
    funext g
    exact hM _ (congrArg (fun y : (ZInQ.Manuscript.RC.SelmerComplex.contCochains ℤ_[2] G M).X m =>
      y.1 g) hx)
  | Int.negSucc m => exact Subsingleton.elim (α := PUnit) _ _

/-- A Selmer complex whose global, local and condition complexes have no `2`-torsion has no
`2`-torsion. PROVED. -/
theorem selCx_twoTorsionFree (D : ZInQ.Contrib.CloudB3RC53.PairedFunctional.SelData ℤ_[2])
    (hG : TwoTorsionFree D.G) (hU : TwoTorsionFree D.U) (hL : TwoTorsionFree D.L) :
    TwoTorsionFree (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx D) := by
  intro n c hc
  obtain ⟨a, u, x⟩ := c
  have h := congrArg (fun c : D.G.X n × D.U.X n × D.L.X (n - 1) => (c.1, c.2.1, c.2.2)) hc
  simp only [Prod.mk.injEq] at h
  change (2 : ℤ_[2]) • a = 0 ∧ (2 : ℤ_[2]) • u = 0 ∧ (2 : ℤ_[2]) • x = 0 at h
  rw [hG n a h.1, hU n u h.2.1, hL (n - 1) x h.2.2]
  rfl

end ModTwo

/-! ### The comparison `j : M_K → C_K` modulo `2^s` -/

section KummerModel

open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz bcHom)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom
  kummerModelHom_quasiIso)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData
  tateKummerLocalConditions_injective)
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}

/-- **`C_K` has no `2`-torsion** (its cochains take values in the Tate module). PROVED. -/
theorem tateKummerSelCx_twoTorsionFree (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K)
    [W.IsElliptic] (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)) :
    TwoTorsionFree (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
      (tateKummerSelData S W hFull)) := by
  have hLv : ∀ v : ZInQ.Manuscript.RC.SelmerComplex.Places K S,
      TwoTorsionFree (ZInQ.Manuscript.RC.SelmerComplex.natCx
        (ZInQ.Manuscript.RC.SelmerComplex.contCochains ℤ_[2]
          (ZInQ.Manuscript.RC.SelmerComplex.Gloc K v.1)
          (ZInQ.Manuscript.RC.SelmerComplex.ResMod (ZInQ.Manuscript.RC.SelmerComplex.locMap K S v.1)
            (ZInQ.Manuscript.RC.LambdaCoef.TateS K S W)))) := fun v =>
    natCx_contCochains_twoTorsionFree fun m hm => tateS_eq_zero_of_two_smul m hm
  refine selCx_twoTorsionFree _ (natCx_contCochains_twoTorsionFree fun m hm =>
    tateS_eq_zero_of_two_smul m hm) ?_ (piCx_twoTorsionFree hLv)
  exact piCx_twoTorsionFree fun v => twoTorsionFree_of_injective _
    (tateKummerLocalConditions_injective S W hFull v) (hLv v)

/-- **The comparison `j : M_K → C_K` is a cohomology isomorphism modulo `2^s`** (base change of
a quasi-isomorphism between complexes without `2`-torsion). PROVED. -/
theorem kummerModelHom_bc_bound (hP : KummerPerfect S W hFull) (s : ℕ) :
    GHomBound (bcHom (Rz s) (kummerModelHom hP)) 1 :=
  bcHom_bound s _ (ghomBound_of_quasiIso _ (kummerModelHom_quasiIso hP))
    (blockComplex_twoTorsionFree _) (tateKummerSelCx_twoTorsionFree S W hFull)

end KummerModel

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
