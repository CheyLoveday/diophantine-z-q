import ZInQKernel.Contrib.OneProof.RC.Even.AppEMinimalModel
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): (E.3) for any bounded finite free model

The 11/5 manuscript, Appendix E (tex 7498–7507). Over a commutative local ring `B` with residue
field `k`, a bounded complex `P` of finite free `B`-modules whose residual complex `P ⊗_B k` has
cohomology of dimension `2` in degree `1` and `0` in every other degree is homotopy equivalent to
`B²[−1]`. No minimality is assumed, and noetherianity is not needed. All results are PROVED,
Mathlib only.

* `exists_split_down`, `exists_split_up`: the Nakayama steps. Above degree one a splitting in
  degree `j + 1` and residual exactness in degree `j` give a splitting in degree `j`; below degree
  one the same holds upwards, by split injectivity over a local ring.
* `localSplit_all`: every degree `j ≠ 1` carries maps `u, t` with `d u + t d = 1`.
* `nonempty_homotopyEquiv_single`, `exists_homotopyEquiv_single`: the local splittings assemble
  into a homotopy equivalence `P ≃ H[−1]`, `H` a finite free direct summand of `P¹`.
* `homotopyEquiv_single_two`: `P ≃ B²[−1]`; the rank of `H` is read off the residual cohomology
  through the base change of the homotopy equivalence.
* `freeModel_homology_two`: `H¹(P) ≅ B²` and `Hⁱ(P) = 0` for `i ≠ 1`.
* `freeModel_homology_two_baseChange`: the same for `P ⊗_B B'` along any ring map `B → B'`.
-/

universe u

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Module

section FreeModel

variable {B : Type u} [CommRing B]

/-- Base change of modules is an additive functor (PROVED). -/
theorem extendScalars_additive {B' : Type u} [CommRing B'] (ψ : B →+* B') :
    (ModuleCat.extendScalars ψ).Additive where
  map_add {M N f g} := ModuleCat.ExtendScalars.hom_ext fun m => by
    refine (ModuleCat.ExtendScalars.map_tmul ψ (f + g) 1 m).trans ?_
    exact TensorProduct.tmul_add (R := B)
      (M := (ModuleCat.restrictScalars ψ).obj (ModuleCat.of B' B')) _ _ _

/-- Linear maps preserve `I • ⊤` (PROVED). -/
theorem map_mem_smul_top {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N]
    [Module B N] (I : Ideal B) (g : M →ₗ[B] N) {x : M} (hx : x ∈ I • (⊤ : Submodule B M)) :
    g x ∈ I • (⊤ : Submodule B N) := by
  have h : g x ∈ Submodule.map g (I • ⊤) := Submodule.mem_map_of_mem hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

variable [IsLocalRing B]

/-- `1 ⊗ x = 0` in `k ⊗ M` iff `x ∈ 𝔪 M` (PROVED). -/
theorem tmul_one_eq_zero_iff {M : Type u} [AddCommGroup M] [Module B M] (x : M) :
    (1 : IsLocalRing.ResidueField B) ⊗ₜ[B] x = 0 ↔
      x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M) := by
  rw [← LinearMap.ker_tensorProductMk (R := B) M (I := IsLocalRing.maximalIdeal B)]
  exact Iff.rfl

/-- **Descending Nakayama step** (PROVED). -/
theorem exists_split_down {M₀ M₁ M₂ M₃ : Type u} [AddCommGroup M₀] [Module B M₀]
    [AddCommGroup M₁] [Module B M₁] [AddCommGroup M₂] [Module B M₂] [AddCommGroup M₃]
    [Module B M₃] [Module.Finite B M₁] [Module.Projective B M₁]
    (a : M₀ →ₗ[B] M₁) (b : M₁ →ₗ[B] M₂) (c : M₂ →ₗ[B] M₃)
    (hab : ∀ y, b (a y) = 0) (hbc : ∀ x, c (b x) = 0)
    (hres : ∀ x, b x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₂) →
      ∃ y, x - a y ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₁))
    (u' : M₂ →ₗ[B] M₁) (t' : M₃ →ₗ[B] M₂) (h : ∀ x, b (u' x) + t' (c x) = x) :
    ∃ u : M₁ →ₗ[B] M₀, ∀ x, a (u x) + u' (b x) = x := by
  let e : M₁ →ₗ[B] M₁ := LinearMap.id - u' ∘ₗ b
  have he : ∀ x, e x = x - u' (b x) := fun x => rfl
  have hbu : ∀ w, b (u' (b w)) = b w := by
    intro w
    have h1 := h (b w)
    rwa [hbc, map_zero, add_zero] at h1
  have hbe : ∀ x, b (e x) = 0 := by
    intro x
    rw [he, map_sub, hbu, sub_self]
  have htop : (⊤ : Submodule B M₁) ≤ LinearMap.range a ⊔ LinearMap.range (u' ∘ₗ b) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    intro x _
    obtain ⟨y, hy⟩ := hres (e x) (by rw [hbe]; exact Submodule.zero_mem _)
    have hx : x = (a y + (u' ∘ₗ b) x) + (e x - a y) := by
      rw [he, LinearMap.comp_apply]; abel
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (LinearMap.mem_range_self a y)
      (LinearMap.mem_range_self (u' ∘ₗ b) x)) hy
  have hrange : ∀ x, e x ∈ LinearMap.range a := by
    intro x
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (htop Submodule.mem_top : x ∈ _)
    obtain ⟨y, rfl⟩ := hp
    obtain ⟨w, rfl⟩ := hq
    refine ⟨y, ?_⟩
    rw [← hpq, map_add, he, he, LinearMap.comp_apply, hab, hbu, map_zero, sub_zero, sub_self,
      add_zero]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property a.rangeRestrict
    (e.codRestrict (LinearMap.range a) hrange) a.surjective_rangeRestrict
  refine ⟨g, fun x => ?_⟩
  have h2 : a (g x) = e x := congrArg Subtype.val (LinearMap.congr_fun hg x)
  rw [h2, he, sub_add_cancel]

/-- **Ascending Nakayama step** (PROVED), by split injectivity over a local ring. -/
theorem exists_split_up {M₀ M₁ M₂ M₃ : Type u} [AddCommGroup M₀] [Module B M₀]
    [AddCommGroup M₁] [Module B M₁] [AddCommGroup M₂] [Module B M₂] [AddCommGroup M₃]
    [Module B M₃] [Module.Finite B M₂] [Module.Finite B M₃] [Module.Free B M₂]
    [Module.Free B M₃]
    (z : M₀ →ₗ[B] M₁) (a : M₁ →ₗ[B] M₂) (b : M₂ →ₗ[B] M₃)
    (hza : ∀ w, a (z w) = 0) (hab : ∀ y, b (a y) = 0)
    (hres : ∀ x, b x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₃) →
      ∃ y, x - a y ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₂))
    (u'' : M₁ →ₗ[B] M₀) (t'' : M₂ →ₗ[B] M₁) (h : ∀ y, z (u'' y) + t'' (a y) = y) :
    ∃ t : M₃ →ₗ[B] M₂, ∀ x, a (t'' x) + t (b x) = x := by
  have hag : ∀ y, a (t'' (a y)) = a y := by
    intro y
    have h1 := congrArg a (h y)
    rwa [map_add, hza, zero_add] at h1
  let L : M₂ →ₗ[B] M₃ × M₂ := LinearMap.prod b (a ∘ₗ t'')
  have hinj : Function.Injective (L.lTensor (IsLocalRing.ResidueField B)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective B M₂ (IsLocalRing.ResidueField B)
      Ideal.Quotient.mk_surjective w
    have hLx : L x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (M₃ × M₂)) :=
      (tmul_one_eq_zero_iff (L x)).mp hw
    have hb : b x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₃) :=
      map_mem_smul_top _ (LinearMap.fst B M₃ M₂) hLx
    have hg : a (t'' x) ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₂) :=
      map_mem_smul_top _ (LinearMap.snd B M₃ M₂) hLx
    obtain ⟨y, hy⟩ := hres x hb
    have hf : x - a (t'' x) ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B M₂) := by
      have h3 := map_mem_smul_top _ (LinearMap.id - a ∘ₗ t'' : M₂ →ₗ[B] M₂) hy
      have e1 : (LinearMap.id - a ∘ₗ t'' : M₂ →ₗ[B] M₂) (x - a y) = x - a (t'' x) := by
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hag]
        abel
      rwa [e1] at h3
    have hx := Submodule.add_mem _ hf hg
    rw [sub_add_cancel] at hx
    exact (tmul_one_eq_zero_iff x).mpr hx
  obtain ⟨L', hL'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective L).mpr hinj
  refine ⟨L' ∘ₗ LinearMap.inl B M₃ M₂, fun x => ?_⟩
  have key := LinearMap.congr_fun hL' (x - a (t'' x))
  have hL : L (x - a (t'' x)) = (b x, 0) := by
    refine Prod.ext ?_ ?_
    · show b (x - a (t'' x)) = b x
      rw [map_sub, hab, sub_zero]
    · show a (t'' (x - a (t'' x))) = 0
      rw [map_sub, map_sub, hag, sub_self]
  rw [LinearMap.comp_apply, hL, LinearMap.id_apply] at key
  rw [LinearMap.comp_apply, LinearMap.inl_apply, key, add_sub_cancel]

/-- `d ∘ d = 0`, elementwise (PROVED). -/
theorem d_d_apply {R : Type u} [Ring R] (P : CochainComplex (ModuleCat.{u} R) ℤ) (i j k : ℤ)
    (x : P.X i) : (P.d j k).hom ((P.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, P.d_comp_d]
  rfl

/-- **Residual exactness, elementwise** (PROVED): vanishing residual cohomology in degree `j`
lets every `x` with `d x ∈ 𝔪 P` be corrected by a boundary modulo `𝔪 P`. -/
theorem resExact_of_finrank_eq_zero (P : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i, Module.Finite B (P.X i)] (j : ℤ)
    (h0 : Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology j) = 0)
    (i k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (x : P.X j)
    (hx : (P.d j k).hom x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (P.X k))) :
    ∃ y : P.X i, x - (P.d i j).hom y ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (P.X j)) := by
  let K := residualComplex (IsLocalRing.residue B) P
  have hfX : Module.Finite (IsLocalRing.ResidueField B) (K.X j) :=
    inferInstanceAs (Module.Finite _ (TensorProduct B (IsLocalRing.ResidueField B) (P.X j)))
  have hfC : Module.Finite (IsLocalRing.ResidueField B) (K.cycles j) :=
    Module.Finite.of_injective (K.iCycles j).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hfH : Module.Finite (IsLocalRing.ResidueField B) (K.homology j) :=
    Module.Finite.of_surjective (K.homologyπ j).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hz : IsZero (K.homology j) := by
    have := Module.finrank_zero_iff.mp h0
    exact ModuleCat.isZero_of_subsingleton _
  have hex : (K.sc' i j k).Exact :=
    (K.exactAt_iff' i j k (by simp; omega) (by simp; omega)).mp
      ((K.exactAt_iff_isZero_homology j).mpr hz)
  obtain ⟨y', hy'⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex
    ((1 : IsLocalRing.ResidueField B) ⊗ₜ[B] x) ((tmul_one_eq_zero_iff _).mpr hx)
  obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective B (P.X i) (IsLocalRing.ResidueField B)
    Ideal.Quotient.mk_surjective y'
  refine ⟨y, (tmul_one_eq_zero_iff _).mp ?_⟩
  have h1 : (1 : IsLocalRing.ResidueField B) ⊗ₜ[B] (P.d i j).hom y = 1 ⊗ₜ x := hy'
  rw [TensorProduct.tmul_sub, h1, sub_self]

/-- The local splitting in degree `j`. -/
def LocalSplit (P : CochainComplex (ModuleCat.{u} B) ℤ) (i j k : ℤ) : Prop :=
  ∃ (u : P.X j →ₗ[B] P.X i) (t : P.X k →ₗ[B] P.X j),
    ∀ x, (P.d i j).hom (u x) + t ((P.d j k).hom x) = x

omit [IsLocalRing B] in
theorem localSplit_of_subsingleton (P : CochainComplex (ModuleCat.{u} B) ℤ) (i j k : ℤ)
    (h : Subsingleton (P.X j)) : LocalSplit P i j k :=
  ⟨0, 0, fun _ => Subsingleton.elim _ _⟩

/-- **Every degree `j ≠ 1` splits** (PROVED). -/
theorem localSplit_all (P : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)]
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hres : ∀ j, j ≠ 1 → Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology j) = 0)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j ≠ 1) : LocalSplit P i j k := by
  obtain ⟨lo, hi, hb⟩ := hbdd
  have top : ∀ n : ℕ, ∀ i j k : ℤ, i + 1 = j → j + 1 = k → 2 ≤ j → hi + 1 ≤ j + n →
      LocalSplit P i j k := by
    intro n
    induction n with
    | zero =>
      intro i j k _ _ _ h
      exact localSplit_of_subsingleton P i j k (hb j (Or.inr (by omega)))
    | succ n ih =>
      intro i j k hij hjk h2 h
      obtain ⟨u', t', hu⟩ := ih j k (k + 1) hjk rfl (by omega) (by omega)
      obtain ⟨u, hu2⟩ := exists_split_down (P.d i j).hom (P.d j k).hom (P.d k (k + 1)).hom
        (d_d_apply P i j k) (d_d_apply P j k (k + 1))
        (resExact_of_finrank_eq_zero P j (hres j (by omega)) i k hij hjk) u' t' hu
      exact ⟨u, u', hu2⟩
  have bot : ∀ n : ℕ, ∀ i j k : ℤ, i + 1 = j → j + 1 = k → j ≤ 0 → j + 1 ≤ lo + n →
      LocalSplit P i j k := by
    intro n
    induction n with
    | zero =>
      intro i j k _ _ _ h
      exact localSplit_of_subsingleton P i j k (hb j (Or.inl (by omega)))
    | succ n ih =>
      intro i j k hij hjk h2 h
      obtain ⟨u'', t'', hu⟩ := ih (i - 1) i j (sub_add_cancel i 1) hij (by omega) (by omega)
      obtain ⟨t, ht⟩ := exists_split_up (P.d (i - 1) i).hom (P.d i j).hom (P.d j k).hom
        (d_d_apply P (i - 1) i j) (d_d_apply P i j k)
        (resExact_of_finrank_eq_zero P j (hres j (by omega)) i k hij hjk) u'' t'' hu
      exact ⟨t'', t, ht⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact bot (j + 1 - lo).toNat i j k hij hjk (by omega) (by omega)
  · exact top (hi + 1 - j).toNat i j k hij hjk (by omega) (by omega)

end FreeModel

section Assembly

variable {B : Type u} [CommRing B]

/-- The homotopy built from local splittings `u`, `t` (degree-one and degree-two terms adjusted). -/
noncomputable def splitHom (P : CochainComplex (ModuleCat.{u} B) ℤ)
    (u : ∀ i j _k : ℤ, P.X j →ₗ[B] P.X i) (t : ∀ _i j k : ℤ, P.X k →ₗ[B] P.X j) (i j : ℤ) :
    P.X i →ₗ[B] P.X j :=
  if j + 1 = i then
    (if i = 1 then
      t (j - 1) j i ∘ₗ (LinearMap.id - u i (i + 1) (i + 1 + 1) ∘ₗ (P.d i (i + 1)).hom)
    else if i = 2 then u j i (i + 1)
    else t (j - 1) j i ∘ₗ (P.d j i).hom ∘ₗ u j i (i + 1))
  else 0

/-- The projection onto the cycles in degree one. -/
noncomputable def splitE (P : CochainComplex (ModuleCat.{u} B) ℤ)
    (u : ∀ i j _k : ℤ, P.X j →ₗ[B] P.X i) : P.X 1 →ₗ[B] P.X 1 :=
  LinearMap.id - u 1 (1 + 1) (1 + 1 + 1) ∘ₗ (P.d 1 (1 + 1)).hom

/-- The idempotent `q` cutting out the degree-one cohomology. -/
noncomputable def splitProj (P : CochainComplex (ModuleCat.{u} B) ℤ)
    (u : ∀ i j _k : ℤ, P.X j →ₗ[B] P.X i) (t : ∀ _i j k : ℤ, P.X k →ₗ[B] P.X j) :
    P.X 1 →ₗ[B] P.X 1 :=
  splitE P u - (P.d (1 - 1) 1).hom ∘ₗ t (1 - 1 - 1) (1 - 1) 1 ∘ₗ splitE P u

/-- The local splitting relations away from degree one. -/
def SplitRel (P : CochainComplex (ModuleCat.{u} B) ℤ)
    (u : ∀ i j _k : ℤ, P.X j →ₗ[B] P.X i) (t : ∀ _i j k : ℤ, P.X k →ₗ[B] P.X j) : Prop :=
  ∀ i j k : ℤ, i + 1 = j → j + 1 = k → j ≠ 1 →
    ∀ x, (P.d i j).hom (u i j k x) + t i j k ((P.d j k).hom x) = x

variable (P : CochainComplex (ModuleCat.{u} B) ℤ)
  (u : ∀ i j _k : ℤ, P.X j →ₗ[B] P.X i) (t : ∀ _i j k : ℤ, P.X k →ₗ[B] P.X j)

theorem splitE_apply (x : P.X 1) :
    splitE P u x = x - u 1 (1 + 1) (1 + 1 + 1) ((P.d 1 (1 + 1)).hom x) := rfl

theorem splitProj_apply (x : P.X 1) :
    splitProj P u t x = splitE P u x -
      (P.d (1 - 1) 1).hom (t (1 - 1 - 1) (1 - 1) 1 (splitE P u x)) := rfl

theorem splitHom_succ_one (n : ℤ) (h : n + 1 = 1) :
    splitHom P u t (n + 1) n = t (n - 1) n (n + 1) ∘ₗ
      (LinearMap.id - u (n + 1) (n + 1 + 1) (n + 1 + 1 + 1) ∘ₗ (P.d (n + 1) (n + 1 + 1)).hom) := by
  rw [splitHom, ite_eq_left rfl, ite_eq_left h]

theorem splitHom_succ_two (n : ℤ) (h : n + 1 = 2) :
    splitHom P u t (n + 1) n = u n (n + 1) (n + 1 + 1) := by
  rw [splitHom, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left h]

theorem splitHom_succ_gen (n : ℤ) (h1 : n + 1 ≠ 1) (h2 : n + 1 ≠ 2) :
    splitHom P u t (n + 1) n =
      t (n - 1) n (n + 1) ∘ₗ (P.d n (n + 1)).hom ∘ₗ u n (n + 1) (n + 1 + 1) := by
  rw [splitHom, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]

theorem splitHom_pred_one (n : ℤ) (h : n = 1) :
    splitHom P u t n (n - 1) = t (n - 1 - 1) (n - 1) n ∘ₗ
      (LinearMap.id - u n (n + 1) (n + 1 + 1) ∘ₗ (P.d n (n + 1)).hom) := by
  rw [splitHom, ite_eq_left (sub_add_cancel n 1), ite_eq_left h]

theorem splitHom_pred_two (n : ℤ) (h : n = 2) :
    splitHom P u t n (n - 1) = u (n - 1) n (n + 1) := by
  rw [splitHom, ite_eq_left (sub_add_cancel n 1), ite_eq_right (by omega), ite_eq_left h]

theorem splitHom_pred_gen (n : ℤ) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    splitHom P u t n (n - 1) =
      t (n - 1 - 1) (n - 1) n ∘ₗ (P.d (n - 1) n).hom ∘ₗ u (n - 1) n (n + 1) := by
  rw [splitHom, ite_eq_left (sub_add_cancel n 1), ite_eq_right h1, ite_eq_right h2]

theorem d_splitE (hs : SplitRel P u t) (x : P.X 1) : (P.d 1 (1 + 1)).hom (splitE P u x) = 0 := by
  have h2 := hs 1 (1 + 1) (1 + 1 + 1) rfl rfl (by norm_num) ((P.d 1 (1 + 1)).hom x)
  rw [d_d_apply, map_zero, add_zero] at h2
  rw [splitE_apply, map_sub, h2, sub_self]

theorem splitE_d (y : P.X (1 - 1)) :
    splitE P u ((P.d (1 - 1) 1).hom y) = (P.d (1 - 1) 1).hom y := by
  rw [splitE_apply, d_d_apply, map_zero, sub_zero]

theorem d_t_d (hs : SplitRel P u t) (y : P.X (1 - 1)) :
    (P.d (1 - 1) 1).hom (t (1 - 1 - 1) (1 - 1) 1 ((P.d (1 - 1) 1).hom y)) =
      (P.d (1 - 1) 1).hom y := by
  have h0 := hs (1 - 1 - 1) (1 - 1) 1 (by norm_num) (by norm_num) (by norm_num) y
  have h1 := congrArg (P.d (1 - 1) 1).hom h0
  rwa [map_add, d_d_apply, zero_add] at h1

theorem d_splitProj (hs : SplitRel P u t) (x : P.X 1) :
    (P.d 1 (1 + 1)).hom (splitProj P u t x) = 0 := by
  rw [splitProj_apply, map_sub, d_splitE P u t hs, d_d_apply, sub_self]

theorem splitProj_d (hs : SplitRel P u t) (y : P.X (1 - 1)) :
    splitProj P u t ((P.d (1 - 1) 1).hom y) = 0 := by
  rw [splitProj_apply, splitE_d, d_t_d P u t hs, sub_self]

theorem splitProj_idem (hs : SplitRel P u t) (x : P.X 1) :
    splitProj P u t (splitProj P u t x) = splitProj P u t x := by
  have he : splitE P u (splitProj P u t x) = splitProj P u t x := by
    rw [splitE_apply, d_splitProj P u t hs, map_zero, sub_zero]
  have hz : (P.d (1 - 1) 1).hom (t (1 - 1 - 1) (1 - 1) 1 (splitProj P u t x)) = 0 := by
    rw [splitProj_apply P u t x, map_sub, map_sub, d_t_d P u t hs, sub_self]
  rw [splitProj_apply P u t (splitProj P u t x), he, hz, sub_zero]

/-- **`P ≃ H[−1]`** for `H` the image of `q` (PROVED). -/
theorem nonempty_homotopyEquiv_single (hs : SplitRel P u t) :
    Nonempty (HomotopyEquiv P
      ((HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 1).obj
        (ModuleCat.of B (LinearMap.range (splitProj P u t))))) := by
  let q := splitProj P u t
  let π : P.X 1 ⟶ ModuleCat.of B (LinearMap.range q) := ModuleCat.ofHom q.rangeRestrict
  let ι : ModuleCat.of B (LinearMap.range q) ⟶ P.X 1 :=
    ModuleCat.ofHom (LinearMap.range q).subtype
  have hιπ : ι ≫ π = 𝟙 _ := by
    ext ⟨_, ⟨x, rfl⟩⟩
    exact splitProj_idem P u t hs x
  have hπι : (π ≫ ι).hom = q := LinearMap.ext fun x => rfl
  let hom : P ⟶ _ := HomologicalComplex.mkHomToSingle π (fun i hi => by
    have hi' : i + 1 = 1 := hi
    obtain rfl : i = 1 - 1 := by omega
    ext y
    exact splitProj_d P u t hs y)
  let inv : _ ⟶ P := HomologicalComplex.mkHomFromSingle ι (fun k hk => by
    have hk' : 1 + 1 = k := hk
    subst hk'
    ext ⟨_, ⟨x, rfl⟩⟩
    exact d_splitProj P u t hs x)
  have hcomp1 : ((hom ≫ inv).f 1).hom = q := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc]
    exact hπι
  have hcomp : ∀ n, n ≠ 1 → (hom ≫ inv).f n = 0 := fun n hn => by
    rw [HomologicalComplex.comp_f,
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt (hom.f n) 0, zero_comp]
  let h : Homotopy (𝟙 P) (hom ≫ inv) :=
    { hom := fun i j => ModuleCat.ofHom (splitHom P u t i j)
      zero := fun i j hij => by
        have hij' : ¬ (j + 1 = i) := hij
        rw [splitHom, ite_eq_right hij', ModuleCat.ofHom_zero]
      comm := fun n => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from sub_add_cancel n 1)]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add,
          ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply, ModuleCat.hom_comp,
          ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          LinearMap.comp_apply]
        by_cases hn1 : n = 1
        · rw [splitHom_succ_two P u t n (by omega), splitHom_pred_one P u t n hn1]
          subst hn1
          rw [hcomp1, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.comp_apply, splitProj_apply, splitE_apply]
          abel
        · rw [hcomp n hn1, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero]
          have hsn := hs (n - 1) n (n + 1) (sub_add_cancel n 1) rfl hn1 x
          have hA : splitHom P u t (n + 1) n ((P.d n (n + 1)).hom x) =
              t (n - 1) n (n + 1) ((P.d n (n + 1)).hom x) := by
            by_cases h0 : n = 0
            · rw [splitHom_succ_one P u t n (by omega), LinearMap.comp_apply,
                LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, d_d_apply,
                map_zero, sub_zero]
            · rw [splitHom_succ_gen P u t n (by omega) (by omega), LinearMap.comp_apply,
                LinearMap.comp_apply]
              have h' := hs n (n + 1) (n + 1 + 1) rfl rfl (by omega) ((P.d n (n + 1)).hom x)
              rw [d_d_apply, map_zero, add_zero] at h'
              rw [h']
          have hB : (P.d (n - 1) n).hom (splitHom P u t n (n - 1) x) =
              (P.d (n - 1) n).hom (u (n - 1) n (n + 1) x) := by
            by_cases h2 : n = 2
            · rw [splitHom_pred_two P u t n h2]
            · rw [splitHom_pred_gen P u t n hn1 h2, LinearMap.comp_apply, LinearMap.comp_apply]
              have h' := congrArg (P.d (n - 1) n).hom (hs (n - 1 - 1) (n - 1) n
                (sub_add_cancel _ 1) (sub_add_cancel n 1) (by omega) (u (n - 1) n (n + 1) x))
              rw [map_add, d_d_apply, zero_add] at h'
              exact h'
          rw [hA, hB, add_comm]
          exact hsn.symm }
  have hinv : inv ≫ hom = 𝟙 _ := by
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.mkHomToSingle_f, Category.assoc, reassoc_of% hιπ, Iso.hom_inv_id,
      HomologicalComplex.id_f]
  exact ⟨HomotopyEquiv.mk hom inv h.symm (Homotopy.ofEq hinv)⟩

end Assembly

section Main

variable {B : Type u} [CommRing B] [IsLocalRing B]

/-- **A bounded finite free model with residual cohomology concentrated in degree one is
homotopy equivalent to a finite free module in degree one** (PROVED). -/
theorem exists_homotopyEquiv_single (P : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)]
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hres : ∀ j, j ≠ 1 → Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology j) = 0) :
    ∃ H : ModuleCat.{u} B, Module.Free B H ∧ Module.Finite B H ∧
      Nonempty (HomotopyEquiv P
        ((HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 1).obj H)) := by
  have key : ∀ i j k : ℤ, ∃ (u : P.X j →ₗ[B] P.X i) (t : P.X k →ₗ[B] P.X j),
      i + 1 = j → j + 1 = k → j ≠ 1 → ∀ x, (P.d i j).hom (u x) + t ((P.d j k).hom x) = x := by
    intro i j k
    by_cases h : i + 1 = j ∧ j + 1 = k ∧ j ≠ 1
    · obtain ⟨u, t, hut⟩ := localSplit_all P hbdd hres i j k h.1 h.2.1 h.2.2
      exact ⟨u, t, fun _ _ _ => hut⟩
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose u t hut using key
  have hs : SplitRel P u t := hut
  have hfin : Module.Finite B (LinearMap.range (splitProj P u t)) := inferInstance
  have hproj : Module.Projective B (LinearMap.range (splitProj P u t)) :=
    Module.Projective.of_split (LinearMap.range (splitProj P u t)).subtype
      (splitProj P u t).rangeRestrict
      (LinearMap.ext fun ⟨_, ⟨x, rfl⟩⟩ => Subtype.ext (splitProj_idem P u t hs x))
  exact ⟨ModuleCat.of B (LinearMap.range (splitProj P u t)), Module.free_of_flat_of_isLocalRing,
    hfin, nonempty_homotopyEquiv_single P u t hs⟩

/-- **(E.3) for any bounded finite free model: `P ≃ B²[−1]`** (PROVED; tex 7498–7507). -/
theorem homotopyEquiv_single_two (P : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)]
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology i) = if i = 1 then 2 else 0) :
    Nonempty (HomotopyEquiv P ((HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ)
      1).obj (ModuleCat.of B (Fin 2 → B)))) := by
  obtain ⟨H, hfree, hfin, ⟨E⟩⟩ := exists_homotopyEquiv_single P hbdd
    (fun j hj => by rw [hdim j, ite_eq_right hj])
  have hA := extendScalars_additive (IsLocalRing.residue B)
  let F := ModuleCat.extendScalars (IsLocalRing.residue B)
  let E' := F.mapHomotopyEquiv (c := ComplexShape.up ℤ) E
  let e : (residualComplex (IsLocalRing.residue B) P).homology 1 ≅ F.obj H :=
    E'.toHomologyIso 1 ≪≫ (HomologicalComplex.homologyFunctor _ _ 1).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 1).app H) ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ _ _
  have h2 : Module.finrank B H = 2 := by
    rw [← finrank_extendScalars_obj (IsLocalRing.residue B) H, ← e.toLinearEquiv.finrank_eq,
      hdim 1, ite_eq_left rfl]
  let b := Module.finBasisOfFinrankEq B H h2
  exact ⟨E.trans (HomotopyEquiv.ofIso
    ((HomologicalComplex.single _ _ 1).mapIso b.equivFun.toModuleIso))⟩

/-- **(E.3), cohomology** (PROVED): `H¹(P) ≅ B²` and `Hⁱ(P) = 0` for `i ≠ 1`. -/
theorem freeModel_homology_two (P : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)]
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology i) = if i = 1 then 2 else 0) :
    Nonempty (P.homology 1 ≅ ModuleCat.of B (Fin 2 → B)) ∧
      ∀ i, i ≠ 1 → IsZero (P.homology i) := by
  obtain ⟨E⟩ := homotopyEquiv_single_two P hbdd hdim
  exact ⟨⟨E.toHomologyIso 1 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _⟩,
    fun i hi => (HomologicalComplex.isZero_single_obj_homology _ _ _ i hi).of_iso
      (E.toHomologyIso i)⟩

/-- **(E.3) after any base change `B → B'`** (PROVED): the base-changed complex has
`H¹ ≅ B'²` and `Hⁱ = 0` for `i ≠ 1`. -/
theorem freeModel_homology_two_baseChange (P : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)]
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) P).homology i) = if i = 1 then 2 else 0)
    {B' : Type u} [CommRing B'] (ψ : B →+* B') :
    Nonempty ((((ModuleCat.extendScalars ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        P).homology 1 ≅ ModuleCat.of B' (Fin 2 → B')) ∧
      ∀ i, i ≠ 1 → IsZero ((((ModuleCat.extendScalars ψ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology i) := by
  obtain ⟨E⟩ := homotopyEquiv_single_two P hbdd hdim
  have hA := extendScalars_additive ψ
  let G := ModuleCat.extendScalars ψ
  let E' := (G.mapHomotopyEquiv (c := ComplexShape.up ℤ) E).trans (HomotopyEquiv.ofIso
    ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 1).app
      (ModuleCat.of B (Fin 2 → B))))
  let _ : Algebra B B' := ψ.toAlgebra
  let eB : G.obj (ModuleCat.of B (Fin 2 → B)) ≅ ModuleCat.of B' (Fin 2 → B') :=
    (TensorProduct.piScalarRight B B' B' (Fin 2)).toModuleIso
  exact ⟨⟨E'.toHomologyIso 1 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _ ≪≫ eB⟩,
    fun i hi => (HomologicalComplex.isZero_single_obj_homology _ _ _ i hi).of_iso
      (E'.toHomologyIso i)⟩

end Main

end ZInQ.Manuscript.RC.Even.AppE
