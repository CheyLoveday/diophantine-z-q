import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# Minimal models of bounded complexes of finite free modules (E5, generic algebra)

`exists_minimal_homotopyEquiv` (PROVED): over a local ring `Λ`, a complex of finite free modules
bounded in a window `[a, b]` is homotopy equivalent to a *minimal* one (`IsMinimalCx`: the
differentials take values in `𝔪 • P`), bounded in the same window. This is the "minimal model"
step (Gaussian elimination).

* `kerCx`, `kerCxHomotopyEquiv`: for a null-homotopic idempotent chain map `E : P ⟶ P`, the
  subcomplex `ker E` is homotopy equivalent to `P` (inclusion and `1 − E`);
* `gaussE`: if `φ (d e) = 1` for some `e ∈ P^i`, `φ : P^{i+1} → Λ`, the null-homotopic map
  `d h + h d` with `h y = φ y • e` is an idempotent of rank one in degrees `i` and `i + 1`, so
  `ker (gaussE)` splits off the contractible `[Λ → Λ]` (`gauss_kerCx_X`: free, finite, rank down
  by one in degree `i`);
* `exists_unit_of_not_minimal`: a non-minimal differential has a unit coordinate;
* induction on the total rank in the window (`windowRank`).

No local instances.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.E5

section KerIdem

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{0} R) c) (E : P ⟶ P)

/-- `ker E`, as a subcomplex. -/
def kerCx : HomologicalComplex (ModuleCat.{0} R) c where
  X n := ModuleCat.of R (LinearMap.ker (E.f n).hom)
  d n m := ModuleCat.ofHom ((P.d n m).hom.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← E.comm, ModuleCat.hom_comp,
      LinearMap.comp_apply, hx, map_zero])
  shape n m h := by
    ext x
    simp [P.shape n m h]
  d_comp_d' n m l _ _ := by
    ext x
    exact ConcreteCategory.congr_hom (P.d_comp_d n m l) x.1

/-- The inclusion `ker E ⟶ P`. -/
def kerCxι : kerCx P E ⟶ P where
  f n := ModuleCat.ofHom (LinearMap.ker (E.f n).hom).subtype
  comm' n m _ := by
    ext x
    rfl

variable {P E}

/-- The projection `P ⟶ ker E`, `x ↦ x − E x`, for an idempotent `E`. -/
def kerCxπ (hE : E ≫ E = E) : P ⟶ kerCx P E where
  f n := ModuleCat.ofHom (LinearMap.codRestrict _ (LinearMap.id - (E.f n).hom) fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply]
    have h := ConcreteCategory.congr_hom (congrArg (fun F : P ⟶ P => F.f n) hE) x
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at h
    exact sub_eq_zero.2 h.symm)
  comm' n m _ := by
    ext x
    have h := ConcreteCategory.congr_hom (E.comm n m) x
    simp only [ConcreteCategory.comp_apply] at h
    apply Subtype.ext
    change (P.d n m).hom (x - (E.f n).hom x) = (P.d n m).hom x - (E.f m).hom ((P.d n m).hom x)
    rw [map_sub, ← h]

theorem kerCxι_π (hE : E ≫ E = E) : kerCxι P E ≫ kerCxπ hE = 𝟙 _ := by
  ext n x
  apply Subtype.ext
  have hx : (E.f n).hom x.1 = 0 := x.2
  change x.1 - (E.f n).hom x.1 = x.1
  rw [hx, sub_zero]

theorem kerCxπ_ι (hE : E ≫ E = E) : kerCxπ hE ≫ kerCxι P E = 𝟙 P - E := by
  ext n x
  rfl

/-- **`ker E ≃ P` for a null-homotopic idempotent `E`.** -/
def kerCxHomotopyEquiv (hE : E ≫ E = E) (h0 : Homotopy E 0) : HomotopyEquiv (kerCx P E) P where
  hom := kerCxι P E
  inv := kerCxπ hE
  homotopyHomInvId := Homotopy.ofEq (kerCxι_π hE)
  homotopyInvHomId := by
    rw [kerCxπ_ι]
    have h1 : Homotopy (-E) 0 := (h0.compRight (-𝟙 P)).trans (Homotopy.ofEq (by simp))
      |>.symm.trans (Homotopy.ofEq (by simp)) |>.symm
    exact (Homotopy.equivSubZero.symm (by simpa using h1))

end KerIdem

section Step

variable {Λ : Type} [CommRing Λ] (P : CochainComplex (ModuleCat.{0} Λ) ℤ) (i : ℤ) (e : P.X i)
  (φ : P.X (i + 1) →ₗ[Λ] Λ)

/-- The homotopy `P^{i+1} → P^i`, `y ↦ φ y • e`, and zero elsewhere. -/
def gaussHom (n m : ℤ) : P.X n ⟶ P.X m :=
  if h : n = i + 1 ∧ m = i then
    (P.XIsoOfEq h.1).hom ≫ ModuleCat.ofHom (φ.smulRight e) ≫ (P.XIsoOfEq h.2).inv
  else 0

/-- The null-homotopic chain map `d ∘ h + h ∘ d`. -/
def gaussE : P ⟶ P := Homotopy.nullHomotopicMap (gaussHom P i e φ)

/-- `gaussE` is null-homotopic. -/
def gaussEHomotopy : Homotopy (gaussE P i e φ) 0 :=
  Homotopy.nullHomotopy _ fun n m h => dite_eq_right fun h' => h (by
    change m + 1 = n
    omega)

theorem gaussE_f_self (x : P.X i) :
    ((gaussE P i e φ).f i).hom x = φ ((P.d i (i + 1)).hom x) • e := by
  rw [gaussE, Homotopy.nullHomotopicMap_f (k₂ := i - 1) (k₀ := i + 1)
    (by simp) (by simp)]
  have h1 : gaussHom P i e φ (i + 1) i =
      ModuleCat.ofHom (φ.smulRight e) := by
    rw [gaussHom, dite_eq_left ⟨rfl, rfl⟩]
    simp
  have h2 : gaussHom P i e φ i (i - 1) = 0 := dite_eq_right (by omega)
  rw [h1, h2]
  simp

theorem gaussE_f_succ (y : P.X (i + 1)) :
    ((gaussE P i e φ).f (i + 1)).hom y = φ y • (P.d i (i + 1)).hom e := by
  rw [gaussE, Homotopy.nullHomotopicMap_f (k₂ := i) (k₀ := i + 1 + 1)
    (by simp) (by simp)]
  have h1 : gaussHom P i e φ (i + 1) i =
      ModuleCat.ofHom (φ.smulRight e) := by
    rw [gaussHom, dite_eq_left ⟨rfl, rfl⟩]
    simp
  have h2 : gaussHom P i e φ (i + 1 + 1) (i + 1) = 0 := dite_eq_right (by omega)
  rw [h1, h2]
  simp

theorem gaussE_f_other (n : ℤ) (h1 : n ≠ i) (h2 : n ≠ i + 1) : (gaussE P i e φ).f n = 0 := by
  rw [gaussE, Homotopy.nullHomotopicMap_f (k₂ := n - 1) (k₀ := n + 1) (by simp) (by simp)]
  have h3 : gaussHom P i e φ (n + 1) n = 0 := dite_eq_right (by omega)
  have h4 : gaussHom P i e φ n (n - 1) = 0 := dite_eq_right (by omega)
  rw [h3, h4]
  simp

variable {P i e φ}

theorem gaussE_idem (hφ : φ ((P.d i (i + 1)).hom e) = 1) :
    gaussE P i e φ ≫ gaussE P i e φ = gaussE P i e φ := by
  ext n x
  change ((gaussE P i e φ).f n).hom (((gaussE P i e φ).f n).hom x) = ((gaussE P i e φ).f n).hom x
  rcases eq_or_ne n i with rfl | h1
  · rw [gaussE_f_self, gaussE_f_self, map_smul, map_smul, hφ, smul_eq_mul, mul_one]
  rcases eq_or_ne n (i + 1) with h2 | h2
  · subst h2
    rw [gaussE_f_succ, gaussE_f_succ, map_smul, hφ, smul_eq_mul, mul_one]
  · rw [gaussE_f_other P i e φ n h1 h2]
    simp

end Step

section RankOne

variable {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]

/-- A rank-one projection `x ↦ ψ x • v` with `ψ v = 1` splits `M ≃ ker × Λ`. -/
def rankOneSplit (ψ : M →ₗ[Λ] Λ) (v : M) (hv : ψ v = 1) :
    M ≃ₗ[Λ] (LinearMap.ker (ψ.smulRight v)) × Λ where
  toFun x := (⟨x - ψ x • v, by simp [hv]⟩, ψ x)
  invFun p := (p.1 : M) + p.2 • v
  map_add' x y := by
    ext
    · simp only [map_add, Prod.fst_add, Submodule.coe_add, add_smul]
      abel
    · simp
  map_smul' c x := by
    ext
    · simp only [map_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, SetLike.val_smul,
        smul_sub, mul_smul]
    · simp
  left_inv x := by simp
  right_inv p := by
    obtain ⟨⟨k, hk⟩, c⟩ := p
    have hk' : ψ k = 0 := by
      have h := congrArg ψ (show ψ k • v = 0 from hk)
      rwa [map_smul, hv, smul_eq_mul, mul_one, map_zero] at h
    ext
    · simp [hk', hv]
    · simp [hk', hv]

variable [IsLocalRing Λ] [Module.Free Λ M] [Module.Finite Λ M]

theorem rankOne_ker_free (ψ : M →ₗ[Λ] Λ) (v : M) (hv : ψ v = 1) :
    Module.Free Λ (LinearMap.ker (ψ.smulRight v)) ∧
      Module.Finite Λ (LinearMap.ker (ψ.smulRight v)) ∧
      Module.finrank Λ (LinearMap.ker (ψ.smulRight v)) + 1 = Module.finrank Λ M := by
  let s : M →ₗ[Λ] LinearMap.ker (ψ.smulRight v) :=
    (LinearMap.fst _ _ _).comp (rankOneSplit ψ v hv).toLinearMap
  have hs : s.comp (LinearMap.ker (ψ.smulRight v)).subtype = LinearMap.id := by
    ext k
    have hk' : ψ k = 0 := by
      have h := congrArg ψ (show ψ k • v = 0 from k.2)
      rwa [map_smul, hv, smul_eq_mul, mul_one, map_zero] at h
    simp [s, rankOneSplit, hk']
  have hproj : Module.Projective Λ (LinearMap.ker (ψ.smulRight v)) :=
    Module.Projective.of_split _ _ hs
  have hfin : Module.Finite Λ (LinearMap.ker (ψ.smulRight v)) :=
    Module.Finite.of_surjective s fun k => ⟨k, by simpa using congrArg (fun f => f k) hs⟩
  have hfree : Module.Free Λ (LinearMap.ker (ψ.smulRight v)) := Module.free_of_flat_of_isLocalRing
  refine ⟨hfree, hfin, ?_⟩
  rw [(rankOneSplit ψ v hv).finrank_eq, Module.finrank_prod, Module.finrank_self]

end RankOne


section Induction

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

/-- A complex is **minimal** when its differentials vanish modulo the maximal ideal. -/
def IsMinimalCx (Q : CochainComplex (ModuleCat.{0} Λ) ℤ) : Prop :=
  ∀ (n : ℤ) (x : Q.X n), (Q.d n (n + 1)).hom x ∈
    (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ (Q.X (n + 1)))

theorem exists_unit_of_not_minimal (Q : CochainComplex (ModuleCat.{0} Λ) ℤ)
    (hfree : ∀ n, Module.Free Λ (Q.X n)) (hfin : ∀ n, Module.Finite Λ (Q.X n))
    (h : ¬ IsMinimalCx Q) :
    ∃ (n : ℤ) (x : Q.X n) (φ : Q.X (n + 1) →ₗ[Λ] Λ), IsUnit (φ ((Q.d n (n + 1)).hom x)) := by
  unfold IsMinimalCx at h
  simp only [not_forall] at h
  obtain ⟨n, x, hx⟩ := h
  let bs := Module.Free.chooseBasis Λ (Q.X (n + 1))
  by_contra hcon
  simp only [not_exists] at hcon
  apply hx
  rw [← bs.sum_repr ((Q.d n (n + 1)).hom x)]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  have := hcon n x (bs.coord j)
  rwa [Module.Basis.coord_apply, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at this

/-- The free ranks of `P` over the window `[a, b]`. -/
noncomputable def windowRank (a b : ℤ) (P : CochainComplex (ModuleCat.{0} Λ) ℤ) : ℕ :=
  ∑ n ∈ Finset.Icc a b, Module.finrank Λ (P.X n)

variable {P : CochainComplex (ModuleCat.{0} Λ) ℤ} {i : ℤ} {e : P.X i} {φ : P.X (i + 1) →ₗ[Λ] Λ}

theorem gauss_kerCx_X (hfree : ∀ n, Module.Free Λ (P.X n)) (hfin : ∀ n, Module.Finite Λ (P.X n))
    (hφ : φ ((P.d i (i + 1)).hom e) = 1) (n : ℤ) :
    Module.Free Λ ((kerCx P (gaussE P i e φ)).X n) ∧
      Module.Finite Λ ((kerCx P (gaussE P i e φ)).X n) ∧
      Module.finrank Λ ((kerCx P (gaussE P i e φ)).X n) ≤ Module.finrank Λ (P.X n) ∧
      (n = i → Module.finrank Λ ((kerCx P (gaussE P i e φ)).X n) < Module.finrank Λ (P.X n)) := by
  change Module.Free Λ (LinearMap.ker ((gaussE P i e φ).f n).hom) ∧
    Module.Finite Λ (LinearMap.ker ((gaussE P i e φ).f n).hom) ∧
    Module.finrank Λ (LinearMap.ker ((gaussE P i e φ).f n).hom) ≤ Module.finrank Λ (P.X n) ∧
    (n = i → Module.finrank Λ (LinearMap.ker ((gaussE P i e φ).f n).hom) <
      Module.finrank Λ (P.X n))
  rcases eq_or_ne n i with rfl | h1
  · have hE : ((gaussE P n e φ).f n).hom = (φ ∘ₗ (P.d n (n + 1)).hom).smulRight e :=
      LinearMap.ext fun x => gaussE_f_self P n e φ x
    rw [hE]
    obtain ⟨h1, h2, h3⟩ := rankOne_ker_free (φ ∘ₗ (P.d n (n + 1)).hom) e hφ
    exact ⟨h1, h2, by omega, fun _ => by omega⟩
  rcases eq_or_ne n (i + 1) with h2 | h2
  · subst h2
    have hE : ((gaussE P i e φ).f (i + 1)).hom = φ.smulRight ((P.d i (i + 1)).hom e) :=
      LinearMap.ext fun y => gaussE_f_succ P i e φ y
    rw [hE]
    obtain ⟨h1', h2', h3⟩ := rankOne_ker_free φ ((P.d i (i + 1)).hom e) hφ
    exact ⟨h1', h2', by omega, fun h => absurd h h1⟩
  · rw [gaussE_f_other P i e φ n h1 h2]
    have heq : LinearMap.ker (ModuleCat.Hom.hom (0 : P.X n ⟶ P.X n)) = ⊤ := by
      ext x
      simp
    rw [heq]
    let f : (⊤ : Submodule Λ (P.X n)) ≃ₗ[Λ] P.X n := LinearEquiv.ofTop ⊤ rfl
    exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm, f.finrank_eq.le,
      fun h => absurd h h1⟩

variable (Λ) in
/-- **Minimal models** (PROVED). A complex of finite free modules over a local ring, bounded in a
window `[a, b]`, is homotopy equivalent to a minimal one bounded in the same window. -/
theorem exists_minimal_homotopyEquiv (a b : ℤ) : ∀ (m : ℕ) (P : CochainComplex (ModuleCat.{0} Λ) ℤ),
    (∀ n, Module.Free Λ (P.X n)) → (∀ n, Module.Finite Λ (P.X n)) →
    (∀ n, (n < a ∨ b < n) → Subsingleton (P.X n)) → windowRank a b P = m →
    ∃ Q : CochainComplex (ModuleCat.{0} Λ) ℤ, (∀ n, Module.Free Λ (Q.X n)) ∧
      (∀ n, Module.Finite Λ (Q.X n)) ∧ (∀ n, (n < a ∨ b < n) → Subsingleton (Q.X n)) ∧
      IsMinimalCx Q ∧ Nonempty (HomotopyEquiv Q P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P hfree hfin hbdd hm
  by_cases hmin : IsMinimalCx P
  · exact ⟨P, hfree, hfin, hbdd, hmin, ⟨HomotopyEquiv.refl P⟩⟩
  obtain ⟨n, x, φ, hu⟩ := exists_unit_of_not_minimal P hfree hfin hmin
  have hn : a ≤ n ∧ n ≤ b := by
    by_contra hcon
    have : Subsingleton (P.X n) := hbdd n (by omega)
    rw [Subsingleton.elim x 0, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  set e : P.X n := ((hu.unit⁻¹ : Λˣ) : Λ) • x
  have hφ : φ ((P.d n (n + 1)).hom e) = 1 := by
    simp only [e, map_smul, smul_eq_mul]
    exact hu.unit.inv_mul
  have hX := gauss_kerCx_X hfree hfin hφ
  obtain ⟨Q', hQ'free, hQ'fin, hQ'bdd, hQ'min, ⟨hQ'⟩⟩ :=
    ih (windowRank a b (kerCx P (gaussE P n e φ)))
    (by
      rw [← hm]
      refine Finset.sum_lt_sum (fun k _ => (hX k).2.2.1) ⟨n, Finset.mem_Icc.2 hn, (hX n).2.2.2 rfl⟩)
    (kerCx P (gaussE P n e φ)) (fun k => (hX k).1) (fun k => (hX k).2.1)
    (fun k hk => by
      have := hbdd k hk
      change Subsingleton (LinearMap.ker ((gaussE P n e φ).f k).hom)
      exact ⟨fun y z => Subtype.ext (Subsingleton.elim y.1 z.1)⟩) rfl
  exact ⟨Q', hQ'free, hQ'fin, hQ'bdd, hQ'min,
    ⟨hQ'.trans (kerCxHomotopyEquiv (gaussE_idem hφ) (gaussEHomotopy P n e φ))⟩⟩

end Induction

end ZInQ.Manuscript.RC.Even.E5
