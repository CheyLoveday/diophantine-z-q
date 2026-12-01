import ZInQKernel.Contrib.OneProof.RC.Even.E5ElemCx
import ZInQKernel.Contrib.OneProof.RC.Even.E5Gauss
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Minimal resolutions (E5, generic algebra: step (A))

`exists_minimal_resolution` (PROVED): over a Noetherian local ring `R`, a cochain complex `K` of
`R`-modules with finitely generated cohomology vanishing above degree `N` receives a
quasi-isomorphism `P ⟶ K` from a complex `P` of finite free modules, zero above degree `N`, which
is minimal (`IsMinimalCx`: its differentials take values in `𝔪 • P`).

Construction, descending from degree `N + 1` (`resSt`, well-founded recursion): given the stage in
degree `n + 1` (rank, differential, map to `K`), the module
`Ē = {(z, y) ∈ Z^{n+1}(P) × K^n | f z = d y} / {(0, d w)}` is finitely generated (an extension of
`H^n(K)` by a submodule of `P^{n+1}`; `stepQ_finite`); `P^n` is free on a minimal set of generators
of `Ē` (`exists_minimal_generators`), with differential and map to `K` the two coordinates of the
chosen lifts. The terms live in the ambient module `ℕ → R` (`suppS r`, the image of `R^r`).

* `resSt_surj`, `resSt_inj`: surjectivity and injectivity on cohomology, degree by degree;
* `resSt_min`: minimality, from the minimality of the generators;
* `resCx`, `resMap`, `resMap_quasiIso`, `resCx_minimal`.

No local instances.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.E5

section MinGen

variable {R : Type} [CommRing R] [IsLocalRing R] {M : Type} [AddCommGroup M] [Module R M]

/-- **Minimal generators** (PROVED): a finite module over a local ring has a finite generating
family whose `R`-linear relations have all coefficients in the maximal ideal. -/
theorem exists_minimal_generators [Module.Finite R M] :
    ∃ (s : ℕ) (g : Fin s → M), Submodule.span R (Set.range g) = ⊤ ∧
      ∀ a : Fin s → R, ∑ i, a i • g i = 0 → ∀ i, a i ∈ IsLocalRing.maximalIdeal R := by
  let k := IsLocalRing.ResidueField R
  let b := Module.finBasis k (TensorProduct R k M)
  have hsurj : Function.Surjective (TensorProduct.mk R k M 1) :=
    TensorProduct.mk_surjective R M k IsLocalRing.residue_surjective
  choose g hg using fun i => hsurj (b i)
  refine ⟨_, g, IsLocalRing.span_eq_top_of_tmul_eq_basis g b hg, fun a ha i => ?_⟩
  have h1 : ∑ j, (algebraMap R k (a j)) • b j = 0 := by
    have := congrArg (TensorProduct.mk R k M 1) ha
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hg j, map_smul, algebraMap_smul]
  have h2 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 i
  rwa [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff] at h2

end MinGen

section Step

variable {R : Type} [CommRing R]

/-- Extension by zero `R^r → (ℕ → R)`. -/
def extZ (r : ℕ) : (Fin r → R) →ₗ[R] (ℕ → R) where
  toFun a i := if h : i < r then a ⟨i, h⟩ else 0
  map_add' a b := by
    ext i
    by_cases h : i < r <;> simp [h]
  map_smul' c a := by
    ext i
    by_cases h : i < r <;> simp [h]

theorem extZ_injective (r : ℕ) : Function.Injective (extZ (R := R) r) := by
  intro a b h
  ext ⟨i, hi⟩
  have := congrFun h i
  simpa [extZ, hi] using this

/-- The `r`-th free module of the resolution, inside the ambient module `ℕ → R`. -/
abbrev suppS (r : ℕ) : Submodule R (ℕ → R) := LinearMap.range (extZ r)

theorem suppS_fg (r : ℕ) : (suppS (R := R) r).FG := by
  rw [suppS, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

variable (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Pairs `(z, y)` with `z ∈ Z` and `fz z = d y`. -/
def stepE (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) :
    Submodule R ((ℕ → R) × K.X m) :=
  Z.comap (LinearMap.fst R _ _) ⊓
    LinearMap.ker (fz ∘ₗ LinearMap.fst R _ _ - (K.d m (m + 1)).hom ∘ₗ LinearMap.snd R _ _)

theorem mem_stepE {m : ℤ} {Z : Submodule R (ℕ → R)} {fz : (ℕ → R) →ₗ[R] K.X (m + 1)}
    (p : (ℕ → R) × K.X m) : p ∈ stepE K m Z fz ↔ p.1 ∈ Z ∧ fz p.1 = (K.d m (m + 1)).hom p.2 := by
  simp [stepE, sub_eq_zero]

/-- The boundaries `(0, d w)` inside `stepE`. -/
def stepB (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) :
    Submodule R (stepE K m Z fz) :=
  (LinearMap.range (LinearMap.inr R (ℕ → R) (K.X m) ∘ₗ (K.d (m - 1) m).hom)).comap
    (stepE K m Z fz).subtype

/-- `Ē = stepE / stepB`. -/
abbrev stepQ (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) : Type :=
  @HasQuotient.Quotient (stepE K m Z fz) (Submodule R (stepE K m Z fz)) Submodule.hasQuotient
    (stepB K m Z fz)

theorem stepB_le_ker (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) :
    stepB K m Z fz ≤ LinearMap.ker (LinearMap.fst R _ _ ∘ₗ (stepE K m Z fz).subtype) := by
  rintro ⟨p, hp⟩ ⟨w, hw⟩
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
  have := congrArg Prod.fst hw
  simpa using this.symm

/-- The first coordinate `Ē → ℕ →₀ R`. -/
def stepFst (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) :
    stepQ K m Z fz →ₗ[R] (ℕ → R) :=
  (stepB K m Z fz).liftQ _ (stepB_le_ker K m Z fz)

/-- The cohomology classes `[y] ↦ [(0, y)]`. -/
def stepH (m : ℤ) (Z : Submodule R (ℕ → R)) (fz : (ℕ → R) →ₗ[R] K.X (m + 1)) :
    (K.sc' (m - 1) m (m + 1)).moduleCatLeftHomologyData.H →ₗ[R] stepQ K m Z fz :=
  Submodule.liftQ _
    ((stepB K m Z fz).mkQ ∘ₗ LinearMap.codRestrict (stepE K m Z fz)
      (LinearMap.inr R (ℕ → R) (K.X m) ∘ₗ (LinearMap.ker (K.d m (m + 1)).hom).subtype)
      (fun y => by
        rw [mem_stepE]
        exact ⟨Z.zero_mem, by simp⟩))
    (by
      intro q hq
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hq
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩)

theorem stepQ_finite [IsNoetherianRing R] (m : ℤ) (Z : Submodule R (ℕ → R)) (hZ : Z.FG)
    (fz : (ℕ → R) →ₗ[R] K.X (m + 1))
    (hH : Module.Finite R (K.sc' (m - 1) m (m + 1)).moduleCatLeftHomologyData.H) :
    Module.Finite R (stepQ K m Z fz) := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (stepFst K m Z fz) ?_ ?_⟩
  · refine hZ.of_le ?_
    rintro _ ⟨q, -, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | H p => exact ((mem_stepE K p.1).1 p.2).1
  · rw [top_inf_eq]
    have h1 : LinearMap.ker (stepFst K m Z fz) ≤ LinearMap.range (stepH K m Z fz) := by
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H p =>
        obtain ⟨⟨z, y⟩, hp⟩ := p
        have hz : z = 0 := hq
        subst hz
        have hy : (K.d m (m + 1)).hom y = 0 := by
          have := ((mem_stepE K (0, y)).1 hp).2
          simp at this
          exact this.symm
        exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
    rw [LinearMap.range_eq_map] at h1
    exact (Module.Finite.fg_top.map (stepH K m Z fz)).of_le h1

variable [IsLocalRing R] [IsNoetherianRing R]

theorem exists_stepData (m : ℤ) (Z : Submodule R (ℕ → R)) (hZ : Z.FG)
    (fz : (ℕ → R) →ₗ[R] K.X (m + 1))
    (hH : Module.Finite R (K.sc' (m - 1) m (m + 1)).moduleCatLeftHomologyData.H) :
    ∃ (s : ℕ) (p : Fin s → stepE K m Z fz),
      Submodule.span R (Set.range fun i => (stepB K m Z fz).mkQ (p i)) = ⊤ ∧
      ∀ a : Fin s → R, ∑ i, a i • (stepB K m Z fz).mkQ (p i) = 0 →
        ∀ i, a i ∈ IsLocalRing.maximalIdeal R := by
  have := stepQ_finite K m Z hZ fz hH
  obtain ⟨s, g, hspan, hmin⟩ := exists_minimal_generators (R := R) (M := stepQ K m Z fz)
  choose p hp using fun i => Submodule.mkQ_surjective (stepB K m Z fz) (g i)
  refine ⟨s, p, ?_, ?_⟩
  · simpa only [hp] using hspan
  · simpa only [hp] using hmin

end Step

section Stages

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  (K : CochainComplex (ModuleCat.{0} R) ℤ)
  (hH : ∀ m : ℤ, Module.Finite R (K.sc' (m - 1) m (m + 1)).moduleCatLeftHomologyData.H)

/-- The data of the resolution in one degree: the rank, the differential (on the ambient module)
and the map to `K`. -/
structure Stage (n : ℤ) where
  r : ℕ
  d : (ℕ → R) →ₗ[R] (ℕ → R)
  f : (ℕ → R) →ₗ[R] K.X n

variable {K}

/-- The cycles of a stage. -/
def Stage.cyc {n : ℤ} (s : Stage K n) : Submodule R (ℕ → R) := suppS s.r ⊓ LinearMap.ker s.d

omit [IsLocalRing R] in
theorem Stage.cyc_fg {n : ℤ} (s : Stage K n) : s.cyc.FG :=
  (suppS_fg s.r).of_le inf_le_left

/-- The linear map `(ℕ → R) → M`, `v ↦ ∑_{i < s} v i • w i`. -/
def sumMap {M : Type} [AddCommGroup M] [Module R M] (s : ℕ) (w : Fin s → M) :
    (ℕ → R) →ₗ[R] M :=
  ∑ i : Fin s, (LinearMap.proj (R := R) (φ := fun _ : ℕ => R) (i : ℕ)).smulRight (w i)

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem sumMap_apply {M : Type} [AddCommGroup M] [Module R M] (s : ℕ) (w : Fin s → M)
    (v : ℕ → R) : sumMap s w v = ∑ i : Fin s, v i • w i := by
  simp [sumMap]

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem sumMap_extZ {M : Type} [AddCommGroup M] [Module R M] (s : ℕ) (w : Fin s → M)
    (a : Fin s → R) : sumMap s w (extZ s a) = ∑ i : Fin s, a i • w i := by
  simp [sumMap, extZ]

variable (K) in
/-- The data chosen in one step. -/
noncomputable def stepChoice (m : ℤ) (s : Stage K (m + 1)) :
    Σ' (r : ℕ) (p : Fin r → stepE K m s.cyc s.f),
      Submodule.span R (Set.range fun i => (stepB K m s.cyc s.f).mkQ (p i)) = ⊤ ∧
      ∀ a : Fin r → R, ∑ i, a i • (stepB K m s.cyc s.f).mkQ (p i) = 0 →
        ∀ i, a i ∈ IsLocalRing.maximalIdeal R :=
  let h := exists_stepData K m s.cyc s.cyc_fg s.f (hH m)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- One step of the resolution. -/
noncomputable def step (m : ℤ) (s : Stage K (m + 1)) : Stage K m where
  r := (stepChoice K hH m s).1
  d := sumMap _ fun i => ((stepChoice K hH m s).2.1 i).1.1
  f := sumMap _ fun i => ((stepChoice K hH m s).2.1 i).1.2

theorem step_decomp (m : ℤ) (t : Stage K (m + 1)) (q : (ℕ → R) × K.X m)
    (hq : q ∈ stepE K m t.cyc t.f) :
    ∃ (c : Fin (step hH m t).r → R) (w : K.X (m - 1)),
      q = ∑ i, c i • (((stepChoice K hH m t).2.1 i : stepE K m t.cyc t.f) : (ℕ → R) × K.X m) +
        (0, (K.d (m - 1) m).hom w) := by
  have hspan := (stepChoice K hH m t).2.2.1
  have hmem : (stepB K m t.cyc t.f).mkQ ⟨q, hq⟩ ∈
      Submodule.span R (Set.range fun i => (stepB K m t.cyc t.f).mkQ
        ((stepChoice K hH m t).2.1 i)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  have h0 : (stepB K m t.cyc t.f).mkQ
      (⟨q, hq⟩ - ∑ i, c i • (stepChoice K hH m t).2.1 i) = 0 := by
    rw [map_sub, map_sum, ← hc]
    simp
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨w, hw⟩ := h0
  refine ⟨c, w, ?_⟩
  have hw' := hw
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sub,
    Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← sub_eq_iff_eq_add']
  exact hw'.symm

theorem step_min (m : ℤ) (t : Stage K (m + 1)) (c : Fin (step hH m t).r → R) (w : K.X (m - 1))
    (h : ∑ i, c i • (((stepChoice K hH m t).2.1 i : stepE K m t.cyc t.f) : (ℕ → R) × K.X m) =
      (0, (K.d (m - 1) m).hom w)) :
    ∀ i, c i ∈ IsLocalRing.maximalIdeal R := by
  apply (stepChoice K hH m t).2.2.2
  have hmem : ∑ i, c i • (stepChoice K hH m t).2.1 i ∈ stepB K m t.cyc t.f := by
    refine ⟨w, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sum,
      Submodule.coe_smul]
    rw [h]
    rfl
  have h1 := (Submodule.Quotient.mk_eq_zero (stepB K m t.cyc t.f)).2 hmem
  have h2 : (stepB K m t.cyc t.f).mkQ (∑ i, c i • (stepChoice K hH m t).2.1 i) =
      ∑ i, c i • (stepB K m t.cyc t.f).mkQ ((stepChoice K hH m t).2.1 i) := by
    simp [map_sum]
  exact h2.symm.trans h1

variable (N : ℤ)

/-- **The minimal resolution**, degree by degree (descending from `N + 1`). -/
noncomputable def resSt (n : ℤ) : Stage K n :=
  if _h : N < n then ⟨0, 0, 0⟩ else step hH n (resSt (n + 1))
termination_by (N + 1 - n).toNat
decreasing_by omega

theorem resSt_of_lt {n : ℤ} (h : N < n) : resSt hH N n = ⟨0, 0, 0⟩ := by
  rw [resSt]
  simp [h]

theorem resSt_of_le {n : ℤ} (h : n ≤ N) : resSt hH N n = step hH n (resSt hH N (n + 1)) := by
  rw [resSt]
  simp [show ¬ N < n by omega]

theorem step_d_extZ (m : ℤ) (s : Stage K (m + 1)) (a : Fin (step hH m s).r → R) :
    (step hH m s).d (extZ _ a) = ∑ i, a i • ((stepChoice K hH m s).2.1 i).1.1 :=
  sumMap_extZ _ _ a

theorem step_f_extZ (m : ℤ) (s : Stage K (m + 1)) (a : Fin (step hH m s).r → R) :
    (step hH m s).f (extZ _ a) = ∑ i, a i • ((stepChoice K hH m s).2.1 i).1.2 :=
  sumMap_extZ _ _ a

theorem step_mem (m : ℤ) (s : Stage K (m + 1)) (i : Fin (step hH m s).r) :
    ((stepChoice K hH m s).2.1 i).1.1 ∈ s.cyc ∧
      s.f ((stepChoice K hH m s).2.1 i).1.1 =
        (K.d m (m + 1)).hom ((stepChoice K hH m s).2.1 i).1.2 :=
  (mem_stepE K _).1 ((stepChoice K hH m s).2.1 i).2

/-- The differential maps a stage into the cycles of the next one. -/
theorem resSt_d_mem (n : ℤ) {x : ℕ → R} (hx : x ∈ suppS (resSt hH N n).r) :
    (resSt hH N n).d x ∈ (resSt hH N (n + 1)).cyc := by
  by_cases h : N < n
  · rw [resSt_of_lt hH N h]
    exact Submodule.zero_mem _
  · rw [resSt_of_le hH N (not_lt.1 h)] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    rw [step_d_extZ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (step_mem hH n _ i).1

/-- The maps to `K` commute with the differentials. -/
theorem resSt_f_d (n : ℤ) {x : ℕ → R} (hx : x ∈ suppS (resSt hH N n).r) :
    (resSt hH N (n + 1)).f ((resSt hH N n).d x) = (K.d n (n + 1)).hom ((resSt hH N n).f x) := by
  by_cases h : N < n
  · rw [resSt_of_lt hH N h]
    simp
  · rw [resSt_of_le hH N (not_lt.1 h)] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    rw [step_d_extZ, step_f_extZ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, (step_mem hH n _ i).2]

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem extZ_zero_eq (a : Fin 0 → R) : extZ 0 a = 0 := by
  ext i
  simp [extZ]

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem eq_zero_of_mem_suppS_zero {x : ℕ → R} (hx : x ∈ suppS (R := R) 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  exact extZ_zero_eq a

theorem step_pair_sum (m : ℤ) (t : Stage K (m + 1)) (c : Fin (step hH m t).r → R) :
    ∑ i, c i • (((stepChoice K hH m t).2.1 i : stepE K m t.cyc t.f) : (ℕ → R) × K.X m) =
      ((step hH m t).d (extZ _ c), (step hH m t).f (extZ _ c)) := by
  rw [step_d_extZ, step_f_extZ]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem step_cycle_min (m : ℤ) (t : Stage K (m + 1)) (c : Fin (step hH m t).r → R)
    (hd : (step hH m t).d (extZ _ c) = 0) (w : K.X (m - 1))
    (hf : (step hH m t).f (extZ _ c) = (K.d (m - 1) m).hom w) :
    ∀ i, c i ∈ IsLocalRing.maximalIdeal R :=
  step_min hH m t c w (by rw [step_pair_sum, hd, hf])

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Transport of a boundary to an equal predecessor index. -/
theorem d_xIsoOfEq (i j n : ℤ) (h : i = j) (w : K.X i) :
    (K.d j n).hom ((K.XIsoOfEq h).hom w) = (K.d i n).hom w := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d]

/-- The terms of the resolution. -/
abbrev resX (n : ℤ) : ModuleCat.{0} R := ModuleCat.of R (suppS (R := R) (resSt hH N n).r)

/-- The differentials of the resolution. -/
def resD (n : ℤ) : resX hH N n ⟶ resX hH N (n + 1) :=
  ModuleCat.ofHom ((resSt hH N n).d.restrict fun _ hx =>
    (Submodule.mem_inf.1 (resSt_d_mem hH N n hx)).1)

theorem resD_apply (n : ℤ) (x : suppS (R := R) (resSt hH N n).r) :
    (((resD hH N n).hom x : suppS (R := R) (resSt hH N (n + 1)).r) : ℕ → R) =
      (resSt hH N n).d x := rfl

theorem resD_comp (n : ℤ) : resD hH N n ≫ resD hH N (n + 1) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
  exact (Submodule.mem_inf.1 (resSt_d_mem hH N n x.2)).2

/-- **The resolution** `P`, a complex of finite free modules. -/
noncomputable abbrev resCx : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (resX hH N) (resD hH N) (resD_comp hH N)

theorem resCx_d (n : ℤ) : (resCx hH N).d n (n + 1) = resD hH N n :=
  CochainComplex.of_d (resX hH N) (resD hH N) n

/-- **The comparison map** `P ⟶ K`. -/
noncomputable def resMap : resCx hH N ⟶ K where
  f n := ModuleCat.ofHom ((resSt hH N n).f ∘ₗ (suppS _).subtype)
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    rw [resCx_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : suppS (R := R) (resSt hH N i).r) => ?_)
    change (K.d i (i + 1)).hom ((resSt hH N i).f x) =
      (resSt hH N (i + 1)).f ((resSt hH N i).d x)
    rw [resSt_f_d hH N i x.2]

variable {N}

/-- Surjectivity on cohomology, on the stages. -/
theorem resSt_surj (hN : ∀ i, N < i → Subsingleton (K.homology i)) (n : ℤ) (y : K.X n)
    (hy : (K.d n (n + 1)).hom y = 0) :
    ∃ x ∈ suppS (R := R) (resSt hH N n).r, (resSt hH N n).d x = 0 ∧
      ∃ w : K.X (n - 1), (resSt hH N n).f x - y = (K.d (n - 1) n).hom w := by
  by_cases h : N < n
  · obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton K (n - 1) n (n + 1) (by omega) rfl
      (hN n h) y hy
    refine ⟨0, Submodule.zero_mem _, map_zero _, -w, ?_⟩
    rw [map_zero, zero_sub, map_neg, hw]
  · rw [resSt_of_le hH N (not_lt.1 h)]
    obtain ⟨c, w, hcw⟩ := step_decomp hH n (resSt hH N (n + 1)) (0, y)
      ((mem_stepE K _).2 ⟨Submodule.zero_mem _, by simp [hy]⟩)
    rw [step_pair_sum] at hcw
    refine ⟨extZ _ c, ⟨c, rfl⟩, ?_, -w, ?_⟩
    · have := congrArg Prod.fst hcw
      simp at this
      exact this.symm
    · have := congrArg Prod.snd hcw
      simp at this
      rw [map_neg, this]
      abel

/-- Injectivity on cohomology, on the stages. -/
theorem resSt_inj (n : ℤ) (x : ℕ → R) (hx : x ∈ suppS (R := R) (resSt hH N (n + 1)).r)
    (hd : (resSt hH N (n + 1)).d x = 0) (w : K.X n)
    (hw : (resSt hH N (n + 1)).f x = (K.d n (n + 1)).hom w) :
    ∃ v ∈ suppS (R := R) (resSt hH N n).r, (resSt hH N n).d v = x := by
  by_cases h : N < n + 1
  · rw [resSt_of_lt hH N h] at hx
    rw [eq_zero_of_mem_suppS_zero hx]
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · rw [resSt_of_le hH N (by omega : n ≤ N)]
    obtain ⟨c, w', hcw⟩ := step_decomp hH n (resSt hH N (n + 1)) (x, w)
      ((mem_stepE K _).2 ⟨⟨hx, hd⟩, hw⟩)
    rw [step_pair_sum] at hcw
    refine ⟨extZ _ c, ⟨c, rfl⟩, ?_⟩
    have := congrArg Prod.fst hcw
    simp at this
    exact this.symm

/-- Minimality, on the stages. -/
theorem resSt_min (n : ℤ) (x : ℕ → R) (hx : x ∈ suppS (R := R) (resSt hH N n).r) :
    ∃ c : Fin (resSt hH N (n + 1)).r → R, (∀ i, c i ∈ IsLocalRing.maximalIdeal R) ∧
      (resSt hH N n).d x = extZ _ c := by
  by_cases h : N < n
  · rw [resSt_of_lt hH N h]
    exact ⟨0, fun _ => Submodule.zero_mem _, by simp [map_zero]⟩
  rw [resSt_of_le hH N (not_lt.1 h)] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  have hz := resSt_d_mem hH N n (x := extZ _ a) (by
    rw [resSt_of_le hH N (not_lt.1 h)]
    exact ⟨a, rfl⟩)
  rw [resSt_of_le hH N (not_lt.1 h)] at hz
  obtain ⟨⟨c, hc⟩, hdz⟩ := Submodule.mem_inf.1 hz
  refine ⟨c, ?_, hc.symm⟩
  have hfz : (resSt hH N (n + 1)).f (extZ _ c) =
      (K.d n (n + 1)).hom ((step hH n (resSt hH N (n + 1))).f (extZ _ a)) := by
    rw [hc, step_d_extZ, step_f_extZ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, (step_mem hH n _ i).2]
  rw [← hc] at hdz
  by_cases h' : N < n + 1
  · intro i
    have h0 : (resSt hH N (n + 1)).r = 0 := by rw [resSt_of_lt hH N h']
    exact absurd i.2 (by omega)
  have key : ∀ s : Stage K (n + 1), s = step hH (n + 1) (resSt hH N (n + 1 + 1)) →
      ∀ c : Fin s.r → R, s.d (extZ _ c) = 0 → ∀ w : K.X n,
        s.f (extZ _ c) = (K.d n (n + 1)).hom w → ∀ i, c i ∈ IsLocalRing.maximalIdeal R := by
    rintro s rfl c hd w hw
    exact step_cycle_min hH (n + 1) _ c hd ((K.XIsoOfEq (by omega : n = n + 1 - 1)).hom w)
      (by rw [d_xIsoOfEq, hw])
  exact key _ (resSt_of_le hH N (by omega)) c hdz _ hfz

variable (N)

theorem resMap_quasiIso (hN : ∀ i, N < i → Subsingleton (K.homology i)) :
    QuasiIso (resMap hH N) := by
  have key : ∀ m : ℤ, QuasiIsoAt (resMap hH N) (m + 1) := by
    intro m
    refine quasiIsoAt_of_elem' _ m (m + 1) (m + 1 + 1) rfl rfl ?_ ?_
    · intro y hy
      obtain ⟨x, hx, hd, w, hw⟩ := resSt_surj hH hN (m + 1) y hy
      refine ⟨⟨x, hx⟩, ?_, (K.XIsoOfEq (by omega : m + 1 - 1 = m)).hom w, ?_⟩
      · rw [resCx_d]
        exact Subtype.ext hd
      · change (resSt hH N (m + 1)).f x - y = _
        rw [d_xIsoOfEq, hw]
    · intro x hx ⟨w, hw⟩
      rw [resCx_d] at hx
      obtain ⟨v, hv, hdv⟩ := resSt_inj hH m x.1 x.2 (congrArg Subtype.val hx) w hw
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [resCx_d]
      exact Subtype.ext hdv
  refine ⟨fun n => ?_⟩
  have := key (n - 1)
  rwa [sub_add_cancel] at this

theorem resCx_free (n : ℤ) : Module.Free R ((resCx hH N).X n) :=
  Module.Free.of_equiv (LinearEquiv.ofInjective (extZ _) (extZ_injective _))

theorem resCx_finite (n : ℤ) : Module.Finite R ((resCx hH N).X n) :=
  Module.Finite.equiv (LinearEquiv.ofInjective (extZ _) (extZ_injective _))

theorem resCx_subsingleton {n : ℤ} (h : N < n) : Subsingleton ((resCx hH N).X n) := by
  change Subsingleton (suppS (R := R) (resSt hH N n).r)
  rw [resSt_of_lt hH N h]
  exact ⟨fun a b => Subtype.ext ((eq_zero_of_mem_suppS_zero a.2).trans
    (eq_zero_of_mem_suppS_zero b.2).symm)⟩

theorem resCx_minimal : IsMinimalCx (resCx hH N) := by
  intro n x
  obtain ⟨c, hc, hdx⟩ := resSt_min hH n x.1 x.2
  rw [resCx_d]
  have he : (resD hH N n).hom x =
      ∑ i, c i • (⟨extZ _ (Pi.single i 1), ⟨_, rfl⟩⟩ : suppS (R := R) (resSt hH N (n + 1)).r) := by
    apply Subtype.ext
    rw [resD_apply, hdx, Submodule.coe_sum]
    simp only [Submodule.coe_smul, ← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i) Submodule.mem_top

end Stages


section Main

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **Minimal resolutions** (PROVED). Over a Noetherian local ring, a cochain complex `K` with
finitely generated cohomology, vanishing in degrees above `N`, receives a quasi-isomorphism from a
minimal complex of finite free modules vanishing in degrees above `N`. -/
theorem exists_minimal_resolution (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hfin : ∀ i, Module.Finite R (K.homology i)) (N : ℤ)
    (hN : ∀ i, N < i → Subsingleton (K.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{0} R) ℤ) (f : P ⟶ K), (∀ i, Module.Free R (P.X i)) ∧
      (∀ i, Module.Finite R (P.X i)) ∧ (∀ i, N < i → Subsingleton (P.X i)) ∧
      IsMinimalCx P ∧ QuasiIso f := by
  have hH : ∀ m : ℤ, Module.Finite R (K.sc' (m - 1) m (m + 1)).moduleCatLeftHomologyData.H :=
    fun m => Module.Finite.equiv (homologyIsoH K (m - 1) m (m + 1) (by omega) rfl).toLinearEquiv
  exact ⟨resCx hH N, resMap hH N, resCx_free hH N, resCx_finite hH N,
    fun i hi => resCx_subsingleton hH N hi, resCx_minimal hH N, resMap_quasiIso hH N hN⟩

end Main

end ZInQ.Manuscript.RC.Even.E5
