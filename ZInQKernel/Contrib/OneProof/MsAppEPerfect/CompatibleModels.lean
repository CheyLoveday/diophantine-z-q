import ZInQKernel.Contrib.OneProof.MsAppEPerfect.ModelDescent
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.MinimalModel
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.LimitComparison

/-!
# Compatible minimal models along a tower of Artin coefficient rings, and the limit model

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426):

> Minimal models at successive quotients are related by invertible matrices … Lifting these
> matrices and comparison homotopies makes the models compatible. … At successive finite
> coefficient quotients, reduction of a minimal finite free model is a minimal model of the reduced
> cochains. Two such models are homotopy equivalent; reducing a homotopy inverse modulo the maximal
> ideal shows that the comparison is degreewise invertible. Lift these invertible matrices to the
> next quotient and change bases. The model differentials then reduce to the preceding
> differentials exactly. The comparison maps to the original cochains agree after reduction up to
> chain homotopy. Since reduction of continuous cochains is termwise surjective, lift that homotopy
> and adjust the upper comparison by its boundary. The comparison maps are now exactly compatible
> and remain quasi-isomorphisms. … The inverse-limit comparison is therefore a quasi-isomorphism
> from the bounded finite free limit model to the continuous coefficient complex.

Setting: local rings `A n` with nilpotent maximal ideals and surjections `ρ n : A (n+1) → A n`;
complexes `X n` of flat `A n`-modules with finite residual cohomology; coefficient-change
transitions `T n : X (n+1) → X n` (`SLTrans`: semilinear, termwise surjective, kernel
`(ker ρ) • X`). This file proves, following the manuscript step by step:

* `perturbHom` — the comparison `i + dK + Kd` adjusted by the boundary of a homotopy;
* `exists_lift_semilinear` — lifting a homotopy through a termwise surjection from a free term;
* `Stage` and `exists_next_stage` — the inductive step: a minimal model of `X (n+1)` (with the
  fixed ranks), whose differential matrices reduce exactly to those of level `n`, and a comparison
  quasi-isomorphism reducing exactly to the comparison of level `n`;
* `exists_compatible_models` — **compatible minimal models**: ranks `r`, differential matrices
  `D n` with `(D (n+1)).map (ρ n) = D n`, graded models with these matrices (actual inclusion,
  projection, contraction), comparison chain maps `φ n` that are quasi-isomorphisms and satisfy
  `T n ∘ φ (n+1) = φ n ∘ (reduction)` exactly;
* `limit_model_isQIso` — **the inverse-limit comparison is a quasi-isomorphism** on compatible
  sequences (`invlim_isQIso`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional Matrix

/-! ### Perturbing a chain map by the boundary of a homotopy -/

section Perturb

variable {S : Type} [CommRing S] {P X : GCx S}

theorem dK_congr (K : ∀ a b : ℤ, b + 1 = a → P.X a →ₗ[S] X.X b) {a b b' c : ℤ} (hb : b = b')
    (h1 : b + 1 = a) (h1' : b' + 1 = a) (h : b + 1 = c) (h' : b' + 1 = c) (x : P.X a) :
    X.d b c h (K a b h1 x) = X.d b' c h' (K a b' h1' x) := by
  subst hb
  rfl

/-- **The comparison adjusted by the boundary of `K`**: `φ = i + dK + Kd`. -/
def perturbHom (i : GHom P X) (K : ∀ a b : ℤ, b + 1 = a → P.X a →ₗ[S] X.X b) : GHom P X where
  f a b h := by
    subst h
    exact i.f a a rfl + X.d (a - 1) a (by omega) ∘ₗ K a (a - 1) (by omega) +
      K (a + 1) a rfl ∘ₗ P.d a (a + 1) rfl
  comm := by
    intro a a₁ b b₁ hab h₁ h₂ hb v
    subst hab hb h₁
    show i.f (a + 1) (a + 1) rfl (P.d a (a + 1) h₂ v) +
        X.d (a + 1 - 1) (a + 1) (by omega) (K (a + 1) (a + 1 - 1) (by omega) (P.d a (a + 1) h₂ v)) +
        K (a + 1 + 1) (a + 1) rfl (P.d (a + 1) (a + 1 + 1) rfl (P.d a (a + 1) h₂ v)) =
      X.d a (a + 1) h₂ (i.f a a rfl v + X.d (a - 1) a (by omega) (K a (a - 1) (by omega) v) +
        K (a + 1) a rfl (P.d a (a + 1) rfl v))
    rw [dK_congr K (b' := a) (by omega) (by omega) rfl (by omega) h₂, P.d_d, map_zero, add_zero, map_add, map_add, X.d_d, add_zero,
      i.comm a (a + 1) a (a + 1) rfl h₂ h₂ rfl v]

theorem perturbHom_apply (i : GHom P X) (K : ∀ a b : ℤ, b + 1 = a → P.X a →ₗ[S] X.X b) (n : ℤ)
    (v : P.X n) : (perturbHom i K).f n n rfl v = i.f n n rfl v +
      X.d (n - 1) n (by omega) (K n (n - 1) (by omega) v) + K (n + 1) n rfl (P.d n (n + 1) rfl v) :=
  rfl

theorem perturbHom_isQIso (R : GRetract X P) (K : ∀ a b : ℤ, b + 1 = a → P.X a →ₗ[S] X.X b) :
    IsQIso (perturbHom R.i K) :=
  isQIso_of_retract R _ K (fun n v => perturbHom_apply R.i K n v)

end Perturb

/-! ### Lifting a semilinear map from a free module through a surjection -/

section LiftHom

variable {A B : Type} [CommRing A] [CommRing B] {ρ : A →+* B}

/-- **Lifting a homotopy** (tex 7406–7408, "lift that homotopy"): a `ρ`-semilinear map from
`A^m` into `Z` lifts through every surjective `ρ`-semilinear `π : Y → Z` to an `A`-linear map. -/
theorem exists_lift_semilinear {Y Z : Type*} [AddCommGroup Y] [Module A Y] [AddCommGroup Z]
    [Module B Z] (π : Y →ₛₗ[ρ] Z) (hπ : Function.Surjective π) {m : ℕ}
    (f : (Fin m → A) →ₛₗ[ρ] Z) : ∃ F : (Fin m → A) →ₗ[A] Y, ∀ v, π (F v) = f v := by
  let y : Fin m → Y := fun j => Function.surjInv hπ (f (fun l => if j = l then 1 else 0))
  let F : (Fin m → A) →ₗ[A] Y :=
    { toFun := fun v => ∑ j, v j • y j
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨F, fun v => ?_⟩
  change π (∑ j, v j • y j) = f v
  conv_rhs => rw [pi_eq_sum_univ v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, map_smulₛₗ, Function.surjInv_eq hπ]

end LiftHom

/-! ### Reduction preserves minimality -/

section Minimal

variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] {ρ : A →+* B}
  (hρ : Function.Surjective ρ)

include hρ in
theorem map_mem_maximalIdeal {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) :
    ρ a ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  exact fun hu => ha (isUnit_of_map_isUnit hρ hu)

theorem mem_maximalIdeal_of_map {a : A} (ha : ρ a ∈ IsLocalRing.maximalIdeal B) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  exact fun hu => ha (hu.map ρ)

end Minimal

/-! ### The inductive step -/

section Tower

variable {A : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, IsLocalRing (A n)]
  {ρ : ∀ n, A (n + 1) →+* A n} (hρ : ∀ n, Function.Surjective (ρ n))
  {X : ∀ n, GCx (A n)} (T : ∀ n, SLTrans (ρ n) (X (n + 1)) (X n))

/-- **A stage of the construction** at level `n`: a minimal model of `X n` with the prescribed
ranks `r`, and the homotopy `K` adjusting its inclusion to the comparison map. -/
structure Stage (X : ∀ n, GCx (A n)) (r : ℤ → ℕ) (n : ℕ) where
  /-- The model. -/
  M : FixedModel (X n) r
  /-- Minimality: model differential entries in the maximal ideal. -/
  min : ∀ (a b : ℤ) (h : a + 1 = b) i j, M.dC a b h i j ∈ IsLocalRing.maximalIdeal (A n)
  /-- The adjusting homotopy. -/
  K : ∀ a b : ℤ, b + 1 = a → (Fin (r a) → A n) →ₗ[A n] (X n).X b

/-- The comparison map of a stage, `i + dK + Kd`. -/
abbrev Stage.phi {r : ℤ → ℕ} {n : ℕ} (s : Stage X r n) : GHom s.M.modelCx (X n) :=
  perturbHom s.M.retract.i s.K

theorem Stage.phi_isQIso {r : ℤ → ℕ} {n : ℕ} (s : Stage X r n) : IsQIso s.phi :=
  perturbHom_isQIso s.M.retract s.K

theorem ghom_comm {S : Type} [CommRing S] {P Q : GCx S} (φ : GHom P Q) (a b : ℤ) (h : a + 1 = b)
    (x : P.X a) : φ.f b b rfl (P.d a b h x) = Q.d a b h (φ.f a a rfl x) :=
  φ.comm a b a b rfl h h rfl x

include hρ in
/-- **The inductive step** (tex 7392–7409). Given a stage at level `n` and a minimal model of
`X (n+1)` (provided by `exists_gradedModel_minimal`), there is a stage at level `n+1` whose model
differentials reduce exactly to those of level `n` and whose comparison map reduces exactly to the
comparison map of level `n`. -/
theorem exists_next_stage {r : ℤ → ℕ} {n : ℕ} (s : Stage X r n) (Q : GradedModel (X (n + 1)))
    (hQ : GradedModel.IsMinimal Q) :
    ∃ s' : Stage X r (n + 1),
      (∀ a b (h : a + 1 = b), (s'.M.dC a b h).map (ρ n) = s.M.dC a b h) ∧
      ∀ a (v : Fin (r a) → A (n + 1)),
        (T n).π a (s'.phi.f a a rfl v) = s.phi.f a a rfl (vecRed (ρ := ρ n) (r a) v) := by
  -- the reduction of the upper model is a model of `X n` (tex 7392–7395)
  let Qd : GRetract (X n) (matCx Q.rank (fun a b h => (Q.dC a b h).map (ρ n))
      (map_dC_sq Q.rank Q.dC Q.dC_sq)) := descendRetract (hρ n) (T n) Q.retract
  let Q' : GradedModel (X n) := ⟨Q.rank, _, _, Qd⟩
  have hQ' : GradedModel.IsMinimal Q' := fun a b h i j =>
    map_mem_maximalIdeal (hρ n) (hQ a b h i j)
  let R : GradedModel (X n) := s.M.toGraded
  have hR : GradedModel.IsMinimal R := s.min
  -- the comparison `p ∘ i` between the two minimal models of `X n` is invertible (tex 7399–7402)
  let g : ∀ a, (Fin (Q.rank a) → A n) ≃ₗ[A n] (Fin (r a) → A n) := fun a =>
    LinearEquiv.ofBijective _ (minimal_comparison_bijective Q' R hQ' hR a)
  have hg : ∀ a w, g a w = s.M.retract.p.f a a rfl (Qd.i.f a a rfl w) := fun a w => rfl
  -- `g` is a chain map
  have hgd : ∀ a b (h : a + 1 = b) (w : Fin (Q.rank a) → A n),
      g b ((Q.dC a b h).map (ρ n) *ᵥ w) = s.M.dC a b h *ᵥ g a w := by
    intro a b h w
    rw [hg, hg]
    have e1 := ghom_comm Qd.i a b h w
    have e2 := ghom_comm s.M.retract.p a b h (Qd.i.f a a rfl w)
    erw [e1, e2]
    rfl
  have hgd' : ∀ a b (h : a + 1 = b) (u : Fin (r a) → A n),
      (Q.dC a b h).map (ρ n) *ᵥ (g a).symm u = (g b).symm (s.M.dC a b h *ᵥ u) := by
    intro a b h u
    apply (g b).injective
    rw [LinearEquiv.apply_symm_apply, hgd, LinearEquiv.apply_symm_apply]
  -- lift the invertible matrices (tex 7402–7403)
  have hlift := fun a => exists_lift_linearEquiv (hρ n) (g a)
  choose e he using hlift
  have he' : ∀ a v, vecRed (ρ := ρ n) (Q.rank a) ((e a).symm v) =
      (g a).symm (vecRed (ρ := ρ n) (r a) v) := by
    intro a v
    apply (g a).injective
    rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  -- change bases (tex 7403)
  let M' : FixedModel (X (n + 1)) r := modelConj Q e
  have hD : ∀ a b (h : a + 1 = b), (M'.dC a b h).map (ρ n) = s.M.dC a b h := by
    intro a b h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    obtain ⟨w, rfl⟩ := vecRed_surjective (hρ n) (r a) u
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← vecRed_mulVec]
    change vecRed (r b) (conjMat e Q.dC a b h *ᵥ w) = _
    rw [conjMat_mulVec, he, vecRed_mulVec, he', hgd', LinearEquiv.apply_symm_apply]
  have hmin' : ∀ (a b : ℤ) (h : a + 1 = b) i j,
      M'.dC a b h i j ∈ IsLocalRing.maximalIdeal (A (n + 1)) := by
    intro a b h i j
    apply mem_maximalIdeal_of_map (ρ := ρ n)
    have := s.min a b h i j
    rwa [← hD a b h] at this
  -- the comparison homotopy at level `n` (tex 7404–7406)
  let Hd : ∀ a b : ℤ, b + 1 = a → (Fin (r a) → A n) →ₗ[A n] (X n).X b := fun a b h =>
    s.M.retract.h a b h ∘ₗ Qd.i.f a a rfl ∘ₗ (g a).symm.toLinearMap - s.K a b h
  -- lift it (tex 7406–7408)
  have hHlift : ∀ a b (h : b + 1 = a), ∃ F : (Fin (r a) → A (n + 1)) →ₗ[A (n + 1)] (X (n + 1)).X b,
      ∀ v, (T n).π b (F v) = Hd a b h (vecRed (ρ := ρ n) (r a) v) := fun a b h =>
    exists_lift_semilinear ((T n).π b) ((T n).surj b)
      ((Hd a b h).comp (vecRed (ρ := ρ n) (r a)))
  choose F hF using hHlift
  refine ⟨⟨M', hmin', fun a b h => -F a b h⟩, hD, fun a v => ?_⟩
  -- the adjusted comparison is exactly compatible (tex 7408–7409)
  set u := vecRed (ρ := ρ n) (r a) v with hu
  change (T n).π a (Q.retract.i.f a a rfl ((e a).symm v) +
      (X (n + 1)).d (a - 1) a (by omega) (-F a (a - 1) (by omega) v) +
      -F (a + 1) a rfl (M'.dC a (a + 1) rfl *ᵥ v)) =
    s.M.retract.i.f a a rfl u + (X n).d (a - 1) a (by omega) (s.K a (a - 1) (by omega) u) +
      s.K (a + 1) a rfl (s.M.dC a (a + 1) rfl *ᵥ u)
  simp only [map_add, map_neg]
  erw [(T n).comm, hF, hF, vecRed_mulVec, hD, ← descendRetract_i_apply (hρ n) (T n) Q.retract, he']
  rw [← hu]
  -- expand `Qd.i (g⁻¹ u)` by the contraction of level `n`
  have hhom := s.M.retract.homotopy a (Qd.i.f a a rfl ((g a).symm u))
  have hpi : s.M.retract.p.f a a rfl (Qd.i.f a a rfl ((g a).symm u)) = u := by
    rw [← hg, LinearEquiv.apply_symm_apply]
  rw [hpi] at hhom
  have hdi : (X n).d a (a + 1) rfl (Qd.i.f a a rfl ((g a).symm u)) =
      Qd.i.f (a + 1) (a + 1) rfl ((g (a + 1)).symm (s.M.dC a (a + 1) rfl *ᵥ u)) := by
    rw [← hgd']
    exact (ghom_comm Qd.i a (a + 1) rfl _).symm
  rw [hdi] at hhom
  simp only [Hd, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  change (Qd.i.f a a rfl ((g a).symm u)) + _ + _ = _
  linear_combination (norm := module) hhom

end Tower

/-! ### Compatible minimal models -/

section Compatible

variable {A : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, IsLocalRing (A n)]
  {ρ : ∀ n, A (n + 1) →+* A n} (hρ : ∀ n, Function.Surjective (ρ n))
  {X : ∀ n, GCx (A n)} (T : ∀ n, SLTrans (ρ n) (X (n + 1)) (X n))
  (hnil : ∀ n, IsNilpotent (IsLocalRing.maximalIdeal (A n)))
  (hflat : ∀ n a, Module.Flat (A n) ((X n).X a))
  (hfin : ∀ n a, Module.Finite (IsLocalRing.ResidueField (A n)) (residualCohomologyAt (X n) a))

include hnil hflat hfin in
theorem exists_minimal_model (n : ℕ) : ∃ Q : GradedModel (X n), GradedModel.IsMinimal Q ∧
    ∀ a, Q.rank a = Module.finrank (IsLocalRing.ResidueField (A n)) (residualCohomologyAt (X n) a) :=
  haveI := hflat n
  exists_gradedModel_minimal (hnil n) (X n) (hfin n)

/-- The initial model and its ranks. -/
def initialModel : GradedModel (X 0) :=
  Classical.choose (exists_minimal_model hnil hflat hfin 0)

/-- The ranks of the compatible models: the residual dimensions at the bottom level. -/
def towerRank : ℤ → ℕ := (initialModel hnil hflat hfin).rank

/-- The initial stage. -/
def initialStage : Stage X (towerRank hnil hflat hfin) 0 where
  M := GradedModel.toFixed (initialModel hnil hflat hfin)
  min := (Classical.choose_spec (exists_minimal_model hnil hflat hfin 0)).1
  K := fun _ _ _ => 0

/-- The stages, constructed recursively by `exists_next_stage`. -/
def stage : ∀ n, Stage X (towerRank hnil hflat hfin) n
  | 0 => initialStage hnil hflat hfin
  | n + 1 => Classical.choose (exists_next_stage hρ T (stage n)
      (Classical.choose (exists_minimal_model hnil hflat hfin (n + 1)))
      (Classical.choose_spec (exists_minimal_model hnil hflat hfin (n + 1))).1)

theorem stage_succ_spec (n : ℕ) :
    (∀ a b (h : a + 1 = b), ((stage hρ T hnil hflat hfin (n + 1)).M.dC a b h).map (ρ n) =
      (stage hρ T hnil hflat hfin n).M.dC a b h) ∧
    ∀ a (v : Fin (towerRank hnil hflat hfin a) → A (n + 1)),
      (T n).π a ((stage hρ T hnil hflat hfin (n + 1)).phi.f a a rfl v) =
        (stage hρ T hnil hflat hfin n).phi.f a a rfl (vecRed (ρ := ρ n) _ v) :=
  Classical.choose_spec (exists_next_stage hρ T (stage hρ T hnil hflat hfin n)
    (Classical.choose (exists_minimal_model hnil hflat hfin (n + 1)))
    (Classical.choose_spec (exists_minimal_model hnil hflat hfin (n + 1))).1)

include hρ T hnil hflat hfin in
/-- **Compatible minimal finite free models** (tex 7386–7409): common ranks `r` equal to the
residual dimensions at the bottom level; at every level a minimal graded model of `X n` with
differential matrices `D n` (actual inclusion, projection and contraction); the matrices reduce
exactly, `(D (n+1)).map (ρ n) = D n`; comparison chain maps `φ n : (A n)^r → X n` that are
quasi-isomorphisms, homotopic to the model inclusions, and exactly compatible with the
reductions. -/
theorem exists_compatible_models :
    ∃ (r : ℤ → ℕ) (M : ∀ n, FixedModel (X n) r) (φ : ∀ n, GHom (M n).modelCx (X n)),
      (∀ a, r a = Module.finrank (IsLocalRing.ResidueField (A 0)) (residualCohomologyAt (X 0) a)) ∧
      (∀ n (a b : ℤ) (h : a + 1 = b) i j,
        (M n).dC a b h i j ∈ IsLocalRing.maximalIdeal (A n)) ∧
      (∀ n a b (h : a + 1 = b), ((M (n + 1)).dC a b h).map (ρ n) = (M n).dC a b h) ∧
      (∀ n, IsQIso (φ n)) ∧
      (∀ n, ∃ K : ∀ a b : ℤ, b + 1 = a → (Fin (r a) → A n) →ₗ[A n] (X n).X b,
        φ n = perturbHom (M n).retract.i K) ∧
      ∀ n a (v : Fin (r a) → A (n + 1)),
        (T n).π a ((φ (n + 1)).f a a rfl v) = (φ n).f a a rfl (vecRed (ρ := ρ n) (r a) v) :=
  ⟨towerRank hnil hflat hfin, fun n => (stage hρ T hnil hflat hfin n).M,
    fun n => (stage hρ T hnil hflat hfin n).phi,
    (Classical.choose_spec (exists_minimal_model hnil hflat hfin 0)).2,
    fun n => (stage hρ T hnil hflat hfin n).min,
    fun n => (stage_succ_spec hρ T hnil hflat hfin n).1,
    fun n => (stage hρ T hnil hflat hfin n).phi_isQIso,
    fun n => ⟨(stage hρ T hnil hflat hfin n).K, rfl⟩,
    fun n => (stage_succ_spec hρ T hnil hflat hfin n).2⟩

end Compatible

/-! ### The inverse limit of the compatible models -/

section Limit

variable {A : ℕ → Type} [∀ n, CommRing (A n)]
  {ρ : ∀ n, A (n + 1) →+* A n} (hρ : ∀ n, Function.Surjective (ρ n))
  {X : ∀ n, GCx (A n)} (T : ∀ n, SLTrans (ρ n) (X (n + 1)) (X n)) {r : ℤ → ℕ}
  (M : ∀ n, FixedModel (X n) r) (φ : ∀ n, GHom (M n).modelCx (X n))
  (hD : ∀ n a b (h : a + 1 = b), ((M (n + 1)).dC a b h).map (ρ n) = (M n).dC a b h)

/-- The reduction of model complexes along `ρ n`, as a chain map of abelian groups. -/
def modelRedInt (n : ℕ) : GHom (M (n + 1)).modelCx.toInt (M n).modelCx.toInt where
  f a b h := by
    subst h
    exact (vecRed (ρ := ρ n) (r a)).toAddMonoidHom.toIntLinearMap
  comm := by
    intro a a₁ b b₁ hab h₁ h₂ hb v
    subst hab hb
    show vecRed (ρ := ρ n) (r a₁) ((M (n + 1)).dC a a₁ h₁ *ᵥ v) = (M n).dC a a₁ h₂ *ᵥ
      vecRed (ρ := ρ n) (r a) v
    erw [vecRed_mulVec, hD]

/-- The transition `X (n+1) → X n`, as a chain map of abelian groups. -/
def transInt (n : ℕ) : GHom (X (n + 1)).toInt (X n).toInt where
  f a b h := by
    subst h
    exact ((T n).π a).toAddMonoidHom.toIntLinearMap
  comm := by
    intro a a₁ b b₁ hab h₁ h₂ hb v
    subst hab hb
    exact (T n).comm a a₁ h₁ v

include hρ hD in
/-- **The inverse-limit comparison is a quasi-isomorphism** (tex 7411–7424): on compatible
sequences, the limit model `lim_n (A n)^r` (with the compatible differentials `D n`) maps
quasi-isomorphically to `lim_n X n`. -/
theorem limit_model_isQIso (hq : ∀ n, IsQIso (φ n))
    (hc : ∀ n a (v : Fin (r a) → A (n + 1)),
      (T n).π a ((φ (n + 1)).f a a rfl v) = (φ n).f a a rfl (vecRed (ρ := ρ n) (r a) v)) :
    (∀ (i : ℤ) (x : ∀ n, (X n).X i), (∀ n, (T n).π i (x (n + 1)) = x n) →
      (∀ n, (X n).d i (i + 1) rfl (x n) = 0) →
      ∃ (v : ∀ n, Fin (r i) → A n) (y : ∀ n, (X n).X (i - 1)),
        (∀ n, vecRed (ρ := ρ n) (r i) (v (n + 1)) = v n) ∧
        (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) ∧
        (∀ n, (T n).π (i - 1) (y (n + 1)) = y n) ∧
        ∀ n, x n = (φ n).f i i rfl (v n) + (X n).d (i - 1) i (by omega) (y n)) ∧
    (∀ (i : ℤ) (v : ∀ n, Fin (r i) → A n) (y : ∀ n, (X n).X (i - 1)),
      (∀ n, vecRed (ρ := ρ n) (r i) (v (n + 1)) = v n) →
      (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) →
      (∀ n, (T n).π (i - 1) (y (n + 1)) = y n) →
      (∀ n, (φ n).f i i rfl (v n) = (X n).d (i - 1) i (by omega) (y n)) →
      ∃ w : ∀ n, Fin (r (i - 1)) → A n, (∀ n, vecRed (ρ := ρ n) (r (i - 1)) (w (n + 1)) = w n) ∧
        ∀ n, (M n).dC (i - 1) i (by omega) *ᵥ w n = v n) :=
  invlim_isQIso (fun n => (M n).modelCx.toInt) (fun n => (X n).toInt) (fun n => (φ n).toInt)
    (modelRedInt M hD) (transInt T)
    (fun n i => vecRed_surjective (hρ n) (r i)) (fun n i => (T n).surj i) hc
    (fun n => (hq n).toInt)

end Limit

end ZInQ.Contrib.MsAppEPerfect
