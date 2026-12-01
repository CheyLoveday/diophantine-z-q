import ZInQKernel.Contrib.OneProof.MsAppEPerfect.DiagRingLocal

/-!
# The tree's `PosLambdaPerfect`, proved from the perfection theorem

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426). The tree states the
perfection of the positive complex over `Λ` as `PosLambdaPerfect S T hcomm`
(`AppEK1/PositivePerfection.lean`): one bounded complex of finite free `Λ`-modules in degrees
`[0, 3]` whose specialization to every level and precision `(k, i)` is the differential of a
finite free model of `C⁺_{k,i}` over `(ℤ/2^i)[Γ_{k+2}]`. This file proves it, for a coefficient
tower `T` whose transitions have the coefficient-change shape (`TowerHyp`: surjective, kernel
`(ker ρ) • M`, flat finite terms), from the printed leaf `MilneADT_I_4_10_rat` — by the
manuscript's route:

* the diagonal `j ↦ (j+1, j+1)` is a `PosTower` over the local rings `(ℤ/2^{j+1})[Γ_{j+3}]`
  (`diagPosTower`), so `posTower_perfect` gives compatible minimal models there;
* `Λ` is the inverse limit along the diagonal (`lamDiag_exists`, `lamDiag_eq_zero`), so the
  compatible matrices come from one bounded complex over `Λ` (`exists_lift_matrices`);
* the models at the remaining `(k, i)` are the coefficient changes of a diagonal model, obtained
  by reduction of models along the level and precision maps (`descendRetract`): **derived
  coefficient change**.

Kinds: definitions and PROVED (from the printed leaf and the stated tower hypotheses).
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional Matrix
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex NumberField IsDedekindDomain

/-! ### Kernels of composite coefficient changes -/

section KerComp

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {ρ₁ : A →+* B} {ρ₂ : B →+* C}
  {M M' M'' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module B M']
  [AddCommGroup M''] [Module C M'']

/-- The kernel condition `ker f ⊆ (ker ρ) • M` is stable under composition. -/
theorem ker_comp_le (hρ₁ : Function.Surjective ρ₁) (f₁ : M →ₛₗ[ρ₁] M') (f₂ : M' →ₛₗ[ρ₂] M'')
    (hs₁ : Function.Surjective f₁)
    (hk₁ : ∀ m, f₁ m = 0 → m ∈ (RingHom.ker ρ₁) • (⊤ : Submodule A M))
    (hk₂ : ∀ m', f₂ m' = 0 → m' ∈ (RingHom.ker ρ₂) • (⊤ : Submodule B M'))
    (m : M) (hm : f₂ (f₁ m) = 0) : m ∈ (RingHom.ker (ρ₂.comp ρ₁)) • (⊤ : Submodule A M) := by
  have hle : RingHom.ker ρ₁ ≤ RingHom.ker (ρ₂.comp ρ₁) := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, ha, map_zero]
  have hlift : ∀ m' ∈ (RingHom.ker ρ₂) • (⊤ : Submodule B M'),
      ∃ m₀ ∈ (RingHom.ker (ρ₂.comp ρ₁)) • (⊤ : Submodule A M), f₁ m₀ = m' := by
    intro m' hm'
    refine Submodule.smul_induction_on hm' (fun r hr x _ => ?_) (fun x y hx hy => ?_)
    · obtain ⟨a, rfl⟩ := hρ₁ r
      obtain ⟨z, rfl⟩ := hs₁ x
      refine ⟨a • z, Submodule.smul_mem_smul ?_ Submodule.mem_top, map_smulₛₗ _ _ _⟩
      rw [RingHom.mem_ker, RingHom.comp_apply]
      exact hr
    · obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      exact ⟨x₀ + y₀, Submodule.add_mem _ hx₀ hy₀, map_add _ _ _⟩
  obtain ⟨m₀, hm₀, he⟩ := hlift _ (hk₂ _ hm)
  have hd : m - m₀ ∈ (RingHom.ker ρ₁) • (⊤ : Submodule A M) := hk₁ _ (by rw [map_sub, he, sub_self])
  have := Submodule.add_mem _ (Submodule.smul_mono_left hle hd) hm₀
  rwa [sub_add_cancel] at this

end KerComp

/-! ### The group-ring structure of a coefficient tower -/

section Tower

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (T : IwTower (GKS ℚ S))

attribute [local instance] towerModule

/-- The precision map, semilinear along `precRed` for the group-ring structures. -/
def precSL (k i : ℕ) : T.M k (i + 1) →ₛₗ[precRed k i] T.M k i where
  toFun := T.prec k i
  map_add' := map_add _
  map_smul' r m := LinearMap.congr_fun (T.prec_gam k i r) m

/-- The level map, semilinear along `levRed` for the group-ring structures. -/
def levSL (k i : ℕ) : T.M (k + 1) i →ₛₗ[levRed k i] T.M k i where
  toFun := T.lev k i
  map_add' := map_add _
  map_smul' r m := LinearMap.congr_fun (T.lev_gam k i r) m

theorem precRed_surjective' (k i : ℕ) : Function.Surjective (precRed k i) := by
  intro z
  obtain ⟨f, rfl⟩ := lamLevel_surjective k i z
  exact ⟨lamLevel k (i + 1) f, precRed_lamLevel k i f⟩

theorem levRed_surjective' (k i : ℕ) : Function.Surjective (levRed k i) := by
  intro z
  obtain ⟨f, rfl⟩ := lamLevel_surjective k i z
  exact ⟨lamLevel (k + 1) i f, levRed_lamLevel k i f⟩

theorem diagRed_surjective (j : ℕ) : Function.Surjective (diagRed j) := by
  intro z
  obtain ⟨f, rfl⟩ := lamLevel_surjective (j + 1) (j + 1) z
  exact ⟨lamLevel (j + 2) (j + 2) f, diagRed_lamLevel j f⟩

variable (hcomm : ∀ k i, @SMulCommClass (GKS ℚ S) (GRing k i) (T.M k i) _
  (towerModule T k i).toSMul)

/-- **Coefficient-change hypotheses on a tower** (the shape of `ℤ[Γ_n](χ) ⊗ E[2^i]`): the
diagonal terms are flat over `(ℤ/2^{j+1})[Γ_{j+3}]`, all terms are finite, and the precision and
level maps are surjective with kernel `(ker ρ) • M`. -/
structure TowerHyp : Prop where
  flat : ∀ j, Module.Flat (GRing (j + 1) (j + 1)) (T.M (j + 1) (j + 1))
  fin : ∀ k i, Finite (T.M k i)
  prec_surj : ∀ k i, Function.Surjective (T.prec k i)
  prec_ker : ∀ k i (m : T.M k (i + 1)), T.prec k i m = 0 →
    m ∈ (RingHom.ker (precRed k i)) • (⊤ : Submodule (GRing k (i + 1)) (T.M k (i + 1)))
  lev_surj : ∀ k i, Function.Surjective (T.lev k i)
  lev_ker : ∀ k i (m : T.M (k + 1) i), T.lev k i m = 0 →
    m ∈ (RingHom.ker (levRed k i)) • (⊤ : Submodule (GRing (k + 1) i) (T.M (k + 1) i))

instance diagRedCompTriple (j : ℕ) :
    RingHomCompTriple (levRed (j + 1) (j + 2)) (precRed (j + 1) (j + 1)) (diagRed j) := ⟨rfl⟩

/-- The diagonal transition `M_{j+2,j+2} → M_{j+1,j+1}` (level, then precision). -/
def diagSL (j : ℕ) : T.M (j + 2) (j + 2) →ₛₗ[diagRed j] T.M (j + 1) (j + 1) :=
  (precSL T (j + 1) (j + 1)).comp (levSL T (j + 1) (j + 2))

variable {T}

/-- **The diagonal of a tower is a `PosTower`** over the local rings `(ℤ/2^{j+1})[Γ_{j+3}]`. -/
def diagPosTower (H : TowerHyp T) : PosTower S where
  A j := GRing (j + 1) (j + 1)
  local_ j := gRingDiag_isLocalRing j
  nil := gRingDiag_nil
  two j := ⟨j + 1, two_pow_GRing (j + 1) (j + 1)⟩
  ρ := diagRed
  ρ_surj := diagRed_surjective
  M j := T.M (j + 1) (j + 1)
  mod j := towerModule T (j + 1) (j + 1)
  comm j := hcomm (j + 1) (j + 1)
  flat := H.flat
  fin j := H.fin (j + 1) (j + 1)
  π := diagSL T
  π_smul j g m := by
    change T.prec (j + 1) (j + 1) (T.lev (j + 1) (j + 2) (g • m)) =
      g • T.prec (j + 1) (j + 1) (T.lev (j + 1) (j + 2) m)
    rw [T.lev_smul, T.prec_smul]
  π_surj j := (H.prec_surj (j + 1) (j + 1)).comp (H.lev_surj (j + 1) (j + 2))
  π_ker j m hm := ker_comp_le (levRed_surjective' (j + 1) (j + 2)) (levSL T (j + 1) (j + 2))
    (precSL T (j + 1) (j + 1)) (H.lev_surj (j + 1) (j + 2)) (H.lev_ker (j + 1) (j + 2))
    (H.prec_ker (j + 1) (j + 1)) m hm

/-! ### Models at every level and precision -/

/-- The group-ring positive complex of `PosLambdaPerfect` at `(k, i)`. -/
abbrev posCxTower (k i : ℕ) : GCx (GRing k i) :=
  @posCx (GRing k i) _ S (T.M k i) _ (towerModule T k i) _ (hcomm k i) _ _ _ _

/-- The model condition of `PosLambdaPerfect` at `(k, i)` for ranks `r` and matrices `D`. -/
def ModelAt (r : ℤ → ℕ)
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda)
    (k i : ℕ) : Prop :=
  ∃ R : GradedModel (posCxTower hcomm k i), ∃ hr : R.rank = r, ∀ a b (h : a + 1 = b),
    (D a b h).map (lamRed k i) =
      Matrix.reindex (finCongr (congrFun hr b)) (finCongr (congrFun hr a)) (R.dC a b h)

theorem lamRed_eq (k i : ℕ) (f : ZInQ.Manuscript.RC.Uniform.Lambda) :
    lamRed k i f = lamLevel k i f :=
  lamCGR_apply f k i

variable {hcomm}

theorem modelAt_iff (r : ℤ → ℕ)
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda)
    (k i : ℕ) : ModelAt hcomm r D k i ↔ ∃ M : FixedModel (posCxTower hcomm k i) r,
      ∀ a b (h : a + 1 = b), (D a b h).map (lamLevel k i) = M.dC a b h := by
  constructor
  · rintro ⟨⟨rk, dC, sq, ret⟩, hr, h⟩
    change rk = r at hr
    subst hr
    refine ⟨⟨dC, sq, ret⟩, fun a b hab => Matrix.ext fun x y => ?_⟩
    have e := congrFun (congrFun (h a b hab) x) y
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, Fin.cast_eq_self, lamRed_eq] at e
    exact e
  · rintro ⟨M, hM⟩
    refine ⟨M.toGraded, rfl, fun a b hab => Matrix.ext fun x y => ?_⟩
    have e := congrFun (congrFun (hM a b hab) x) y
    simp only [Matrix.map_apply] at e
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, lamRed_eq]
    exact e

variable (H : TowerHyp T)

/-- The reduction of positive complexes along the level map. -/
def levTrans (k i : ℕ) : SLTrans (levRed k i) (posCxTower hcomm (k + 1) i) (posCxTower hcomm k i) where
  π n := posMapSL (levRed k i) (levSL T k i) (T.lev_smul k i) n
  comm a b h x := posMapSL_comm (levRed k i) (levSL T k i) (T.lev_smul k i) a b h x
  surj n := posMapSL_surjective (levRed k i) (levSL T k i) (T.lev_smul k i) (H.lev_surj k i) n
  ker n x hx := ker_posMapSL_le (levRed k i) (levSL T k i) (T.lev_smul k i) (H.lev_ker k i) n x hx

/-- The reduction of positive complexes along the precision map. -/
def precTrans (k i : ℕ) : SLTrans (precRed k i) (posCxTower hcomm k (i + 1)) (posCxTower hcomm k i) where
  π n := posMapSL (precRed k i) (precSL T k i) (T.prec_smul k i) n
  comm a b h x := posMapSL_comm (precRed k i) (precSL T k i) (T.prec_smul k i) a b h x
  surj n := posMapSL_surjective (precRed k i) (precSL T k i) (T.prec_smul k i) (H.prec_surj k i) n
  ker n x hx := ker_posMapSL_le (precRed k i) (precSL T k i) (T.prec_smul k i) (H.prec_ker k i) n x hx

include H in
/-- **Coefficient change along the level map** (reduction of a model is a model). -/
theorem modelAt_lev {r : ℤ → ℕ}
    {D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda}
    {k i : ℕ} (h : ModelAt hcomm r D (k + 1) i) : ModelAt hcomm r D k i := by
  rw [modelAt_iff] at h ⊢
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨_, map_dC_sq r M.dC M.dC_sq,
    descendRetract (levRed_surjective' k i) (levTrans H k i) M.retract⟩, fun a b hab => ?_⟩
  change (D a b hab).map (lamLevel k i) = (M.dC a b hab).map (levRed k i)
  rw [← hM, Matrix.map_map]
  congr 1
  funext f
  exact (levRed_lamLevel k i f).symm

include H in
/-- **Coefficient change along the precision map** (reduction of a model is a model). -/
theorem modelAt_prec {r : ℤ → ℕ}
    {D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda}
    {k i : ℕ} (h : ModelAt hcomm r D k (i + 1)) : ModelAt hcomm r D k i := by
  rw [modelAt_iff] at h ⊢
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨_, map_dC_sq r M.dC M.dC_sq,
    descendRetract (precRed_surjective' k i) (precTrans H k i) M.retract⟩, fun a b hab => ?_⟩
  change (D a b hab).map (lamLevel k i) = (M.dC a b hab).map (precRed k i)
  rw [← hM, Matrix.map_map]
  congr 1
  funext f
  exact (precRed_lamLevel k i f).symm

include H in
theorem modelAt_lev_iter {r : ℤ → ℕ}
    {D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda}
    (i : ℕ) : ∀ d k, ModelAt hcomm r D (k + d) i → ModelAt hcomm r D k i
  | 0, _, h => h
  | d + 1, k, h => modelAt_lev H (modelAt_lev_iter i d (k + 1) (by
      rw [show k + 1 + d = k + (d + 1) by omega]; exact h))

include H in
theorem modelAt_prec_iter {r : ℤ → ℕ}
    {D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda}
    (k : ℕ) : ∀ d i, ModelAt hcomm r D k (i + d) → ModelAt hcomm r D k i
  | 0, _, h => h
  | d + 1, i, h => modelAt_prec H (modelAt_prec_iter k d (i + 1) (by
      rw [show i + 1 + d = i + (d + 1) by omega]; exact h))

include H in
/-- **The tree's `PosLambdaPerfect`, proved** (tex 7386–7426): from the printed leaf
`MilneADT_I_4_10_rat` (inputs `hfin`, `hvan` at every level) and the coefficient-change hypotheses
on the tower. -/
theorem posLambdaPerfect_of_tate (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    PosLambdaPerfect S T hcomm := by
  obtain ⟨r, M, φ, hr, -, hD, -, -, -, -⟩ := posTower_perfect hT hS h2 (diagPosTower hcomm H)
  obtain ⟨D, -, hDred⟩ := exists_lift_matrices (A := fun j => GRing (j + 1) (j + 1))
    (ρ := diagRed) (fun j => lamLevel (j + 1) (j + 1)) lamDiag_eq_zero lamDiag_exists
    (fun n a b h => (M n).dC a b h) hD (fun n a b c hab hbc => (M n).dC_sq a b c hab hbc)
  have hdiag : ∀ j, ModelAt hcomm r D (j + 1) (j + 1) := fun j =>
    (modelAt_iff r D _ _).mpr ⟨M j, fun a b h => hDred j a b h⟩
  refine ⟨r, D, hr, fun k i => ?_⟩
  have h1 : ModelAt hcomm r D (k + (i + 1)) (k + i + 1) := hdiag (k + i)
  have h2' := modelAt_lev_iter H (k + i + 1) (i + 1) k h1
  rw [show k + i + 1 = i + (k + 1) by omega] at h2'
  exact modelAt_prec_iter H k (k + 1) i h2'

end Tower

end ZInQ.Contrib.MsAppEPerfect
