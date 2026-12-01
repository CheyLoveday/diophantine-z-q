import ZInQKernel.Contrib.OneProof.MsAppEPerfect.CompatibleModels
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.PositiveCoefChange
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.TateLeaves

/-!
# Perfection of the positive complex along a coefficient tower, with derived coefficient change

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426). The positive complex `C⁺`
(the fiber of the global cochains to the real cochains, real degree zero retained) of a tower of
finite coefficient modules over Artin local coefficient rings has compatible finite free models,
bounded in degrees `[0, 3]`, whose inverse limit maps quasi-isomorphically to the limit complex;
the models at the finite levels are the coefficient changes of one another ("This also identifies
its derived coefficient changes with the finite-quotient constructions", tex 7424–7426).

* `subquotientEquiv` — isomorphic three-term complexes have isomorphic middle cohomology.
* `residualPosEquiv` — **`C⁺ ⊗ k ≅ C⁺(M ⊗ k)` on cohomology**: the residual cohomology of
  `C⁺_A(M)` is the cohomology of `C⁺_k(M ⧸ 𝔪M)` (from `posCxQuotEquiv`).
* `posCx_hfin`, `posCx_hvan` — **the inputs `hfin`, `hvan` of `posCx_gradedModel` from Tate's
  theorems**: for finite `M` of `2`-power order, from `MilneADT_I_4_10_rat` (printed leaf).
* `PosTower` — a tower of coefficient modules `M n` over local rings `A n` (nilpotent maximal
  ideals, surjections `ρ n`), flat and finite, with surjective semilinear transitions of kernel
  `(ker ρ) • M` — the shape of `(ℤ/2^i)[Γ_n × G](χ) ⊗ E[2^i]` along the diagonal.
* `posTower_perfect` — **the perfection theorem**: ranks `r` vanishing outside `[0, 3]`, compatible
  minimal models of the `C⁺_n` with matrices `D n`, `(D (n+1)).map (ρ n) = D n`, exactly compatible
  comparison quasi-isomorphisms, and the inverse-limit quasi-isomorphism.
* `exists_lift_matrices` — compatible matrices over the `A n` come from one matrix over any ring
  that maps isomorphically onto the inverse limit, with `D² = 0` preserved (used for `Λ[G]`).

Kinds: definitions and PROVED, from the printed leaf `MilneADT_I_4_10_rat`.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional Matrix
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex NumberField IsDedekindDomain
open scoped TensorProduct ZInQ.Contrib.MsAppEPerfect

/-! ### Isomorphic three-term complexes have isomorphic cohomology -/

section Subquotient

variable {R : Type*} [Ring R] {V W Z V' W' Z' : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup Z] [Module R Z] [AddCommGroup V'] [Module R V']
  [AddCommGroup W'] [Module R W'] [AddCommGroup Z'] [Module R Z']

/-- **Isomorphic three-term complexes have isomorphic cohomology** `ker g / im f`. -/
def subquotientEquiv (f : V →ₗ[R] W) (g : W →ₗ[R] Z) (f' : V' →ₗ[R] W') (g' : W' →ₗ[R] Z')
    (e0 : V ≃ₗ[R] V') (e1 : W ≃ₗ[R] W') (e2 : Z ≃ₗ[R] Z') (h1 : ∀ x, e1 (f x) = f' (e0 x))
    (h2 : ∀ x, e2 (g x) = g' (e1 x)) : subquotientOf f g ≃ₗ[R] subquotientOf f' g' :=
  let eK : LinearMap.ker g ≃ₗ[R] LinearMap.ker g' :=
    e1.ofSubmodules _ _ (by
      ext y
      simp only [Submodule.mem_map_equiv, LinearMap.mem_ker]
      constructor
      · intro hy
        have := h2 (e1.symm y)
        rw [hy, map_zero, LinearEquiv.apply_symm_apply] at this
        exact this.symm
      · intro hy
        have := h2 (e1.symm y)
        rw [LinearEquiv.apply_symm_apply, hy] at this
        exact e2.injective (this.trans (map_zero _).symm))
  Submodule.Quotient.equiv _ _ eK (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e0 x, ?_⟩
      rw [← h1, hx]
      change e1 (e1.symm y) = y
      exact LinearEquiv.apply_symm_apply _ _
    · rintro ⟨x, hx⟩
      refine ⟨e0.symm x, ?_⟩
      apply e1.injective
      rw [h1, LinearEquiv.apply_symm_apply, hx]
      change y = e1 (e1.symm y)
      exact (LinearEquiv.apply_symm_apply _ _).symm)

end Subquotient

/-! ### `C⁺ ⊗ k ≅ C⁺(M ⊗ k)` on cohomology, and `hfin`, `hvan` -/

section Residual

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {A : Type} [CommRing A] [IsLocalRing A]
  (M : Type) [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]

/-- `M ⧸ 𝔪M` as a module over the residue field. -/
abbrev residueModuleQuot : Module (IsLocalRing.ResidueField A)
    (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) :=
  inferInstanceAs (Module (A ⧸ IsLocalRing.maximalIdeal A) _)

attribute [local instance] residueModuleQuot

/-- The Galois action on `M ⧸ 𝔪M` commutes with the residue field. -/
abbrev residueCommQuot : SMulCommClass (GKS ℚ S) (IsLocalRing.ResidueField A)
    (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) :=
  inferInstanceAs (SMulCommClass (GKS ℚ S) (A ⧸ IsLocalRing.maximalIdeal A) _)

attribute [local instance] residueCommQuot

/-- **The residual cohomology of `C⁺_A(M)` is the cohomology of `C⁺_k(M ⧸ 𝔪M)`**
(`C⁺ ⊗ k ≅ C⁺(M ⊗ k)`, the identification behind `hfin`, `hvan`; tex 7386–7391). -/
def residualPosEquiv (n : ℤ) :
    residualCohomologyAt (posCx A S M) n ≃ₗ[IsLocalRing.ResidueField A]
      cohAt (posCx (IsLocalRing.ResidueField A) S
        (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M))) n :=
  subquotientEquiv _ _ _ _ (posCxQuotEquiv (S := S) (M := M) (IsLocalRing.maximalIdeal A) (n - 1))
    (posCxQuotEquiv (S := S) (M := M) (IsLocalRing.maximalIdeal A) n)
    (posCxQuotEquiv (S := S) (M := M) (IsLocalRing.maximalIdeal A) (n + 1))
    (fun x => posCxQuotEquiv_comm (S := S) (M := M) (IsLocalRing.maximalIdeal A) _ _ _ x)
    (fun x => posCxQuotEquiv_comm (S := S) (M := M) (IsLocalRing.maximalIdeal A) _ _ _ x)

omit [DistribMulAction (GKS ℚ S) M] [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M] in
theorem quot_two_pow_smul {e : ℕ} (he : (2 : A) ^ e = 0)
    (x : M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) : (2 ^ e : ℕ) • x = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, Nat.cast_ofNat, he,
    zero_smul, Submodule.Quotient.mk_zero]

/-- **`hfin` from Tate's finiteness theorem** (printed leaf `MilneADT_I_4_10_rat` (a)): the
residual cohomology of `C⁺_A(M)` is finite in every degree, for finite `M` of `2`-power order. -/
theorem posCx_hfin (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) [Finite M] {e : ℕ}
    (he : (2 : A) ^ e = 0) (n : ℤ) :
    Module.Finite (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n) := by
  have : Finite (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have := posCx_cohAt_finite (IsLocalRing.ResidueField A) (S := S)
    (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) hT hS h2
    (quot_two_pow_smul M he) n
  have : Finite (residualCohomologyAt (posCx A S M) n) :=
    Finite.of_equiv _ (residualPosEquiv M n).symm.toEquiv
  exact Module.Finite.of_finite

/-- **`hvan` from Tate's comparison theorem** (printed leaf `MilneADT_I_4_10_rat` (c)): the
residual cohomology of `C⁺_A(M)` vanishes above degree three. -/
theorem posCx_hvan (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) [Finite M] {e : ℕ}
    (he : (2 : A) ^ e = 0) (n : ℤ) (hn : 3 < n) :
    Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n) = 0 := by
  have : Finite (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have := posCx_cohAt_subsingleton (IsLocalRing.ResidueField A) (S := S)
    (M ⧸ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M)) hT hS h2
    (quot_two_pow_smul M he) n hn
  have : Subsingleton (residualCohomologyAt (posCx A S M) n) :=
    (residualPosEquiv M n).toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- **The finite free model at a finite level** (`posCx_gradedModel`) **with its inputs discharged
from Tate's theorems** (printed leaf). -/
theorem posCx_gradedModel_of_tate (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) [Finite M] {e : ℕ}
    (he : (2 : A) ^ e = 0) (hnil : IsNilpotent (IsLocalRing.maximalIdeal A)) [Module.Flat A M] :
    ∃ R : GradedModel (posCx A S M), (∀ n, R.rank n =
      Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n)) ∧
      ∀ n, n < 0 ∨ 3 < n → R.rank n = 0 :=
  posCx_gradedModel hnil S M (posCx_hfin M hT hS h2 he) (posCx_hvan M hT hS h2 he)

end Residual

/-! ### Towers of coefficient modules and the perfection theorem -/

/-- **A tower of finite coefficient modules over Artin local rings** for the positive complex:
local rings `A n` with nilpotent maximal ideals in which `2` is nilpotent, surjections
`ρ n : A (n+1) → A n`; flat finite discrete `A n[G_{ℚ,S}]`-modules `M n`; surjective
`ρ n`-semilinear equivariant transitions `M (n+1) → M n` with kernel `(ker ρ n) • M (n+1)` (i.e.
`M n = A n ⊗ M (n+1)`). -/
structure PosTower (S : Set (HeightOneSpectrum (𝓞 ℚ))) where
  /-- The coefficient rings. -/
  A : ℕ → Type
  [ring : ∀ n, CommRing (A n)]
  [local_ : ∀ n, IsLocalRing (A n)]
  nil : ∀ n, IsNilpotent (IsLocalRing.maximalIdeal (A n))
  two : ∀ n, ∃ e : ℕ, (2 : A n) ^ e = 0
  /-- The reductions. -/
  ρ : ∀ n, A (n + 1) →+* A n
  ρ_surj : ∀ n, Function.Surjective (ρ n)
  /-- The coefficient modules. -/
  M : ℕ → Type
  [acg : ∀ n, AddCommGroup (M n)]
  [mod : ∀ n, Module (A n) (M n)]
  [dma : ∀ n, DistribMulAction (GKS ℚ S) (M n)]
  [comm : ∀ n, SMulCommClass (GKS ℚ S) (A n) (M n)]
  [top : ∀ n, TopologicalSpace (M n)]
  [disc : ∀ n, DiscreteTopology (M n)]
  [cadd : ∀ n, ContinuousAdd (M n)]
  [csmul : ∀ n, ContinuousSMul (GKS ℚ S) (M n)]
  [flat : ∀ n, Module.Flat (A n) (M n)]
  [fin : ∀ n, Finite (M n)]
  /-- The transitions. -/
  π : ∀ n, M (n + 1) →ₛₗ[ρ n] M n
  π_smul : ∀ n (g : GKS ℚ S) (m : M (n + 1)), π n (g • m) = g • π n m
  π_surj : ∀ n, Function.Surjective (π n)
  π_ker : ∀ n (m : M (n + 1)), π n m = 0 → m ∈ (RingHom.ker (ρ n)) • (⊤ : Submodule (A (n + 1)) (M (n + 1)))

attribute [instance] PosTower.ring PosTower.local_ PosTower.acg PosTower.mod PosTower.dma
  PosTower.comm PosTower.top PosTower.disc PosTower.cadd PosTower.csmul PosTower.flat PosTower.fin

namespace PosTower

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (P : PosTower S)

/-- The positive complexes `C⁺_n = C⁺_{A n}(M n)`. -/
abbrev X (n : ℕ) : GCx (P.A n) := posCx (P.A n) S (P.M n)

/-- The reductions `C⁺_{n+1} → C⁺_n` (termwise surjective, kernel `(ker ρ) • C⁺`). -/
def trans (n : ℕ) : SLTrans (P.ρ n) (P.X (n + 1)) (P.X n) where
  π a := posMapSL (P.ρ n) (P.π n) (P.π_smul n) a
  comm a b h x := posMapSL_comm (P.ρ n) (P.π n) (P.π_smul n) a b h x
  surj a := posMapSL_surjective (P.ρ n) (P.π n) (P.π_smul n) (P.π_surj n) a
  ker a x hx := ker_posMapSL_le (P.ρ n) (P.π n) (P.π_smul n) (P.π_ker n) a x hx

theorem flat_X (n : ℕ) (a : ℤ) : Module.Flat (P.A n) ((P.X n).X a) :=
  flat_posCx_X (P.nil n) S (P.M n) a

theorem hfin (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) (n : ℕ) (a : ℤ) :
    Module.Finite (IsLocalRing.ResidueField (P.A n)) (residualCohomologyAt (P.X n) a) :=
  posCx_hfin (P.M n) hT hS h2 (P.two n).choose_spec a

theorem hvan (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) (n : ℕ) (a : ℤ)
    (ha : 3 < a) :
    Module.finrank (IsLocalRing.ResidueField (P.A n)) (residualCohomologyAt (P.X n) a) = 0 :=
  posCx_hvan (P.M n) hT hS h2 (P.two n).choose_spec a ha

theorem residual_neg (n : ℕ) (a : ℤ) (ha : a < 0) :
    Module.finrank (IsLocalRing.ResidueField (P.A n)) (residualCohomologyAt (P.X n) a) = 0 := by
  have := subsingleton_posCx_X (A := P.A n) S (P.M n) ha
  have : Subsingleton (IsLocalRing.ResidueField (P.A n) ⊗[P.A n] (P.X n).X a) := ⟨fun y z => by
    obtain ⟨x, rfl⟩ := exists_residual_lift y
    obtain ⟨x', rfl⟩ := exists_residual_lift z
    rw [Subsingleton.elim x x']⟩
  have : Subsingleton (residualCohomologyAt (P.X n) a) := by
    unfold residualCohomologyAt subquotientOf
    infer_instance
  exact Module.finrank_zero_of_subsingleton

end PosTower

/-- **Perfection of the positive complex with derived coefficient change** (tex 7386–7426, the
statement of Proposition `ex:app-even-scalar`: "It has a compatible finite free model under the
coefficient changes used here"), as data on a `PosTower`: ranks `r` vanishing outside `[0, 3]`;
at every level a minimal graded finite free model of `C⁺_n` (actual inclusion, projection,
contraction) with differential matrices `D n`; the coefficient change of the level-`(n+1)` model
is the level-`n` model, `(D (n+1)).map (ρ n) = D n`; comparison chain maps `φ n` that are
quasi-isomorphisms and exactly compatible with the reductions; and the inverse limit of the models
maps quasi-isomorphically to the inverse limit of the `C⁺_n`. -/
def PosTowerPerfect {S : Set (HeightOneSpectrum (𝓞 ℚ))} (P : PosTower S) : Prop :=
  ∃ (r : ℤ → ℕ) (M : ∀ n, FixedModel (P.X n) r) (φ : ∀ n, GHom (M n).modelCx (P.X n)),
    (∀ a, a < 0 ∨ 3 < a → r a = 0) ∧
    (∀ n (a b : ℤ) (h : a + 1 = b) i j, (M n).dC a b h i j ∈ IsLocalRing.maximalIdeal (P.A n)) ∧
    (∀ n a b (h : a + 1 = b), ((M (n + 1)).dC a b h).map (P.ρ n) = (M n).dC a b h) ∧
    (∀ n, IsQIso (φ n)) ∧
    (∀ n a (v : Fin (r a) → P.A (n + 1)),
      (P.trans n).π a ((φ (n + 1)).f a a rfl v) = (φ n).f a a rfl (vecRed (ρ := P.ρ n) (r a) v)) ∧
    (∀ (i : ℤ) (x : ∀ n, (P.X n).X i), (∀ n, (P.trans n).π i (x (n + 1)) = x n) →
      (∀ n, (P.X n).d i (i + 1) rfl (x n) = 0) →
      ∃ (v : ∀ n, Fin (r i) → P.A n) (y : ∀ n, (P.X n).X (i - 1)),
        (∀ n, vecRed (ρ := P.ρ n) (r i) (v (n + 1)) = v n) ∧
        (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) ∧
        (∀ n, (P.trans n).π (i - 1) (y (n + 1)) = y n) ∧
        ∀ n, x n = (φ n).f i i rfl (v n) + (P.X n).d (i - 1) i (by omega) (y n)) ∧
    (∀ (i : ℤ) (v : ∀ n, Fin (r i) → P.A n) (y : ∀ n, (P.X n).X (i - 1)),
      (∀ n, vecRed (ρ := P.ρ n) (r i) (v (n + 1)) = v n) →
      (∀ n, (M n).dC i (i + 1) rfl *ᵥ v n = 0) →
      (∀ n, (P.trans n).π (i - 1) (y (n + 1)) = y n) →
      (∀ n, (φ n).f i i rfl (v n) = (P.X n).d (i - 1) i (by omega) (y n)) →
      ∃ w : ∀ n, Fin (r (i - 1)) → P.A n,
        (∀ n, vecRed (ρ := P.ρ n) (r (i - 1)) (w (n + 1)) = w n) ∧
        ∀ n, (M n).dC (i - 1) i (by omega) *ᵥ w n = v n)

/-- **The perfection theorem** (tex 7386–7426), from Tate's theorems (printed leaf
`MilneADT_I_4_10_rat`, for the inputs `hfin`, `hvan` at each level). -/
theorem posTower_perfect {S : Set (HeightOneSpectrum (𝓞 ℚ))} (hT : MilneADT_I_4_10_rat)
    (hS : S.Finite) (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S)
    (P : PosTower S) : PosTowerPerfect P := by
  obtain ⟨r, M, φ, hr, hmin, hD, hq, -, hc⟩ := exists_compatible_models P.ρ_surj P.trans P.nil
    P.flat_X (P.hfin hT hS h2)
  obtain ⟨hlimS, hlimI⟩ := limit_model_isQIso P.ρ_surj P.trans M φ hD hq hc
  refine ⟨r, M, φ, fun a ha => ?_, hmin, hD, hq, hc, hlimS, hlimI⟩
  rw [hr]
  rcases ha with ha | ha
  · exact P.residual_neg 0 a ha
  · exact P.hvan hT hS h2 0 a ha

/-! ### Lifting compatible matrices to a ring mapping onto the inverse limit -/

section LiftMatrices

variable {L : Type*} [CommRing L] {A : ℕ → Type*} [∀ n, CommRing (A n)]
  {ρ : ∀ n, A (n + 1) →+* A n} (red : ∀ n, L →+* A n)
  (hinj : ∀ x, (∀ n, red n x = 0) → x = 0)
  (hsurj : ∀ y : ∀ n, A n, (∀ n, ρ n (y (n + 1)) = y n) → ∃ x, ∀ n, red n x = y n)

include hsurj in
/-- Compatible families of matrices come from matrices over `L`. -/
theorem exists_lift_matrix {m m' : Type*} (D : ∀ n, Matrix m m' (A n))
    (hD : ∀ n, (D (n + 1)).map (ρ n) = D n) : ∃ D' : Matrix m m' L, ∀ n, D'.map (red n) = D n := by
  have h : ∀ i j, ∃ x : L, ∀ n, red n x = D n i j := fun i j =>
    hsurj (fun n => D n i j) (fun n => by rw [← hD n]; rfl)
  choose x hx using h
  exact ⟨Matrix.of x, fun n => by ext i j; exact hx i j n⟩

include hinj hsurj in
/-- **The limit model over `L`** (tex 7411–7426: "the bounded finite free limit model"):
compatible model matrices with `d² = 0` at every level come from matrices over `L` with `d² = 0`,
whose coefficient change to every level is the model of that level. -/
theorem exists_lift_matrices {r : ℤ → ℕ}
    (D : ∀ n (a b : ℤ), a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) (A n))
    (hD : ∀ n a b (h : a + 1 = b), (D (n + 1) a b h).map (ρ n) = D n a b h)
    (hsq : ∀ n a b c (hab : a + 1 = b) (hbc : b + 1 = c), D n b c hbc * D n a b hab = 0) :
    ∃ D' : ∀ (a b : ℤ), a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) L,
      (∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D' b c hbc * D' a b hab = 0) ∧
      ∀ n a b (h : a + 1 = b), (D' a b h).map (red n) = D n a b h := by
  have h := fun a b (h : a + 1 = b) =>
    exists_lift_matrix red hsurj (fun n => D n a b h) (fun n => hD n a b h)
  choose D' hD' using h
  refine ⟨D', fun a b c hab hbc => ?_, fun n a b h => hD' a b h n⟩
  ext i j
  apply hinj
  intro n
  have hm : (D' b c hbc * D' a b hab).map (red n) = 0 := by
    rw [Matrix.map_mul, hD' _ _ _ n, hD' _ _ _ n, hsq]
  have := congrArg (fun Q => Q i j) hm
  simpa using this

end LiftMatrices

end ZInQ.Contrib.MsAppEPerfect
