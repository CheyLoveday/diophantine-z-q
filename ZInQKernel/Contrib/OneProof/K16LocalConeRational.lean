import ZInQKernel.Contrib.OneProof.K16LocalConeAssembly
import ZInQKernel.Contrib.OneProof.IwasawaLimitExact
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# K16 lane L4: from the finite levels to `W_q ⊗ ℚ₂`

Manuscript (Deicyde/diophantine-z-q, commit fd94625), ¶8, tex 7258 and 7272–7275: `W_q` is the
rational inertia cohomology `H¹(I_q, Vχ)`; at a good inactive prime `W_q = Vχ(-1)` and
`D_q = E_q(χ)`; at a good active prime its rational cohomology vanishes and `D_q = 1`.

Here `W_q` is built from the finite levels exactly as in the K16 passage: the integral module is
the inverse limit `lim_n H¹(I, T / 2ⁿ T)` (the sequential limit `seqLim` of lane L3,
`IwasawaLimitExact`, imported), and `W_q ⊗ B` for any `ℤ₂`-algebra `B` in which the cone is
taken (`ℚ₂`, `ℚ₂[Γ]`, or a localisation `A_𝔭`).

## Results
* `isAdicComplete_of_basis`: a finite free module over an `I`-adically complete ring is
  `I`-adically complete; `tateLimEquiv`: `T ≃ₗ lim_n T / 𝔪ⁿ T` for `T` free over `ℤ₂`
  (`𝔪 = (2)`).
* `tateH1Equiv`: for `T` free over `ℤ₂` with trivial inertia action at every level,
  `lim_n H¹(I, T / 𝔪ⁿ T) ≃+ T` (levelwise `[f] ↦ f(F)`, L4b).
* `tateH1Equiv_frob`: the Frobenius of the limit, computed levelwise by `frobCocycle`, corresponds
  to `(χq * qinv) • Fr₀` on `T` (the Frobenius of `Tχ(-1)`), under the tame relation.
* `coneDet_rational_inactive`: hence for every commutative `ℤ₂`-algebra `K` (e.g. `ℚ₂`) and
  `σ ∈ Γ`, the cone determinant on `W_q ⊗ K[Γ]` is
  `E_q(χ) = 1 - (a χ(q)/q) σ⁻¹ + (1/q) σ⁻²`, also in the `eulerFactor` convention.
* `coneDet_rational_active`: if every level `H¹` is killed by `2` (L4c), then
  `K ⊗ lim_n H¹ = 0` whenever `2` is a unit of `K`, and `D_q = 1`.

The characteristic polynomial of `Fr₀`, the trivial inertia action (unramifiedness) and the tame
relation remain explicit hypotheses (their printed sources were not read in this lane).
-/

universe u v w x

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicCohomology IsLocalRing Polynomial

/-! ### Adic completeness of finite free modules and `T = lim T / 𝔪ⁿ T` -/

section Completeness

variable {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R]

theorem of_pi_bijective (ι : Type v) [Fintype ι] [DecidableEq ι] :
    Function.Bijective (AdicCompletion.of I (ι → R)) := by
  have h : ∀ y : ι → R, AdicCompletion.pi I (fun _ : ι => R) (AdicCompletion.of I (ι → R) y) =
      fun j => AdicCompletion.of I R (y j) := fun y => rfl
  constructor
  · intro y z hyz
    funext j
    have hj := congrFun (congrArg (AdicCompletion.pi I (fun _ : ι => R)) hyz) j
    rw [h, h] at hj
    exact (AdicCompletion.of_bijective I R).1 hj
  · intro w
    choose y hy using fun j =>
      (AdicCompletion.of_bijective I R).2 (AdicCompletion.pi I (fun _ : ι => R) w j)
    refine ⟨y, (AdicCompletion.piEquivOfFintype I (fun _ : ι => R)).injective ?_⟩
    rw [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.piEquivOfFintype_apply, h]
    funext j
    exact hy j

/-- A finite free module over an `I`-adically complete ring is `I`-adically complete. -/
theorem isAdicComplete_of_basis {ι : Type v} [Fintype ι] [DecidableEq ι] {T : Type w}
    [AddCommGroup T] [Module R T] (b : Module.Basis ι R T) : IsAdicComplete I T := by
  rw [← AdicCompletion.of_bijective_iff]
  have hfun : (AdicCompletion.of I T : T → AdicCompletion I T) =
      (AdicCompletion.congr I b.equivFun).symm ∘ (AdicCompletion.of I (ι → R)) ∘ b.equivFun := by
    funext y
    have hc : AdicCompletion.congr I b.equivFun (AdicCompletion.of I T y) =
        AdicCompletion.of I (ι → R) (b.equivFun y) := rfl
    rw [Function.comp_apply, Function.comp_apply, ← hc, LinearEquiv.symm_apply_apply]
  rw [hfun]
  exact (AdicCompletion.congr I b.equivFun).symm.bijective.comp
    ((of_pi_bijective I ι).comp b.equivFun.bijective)

variable (T : Type w) [AddCommGroup T] [Module R T]

/-- The finite level `T / Iⁿ T`. -/
abbrev levelQ (n : ℕ) : Type w := T ⧸ (I ^ n • (⊤ : Submodule R T))

/-- The reduction `T / Iⁿ⁺¹ T → T / Iⁿ T`. -/
def levelP (n : ℕ) : levelQ I T (n + 1) →ₗ[R] levelQ I T n :=
  AdicCompletion.transitionMap I T (Nat.le_succ n)

variable {I T}

omit [IsAdicComplete I R] in
theorem levelP_mk (n : ℕ) (y : T) :
    levelP I T n (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

omit [IsAdicComplete I R] in
theorem seqLim_levelP_compat {x : ∀ n, levelQ I T n} (hx : x ∈ seqLim (levelP I T))
    {m n : ℕ} (hmn : m ≤ n) : AdicCompletion.transitionMap I T hmn (x n) = x m := by
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x m)
    rw [← hy]
    rfl
  | succ n hmn ih =>
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x (n + 1))
    have hxn : x n = Submodule.Quotient.mk y := by
      rw [← (mem_seqLim (levelP I T)).1 hx n, ← hy]
      rfl
    rw [← hy, ← ih, hxn]
    rfl

variable (I T)

/-- The sequential limit of the levels is the adic completion. -/
def seqLimEquivAdic : seqLim (levelP I T) ≃ₗ[R] AdicCompletion I T where
  toFun x := ⟨x.1, fun hmn => seqLim_levelP_compat x.2 hmn⟩
  invFun f := ⟨f.1, (mem_seqLim (levelP I T)).2 fun n => f.2 (Nat.le_succ n)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {I T}

/-- `T ≃ₗ lim_n T / Iⁿ T` for `T` finite free over an `I`-adically complete ring. -/
def tateLimEquiv {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R T) :
    T ≃ₗ[R] seqLim (levelP I T) :=
  letI _hc : IsAdicComplete I T := isAdicComplete_of_basis I b
  (AdicCompletion.ofLinearEquiv I T).trans (seqLimEquivAdic I T).symm

theorem tateLimEquiv_apply {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R T)
    (y : T) (n : ℕ) : (tateLimEquiv (I := I) b y).1 n = Submodule.Quotient.mk y := rfl

end Completeness

/-! ### The levels `T / 2ⁿ T` over `ℤ₂` -/

section Levels

variable {T : Type w} [AddCommGroup T] [Module ℤ_[2] T]

theorem two_mem_maximalIdeal : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (by norm_num)

theorem levelQ_twoPrimary (n : ℕ) : IsTwoPrimary (levelQ (maximalIdeal ℤ_[2]) T n) := by
  intro z
  refine ⟨n, ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact Ideal.pow_mem_pow two_mem_maximalIdeal n

/-- An endomorphism of `T` acting on the level `T / 𝔪ⁿ T`. -/
def frLevel (n : ℕ) (L : T →ₗ[ℤ_[2]] T) :
    levelQ (maximalIdeal ℤ_[2]) T n →ₗ[ℤ_[2]] levelQ (maximalIdeal ℤ_[2]) T n :=
  Submodule.mapQ _ _ L (Submodule.smul_le.mpr fun r hr y _ => by
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top)

theorem frLevel_mk (n : ℕ) (L : T →ₗ[ℤ_[2]] T) (y : T) :
    frLevel n L (Submodule.Quotient.mk y) = Submodule.Quotient.mk (L y) := rfl

theorem levelP_frLevel (n : ℕ) (L : T →ₗ[ℤ_[2]] T) (z : levelQ (maximalIdeal ℤ_[2]) T (n + 1)) :
    levelP (maximalIdeal ℤ_[2]) T n (frLevel (n + 1) L z) = frLevel n L (levelP (maximalIdeal ℤ_[2]) T n z) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

end Levels

/-! ### The limit of the level cohomology groups -/

section Limit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  {F : G}
variable {T : Type w} [AddCommGroup T] [Module ℤ_[2] T]
  [hact : ∀ n, DistribMulAction G (levelQ (maximalIdeal ℤ_[2]) T n)]

/-- The level cohomology group `H¹(I, T / 𝔪ⁿ T)`. -/
abbrev h1Level (G : Type u) [Group G] [TopologicalSpace G] (T : Type w) [AddCommGroup T]
    [Module ℤ_[2] T] [∀ n, DistribMulAction G (levelQ (maximalIdeal ℤ_[2]) T n)] (n : ℕ) :
    Type (max u w) :=
  contH1 G (levelQ (maximalIdeal ℤ_[2]) T n)

/-- Reduction of cocycles from level `n + 1` to level `n` (trivial action). -/
def redCocycle (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (n : ℕ) :
    contCocycles1 G (levelQ (maximalIdeal ℤ_[2]) T (n + 1)) →+
      contCocycles1 G (levelQ (maximalIdeal ℤ_[2]) T n) where
  toFun f := ⟨fun g => levelP (maximalIdeal ℤ_[2]) T n ((f : G → _) g), f.2.1.comp _, fun g h => by
    show levelP (maximalIdeal ℤ_[2]) T n ((f : G → _) (g * h)) =
      levelP (maximalIdeal ℤ_[2]) T n ((f : G → _) g) + g • levelP (maximalIdeal ℤ_[2]) T n ((f : G → _) h)
    rw [f.2.2, map_add, htriv (n + 1) g, htriv n g]⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    exact map_zero _
  map_add' f f' := by
    apply Subtype.ext
    funext g
    exact map_add _ _ _

/-- The transition map `H¹(I, T / 𝔪ⁿ⁺¹ T) → H¹(I, T / 𝔪ⁿ T)`. -/
def h1Trans (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (n : ℕ) :
    contH1 G (levelQ (maximalIdeal ℤ_[2]) T (n + 1)) →+
      contH1 G (levelQ (maximalIdeal ℤ_[2]) T n) :=
  QuotientAddGroup.map _ _ (redCocycle htriv n) (by
    rw [contCoboundaries1_eq_bot (htriv (n + 1))]
    exact bot_le)

/-- The level isomorphisms `H¹(I, T / 𝔪ⁿ T) ≃+ T / 𝔪ⁿ T` (L4b). -/
def h1LevelEquiv (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (n : ℕ) :
    contH1 G (levelQ (maximalIdeal ℤ_[2]) T n) ≃+ levelQ (maximalIdeal ℤ_[2]) T n :=
  h1TrivEquiv hq (htriv n) (levelQ_twoPrimary n)

theorem h1LevelEquiv_trans (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (n : ℕ)
    (z : contH1 G (levelQ (maximalIdeal ℤ_[2]) T (n + 1))) :
    h1LevelEquiv hq htriv n (h1Trans htriv n z) = levelP (maximalIdeal ℤ_[2]) T n (h1LevelEquiv hq htriv (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H f => rfl

/-- The inverse system of level cohomology groups, as `ℤ`-linear maps. -/
def h1TransLin (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (n : ℕ) :
    h1Level G T (n + 1) →ₗ[ℤ] h1Level G T n :=
  (h1Trans htriv n).toIntLinearMap

omit [IsTopologicalGroup G] in
theorem h1TransLin_apply (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m)
    (n : ℕ) (z : h1Level G T (n + 1)) : h1TransLin htriv n z = h1Trans htriv n z := rfl

/-- `lim_n H¹(I, T / 𝔪ⁿ T) ≃+ lim_n T / 𝔪ⁿ T`. -/
def h1LimEquiv (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) :
    seqLim (A := h1Level G T) (h1TransLin htriv) ≃+ seqLim (levelP (maximalIdeal ℤ_[2]) T) where
  toFun x := ⟨fun n => h1LevelEquiv hq htriv n (x.1 n), by
    rw [mem_seqLim]
    intro n
    rw [← h1LevelEquiv_trans]
    congr 1
    exact (mem_seqLim (A := h1Level G T) (h1TransLin htriv)).1 x.2 n⟩
  invFun y := ⟨fun n => (h1LevelEquiv hq htriv n).symm (y.1 n), by
    rw [mem_seqLim]
    intro n
    apply (h1LevelEquiv hq htriv n).injective
    rw [h1TransLin_apply]
    rw [h1LevelEquiv_trans, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact (mem_seqLim (levelP (maximalIdeal ℤ_[2]) T)).1 y.2 n⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact AddEquiv.symm_apply_apply _ _
  right_inv y := by
    apply Subtype.ext
    funext n
    exact AddEquiv.apply_symm_apply _ _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _

/-- **`lim_n H¹(I, T / 2ⁿ T) ≃+ T`** for `T` free over `ℤ₂` with trivial inertia action. -/
def tateH1Equiv (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m)
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) :
    seqLim (A := h1Level G T) (h1TransLin htriv) ≃+ T :=
  (h1LimEquiv hq htriv).trans (tateLimEquiv b).symm.toAddEquiv

/-- The level Frobenius on `H¹(I, T / 𝔪ⁿ T)` induced by `frobCocycle`. -/
def frobH1 (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (ψ : G →* G)
    (hψ : Continuous ψ) (L : T →ₗ[ℤ_[2]] T) (n : ℕ) :
    contH1 G (levelQ (maximalIdeal ℤ_[2]) T n) →+ contH1 G (levelQ (maximalIdeal ℤ_[2]) T n) :=
  QuotientAddGroup.map _ _ (frobCocycle (htriv n) ψ hψ (frLevel n L).toAddMonoidHom) (by
    rw [contCoboundaries1_eq_bot (htriv n)]
    exact bot_le)

theorem h1LevelEquiv_frob (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m) (ψ : G →* G)
    (hψ : Continuous ψ) (L : T →ₗ[ℤ_[2]] T) (q : ℕ) (qinv : ℤ_[2])
    (hqinv : (q : ℤ_[2]) * qinv = 1)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) (n : ℕ)
    (z : contH1 G (levelQ (maximalIdeal ℤ_[2]) T n)) :
    h1LevelEquiv hq htriv n (frobH1 htriv ψ hψ L n z) =
      qinv • frLevel n L (h1LevelEquiv hq htriv n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H f =>
    exact evalAt_frobCocycle_eq hq (htriv n) (levelQ_twoPrimary n) ψ hψ (frLevel n L) q qinv
      hqinv htame f

/-- **The Frobenius of `lim_n H¹(I, T / 2ⁿ T)`**: the levelwise Frobenius preserves the limit,
and under `tateH1Equiv` it is `qinv • L` on `T` (for `L = χq • Fr₀`, the Frobenius of
`Tχ(-1)` is `(χq * qinv) • Fr₀`). -/
theorem tateH1Equiv_frob (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ n (g : G) (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m)
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (ψ : G →* G)
    (hψ : Continuous ψ) (L : T →ₗ[ℤ_[2]] T) (q : ℕ) (qinv : ℤ_[2])
    (hqinv : (q : ℤ_[2]) * qinv = 1)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (x : seqLim (A := h1Level G T) (h1TransLin htriv)) :
    ∃ hmem : (fun n => frobH1 htriv ψ hψ L n (x.1 n)) ∈ seqLim (A := h1Level G T) (h1TransLin htriv),
      tateH1Equiv hq htriv b ⟨_, hmem⟩ = qinv • L (tateH1Equiv hq htriv b x) := by
  have hlev := h1LevelEquiv_frob hq htriv ψ hψ L q qinv hqinv htame
  have hmem : (fun n => frobH1 htriv ψ hψ L n (x.1 n)) ∈ seqLim (A := h1Level G T) (h1TransLin htriv) := by
    rw [mem_seqLim]
    intro n
    apply (h1LevelEquiv hq htriv n).injective
    rw [h1TransLin_apply]
    rw [h1LevelEquiv_trans, hlev, hlev, map_smul, levelP_frLevel, ← h1LevelEquiv_trans]
    congr 3
    exact (mem_seqLim (A := h1Level G T) (h1TransLin htriv)).1 x.2 n
  refine ⟨hmem, ?_⟩
  apply (tateLimEquiv (I := maximalIdeal ℤ_[2]) b).injective
  apply Subtype.ext
  funext n
  have hy : ∀ n, Submodule.Quotient.mk (tateH1Equiv hq htriv b x) =
      h1LevelEquiv hq htriv n (x.1 n) := by
    intro n
    have h := congrArg (fun z => z.1 n)
      ((tateLimEquiv (I := maximalIdeal ℤ_[2]) b).apply_symm_apply (h1LimEquiv hq htriv x))
    exact h
  have h1 := congrArg (fun z => z.1 n)
    ((tateLimEquiv (I := maximalIdeal ℤ_[2]) b).apply_symm_apply
      (h1LimEquiv hq htriv ⟨_, hmem⟩))
  change (tateLimEquiv (I := maximalIdeal ℤ_[2]) b
      ((tateLimEquiv (I := maximalIdeal ℤ_[2]) b).symm (h1LimEquiv hq htriv ⟨_, hmem⟩))).1 n = _
  rw [h1, tateLimEquiv_apply]
  change h1LevelEquiv hq htriv n (frobH1 htriv ψ hψ L n (x.1 n)) = _
  rw [hlev, ← hy n, frLevel_mk, ← Submodule.Quotient.mk_smul]

end Limit

/-! ### The cone determinant over `W_q ⊗ K[Γ]` -/

section Rational

variable {T : Type w} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T]
variable {K : Type x} [CommRing K] [Algebra ℤ_[2] K] {Γ : Type v} [CommGroup Γ]

/-- **L4d over `K[Γ]`** (`K` any commutative `ℤ₂`-algebra, e.g. `ℚ₂`): the cone determinant of
`(χq * qinv) • Fr₀` on `K[Γ] ⊗ T` is `E_q(χ)`. -/
theorem coneDet_rational_inactive (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (a : ℤ_[2]) (q : ℕ) (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2]))
    (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1) (σ : Γ) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K) •
        ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K Γ)) =
      1 - MonoidAlgebra.single σ⁻¹ (algebraMap ℤ_[2] K (a * χq * qinv)) +
        MonoidAlgebra.single (σ⁻¹ ^ 2) (algebraMap ℤ_[2] K qinv) ∧
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K) •
        ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K Γ)) =
      eulerFactorL4 (revCharPoly (algebraMap ℤ_[2] K (a * χq)) (algebraMap ℤ_[2] K q))
        (algebraMap ℤ_[2] K qinv) σ := by
  have hc := charpoly_smul_of_charpoly b Fr₀ a q (χq * qinv) hchar
  have hdet := det_one_sub_smul_baseChange (B := MonoidAlgebra K Γ) b ((χq * qinv) • Fr₀) _ _ hc
    (MonoidAlgebra.single σ⁻¹ (1 : K))
  have e1 : (χq * qinv) * a = a * χq * qinv := by ring
  have e2 : (χq * qinv) ^ 2 * (q : ℤ_[2]) = qinv := by
    linear_combination (qinv ^ 2 * (q : ℤ_[2])) * hχ + qinv * hqinv
  rw [e1, e2] at hdet
  refine ⟨?_, ?_⟩
  · rw [hdet]
    simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.single_pow,
      MonoidAlgebra.single_mul_single, one_mul, mul_one, one_pow]
  · rw [hdet, eulerFactorL4_eq_aeval, aeval_revCharPoly]
    simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.single_pow,
      MonoidAlgebra.single_mul_single, one_mul, mul_one, one_pow, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [← map_mul, ← map_pow, ← map_mul,
      show (q : ℤ_[2]) * qinv ^ 2 = qinv by rw [pow_two, ← mul_assoc, hqinv, one_mul]]

end Rational

section Active

/-- A module killed by `2` vanishes after tensoring with a ring in which `2` is a unit. -/
theorem subsingleton_tensor_of_two_nsmul {W : Type u} [AddCommGroup W]
    (hW : ∀ w : W, 2 • w = 0) {K : Type v} [CommRing K] (h2 : IsUnit (2 : K)) :
    Subsingleton (TensorProduct ℤ K W) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : TensorProduct ℤ K W, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k w =>
      obtain ⟨u, hu⟩ := h2
      have hk2 : (2 : ℤ) • (k * ↑u⁻¹) = k := by
        rw [two_zsmul, ← two_mul, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one]
      rw [← hk2, TensorProduct.smul_tmul, two_zsmul, ← two_nsmul, hW, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz x, hz y]

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] (p : ∀ n, A (n + 1) →ₗ[ℤ] A n)

/-- **Active prime over `K`**: if every level is killed by `2` (L4c), then the limit is killed by
`2`, `K ⊗ lim = 0` when `2` is a unit of `K` (so `W_q = 0`), and the cone determinant is `1`. -/
theorem coneDet_rational_active (hA : ∀ n (z : A n), 2 • z = 0) {K : Type v} [CommRing K]
    (h2 : IsUnit (2 : K)) (FrW : seqLim p →ₗ[ℤ] seqLim p) (t : K) :
    (∀ z : seqLim p, 2 • z = 0) ∧ Subsingleton (TensorProduct ℤ K (seqLim p)) ∧
      LinearMap.det (1 - t • FrW.baseChange K) = 1 := by
  have hW : ∀ z : seqLim p, 2 • z = 0 := by
    intro z
    apply Subtype.ext
    funext n
    exact hA n (z.1 n)
  have hs := subsingleton_tensor_of_two_nsmul hW h2
  exact ⟨hW, hs, LinearMap.det_eq_one_of_subsingleton _⟩

end Active

end ZInQ.Contrib.K16LocalCone
