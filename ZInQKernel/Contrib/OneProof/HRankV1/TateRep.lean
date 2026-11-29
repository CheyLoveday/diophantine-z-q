import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package L3: the `ℓ`-adic representation of `E` (P-Gal) and P-Tr

Proofs of three package Props of `Interfaces.lean`:

* `tateRepExists_holds : TateRepExists`. For `E/ℚ` elliptic and a prime `ℓ`, Tau Ceti's
  `WeierstrassCurve.tateModuleGaloisRepresentation` on `T_ℓ E` over `ℚ̄`, read in a `ℤ_ℓ`-basis
  of `T_ℓ E` (free of rank 2: `WeierstrassCurve.free_tateModule`, `finite_tateModule`,
  `finrank_tateModule`) and pushed to `ℚ̄_ℓ`, is a continuous `GaloisRep ℓ 2`
  (`continuous_tateModuleGaloisRepresentation_apply`, plus continuity of the coordinates of a
  basis: `ℤ_ℓ² → T_ℓ E` is a continuous bijection from a compact space onto a Hausdorff space).
  Every `ρ` with `IsTateRep E ℓ ρ` has entries in `ℚ_ℓ`, and its restriction to `G_{ℚ_p}` is the
  push-forward of a matrix form `ρ'` of R2's `IsTateMatrixRep`, in the same basis.
* `serreToTate_holds : SerreToTate`. R3 (`Serre1972Sec56a`) moved to `T_ℓ E` along
  `LocalInertiaMaps`: the `[I_v : N]`-th power of an inertia element lies in R3's normal subgroup
  `N` of finite index, which fixes every `E[ℓ^k]` (`p ∤ ℓ^k`), so it acts trivially on `T_ℓ E`
  (`tateModuleGaloisRepresentation_eq_one_iff`); an inertia element outside `N` (`N ≠ ⊤`) acts
  nontrivially on `E[ℓ²]` (R3's faithfulness, `ℓ² ≥ 3`), hence on `T_ℓ E`.
* `goodTraceOfSerre_holds : GoodTraceOfSerre`. R6S′ (`Serre1972Sec41Rem2`), R6a (`TateThm2`)
  and G1 (`G1LocalGood`) give `GoodTraceDictionary`. The adapter supplies the ellipticity of
  `Ẽ_p` over `ZMod p` (from good reduction), the Frobenius `σ_p` of `𝔽̄_p`, a `ℤ_ℓ`-basis of
  `T_ℓ(Ẽ_p)`, and `tr A = tr B` from the coefficient of `T` in R6S′'s `det(1 − T·A)`;
  `IsTateRep` moves the `ℤ_ℓ`-matrix statements to `ρ.mat`.

Auxiliary declarations are in the namespace `ZInQ.Manuscript.PoleS12.HRankV1.TateRep`. As in
`Interfaces.lean`, the decidable equality on `ℚ̄` used by the point group is the classical one.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond ZInQ.Manuscript.PoleS12.HRankTwist.Local
open scoped WeierstrassCurve

namespace TateRep

open Classical

/-- `T_ℓ E` over `ℚ̄`: Tau Ceti's Tate module of the points of `E` over `ℚ̄`, the module of
`IsTateRep` and `IsTateMatrixRep`. Data: the curve `E/ℚ` and the natural number `ℓ`. -/
abbrev TateQbar (E : WeierstrassCurve ℚ) (ℓ : ℕ) : Type :=
  TauCeti.TateModule ℓ (E⁄Qbar).toAffine.Point

/-- `ℓ ≠ 0` in `ℚ̄`, which has characteristic zero: the hypothesis of Tau Ceti's rank and
torsion results over `ℚ̄`. Hypothesis: `ℓ` is prime. -/
theorem natCast_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] : ((ℓ : ℕ) : Qbar) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

/-- `algebraMap ℤ_ℓ ℚ̄_ℓ` is continuous (it is `ℤ_ℓ ⊂ ℚ_ℓ` followed by `ℚ_ℓ → ℚ̄_ℓ`).
Hypothesis: `ℓ` is prime. -/
theorem continuous_algebraMap_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), RingHom.coe_comp]
  exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val

/-- `algebraMap ℤ_ℓ ℚ̄_ℓ` is injective. Hypothesis: `ℓ` is prime. -/
theorem algebraMap_padicAlgCl_injective (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), RingHom.coe_comp]
  exact (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])

/-- The matrix form `G_ℚ → GL₂(ℤ_ℓ)` of `ρ_{E,ℓ}` (Tau Ceti's `tateModuleGaloisRepresentation`
on `T_ℓ E` over `ℚ̄`) in the `ℤ_ℓ`-basis `b` of `T_ℓ E`: `σ` goes to the matrix of `ρ_{E,ℓ}(σ)`
in `b` (Darmon–Diamond–Taylor, p. 56: "we get a representation (defined up to conjugation)
`ρ_{E,ℓ} : G_ℚ → GL₂(ℤ_ℓ)`"). Data: `E/ℚ`, the prime `ℓ` and the basis `b`. -/
def matHom {E : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) : GQ →* GL (Fin 2) ℤ_[ℓ] :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom).comp
    (E.tateModuleGaloisRepresentation (K := Qbar) ℓ).asGroupHom

/-- The matrix of `matHom b σ` is the matrix of `ρ_{E,ℓ}(σ)` in `b`. Hypotheses: `b` a
`ℤ_ℓ`-basis of `T_ℓ E`, `σ ∈ G_ℚ`. -/
theorem coe_matHom {E : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) (σ : GQ) :
    ((matHom b σ : GL (Fin 2) ℤ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) =
      LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ) :=
  rfl

/-- The coordinates of a `ℤ_ℓ`-basis `b` of `T_ℓ E` are continuous for the inverse-limit
topology: `c ↦ ∑ cᵢ bᵢ` is a continuous bijection from the compact `ℤ_ℓ²` onto the Hausdorff
`T_ℓ E` (Tau Ceti's `ContinuousSMul` and `T2Space` instances), so its inverse is continuous.
Hypotheses: `b` a `ℤ_ℓ`-basis of `T_ℓ E`, `i : Fin 2`. -/
theorem continuous_repr {E : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) (i : Fin 2) :
    Continuous fun x : TateQbar E ℓ ↦ b.repr x i := by
  have hc : Continuous (b.equivFun.symm.toEquiv : (Fin 2 → ℤ_[ℓ]) → TateQbar E ℓ) := by
    have h : (b.equivFun.symm.toEquiv : (Fin 2 → ℤ_[ℓ]) → TateQbar E ℓ) =
        fun c ↦ ∑ j, c j • b j := funext fun c ↦ b.equivFun_symm_apply c
    rw [h]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have h2 : Continuous (b.equivFun : TateQbar E ℓ → Fin 2 → ℤ_[ℓ]) := by
    simpa using hc.continuous_symm_of_equiv_compact_to_t2
  refine ((continuous_apply i).comp h2).congr fun x ↦ ?_
  change b.equivFun x i = b.repr x i
  rw [Module.Basis.equivFun_apply]

/-- Each entry of `matHom b σ` is continuous in `σ` for the Krull topology: Tau Ceti's action
`(σ, x) ↦ σ x` on `T_ℓ E` is jointly continuous (`continuous_tateModuleGaloisRepresentation_apply`)
and the coordinates of `b` are continuous. Hypotheses: `E/ℚ` elliptic, `b` a `ℤ_ℓ`-basis of
`T_ℓ E`, `i j : Fin 2`. -/
theorem continuous_matHom_apply {E : WeierstrassCurve ℚ} [E.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) (i j : Fin 2) :
    Continuous fun σ : GQ ↦
      ((matHom b σ : GL (Fin 2) ℤ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) i j := by
  have hpair : Continuous fun σ : GQ ↦ (σ, b j) := continuous_id.prodMk continuous_const
  have h1 := (E.continuous_tateModuleGaloisRepresentation_apply (K := Qbar) ℓ).comp hpair
  have h2 := (continuous_repr b i).comp h1
  refine h2.congr fun σ ↦ ?_
  change b.repr (E.tateModuleGaloisRepresentation ℓ σ (b j)) i = _
  rw [coe_matHom, LinearMap.toMatrix_apply]

/-- **The `ℓ`-adic representation of `E` as a `GaloisRep ℓ 2`**: the matrices of `ρ_{E,ℓ}` in
the `ℤ_ℓ`-basis `b` of `T_ℓ E`, pushed to `ℚ̄_ℓ`. It is continuous (Serre, Invent. Math. 15
(1972), §4.1, p. 293: "Les `φ_{l^n}` définissent un homomorphisme continu
`ρ_l : G → GL(T_l)`"). Data: `E/ℚ` elliptic, the prime `ℓ` and the basis `b`. -/
def galoisRep {E : WeierstrassCurve ℚ} [E.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) : GaloisRep ℓ 2 where
  toHom := (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).comp (matHom b)
  continuous_toHom := by
    have hval : Continuous fun σ : GQ ↦ (((Matrix.GeneralLinearGroup.map
        (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).comp (matHom b) σ : GL (Fin 2) (PadicAlgCl ℓ)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply]
      exact (continuous_algebraMap_padicAlgCl ℓ).comp (continuous_matHom_apply b i j)
    refine Units.continuous_iff.2 ⟨hval, ?_⟩
    simp only [← map_inv]
    exact hval.comp continuous_inv

/-- The matrices of `galoisRep b` are those of `ρ_{E,ℓ}` in `b`, read in `ℚ̄_ℓ`. Hypotheses:
`E/ℚ` elliptic, `b` a `ℤ_ℓ`-basis of `T_ℓ E`, `σ ∈ G_ℚ`. -/
theorem galoisRep_mat {E : WeierstrassCurve ℚ} [E.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ)) (σ : GQ) :
    (galoisRep b).mat σ = (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).map
      (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) :=
  rfl

/-- A `ℤ_ℓ`-basis of `T_ℓ E` indexed by `Fin 2`: over the separably closed `ℚ̄`, where `ℓ ≠ 0`,
`T_ℓ E` is free and finitely generated of rank `2` over `ℤ_ℓ` (Silverman, *The Arithmetic of
Elliptic Curves*, III.7.1; Tau Ceti's `free_tateModule`, `finite_tateModule`,
`finrank_tateModule`). Data: `E/ℚ` elliptic and the prime `ℓ`. -/
def basis (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ) :=
  haveI := (E⁄Qbar).free_tateModule (natCast_ne_zero ℓ)
  haveI := (E⁄Qbar).finite_tateModule (natCast_ne_zero ℓ)
  Module.finBasisOfFinrankEq ℤ_[ℓ] (TateQbar E ℓ)
    ((E⁄Qbar).finrank_tateModule (natCast_ne_zero ℓ))

/-- Under `IsTateRep` (in the basis `b`), `ρ(g) = 1` exactly when `ρ_{E,ℓ}(g) = 1` on `T_ℓ E`:
taking matrices in `b` and pushing them along the injective `ℤ_ℓ → ℚ̄_ℓ` are both injective.
Hypotheses: `b` a `ℤ_ℓ`-basis of `T_ℓ E`, `hb` the `IsTateRep` identity for `ρ` in `b`,
`g ∈ G_ℚ`. -/
theorem toHom_eq_one_iff {E : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] {ρ : GaloisRep ℓ 2}
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateQbar E ℓ))
    (hb : ∀ σ : GQ, ρ.mat σ = (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).map
      (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))) (g : GQ) :
    ρ.toHom g = 1 ↔ E.tateModuleGaloisRepresentation ℓ g = 1 := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  constructor
  · intro h
    have hm : ρ.mat g = 1 := by rw [GaloisRep.mat, h, Units.val_one]
    rw [hb, ← hone, ← LinearMap.toMatrix_one b] at hm
    exact (LinearMap.toMatrix b b).injective
      (Matrix.map_injective (algebraMap_padicAlgCl_injective ℓ) hm)
  · intro h
    apply Units.ext
    change ρ.mat g = 1
    rw [hb, h, LinearMap.toMatrix_one, hone]

/-- R3's torsion action, read on points: `torsionGaloisAction n g = 1` exactly when `g` fixes
every point of `E(ℚ̄)` killed by `n`. Hypotheses: `E/ℚ` elliptic, `n : ℕ`, `g ∈ G_ℚ`. -/
theorem torsionGaloisAction_eq_one_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ)
    (g : GQ) :
    E.torsionGaloisAction (K := Qbar) (n : ℤ) g = 1 ↔
      ∀ P : (E⁄Qbar).toAffine.Point, n • P = 0 →
        WeierstrassCurve.Affine.Point.map g.toAlgHom P = P := by
  constructor
  · intro h P hP
    have hmem : P ∈ AddSubgroup.torsionBy (E⁄Qbar).toAffine.Point (n : ℤ) :=
      AddSubgroup.torsionBy.nsmul_iff.2 hP
    have h' := congrArg Subtype.val
      (DFunLike.congr_fun (congrArg Multiplicative.toAdd h) ⟨P, hmem⟩)
    rw [WeierstrassCurve.torsionGaloisAction_apply_coe, WeierstrassCurve.pointGaloisAction_apply,
      toAdd_one, AddAut.zero_apply] at h'
    exact h'
  · intro h
    apply Multiplicative.toAdd.injective
    ext P
    rw [WeierstrassCurve.torsionGaloisAction_apply_coe, WeierstrassCurve.pointGaloisAction_apply,
      toAdd_one, AddAut.zero_apply]
    exact h P (AddSubgroup.torsionBy.nsmul_iff.1 P.2)

/-- **The reduction `Ẽ_p` is elliptic at a prime of good reduction** (adapter input (i) of
`GoodTraceOfSerre`). If `E/ℚ` has integral coefficients `E.aᵢ = aᵢ` and Mathlib's good reduction
at `p` (the valuation of `Δ` at `p` is `1`), then `p ∤ Δ(a₁, …, a₆)`, so the curve
`⟨a₁, …, a₆⟩` over `ZMod p` has nonzero discriminant. Hypotheses: `ha` the integral
coefficients, `p` prime, `hgood` good reduction at `p`. -/
theorem isElliptic_reduction {E : WeierstrassCurve ℚ} {a₁ a₂ a₃ a₄ a₆ : ℤ}
    (ha : E.a₁ = a₁ ∧ E.a₂ = a₂ ∧ E.a₃ = a₃ ∧ E.a₄ = a₄ ∧ E.a₆ = a₆) {p : ℕ} [Fact p.Prime]
    (hgood : (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p]) :
    (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).IsElliptic := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := ha
  have hE : E = (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) := by
    ext <;> simp [h1, h2, h3, h4, h6]
  have hred : (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)) =
      (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p)) := by
    ext <;> simp
  have hΔ : (E.baseChange ℚ_[p]).Δ =
      algebraMap ℤ_[p] ℚ_[p] ((⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve ℤ).Δ : ℤ_[p]) := by
    simp only [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast, map_intCast]
  have hv := hgood.goodReduction
  rw [hΔ, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hv
  have hnot : ((⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve ℤ).Δ : ℤ_[p]) ∉
      IsLocalRing.maximalIdeal ℤ_[p] := by
    intro hmem
    have hlt := (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) _).2 hmem
    rw [hv] at hlt
    exact lt_irrefl _ hlt
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast] at hnot
  rw [hred]
  exact ⟨isUnit_iff_ne_zero.2 (by rwa [WeierstrassCurve.map_Δ, eq_intCast])⟩

/-- `ℓ ≠ 0` in `ZMod p` for primes `ℓ ≠ p` (`p ∤ ℓ`). Hypotheses: `p`, `ℓ` prime, `ℓ ≠ p`. -/
theorem natCast_zmod_ne_zero {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    ((ℓ : ℕ) : ZMod p) ≠ 0 := fun h ↦
  hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1
    ((CharP.cast_eq_zero_iff (ZMod p) p ℓ).1 h)).symm

/-- `ℓ ≠ 0` in `𝔽̄_p = AlgebraicClosure (ZMod p)` for primes `ℓ ≠ p`: the hypothesis of Tau
Ceti's rank results over `𝔽̄_p`. Hypotheses: `p`, `ℓ` prime, `ℓ ≠ p`. -/
theorem natCast_algebraicClosure_ne_zero {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (hℓp : ℓ ≠ p) : ((ℓ : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  exact natCast_zmod_ne_zero hℓp

/-- **A Frobenius automorphism `σ_p` of `𝔽̄_p`** (adapter input (ii) of `GoodTraceOfSerre`):
Mathlib's `FiniteField.frobeniusAlgEquivOfAlgebraic`, `x ↦ x^q` with `q = Card 𝔽_p`, as a
`ZMod p`-algebra automorphism of `AlgebraicClosure (ZMod p)`. Data: the prime `p`. -/
def frobenius (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (AlgebraicClosure (ZMod p))

/-- `σ_p x = x^p` (`Card 𝔽_p = p`). Hypotheses: `p` prime, `x ∈ 𝔽̄_p`. -/
theorem frobenius_apply (p : ℕ) [Fact p.Prime] (x : AlgebraicClosure (ZMod p)) :
    frobenius p x = x ^ p := by
  rw [frobenius, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card]

/-- **A `ℤ_ℓ`-basis of `T_ℓ(Ẽ)` over `𝔽̄_p`** (adapter input (iii) of `GoodTraceOfSerre`), for an
elliptic curve `Ẽ` over `ZMod p` and a prime `ℓ` nonzero in `𝔽̄_p`: Tau Ceti's
`free_tateModule`, `finite_tateModule` and `finrank_tateModule` over the separably closed `𝔽̄_p`
(Silverman, III.7.1). Data: `Ẽ`, the prime `ℓ`, and `hℓ : (ℓ : 𝔽̄_p) ≠ 0`. -/
def basisReduction {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ((ℓ : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0) :
    Module.Basis (Fin 2) ℤ_[ℓ]
      (TauCeti.TateModule ℓ (W⁄(AlgebraicClosure (ZMod p))).toAffine.Point) :=
  haveI := (W⁄(AlgebraicClosure (ZMod p))).free_tateModule hℓ
  haveI := (W⁄(AlgebraicClosure (ZMod p))).finite_tateModule hℓ
  Module.finBasisOfFinrankEq ℤ_[ℓ] _ ((W⁄(AlgebraicClosure (ZMod p))).finrank_tateModule hℓ)

/-- **The trace from `det(1 − T·A)`** (adapter step (iv) of `GoodTraceOfSerre`): if
`charpolyRev A = 1 − t·T + c·T²` for a `2 × 2` matrix `A`, then `tr A = t` (compare the
coefficients of `T`; Mathlib's `Matrix.coeff_charpolyRev_eq_neg_trace`). Hypotheses: `A`, `t`,
`c` over a commutative ring and the identity `h`. -/
theorem trace_eq_of_charpolyRev_eq {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}
    {t c : R} (h : A.charpolyRev =
      1 - Polynomial.C t * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) :
    A.trace = t := by
  have h1 := congrArg (fun q ↦ Polynomial.coeff q 1) h
  simp only [Matrix.coeff_charpolyRev_eq_neg_trace, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h1
  simpa using h1

end TateRep

open Classical in
/-- **P-Gal, `TateRepExists` (proved).** For every `E/ℚ` with `[E.IsElliptic]` and every prime
`ℓ` (`[Fact ℓ.Prime]`):
(i) some `ρ : GaloisRep ℓ 2` satisfies `IsTateRep E ℓ ρ`, namely `TateRep.galoisRep` in the
basis `TateRep.basis E ℓ` (`T_ℓ E` free of rank 2, Silverman III.7.1; continuity, Serre 1972,
§4.1, p. 293);
(ii) for every `ρ` with `IsTateRep E ℓ ρ`, every `σ ∈ G_ℚ` and `i, j`, the entry `ρ(σ)ᵢⱼ` lies
in `ℚ_ℓ ⊂ ℚ̄_ℓ` (it is the image of an element of `ℤ_ℓ`);
(iii) for every such `ρ` and every prime `p` (`[Fact p.Prime]`) there is `ρ' : G_{ℚ_p} → GL₂(ℚ_ℓ)`
with R2's `IsTateMatrixRep E ℓ p ρ'` (in the same basis as `IsTateRep`) whose push-forward to
`ℚ̄_ℓ` is `ρ.restrictLocal p`. -/
theorem tateRepExists_holds : TateRepExists := by
  intro E _ ℓ _
  refine ⟨⟨TateRep.galoisRep (TateRep.basis E ℓ), TateRep.basis E ℓ,
    TateRep.galoisRep_mat (TateRep.basis E ℓ)⟩, fun ρ hρ σ i j ↦ ?_, fun ρ hρ p _ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hρ
    rw [hb σ, Matrix.map_apply, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact IntermediateField.algebraMap_mem _ _
  · obtain ⟨b, hb⟩ := hρ
    refine ⟨(Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).comp
      ((TateRep.matHom b).comp (decomp p)), ⟨b, fun σ ↦ rfl⟩, fun σ ↦ ?_⟩
    ext i j
    change ρ.mat (decomp p σ) i j = _
    rw [hb, Matrix.map_apply, Matrix.map_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      Matrix.GeneralLinearGroup.map_apply, TateRep.coe_matHom,
      IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]

open Classical in
/-- **P-Gal, `SerreToTate` (proved).** Assume `LocalInertiaMaps` and R3 (`Serre1972Sec56a`,
Serre, Invent. Math. 15 (1972), §5.6 a), pp. 311–312). Let `E/ℚ` with `[E.IsElliptic]`, integral
coefficients `a₁, …, a₆`, minimal at every prime; `p` a prime (`[Fact p.Prime]`) at which `E`
has neither good nor multiplicative reduction, with `v_p(j) ≥ 0`; `ℓ ≠ p` a prime; and
`IsTateRep E ℓ ρ`. Then
(i) every element of `ρ(I_p)` (LadicCond's `inertiaSet`, mapped to Mathlib's inertia at a place
`v | p` by `LocalInertiaMaps`) has finite order: its `[I_v : N]`-th power lies in R3's `N`, which
fixes every `E[ℓ^k]`, hence acts trivially on `T_ℓ E`;
(ii) at every place `v` of `ℚ̄` above `p`, some `τ` in Mathlib's inertia subgroup has
`ρ(τ) ≠ 1`: take `τ ∉ N` (`N ≠ ⊤`); if `ρ(τ) = 1`, then `τ` fixes `E[ℓ²]`, and R3's
faithfulness at `n = ℓ² ≥ 3`, `p ∤ ℓ²`, puts `τ` in `N`. -/
theorem serreToTate_holds : SerreToTate := by
  intro hLIM hR3 E _ hint hmin p _ hns hj ℓ _ hℓp ρ hρ
  obtain ⟨b, hb⟩ := hρ
  have hpl : ∀ k : ℕ, ¬ p ∣ ℓ ^ k := fun k h ↦
    hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1
      ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm
  refine ⟨fun σ hσ ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨v, hv, hloc⟩ := hLIM p
    obtain ⟨τ, hτI, hτσ⟩ := hloc σ hσ
    obtain ⟨N, hNn, hNf, -, hNtriv, -⟩ := hR3 E hint hmin p hns hj v hv
    have hmem : (⟨τ, hτI⟩ : v.inertiaSubgroup ℚ) ^ N.index ∈ N :=
      @Subgroup.pow_index_mem _ _ N hNn _
    have hrep : E.tateModuleGaloisRepresentation ℓ
        (((((⟨τ, hτI⟩ : v.inertiaSubgroup ℚ) ^ N.index : v.inertiaSubgroup ℚ) :
          v.decompositionSubgroup ℚ) : GQ)) = 1 := by
      rw [WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff (TateRep.natCast_ne_zero ℓ)]
      intro k P hP
      exact (TateRep.torsionGaloisAction_eq_one_iff E (ℓ ^ k) _).1
        (hNtriv (ℓ ^ k) (hpl k) _ hmem) P hP
    have hcoe : (((((⟨τ, hτI⟩ : v.inertiaSubgroup ℚ) ^ N.index : v.inertiaSubgroup ℚ) :
        v.decompositionSubgroup ℚ) : GQ)) = decomp p σ ^ N.index := by
      rw [SubgroupClass.coe_pow, SubgroupClass.coe_pow, ← hτσ]
    refine isOfFinOrder_iff_pow_eq_one.2
      ⟨N.index, Nat.pos_of_ne_zero (@Subgroup.FiniteIndex.index_ne_zero _ _ N hNf), ?_⟩
    rw [GaloisRep.restrictLocal, MonoidHom.comp_apply, ← map_pow, ← hcoe]
    exact (TateRep.toHom_eq_one_iff b hb _).2 hrep
  · obtain ⟨N, -, -, hNtop, -, hNfaith⟩ := hR3 E hint hmin p hns hj v hv
    obtain ⟨τ, hτ⟩ : ∃ τ : v.inertiaSubgroup ℚ, τ ∉ N := by
      by_contra h
      exact hNtop (eq_top_iff.2 fun x _ ↦ not_not.1 fun hx ↦ h ⟨x, hx⟩)
    refine ⟨τ, τ.2, fun h1 ↦ hτ ?_⟩
    have hrep := (TateRep.toHom_eq_one_iff b hb _).1 h1
    rw [WeierstrassCurve.tateModuleGaloisRepresentation_eq_one_iff
      (TateRep.natCast_ne_zero ℓ)] at hrep
    refine hNfaith (ℓ ^ 2) (hpl 2) ?_ τ ((TateRep.torsionGaloisAction_eq_one_iff E (ℓ ^ 2) _).2
      (hrep 2))
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le 2)

open Classical in
/-- **P-Tr, `GoodTraceOfSerre` (proved).** Assume R6S′ (`Serre1972Sec41Rem2`, Serre, Invent.
Math. 15 (1972), §4.1, Remarques 2), p. 294, and §5.1, p. 303), R6a (`TateThm2`, Tate, Invent.
Math. 23 (1974), Thm 2, p. 187) and G1 (`G1LocalGood`). Let `E/ℚ` with `[E.IsElliptic]` and
integral coefficients `E.aᵢ = aᵢ`, minimal at every prime; `p` a prime (`[Fact p.Prime]`) of
good reduction; `ℓ ≠ p` a prime; and `IsTateRep E ℓ ρ` in a basis `b`. The adapter supplies
(i) the ellipticity of `Ẽ_p = ⟨a₁, …, a₆⟩` over `ZMod p` (`TateRep.isElliptic_reduction`),
(ii) the Frobenius `σ_p` of `𝔽̄_p` (`TateRep.frobenius`) and (iii) a `ℤ_ℓ`-basis `b'` of
`T_ℓ(Ẽ_p)` (`TateRep.basisReduction`). Then `ρ` is unramified at `p` (R6S′ (i): Mathlib's
inertia at every `v | p` acts trivially on `T_ℓ E`, so `ρ(τ) = 1`), and at every arithmetic
Frobenius `σ` at a place `v | p`: `tr ρ(σ)` is the image of `tr A` for the matrix `A` of
`ρ_{E,ℓ}(σ)` in `b`; (iv) `tr A = tr B` for the matrix `B` of `σ_p` on `T_ℓ(Ẽ_p)` in `b'`
(R6S′ (ii), coefficient of `T` in `det(1 − T·A)`); `Card Ẽ_p(𝔽_p) = 1 − tr B + p` (R6a at
`k = ZMod p`); and `p + 1 − Card Ẽ_p(𝔽_p) = E.LFunction p` (G1). -/
theorem goodTraceOfSerre_holds : GoodTraceOfSerre := by
  intro hR6S hR6a hG1 E _ a₁ a₂ a₃ a₄ a₆ ha hmin p _ hgood ℓ _ hℓp ρ hρ
  obtain ⟨b, hb⟩ := hρ
  have hell : (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)).IsElliptic :=
    TateRep.isElliptic_reduction ha hgood
  obtain ⟨hunr, hfrob⟩ := hR6S E a₁ a₂ a₃ a₄ a₆ ha hmin p hgood ℓ hℓp
  refine ⟨fun v hv τ hτ ↦ (TateRep.toHom_eq_one_iff b hb _).2 (hunr v hv τ hτ),
    fun v σ hv hσ ↦ ?_⟩
  have htr := TateRep.trace_eq_of_charpolyRev_eq
    (hfrob v σ hv hσ (TateRep.frobenius p) (TateRep.frobenius_apply p) b
      (TateRep.basisReduction _ ℓ (TateRep.natCast_algebraicClosure_ne_zero hℓp)))
  have hcount := (hR6a (ZMod p) (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod p)) ℓ
    (TateRep.natCast_zmod_ne_zero hℓp) (TateRep.frobenius p)
    (fun x ↦ by rw [TateRep.frobenius_apply, ZMod.card])
    (TateRep.basisReduction _ ℓ (TateRep.natCast_algebraicClosure_ne_zero hℓp))).1
  rw [ZMod.card] at hcount
  have hG := hG1 E a₁ a₂ a₃ a₄ a₆ ha p hgood
  have htrA : (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).trace =
      ((E.LFunction p : ℤ) : ℤ_[ℓ]) := by
    rw [htr, hG]
    push_cast
    linear_combination hcount
  rw [hb, ← AddMonoidHom.map_trace, htrA, map_intCast]

/-- **Concrete inhabitant.** For `E : y² = x³ − x` (discriminant `64`, so `[E.IsElliptic]`) and
`ℓ = 2`, some `ρ : GaloisRep 2 2` satisfies `IsTateRep E 2 ρ` (`tateRepExists_holds` (i)): the
data-carrying hypotheses `IsTateRep E ℓ ρ` of `SerreToTate` and `GoodTraceDictionary` are
satisfiable. -/
theorem exists_isTateRep_y_sq_eq_x_cube_sub_x :
    ∃ ρ : GaloisRep 2 2, IsTateRep (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) 2 ρ := by
  have : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩
  exact (tateRepExists_holds _ 2).1

end ZInQ.Manuscript.PoleS12.HRankV1
