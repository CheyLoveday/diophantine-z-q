import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.PAdicHodge.Basic

/-! # The `2`-adic Tate representation of an elliptic curve as a representation of `G_{ℚ₂}`

The native carriers for Appendix E's local data at `2`, over `G_{ℚ₂} = GK 2 ⊥ = Gal(ℚ̄₂/ℚ₂)`:

* `T2E E : TopRep ℤ₂ G_{ℚ₂}`: the Tate module `T₂(E) = lim_n E[2ⁿ](ℚ̄)` (Tau Ceti's Tate module of `E(ℚ̄)`,
  `ℚ̄ = algebraicClosure ℚ ℚ̄₂`) with its inverse-limit topology, `G_{ℚ₂}` acting through restriction to `ℚ̄`
  (`ellTateRepRestrict`); the action is jointly continuous (`isContAct_T2E`).
* `V2E E : TopRep ℚ₂ G_{ℚ₂}`: `V₂(E) = ℚ₂ ⊗_{ℤ₂} T₂(E)` with the `ℚ₂`-module topology, `g` acting by
  `1 ⊗ g`; jointly continuous for elliptic `E` (`isContAct_V2E`), of dimension `2` (`finrank_V2E`).
* `iotaE E : T₂(E) → V₂(E)`, `t ↦ 1 ⊗ t`: semilinear, continuous, equivariant and injective, with
  `V₂(E) = ⋃ₙ 2⁻ⁿ ι(T₂(E))` (`iotaE_smul`, `continuous_iotaE`, `iotaE_equivariant`, `iotaE_injective`,
  `iotaE_span`); these are the hypotheses of `H¹(T) → H¹(V)` and of its torsion kernel.

The continuity of `ι` rests on the continuity of the coordinates of a `ℤ₂`-basis of `T₂(E)`: the kernel of
the projection to level `n` is open and equals `2ⁿ T₂(E)` (`continuous_tateBasis_coord`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

section General

variable (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω] [Algebra F Ω]
  [IsAlgClosed Ω] [DecidableEq Ω]

/-- Each `σ ∈ Gal(Ω/F)` acts continuously on `T₂(E)`. -/
theorem continuous_ellTateRepRestrict_apply (σ : Ω ≃ₐ[F] Ω) :
    Continuous (ellTateRepRestrict E F Ω σ) := by
  have h : Continuous fun t : ellTate E (algebraicClosure ℚ Ω) =>
      ellTateRepRestrict E F Ω ((σ, t) : (Ω ≃ₐ[F] Ω) × ellTate E (algebraicClosure ℚ Ω)).1
        ((σ, t) : (Ω ≃ₐ[F] Ω) × ellTate E (algebraicClosure ℚ Ω)).2 :=
    (continuous_ellTateRepRestrict E F Ω).comp ((continuous_const (y := σ)).prodMk continuous_id)
  exact h.congr fun _ => rfl

end General

/-- The decidable equality fixed on `ℚ̄₂` (classical). -/
@[instance_reducible] def decEqQ2bar : DecidableEq (PadicAlgCl 2) := Classical.decEq _

attribute [local instance] decEqQ2bar

section Tate

variable (E : WeierstrassCurve ℚ)

/-- The carrier of `T₂(E)`: the Tate module of `E(ℚ̄)`, `ℚ̄ = algebraicClosure ℚ ℚ̄₂`. -/
abbrev T2Carrier : Type := ellTate E (algebraicClosure ℚ (PadicAlgCl 2))

/-- The action of `g ∈ G_{ℚ₂}` on `T₂(E)`, a continuous `ℤ₂`-linear map. -/
def tateRho (g : GK 2 ⊥) : T2Carrier E →L[ℤ_[2]] T2Carrier E :=
  ⟨(ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) (g : GQp 2)).toLinearMap,
    continuous_ellTateRepRestrict_apply E (g : GQp 2)⟩

theorem tateRho_apply (g : GK 2 ⊥) (t : T2Carrier E) :
    tateRho E g t = ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) (g : GQp 2) t := rfl

/-- The action of `G_{ℚ₂}` on `T₂(E)`. -/
def tateRhoHom : GK 2 ⊥ →* (T2Carrier E →L[ℤ_[2]] T2Carrier E) where
  toFun := tateRho E
  map_one' := ContinuousLinearMap.ext fun t => by
    rw [tateRho_apply, OneMemClass.coe_one, map_one]
    rfl
  map_mul' g g' := ContinuousLinearMap.ext fun t => by
    rw [tateRho_apply, Subgroup.coe_mul, map_mul]
    rfl

/-- **`T₂(E)` as a topological `ℤ₂`-representation of `G_{ℚ₂}`.** -/
def T2E : TopRep.{0} ℤ_[2] (GK 2 ⊥) := TopRep.of (ContRepresentation.ofMonoidHom (tateRhoHom E))

theorem T2E_ρ_apply (g : GK 2 ⊥) (t : T2Carrier E) :
    (T2E E).ρ g t = ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) (g : GQp 2) t := rfl

/-- The action of `G_{ℚ₂}` on `T₂(E)` is jointly continuous. -/
theorem continuous_tateRho :
    Continuous fun x : GK 2 ⊥ × T2Carrier E => tateRho E x.1 x.2 :=
  ((continuous_ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2)).comp
    (continuous_subtype_val.prodMap continuous_id)).congr fun _ => rfl

/-- The action of `G_{ℚ₂}` on `T₂(E)` is jointly continuous (`IsContAct`). -/
theorem isContAct_T2E : IsContAct (T2E E) := continuous_tateRho E

end Tate

section Rational

variable (E : WeierstrassCurve ℚ)

/-- The carrier of `V₂(E) = ℚ₂ ⊗_{ℤ₂} T₂(E)`. -/
abbrev V2Carrier : Type := ℚ_[2] ⊗[ℤ_[2]] T2Carrier E

/-- The topology of `V₂(E)`: the `ℚ₂`-module topology. -/
@[instance_reducible] def v2Top : TopologicalSpace (V2Carrier E) := moduleTopology ℚ_[2] (V2Carrier E)

attribute [local instance] v2Top

theorem v2_isModuleTopology : IsModuleTopology ℚ_[2] (V2Carrier E) := ⟨rfl⟩

attribute [local instance] v2_isModuleTopology

theorem v2_continuousSMul : ContinuousSMul ℚ_[2] (V2Carrier E) :=
  IsModuleTopology.toContinuousSMul ℚ_[2] (V2Carrier E)

attribute [local instance] v2_continuousSMul

theorem v2_isTopologicalAddGroup : IsTopologicalAddGroup (V2Carrier E) :=
  { toContinuousAdd := IsModuleTopology.toContinuousAdd ℚ_[2] (V2Carrier E)
    toContinuousNeg := ⟨by simpa only [neg_one_smul] using
      (continuous_const_smul (-1 : ℚ_[2]) : Continuous fun x : V2Carrier E => (-1 : ℚ_[2]) • x)⟩ }

attribute [local instance] v2_isTopologicalAddGroup

/-- The action of `g ∈ G_{ℚ₂}` on `V₂(E)`: `1 ⊗ g`. -/
def v2Rho (g : GK 2 ⊥) : V2Carrier E →L[ℚ_[2]] V2Carrier E where
  toLinearMap := (tateRhoHom E g).toLinearMap.baseChange ℚ_[2]
  cont := IsModuleTopology.continuous_of_linearMap _

theorem v2Rho_tmul (g : GK 2 ⊥) (a : ℚ_[2]) (t : T2Carrier E) :
    v2Rho E g (a ⊗ₜ t) = a ⊗ₜ tateRho E g t := rfl

/-- The action of `G_{ℚ₂}` on `V₂(E)`. -/
def v2RhoHom : GK 2 ⊥ →* (V2Carrier E →L[ℚ_[2]] V2Carrier E) where
  toFun := v2Rho E
  map_one' := ContinuousLinearMap.coe_injective (by
    change (tateRhoHom E 1).toLinearMap.baseChange ℚ_[2] = _
    rw [map_one, ContinuousLinearMap.toLinearMap_one, LinearMap.baseChange_one,
      ContinuousLinearMap.toLinearMap_one])
  map_mul' g g' := ContinuousLinearMap.coe_injective (by
    change (tateRhoHom E (g * g')).toLinearMap.baseChange ℚ_[2] = _
    rw [map_mul, ContinuousLinearMap.toLinearMap_mul, LinearMap.baseChange_mul,
      ContinuousLinearMap.toLinearMap_mul]
    rfl)

/-- **`V₂(E) = ℚ₂ ⊗_{ℤ₂} T₂(E)` as a topological `ℚ₂`-representation of `G_{ℚ₂}`.** -/
def V2E : TopRep.{0} ℚ_[2] (GK 2 ⊥) := TopRep.of (ContRepresentation.ofMonoidHom (v2RhoHom E))

theorem V2E_ρ_apply (g : GK 2 ⊥) (v : V2Carrier E) : (V2E E).ρ g v = v2Rho E g v := rfl

/-- **`ι : T₂(E) → V₂(E)`, `t ↦ 1 ⊗ t`** (on the carriers; it is a map `T2E E →+ V2E E`). -/
def iotaE : T2Carrier E →+ V2Carrier E := (TensorProduct.mk ℤ_[2] ℚ_[2] (T2Carrier E) 1).toAddMonoidHom

theorem iotaE_apply (t : T2Carrier E) : iotaE E t = (1 : ℚ_[2]) ⊗ₜ t := rfl

/-- `ι` is semilinear along `ℤ₂ → ℚ₂`. -/
theorem iotaE_smul (c : ℤ_[2]) (t : T2Carrier E) : iotaE E (c • t) = (c : ℚ_[2]) • iotaE E t := by
  change (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (c • t) = (c : ℚ_[2]) • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] t)
  rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[2] c]
  rfl

/-- `ι` is equivariant. -/
theorem iotaE_equivariant (g : GK 2 ⊥) (t : T2Carrier E) :
    iotaE E (tateRho E g t) = v2Rho E g (iotaE E t) := rfl

section Elliptic

variable [E.IsElliptic]

/-- A `ℤ₂`-basis of `T₂(E)` (`T₂(E)` is free of rank `2`). -/
def tateBasis : Module.Basis (Fin 2) ℤ_[2] (T2Carrier E) :=
  Module.finBasisOfFinrankEq ℤ_[2] (T2Carrier E) (finrank_ellTate E (algebraicClosure ℚ (PadicAlgCl 2)))

/-- **The coordinates of a basis of `T₂(E)` are continuous**: the kernel of the projection to level `n`
is open and lies in `2ⁿ T₂(E)`. -/
theorem continuous_tateBasis_coord (i : Fin 2) : Continuous ((tateBasis E).coord i) := by
  refine continuous_of_continuousAt_zero ((tateBasis E).coord i) ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hopen : IsOpen {t : T2Carrier E | TauCeti.TateModule.proj n t = 0} :=
    (TauCeti.TateModule.isLocallyConstant_proj n).isOpen_fiber 0
  filter_upwards [hopen.mem_nhds (map_zero (TauCeti.TateModule.proj (p := 2) n))] with t ht
  obtain ⟨y, rfl⟩ := TauCeti.TateModule.proj_eq_zero_iff.mp ht
  rw [dist_zero_right, map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow, PadicInt.norm_p_pow]
  calc (2 : ℝ) ^ (-(n : ℤ)) * ‖(tateBasis E).coord i y‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ)⁻¹ ^ n := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hn

/-- `ι t = ∑ᵢ tᵢ • (1 ⊗ bᵢ)` in the basis `b = tateBasis E`. -/
theorem iotaE_eq_sum (t : T2Carrier E) :
    iotaE E t = ∑ i, ((tateBasis E).coord i t : ℚ_[2]) • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (tateBasis E) i) := by
  conv_lhs => rw [← (tateBasis E).sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact iotaE_smul E _ _

/-- **`ι` is continuous.** -/
theorem continuous_iotaE : Continuous (iotaE E) := by
  have h : (iotaE E : T2Carrier E → V2Carrier E) =
      fun t => ∑ i, ((tateBasis E).coord i t : ℚ_[2]) • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] (tateBasis E) i) :=
    funext (iotaE_eq_sum E)
  rw [h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_smul.comp
    ((continuous_subtype_val.comp (continuous_tateBasis_coord E i)).prodMk continuous_const)

/-- **`ι` is injective.** -/
theorem iotaE_injective : Function.Injective (iotaE E) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have h := congrArg (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).repr ht
  rw [map_zero] at h
  change (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).repr ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] t) = 0 at h
  rw [Algebra.TensorProduct.basis_repr_tmul, one_smul] at h
  apply (tateBasis E).repr.injective
  refine Finsupp.ext fun i => ?_
  have hi := DFunLike.congr_fun h i
  rw [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at hi
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact PadicInt.coe_eq_zero.mp hi

/-- **`V₂(E) = ⋃ₙ 2⁻ⁿ ι(T₂(E))`.** -/
theorem iotaE_span (v : V2Carrier E) :
    ∃ (n : ℕ) (t : T2Carrier E), ((2 : ℕ) : ℚ_[2]) ^ n • v = iotaE E t := by
  set bV := Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖bV.repr v 0‖ + ‖bV.repr v 1‖) (by norm_num : (1 : ℝ) < 2)
  have hz : ∀ i, ‖((2 : ℕ) : ℚ_[2]) ^ n * bV.repr v i‖ ≤ 1 := by
    intro i
    have hi : ‖bV.repr v i‖ ≤ ‖bV.repr v 0‖ + ‖bV.repr v 1‖ := by
      fin_cases i
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    rw [norm_mul, Padic.norm_p_pow]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    calc ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) * ‖bV.repr v i‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := by
          push_cast
          exact mul_le_mul_of_nonneg_left (hi.trans hn.le) h2.le
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  let z : Fin 2 → ℤ_[2] := fun i => ⟨_, hz i⟩
  refine ⟨n, ∑ i, z i • (tateBasis E) i, ?_⟩
  rw [map_sum]
  conv_lhs => rw [← bV.sum_repr v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iotaE_smul, iotaE_apply, smul_smul, Algebra.TensorProduct.basis_apply]

/-- `V₂(E)` is finite-dimensional (a theorem, to be used as a local instance). -/
theorem finiteDimensional_V2E : FiniteDimensional ℚ_[2] (V2E E) :=
  Module.Finite.base_change ℤ_[2] ℚ_[2] (T2Carrier E)

/-- `dim_{ℚ₂} V₂(E) = 2`. -/
theorem finrank_V2E : Module.finrank ℚ_[2] (V2E E) = 2 :=
  (Module.finrank_eq_card_basis (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E))).trans (Fintype.card_fin 2)

/-- The action on `V₂(E)` in the basis `1 ⊗ bᵢ`. -/
theorem v2Rho_eq_sum (g : GK 2 ⊥) (v : V2Carrier E) :
    v2Rho E g v = ∑ i, (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).coord i v •
      iotaE E (tateRho E g ((tateBasis E) i)) := by
  conv_lhs => rw [← (Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.TensorProduct.basis_apply]
  rfl

/-- **The action of `G_{ℚ₂}` on `V₂(E)` is jointly continuous.** -/
theorem continuous_v2Rho : Continuous fun x : GK 2 ⊥ × V2Carrier E => v2Rho E x.1 x.2 := by
  have hcoord : ∀ i, Continuous ((Algebra.TensorProduct.basis ℚ_[2] (tateBasis E)).coord i) :=
    fun i => IsModuleTopology.continuous_of_linearMap _
  have hT : ∀ i, Continuous fun g : GK 2 ⊥ => tateRho E g ((tateBasis E) i) := fun i => by
    have h : Continuous fun g : GK 2 ⊥ =>
        tateRho E ((g, (tateBasis E) i) : GK 2 ⊥ × T2Carrier E).1
          ((g, (tateBasis E) i) : GK 2 ⊥ × T2Carrier E).2 :=
      (continuous_tateRho E).comp (continuous_id.prodMk (continuous_const (y := (tateBasis E) i)))
    exact h.congr fun _ => rfl
  simp_rw [v2Rho_eq_sum]
  exact continuous_finsetSum _ fun i _ => continuous_smul.comp
    (((hcoord i).comp continuous_snd).prodMk ((continuous_iotaE E).comp ((hT i).comp continuous_fst)))

/-- The action of `G_{ℚ₂}` on `V₂(E)` is jointly continuous (`IsContAct`). -/
theorem isContAct_V2E : IsContAct (V2E E) := continuous_v2Rho E

end Elliptic

end Rational

end ZInQ.Manuscript.RC.Even.ExpStar
