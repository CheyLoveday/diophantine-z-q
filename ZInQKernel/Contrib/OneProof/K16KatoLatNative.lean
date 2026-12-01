import ZInQKernel.Contrib.OneProof.K16KatoE1

/-! # Native lattice facts: the comparison index `cE` and the continuity of `L(1)`

For `W : KatoNewformRep E'` and any `KatoLattice W` `L` (no further hypotheses):

* `katoExistsPow_of_mem_span`, `katoExistsPow_fg`: a finitely generated `ℤ₂`-submodule `P` of `V`
  has a uniform `2`-power multiple inside any `ℤ₂`-submodule `Q` spanning `V` over `ℚ₂`.
* `katoTateLat_span`: `e(1 ⊗ T₂E')` spans `V`.
* `katoLatIdx L` (`cE`), `katoLatIdx_spec`: `∀ v ∈ L, 2^{cE} v ∈ e(1 ⊗ T₂E')`;
  `katoLatIdx'`, `katoLatIdx'_spec`: `∀ w ∈ e(1 ⊗ T₂E'), 2^{c'} w ∈ L`.
* **`katoL1Cont`**: `KatoContinuous L (katoL1Rep W L)`, from the continuity of `T₂E'`
  (`katoContinuous_ellTateTwistRep`), the equivariance of `ι`, and the two index inclusions.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoModular

section Native

variable {E' : WeierstrassCurve ℚ}

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable (W : KatoNewformRep E')

theorem katoZ2_smul_eq (c : ℤ_[2]) (v : W.V) : c • v = (c : ℚ_[2]) • v :=
  (algebraMap_smul ℚ_[2] c v).symm

/-- Every `r ∈ ℚ₂` has `2^k r ∈ ℤ₂` for some `k`. -/
theorem katoExists_two_pow_mul_int (r : ℚ_[2]) : ∃ k : ℕ, ‖(2 : ℚ_[2]) ^ k * r‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖r‖ (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    exact_mod_cast this
  rw [h2, inv_pow]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hk.le

/-- **An element of the `ℚ₂`-span of `Q` has a `2`-power multiple in `Q`.** -/
theorem katoExistsPow_of_mem_span (Q : Submodule ℤ_[2] W.V) {v : W.V}
    (hv : v ∈ Submodule.span ℚ_[2] (Q : Set W.V)) : ∃ c : ℕ, (2 : ℤ_[2]) ^ c • v ∈ Q := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact Q.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [smul_add]
    refine Q.add_mem ?_ ?_
    · rw [pow_add, mul_comm, mul_smul]
      exact Q.smul_mem _ ha
    · rw [pow_add, mul_smul]
      exact Q.smul_mem _ hb
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨k, hk⟩ := katoExists_two_pow_mul_int r
    obtain ⟨u, hu⟩ : ∃ u : ℤ_[2], (u : ℚ_[2]) = (2 : ℚ_[2]) ^ k * r := ⟨⟨_, hk⟩, rfl⟩
    refine ⟨a + k, ?_⟩
    have key : (2 : ℤ_[2]) ^ (a + k) • (r • x) = u • ((2 : ℤ_[2]) ^ a • x) := by
      rw [katoZ2_smul_eq, katoZ2_smul_eq W u, katoZ2_smul_eq W ((2 : ℤ_[2]) ^ a), smul_smul,
        smul_smul, hu]
      congr 1
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := map_ofNat (PadicInt.Coe.ringHom (p := 2)) 2
      push_cast
      rw [h2c]
      ring
    rw [key]
    exact Q.smul_mem _ ha

/-- **A uniform `2`-power multiple of a finitely generated `P` lies in `Q`** (`Q` spans `V`). -/
theorem katoExistsPow_fg (P Q : Submodule ℤ_[2] W.V) (hP : P.FG)
    (hQ : Submodule.span ℚ_[2] (Q : Set W.V) = ⊤) :
    ∃ c : ℕ, ∀ v ∈ P, (2 : ℤ_[2]) ^ c • v ∈ Q := by
  obtain ⟨G, rfl⟩ := hP
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨0, fun v hv => ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, smul_zero]
    exact Q.zero_mem
  | insert g G _ ih =>
    obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ := katoExistsPow_of_mem_span W Q (v := g) (by rw [hQ]; exact Submodule.mem_top)
    refine ⟨c₁ + c₂, fun v hv => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hv
    obtain ⟨a, w, hw, rfl⟩ := hv
    rw [smul_add, smul_comm _ a]
    refine Q.add_mem (Q.smul_mem a ?_) ?_
    · rw [pow_add, mul_smul]
      exact Q.smul_mem _ hc₂
    · rw [pow_add, mul_comm, mul_smul]
      exact Q.smul_mem _ (hc₁ w hw)

variable [E'.IsElliptic]

omit [E'.IsElliptic] in
/-- **`e(1 ⊗ T₂E')` spans `V` over `ℚ₂`.** -/
theorem katoTateLat_span : Submodule.span ℚ_[2] (katoTateLat W : Set W.V) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← W.e.apply_symm_apply v]
  induction W.e.symm v using TensorProduct.inductionOn with
  | tmul q t =>
    have h : W.e (q ⊗ₜ t) = q • W.e (1 ⊗ₜ t) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ q (Submodule.subset_span ⟨t, rfl⟩)
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem katoTateLat_fg : (katoTateLat W).FG := by
  rw [katoTateLat_eq, LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

variable {W} (L : KatoLattice W)

omit [E'.IsElliptic] in
theorem katoLatIdx_exists : ∃ c : ℕ, ∀ v ∈ L.L, (2 : ℤ_[2]) ^ c • v ∈ katoTateLat W :=
  katoExistsPow_fg W L.L (katoTateLat W) L.fg (katoTateLat_span W)

/-- **The comparison exponent `cE`** of `L` in `e(1 ⊗ T₂E')` (tex 6920–6921). -/
def katoLatIdx : ℕ := Classical.choose (katoLatIdx_exists L)

omit [E'.IsElliptic] in
theorem katoLatIdx_spec : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ katoLatIdx L • v ∈ katoTateLat W :=
  Classical.choose_spec (katoLatIdx_exists L)

theorem katoLatIdx'_exists : ∃ c : ℕ, ∀ w ∈ katoTateLat W, (2 : ℤ_[2]) ^ c • w ∈ L.L :=
  katoExistsPow_fg W (katoTateLat W) L.L (katoTateLat_fg W) L.span_eq

/-- The reverse exponent: `2^{c'} e(1 ⊗ T₂E') ⊆ L`. -/
def katoLatIdx' : ℕ := Classical.choose (katoLatIdx'_exists L)

theorem katoLatIdx'_spec : ∀ w ∈ katoTateLat W, (2 : ℤ_[2]) ^ katoLatIdx' L • w ∈ L.L :=
  Classical.choose_spec (katoLatIdx'_exists L)

/-- **`L(1)` is continuous** (for every stable lattice `L`). -/
theorem katoL1Cont : KatoContinuous L.L (katoL1Rep W L) := by
  intro n v
  set cE := katoLatIdx L
  set c' := katoLatIdx' L
  have hT : KatoContinuous (ellTate E' katoGTOmega) (katoRTTwistRep E' 1) :=
    katoRTTwistRep_cont 1 (by rw [MonoidHom.ker_one]; exact isOpen_univ)
  set t := katoTateIncl L cE (katoLatIdx_spec L) v
  have hset : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      ∃ u, katoL1Rep W L σ v - v = (2 ^ n : ℤ_[2]) • u} =
      (MulAction.stabilizer (katoGTOmega ≃ₐ[ℚ] katoGTOmega)
        (katoNATMk L.L (katoL1Rep W L) n v) : Set _) := by
    ext σ
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
    rfl
  rw [hset]
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _
    (katoNATMk (ellTate E' katoGTOmega) (katoRTTwistRep E' 1) (n + cE + c') t)) ?_
    (katoNATLevel_isOpen _ _ hT _ _)
  intro σ hσ
  have hσ' : σ • katoNATMk (ellTate E' katoGTOmega) (katoRTTwistRep E' 1) (n + cE + c') t =
      katoNATMk (ellTate E' katoGTOmega) (katoRTTwistRep E' 1) (n + cE + c') t := hσ
  rw [katoNATLevel_smul_mk, katoNATMk_eq_iff] at hσ'
  obtain ⟨s, hs⟩ := hσ'
  rw [katoRTTwistRep_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] at hs
  have hsL := katoLatIdx'_spec L (katoTateMap W s) ⟨s, rfl⟩
  set m : L.L := ⟨(2 : ℤ_[2]) ^ c' • katoTateMap W s, hsL⟩
  rw [MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
  refine ⟨m, Subtype.ext ?_⟩
  -- `2^{cE} (κρ(σ) v − v) = e(ρ_{E'}(σ) t − t) = 2^{n+cE} m`
  have h1 : katoTateMap W (katoTateIncl L cE (katoLatIdx_spec L) (katoL1Rep W L σ v)) -
      katoTateMap W t = katoTateMap W ((2 ^ (n + cE + c') : ℤ_[2]) • s) := by
    rw [katoTateIncl_equivariant, ← map_sub, ← hs]
  rw [katoTateMap_katoTateIncl, katoTateMap_katoTateIncl, map_smul, ← smul_sub] at h1
  have h2 : ((2 : ℤ_[2]) ^ cE : ℤ_[2]) • (((katoL1Rep W L σ v : L.L) : W.V) - (v : W.V)) =
      ((2 : ℤ_[2]) ^ cE : ℤ_[2]) • (((2 ^ n : ℤ_[2]) • m : L.L) : W.V) := by
    rw [h1]
    change _ = (2 : ℤ_[2]) ^ cE • ((2 ^ n : ℤ_[2]) • ((2 : ℤ_[2]) ^ c' • katoTateMap W s))
    rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
    congr 2
    omega
  rw [katoZ2_smul_eq, katoZ2_smul_eq W ((2 : ℤ_[2]) ^ cE)] at h2
  have h0 : (((2 : ℤ_[2]) ^ cE : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    rw [PadicInt.coe_pow]
    exact pow_ne_zero _ (by norm_num)
  exact smul_right_injective W.V h0 h2

end Native

end ZInQ.Manuscript.RC.KatoSupport
