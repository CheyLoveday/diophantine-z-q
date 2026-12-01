import ZInQKernel.Contrib.OneProof.RC.Even.AppEResShapiro

/-!
# E8: Mackey at the real place, `H^q(H_ℝ, Ind_n) ≅ Ind_n`, and the restriction square vs `resE7`

* `h1CM`, `h2CM`: for `c` of order two and a discrete `𝔽₂`-module `M` with trivial `⟨c⟩`-action,
  `H¹(⟨c⟩, M) ≃ M` (`[f] ↦ f(c)`) and `H²(⟨c⟩, M) ≃ M` (`[f] ↦ f(c, c) + f(1, 1)`); the `𝔽₂`-valued
  case is E7's `h1C`, `h2C`.
* `cocycle1_conj`, `cocycle2_conj`: **conjugation acts trivially** on trivial-coefficient cocycles at
  an involution: `ψ(k h k⁻¹) = ψ(h)` and, when `h² = 1`, `ψ(k h k⁻¹, k h k⁻¹) = ψ(h, h)`.
* `mackey1`, `mackey2` (**the Mackey square**): `H_ℝ = ⟨conjE7 S⟩ ⊆ H_n` acts trivially on `Ind_n`;
  under `h1CM`/`h2CM`, the coordinate `x` of the restriction to `H_ℝ` of the class induced from
  `[ψ] ∈ H^q(H_n, 𝔽₂)` is the invariant (`h1C`/`h2C`) of the restriction of `[ψ]` to
  `⟨cE7 h2 n x⁻¹⟩` (E7's `resE7`, with its `q.out` representatives), for every coset `x`, the trivial
  one included (there by `cocycle1_conj`/`cocycle2_conj`). `mackeyE7_1`, `mackeyE7_2`: the same for
  every class of `H^q(G_S, Ind_n)`, through Shapiro.
* `exists_res1_eq`, `exists_res2_eq`: restriction `H^q(G_S, Ind_n) → H^q(H_ℝ, Ind_n)` is onto
  (`q = 1, 2`), from E7's real surjectivity (`real_surj_H1`, `real_surj_H2`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT TauCeti.ContCohomology

/-! ### `H^q(⟨c⟩, M) ≃ M` for a trivial `𝔽₂`-module `M` -/

section Generic

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] {c : Γ}
  {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Subgroup.zpowers c) M] [ContinuousSMul (Subgroup.zpowers c) M]

omit [TopologicalSpace M] [DiscreteTopology M] in
theorem add_self_zmod2 (m : M) : m + m = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2) m, h, zero_smul]

omit [IsTopologicalGroup Γ] [T2Space Γ] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Subgroup.zpowers c) M] [ContinuousSMul (Subgroup.zpowers c) M] in
/-- A homomorphism `⟨c⟩ → Multiplicative M` with value `m` at `c` (`m + m = 0`). -/
def charOfM (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (m : M) :
    Subgroup.zpowers c →* Multiplicative M := by
  classical
  exact
  { toFun := fun x => if x = 1 then 1 else Multiplicative.ofAdd m
    map_one' := ite_eq_left rfl
    map_mul' := fun x y => by
      rcases zpowers_cases hc2 x with rfl | rfl <;> rcases zpowers_cases hc2 y with rfl | rfl
      · simp
      · simp
      · simp
      · rw [cC_mul_cC hc2, ite_eq_left rfl, ite_eq_right (cC_ne_one hc1), ← ofAdd_add,
          add_self_zmod2, ofAdd_zero] }

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction (Subgroup.zpowers c) M]
  [ContinuousSMul (Subgroup.zpowers c) M] in
theorem charOfM_cC (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (m : M) :
    charOfM hc2 hc1 m (cC c) = Multiplicative.ofAdd m := by
  simp [charOfM, cC_ne_one hc1]

/-- Evaluation at `c` of continuous homomorphisms `⟨c⟩ → M`. -/
def evHomM (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) :
    Additive (ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative M)) ≃+ M :=
  AddEquiv.ofBijective
    ({ toFun := fun φ => Multiplicative.toAdd (Additive.toMul φ (cC c))
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      Additive (ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative M)) →+ M)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      apply Additive.toMul.injective
      ext x
      rcases zpowers_cases hc2 x with rfl | rfl
      · simp
      · exact hφ,
     fun m => by
      have := discreteTopology_zpowers hc2
      refine ⟨Additive.ofMul
        ({ toMonoidHom := charOfM hc2 hc1 m
           continuous_toFun := continuous_of_discreteTopology } :
          ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative M)), ?_⟩
      change Multiplicative.toAdd (charOfM hc2 hc1 m (cC c)) = m
      rw [charOfM_cC, toAdd_ofAdd]⟩

/-- **`H¹(⟨c⟩, M) ≃ M`**, `[f] ↦ f(c)`, for a trivial `𝔽₂`-module `M`. -/
def h1CM (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) :
    H1 (Subgroup.zpowers c) M ≃+ M :=
  (H1EquivOfSmulEqSelf htriv).trans (evHomM hc2 hc1)

omit [IsTopologicalGroup Γ] in
theorem h1CM_mk (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1)
    (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) (f : Z1 (Subgroup.zpowers c) M) :
    h1CM hc2 hc1 htriv (f : H1 (Subgroup.zpowers c) M) = (f : Subgroup.zpowers c → M) (cC c) := by
  rw [h1CM, AddEquiv.trans_apply, H1EquivOfSmulEqSelf_mk]
  change Multiplicative.toAdd (Additive.toMul (Z1EquivOfSmulEqSelf htriv f) (cC c)) = _
  rw [Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]

omit [T2Space Γ] [IsTopologicalGroup Γ] [ContinuousSMul (Subgroup.zpowers c) M] in
theorem B2_le_ker_ev2M (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) (hc2 : c ^ 2 = 1) :
    (B2 (Subgroup.zpowers c) M).addSubgroupOf (Z2 (Subgroup.zpowers c) M) ≤
      (({ toFun := fun f => (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (cC c, cC c) +
            (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1)
          map_zero' := by simp
          map_add' := fun f g => by
            simp only [AddSubgroup.coe_add, Pi.add_apply]
            abel } : Z2 (Subgroup.zpowers c) M →+ M)).ker := by
  intro f hf
  rw [AddSubgroup.mem_addSubgroupOf, mem_B2_iff'] at hf
  obtain ⟨u, -, hu⟩ := hf
  rw [AddMonoidHom.mem_ker]
  change (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (cC c, cC c) +
    (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) = 0
  rw [← hu, ← hu, cC_mul_cC hc2, htriv, htriv, one_mul]
  have h := add_self_zmod2 (u (cC c))
  rw [← h]
  abel

/-- The invariant `[f] ↦ f(c, c) + f(1, 1)` on `H²(⟨c⟩, M)`. -/
def h2LiftM (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) (hc2 : c ^ 2 = 1) :
    H2 (Subgroup.zpowers c) M →+ M :=
  QuotientAddGroup.lift _ _ (B2_le_ker_ev2M htriv hc2)

omit [T2Space Γ] in
theorem h2LiftM_mk (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) (hc2 : c ^ 2 = 1)
    (f : Z2 (Subgroup.zpowers c) M) :
    h2LiftM htriv hc2 (f : H2 (Subgroup.zpowers c) M) =
      (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (cC c, cC c) +
        (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) := rfl

theorem h2LiftM_surjective (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m)
    (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : Function.Surjective (h2LiftM htriv hc2) := by
  classical
  have := discreteTopology_zpowers hc2
  have hne := cC_ne_one hc1
  have hcc := cC_mul_cC hc2
  intro m
  let f : Subgroup.zpowers c × Subgroup.zpowers c → M := fun p => if p = (cC c, cC c) then m else 0
  have hf : f ∈ Z2 (Subgroup.zpowers c) M := by
    refine mem_Z2_iff.2 ⟨continuous_of_discreteTopology, fun g h j => ?_⟩
    rw [htriv]
    rcases zpowers_cases hc2 g with rfl | rfl <;> rcases zpowers_cases hc2 h with rfl | rfl <;>
      rcases zpowers_cases hc2 j with rfl | rfl <;> simp [f, hne.symm, hcc]
  refine ⟨((⟨f, hf⟩ : Z2 (Subgroup.zpowers c) M) : H2 (Subgroup.zpowers c) M), ?_⟩
  rw [h2LiftM_mk]
  change f (cC c, cC c) + f (1, 1) = m
  simp [f, hne.symm]

theorem h2LiftM_injective (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m)
    (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : Function.Injective (h2LiftM htriv hc2) := by
  classical
  have := discreteTopology_zpowers hc2
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    rw [h2LiftM_mk] at hx
    rw [H2pi_eq_zero_iff, mem_B2_iff']
    have hf1 : ∀ g, (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, g) =
        (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) :=
      map_one_fst_of_mem_Z2 f.2
    have hf2 : ∀ g, (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (g, 1) =
        (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) := fun g => by
      rw [map_one_snd_of_mem_Z2 f.2 g, htriv]
    have hcc : (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (cC c, cC c) =
        -(f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) := eq_neg_of_add_eq_zero_left hx
    have hne := cC_ne_one hc1
    refine ⟨fun x => if x = 1 then (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1)
      else 0, continuous_of_discreteTopology, fun g h => ?_⟩
    rw [htriv]
    rcases zpowers_cases hc2 g with rfl | rfl <;> rcases zpowers_cases hc2 h with rfl | rfl
    · simp
    · simp [hne, hf1]
    · simp [hne, hf2]
    · simp only [hne, cC_mul_cC hc2, ite_eq_left, ite_false, hcc]
      abel

/-- **`H²(⟨c⟩, M) ≃ M`**, `[f] ↦ f(c, c) + f(1, 1)`, for a trivial `𝔽₂`-module `M`. -/
def h2CM (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) :
    H2 (Subgroup.zpowers c) M ≃+ M :=
  AddEquiv.ofBijective (h2LiftM htriv hc2)
    ⟨h2LiftM_injective htriv hc2 hc1, h2LiftM_surjective htriv hc2 hc1⟩

theorem h2CM_mk (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1)
    (htriv : ∀ (g : Subgroup.zpowers c) (m : M), g • m = m) (f : Z2 (Subgroup.zpowers c) M) :
    h2CM hc2 hc1 htriv (f : H2 (Subgroup.zpowers c) M) =
      (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (cC c, cC c) +
        (f : Subgroup.zpowers c × Subgroup.zpowers c → M) (1, 1) := rfl

end Generic

/-! ### Conjugation acts trivially on trivial-coefficient cocycles at an involution -/

section Conj

attribute [local instance] trivZ2 continuousSMul_trivZ2

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

/-- `ψ(k h k⁻¹) = ψ(h)` for a `1`-cocycle with trivial `𝔽₂` coefficients. -/
theorem cocycle1_conj (ψ : Z1 Γ (ZMod 2)) (k h : Γ) :
    (ψ : Γ → ZMod 2) (k * h * k⁻¹) = (ψ : Γ → ZMod 2) h := by
  have h1 := cocycle1_mul ψ (k * h) k⁻¹
  have h2 := cocycle1_mul ψ k h
  have h3 := cocycle1_mul ψ k k⁻¹
  rw [mul_inv_cancel, map_one_of_mem_Z1 ψ.2] at h3
  linear_combination h1 + h2 - h3

/-- `ψ(k h k⁻¹, k h k⁻¹) = ψ(h, h)` for a `2`-cocycle with trivial `𝔽₂` coefficients, `h² = 1`. -/
theorem cocycle2_conj (ψ : Z2 Γ (ZMod 2)) (k h : Γ) (hh : h * h = 1) :
    (ψ : Γ × Γ → ZMod 2) (k * h * k⁻¹, k * h * k⁻¹) = (ψ : Γ × Γ → ZMod 2) (h, h) := by
  set A := k * h * k⁻¹ with hA
  have hAk : A * k = k * h := by rw [hA]; group
  have hAA : A * A = 1 := by
    rw [hA, show k * h * k⁻¹ * (k * h * k⁻¹) = k * (h * h) * k⁻¹ by group, hh, mul_one,
      mul_inv_cancel]
  have e1 := cocycle2_id ψ k h h
  have e2 := cocycle2_id ψ A k h
  have e3 := cocycle2_id ψ A A k
  rw [hh] at e1
  rw [hAk] at e2
  rw [hAA, hAk] at e3
  have hk1 : (ψ : Γ × Γ → ZMod 2) (k, 1) = (ψ : Γ × Γ → ZMod 2) (1, 1) :=
    map_one_snd_of_mem_Z2 ψ.2 k
  have h1k : (ψ : Γ × Γ → ZMod 2) (1, k) = (ψ : Γ × Γ → ZMod 2) (1, 1) :=
    map_one_fst_of_mem_Z2 ψ.2 k
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination e1 - e2 + e3 + hk1 - h1k +
    ((ψ : Γ × Γ → ZMod 2) (A, k) - (ψ : Γ × Γ → ZMod 2) (k, h)) * htwo

end Conj

/-! ### The Mackey square at the real place -/

section Mackey

attribute [local instance] HE7_normal discreteTopology_quotE7 finite_quotE7 indAddCommGroup
  indModule indTop indDiscrete indAction indSMulComm indContSMulR indContSMul indFinite trivZ2
  continuousSMul_trivZ2 GS_t2Space

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- `H_ℝ = ⟨conjE7 S⟩` acts trivially on `Ind_n` (`conjE7 S ∈ H_n`). -/
theorem htrivInd (g : Subgroup.zpowers (conjE7 S)) (m : IndE7 h2 n) : g • m = m := by
  have hg : (g : GS S) ∈ HE7 h2 n :=
    (Subgroup.zpowers_le.2 (conjE7_mem_HE7 h2 n)) g.2
  exact smul_ind_of_mem h2 n hg m

/-- **`H¹(H_ℝ, Ind_n) ≃ Ind_n`.** -/
abbrev h1Real : H1 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+ IndE7 h2 n :=
  h1CM conjE7_sq (conjE7_ne_one h2) (htrivInd h2 n)

/-- **`H²(H_ℝ, Ind_n) ≃ Ind_n`.** -/
abbrev h2Real : H2 (Subgroup.zpowers (conjE7 S)) (IndE7 h2 n) ≃+ IndE7 h2 n :=
  h2CM conjE7_sq (conjE7_ne_one h2) (htrivInd h2 n)

/-- At a nontrivial coset, the conjugate of `c` by the section is E7's representative. -/
theorem aE7_conj_of_ne {x : GS S ⧸ HE7 h2 n} (hx : x ≠ 1) :
    aE7 h2 n x (conjE7 S) = cE7 h2 n x⁻¹ := by
  apply Subtype.ext
  rw [coe_aE7_of_mem h2 n x (conjE7_mem_HE7 h2 n), secE7_of_ne h2 n hx, inv_inv]
  rfl

/-- At the trivial coset, E7's representative is a conjugate of `c` by an element of `H_n`. -/
theorem cE7_one_eq :
    cE7 h2 n 1 = ⟨(1 : GS S ⧸ HE7 h2 n).out, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']⟩ *
      ⟨conjE7 S, conjE7_mem_HE7 h2 n⟩ *
      (⟨(1 : GS S ⧸ HE7 h2 n).out, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']⟩ : HE7 h2 n)⁻¹ := by
  apply Subtype.ext
  rfl

theorem aE7_conj_one : aE7 h2 n 1 (conjE7 S) = ⟨conjE7 S, conjE7_mem_HE7 h2 n⟩ :=
  aE7_one_left h2 n ⟨conjE7 S, conjE7_mem_HE7 h2 n⟩

/-- **The Mackey square, degree one**, for the class induced from a cocycle `ψ` on `H_n`. -/
theorem mackey1 (ψ : Z1 (HE7 h2 n) (ZMod 2)) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (h1Real h2 n (explicitRes1 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S))
        (ind1bar h2 n (ψ : H1 (HE7 h2 n) (ZMod 2))))) x =
      h1C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        (explicitRes1 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n x⁻¹))
          (ψ : H1 (HE7 h2 n) (ZMod 2))) := by
  rw [ind1bar_mk, explicitRes1_mk, h1CM_mk, h1C_res, cocyclesMap1_apply]
  change indEv h2 n (indCoch1 h2 n (ψ : HE7 h2 n → ZMod 2) (conjE7 S)) x = _
  rw [indEv_indCoch1]
  by_cases hx : x = 1
  · subst hx
    rw [aE7_conj_one, inv_one, cE7_one_eq, cocycle1_conj]
  · rw [aE7_conj_of_ne h2 n hx]

theorem coe_cC_eq {Γ : Type} [Group Γ] (c : Γ) : ((cC c : Subgroup.zpowers c) : Γ) = c := rfl

theorem subgroupSubtype_apply_eq {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G)
    (x : H) : TauCeti.ContinuousMonoidHom.subgroupSubtype H x = (x : G) := rfl

/-- **The Mackey square, degree two**, for the class induced from a cocycle `ψ` on `H_n`. -/
theorem mackey2 (ψ : Z2 (HE7 h2 n) (ZMod 2)) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (h2Real h2 n (explicitRes2 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S))
        (ind2bar h2 n (ψ : H2 (HE7 h2 n) (ZMod 2))))) x =
      h2C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        (explicitRes2 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n x⁻¹))
          (ψ : H2 (HE7 h2 n) (ZMod 2))) := by
  have hL : indEv h2 n (h2Real h2 n (explicitRes2 (GS S) (IndE7 h2 n)
      (Subgroup.zpowers (conjE7 S)) (ind2bar h2 n (ψ : H2 (HE7 h2 n) (ZMod 2))))) x =
      (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (aE7 h2 n x (conjE7 S), aE7 h2 n x (conjE7 S)) +
        (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (1, 1) := by
    rw [ind2bar_mk, explicitRes2_mk, h2CM_mk, cocyclesMap2_apply, cocyclesMap2_apply,
      AddMonoidHom.id_apply, AddMonoidHom.id_apply, coe_ind2, indEv_add, indEv_indCoch2,
      indEv_indCoch2]
    simp only [subgroupSubtype_apply_eq, coe_cC_eq, OneMemClass.coe_one]
    rw [smul_quotE7_of_mem (inv_mem (conjE7_mem_HE7 h2 n)), aE7_one_right, inv_one, one_smul,
      aE7_one_right]
  have hR : h2C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
      (explicitRes2 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n x⁻¹))
        (ψ : H2 (HE7 h2 n) (ZMod 2))) =
      (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (cE7 h2 n x⁻¹, cE7 h2 n x⁻¹) +
        (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (1, 1) := by
    rw [h2C_apply, explicitRes2_mk, h2Lift_mk, cocyclesMap2_apply, cocyclesMap2_apply]
    rfl
  rw [hL, hR]
  by_cases hx : x = 1
  · subst hx
    rw [aE7_conj_one, inv_one, cE7_one_eq, cocycle2_conj]
    exact Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_one, ← sq]; exact conjE7_sq)
  · rw [aE7_conj_of_ne h2 n hx]

/-- **The Mackey square, degree one, for every class**: under Shapiro, the coordinates of the
restriction to `H_ℝ` are the invariants of the restrictions to `⟨cE7 h2 n x⁻¹⟩`. -/
theorem mackeyE7_1 (z : H1 (GS S) (IndE7 h2 n)) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (h1Real h2 n (explicitRes1 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) z)) x =
      h1C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        (explicitRes1 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n x⁻¹))
          (shapiroE7_1 h2 n z)) := by
  have hz : z = ind1bar h2 n (shapiroE7_1 h2 n z) := (ind1bar_shap1 h2 n z).symm
  generalize shapiroE7_1 h2 n z = w at hz
  subst hz
  induction w using QuotientAddGroup.induction_on with
  | H ψ => exact mackey1 h2 n ψ x

/-- **The Mackey square, degree two, for every class.** -/
theorem mackeyE7_2 (z : H2 (GS S) (IndE7 h2 n)) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (h2Real h2 n (explicitRes2 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) z)) x =
      h2C (cE7_sq h2 n x⁻¹) (cE7_ne_one h2 n x⁻¹)
        (explicitRes2 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n x⁻¹))
          (shapiroE7_2 h2 n z)) := by
  have hz : z = ind2bar h2 n (shapiroE7_2 h2 n z) := (ind2bar_shap2 h2 n z).symm
  generalize shapiroE7_2 h2 n z = w at hz
  subst hz
  induction w using QuotientAddGroup.induction_on with
  | H ψ => exact mackey2 h2 n ψ x

/-- **Restriction to `H_ℝ` is onto in degree one** (explicit model). -/
theorem exists_res1_eq (hL1 : NSW834 S) (v : IndE7 h2 n) :
    ∃ z : H1 (GS S) (IndE7 h2 n),
      h1Real h2 n (explicitRes1 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) z) = v := by
  obtain ⟨χ, hχ⟩ := real_surj_H1 h2 n hL1 (fun q => indEv h2 n v q⁻¹)
  refine ⟨ind1bar h2 n (χ : H1 (HE7 h2 n) (ZMod 2)), ind_ext h2 n fun x => ?_⟩
  rw [mackey1, hχ, inv_inv]

/-- **Restriction to `H_ℝ` is onto in degree two** (explicit model). -/
theorem exists_res2_eq (hL1 : NSW834 S) (v : IndE7 h2 n) :
    ∃ z : H2 (GS S) (IndE7 h2 n),
      h2Real h2 n (explicitRes2 (GS S) (IndE7 h2 n) (Subgroup.zpowers (conjE7 S)) z) = v := by
  obtain ⟨y, hy⟩ := real_surj_H2 h2 n hL1 (fun q => indEv h2 n v q⁻¹)
  refine ⟨ind2bar h2 n y, ind_ext h2 n fun x => ?_⟩
  have h := mackeyE7_2 h2 n (ind2bar h2 n y) x
  rw [show shapiroE7_2 h2 n (ind2bar h2 n y) = y from shap2_ind2bar h2 n y] at h
  rw [h, hy, inv_inv]

end Mackey

end ZInQ.Manuscript.RC.Even.E7
