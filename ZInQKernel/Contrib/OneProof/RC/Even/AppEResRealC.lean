import ZInQKernel.Contrib.OneProof.RC.Even.AppEResKummer

/-!
# E7, the cohomology of a real conjugation `⟨c⟩ ≅ ℤ/2`, and the cup square

For a Hausdorff topological group `Γ` and `c ∈ Γ` of order two, `C = ⟨c⟩ = {1, c}` is finite and
discrete, and with trivial `𝔽₂` coefficients (explicit model):

* `H¹(C, 𝔽₂) ≃ 𝔽₂`, the class of `f` going to `f(c)` (`h1C`, `h1C_mk`);
* `H²(C, 𝔽₂) ≃ 𝔽₂`, the class of `f` going to `f(c, c) + f(1, 1)` (`h2C`, `h2C_mk`): this
  invariant kills `B²` since `c² = 1`, and a cocycle with invariant `0` is the coboundary of
  `u = f(1,1)·[x = 1]`.

**The cup square** (`sqZ2`): for a `1`-cocycle (continuous homomorphism) `χ : Γ → 𝔽₂`, the
`2`-cochain `(x, y) ↦ χ(x) χ(y)` is a continuous `2`-cocycle, and its restriction to `C` has
invariant `χ(c)² + χ(1)² = χ(c)` (`h2C_res_sqZ2`), while the restriction of `χ` has invariant
`χ(c)` (`h1C_res`). So restriction of `[χ ∪ χ]` to `C` is nonzero exactly when restriction of `[χ]`
is: this is how degree-two real surjectivity follows from degree one (this replaces the
manuscript's local-invariant projection).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open TauCeti.ContCohomology

attribute [local instance] trivZ2 continuousSMul_trivZ2

set_option synthInstance.maxHeartbeats 400000

section CyclicAlg

variable {Γ : Type} [Group Γ] {c : Γ}

variable (c) in
/-- `c` as an element of `⟨c⟩`. -/
def cC : Subgroup.zpowers c := ⟨c, Subgroup.mem_zpowers c⟩

theorem zpow_eq_zpow_emod_two (hc2 : c ^ 2 = 1) (k : ℤ) : c ^ k = c ^ (k % 2) := by
  have hk : k = k % 2 + 2 * (k / 2) := by omega
  conv_lhs => rw [hk]
  rw [zpow_add, zpow_mul, show c ^ (2 : ℤ) = c ^ 2 from zpow_ofNat c 2, hc2, one_zpow, mul_one]

theorem zpowers_cases (hc2 : c ^ 2 = 1) (x : Subgroup.zpowers c) : x = 1 ∨ x = cC c := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 x.2
  rw [zpow_eq_zpow_emod_two hc2] at hk
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    apply Subtype.ext
    rw [← hk, h, zpow_zero]
    rfl
  · right
    apply Subtype.ext
    rw [← hk, h, zpow_one]
    rfl

theorem cC_ne_one (hc1 : c ≠ 1) : cC c ≠ 1 := fun h => hc1 (congrArg Subtype.val h)

theorem cC_mul_cC (hc2 : c ^ 2 = 1) : cC c * cC c = 1 :=
  Subtype.ext (by rw [Subgroup.coe_mul, ← sq]; exact hc2)

theorem finite_zpowers (hc2 : c ^ 2 = 1) : Finite (Subgroup.zpowers c) :=
  Finite.of_surjective (fun b : Bool => if b then cC c else 1) fun x => by
    rcases zpowers_cases hc2 x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

end CyclicAlg

section Cyclic

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {c : Γ}

omit [IsTopologicalGroup Γ] in
theorem discreteTopology_zpowers (hc2 : c ^ 2 = 1) : DiscreteTopology (Subgroup.zpowers c) := by
  have := finite_zpowers hc2
  infer_instance

theorem zmod_two_mul_self (t : ZMod 2) : t * t = t := by
  have h : ∀ s : ZMod 2, s * s = s := by decide
  exact h t

theorem zmod_two_add_self (t : ZMod 2) : t + t = 0 := by
  have h : ∀ s : ZMod 2, s + s = 0 := by decide
  exact h t

/-! ### `H¹(⟨c⟩, 𝔽₂) ≃ 𝔽₂` -/

/-- Evaluation at `c` of continuous homomorphisms `⟨c⟩ → 𝔽₂`. -/
def evHom (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) :
    Additive (ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative (ZMod 2))) ≃+ ZMod 2 :=
  AddEquiv.ofBijective
    ({ toFun := fun φ => Multiplicative.toAdd (Additive.toMul φ (cC c))
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      Additive (ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative (ZMod 2))) →+ ZMod 2)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      apply Additive.toMul.injective
      ext x
      rcases zpowers_cases hc2 x with rfl | rfl
      · simp
      · exact hφ,
     fun t => by
      classical
      have := discreteTopology_zpowers hc2
      refine ⟨Additive.ofMul
        ({ toFun := fun x => if x = 1 then 1 else Multiplicative.ofAdd t
           map_one' := ite_eq_left rfl
           map_mul' := fun x y => ?_
           continuous_toFun := continuous_of_discreteTopology } :
          ContinuousMonoidHom (Subgroup.zpowers c) (Multiplicative (ZMod 2))), ?_⟩
      · rcases zpowers_cases hc2 x with rfl | rfl <;> rcases zpowers_cases hc2 y with rfl | rfl
        · simp
        · simp
        · simp
        · rw [cC_mul_cC hc2, ite_eq_left rfl, ite_eq_right (cC_ne_one hc1), ← ofAdd_add,
            zmod_two_add_self, ofAdd_zero]
      · change Multiplicative.toAdd (if cC c = 1 then 1 else Multiplicative.ofAdd t) = t
        rw [ite_eq_right (cC_ne_one hc1), toAdd_ofAdd]⟩

/-- **`H¹(⟨c⟩, 𝔽₂) ≃ 𝔽₂`**, `[f] ↦ f(c)`. -/
def h1C (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : H1 (Subgroup.zpowers c) (ZMod 2) ≃+ ZMod 2 :=
  (H1EquivOfSmulEqSelf (G := Subgroup.zpowers c) (M := ZMod 2) fun _ _ => rfl).trans
    (evHom hc2 hc1)

omit [IsTopologicalGroup Γ] in
theorem h1C_mk (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (f : Z1 (Subgroup.zpowers c) (ZMod 2)) :
    h1C hc2 hc1 (f : H1 (Subgroup.zpowers c) (ZMod 2)) =
      (f : Subgroup.zpowers c → ZMod 2) (cC c) := by
  rw [h1C, AddEquiv.trans_apply, H1EquivOfSmulEqSelf_mk]
  change Multiplicative.toAdd (Additive.toMul (Z1EquivOfSmulEqSelf (G := Subgroup.zpowers c)
    (M := ZMod 2) (fun _ _ => rfl) f) (cC c)) = _
  rw [Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]

/-! ### `H²(⟨c⟩, 𝔽₂) ≃ 𝔽₂` -/

variable (c) in
/-- The invariant `f ↦ f(c, c) + f(1, 1)` of `2`-cocycles of `⟨c⟩`. -/
def ev2 : Z2 (Subgroup.zpowers c) (ZMod 2) →+ ZMod 2 where
  toFun f := (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (cC c, cC c) +
    (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1)
  map_zero' := by simp
  map_add' f g := by
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    ring

omit [IsTopologicalGroup Γ] [T2Space Γ] in
theorem B2_le_ker_ev2 (hc2 : c ^ 2 = 1) :
    (B2 (Subgroup.zpowers c) (ZMod 2)).addSubgroupOf (Z2 (Subgroup.zpowers c) (ZMod 2)) ≤
      (ev2 c).ker := by
  intro f hf
  rw [AddSubgroup.mem_addSubgroupOf, mem_B2_iff'] at hf
  obtain ⟨u, -, hu⟩ := hf
  rw [AddMonoidHom.mem_ker]
  change (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (cC c, cC c) +
    (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1) = 0
  rw [← hu, ← hu, cC_mul_cC hc2, one_mul]
  change u (cC c) - u 1 + u (cC c) + (u 1 - u 1 + u 1) = 0
  have h := zmod_two_add_self (u (cC c))
  linear_combination h

/-- The invariant on `H²(⟨c⟩, 𝔽₂)`. -/
def h2Lift (hc2 : c ^ 2 = 1) : H2 (Subgroup.zpowers c) (ZMod 2) →+ ZMod 2 :=
  QuotientAddGroup.lift _ (ev2 c) (B2_le_ker_ev2 hc2)

omit [T2Space Γ] in
theorem h2Lift_mk (hc2 : c ^ 2 = 1) (f : Z2 (Subgroup.zpowers c) (ZMod 2)) :
    h2Lift hc2 (f : H2 (Subgroup.zpowers c) (ZMod 2)) =
      (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (cC c, cC c) +
        (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1) := rfl

/-! ### The cup square -/

section Square

variable {Γ' : Type} [Group Γ'] [TopologicalSpace Γ']

/-- **The cup square** `χ ∪ χ : (x, y) ↦ χ(x) χ(y)` of a continuous `1`-cocycle. -/
def sqZ2 (χ : Z1 Γ' (ZMod 2)) : Z2 Γ' (ZMod 2) :=
  ⟨fun p => (χ : Γ' → ZMod 2) p.1 * (χ : Γ' → ZMod 2) p.2, by
    obtain ⟨hcont, hcoc0⟩ := mem_Z1_iff.1 χ.2
    have hcoc : ∀ g h : Γ', (χ : Γ' → ZMod 2) (g * h) =
        (χ : Γ' → ZMod 2) h + (χ : Γ' → ZMod 2) g := fun g h => hcoc0 g h
    refine mem_Z2_iff.2 ⟨(hcont.comp continuous_fst).mul (hcont.comp continuous_snd), ?_⟩
    intro g h j
    change (χ : Γ' → ZMod 2) (g * h) * (χ : Γ' → ZMod 2) j +
        (χ : Γ' → ZMod 2) g * (χ : Γ' → ZMod 2) h =
      (χ : Γ' → ZMod 2) h * (χ : Γ' → ZMod 2) j +
        (χ : Γ' → ZMod 2) g * (χ : Γ' → ZMod 2) (h * j)
    rw [hcoc g h, hcoc h j]
    ring⟩

theorem coe_sqZ2 (χ : Z1 Γ' (ZMod 2)) (p : Γ' × Γ') :
    (sqZ2 χ : Γ' × Γ' → ZMod 2) p = (χ : Γ' → ZMod 2) p.1 * (χ : Γ' → ZMod 2) p.2 := rfl

end Square

/-! ### Restriction to `⟨c⟩` -/

omit [IsTopologicalGroup Γ] in
theorem h1C_res (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (χ : Z1 Γ (ZMod 2)) :
    h1C hc2 hc1 (explicitRes1 Γ (ZMod 2) (Subgroup.zpowers c) (χ : H1 Γ (ZMod 2))) =
      (χ : Γ → ZMod 2) c := by
  rw [explicitRes1_mk, h1C_mk, cocyclesMap1_apply]
  rfl

omit [T2Space Γ] in
theorem h2C_res_sqZ2 (hc2 : c ^ 2 = 1) (χ : Z1 Γ (ZMod 2)) :
    h2Lift hc2 (explicitRes2 Γ (ZMod 2) (Subgroup.zpowers c) (sqZ2 χ : H2 Γ (ZMod 2))) =
      (χ : Γ → ZMod 2) c := by
  rw [explicitRes2_mk, h2Lift_mk, cocyclesMap2_apply, cocyclesMap2_apply]
  change (χ : Γ → ZMod 2) c * (χ : Γ → ZMod 2) c +
    (χ : Γ → ZMod 2) 1 * (χ : Γ → ZMod 2) 1 = (χ : Γ → ZMod 2) c
  rw [map_one_of_mem_Z1 χ.2, mul_zero, add_zero, zmod_two_mul_self]

/-- The invariant is onto: the cup square of the nontrivial character of `⟨c⟩` has invariant `1`. -/
theorem h2Lift_surjective (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : Function.Surjective (h2Lift hc2) := by
  have := discreteTopology_zpowers hc2
  intro t
  obtain ⟨χ, hχ⟩ := (h1C hc2 hc1).surjective t
  induction χ using QuotientAddGroup.induction_on with
  | H χ =>
    refine ⟨(sqZ2 χ : H2 (Subgroup.zpowers c) (ZMod 2)), ?_⟩
    rw [h1C_mk] at hχ
    rw [h2Lift_mk, coe_sqZ2, coe_sqZ2]
    change (χ : Subgroup.zpowers c → ZMod 2) (cC c) * (χ : Subgroup.zpowers c → ZMod 2) (cC c) +
      (χ : Subgroup.zpowers c → ZMod 2) 1 * (χ : Subgroup.zpowers c → ZMod 2) 1 = t
    rw [map_one_of_mem_Z1 χ.2, mul_zero, add_zero, zmod_two_mul_self, hχ]

/-- The invariant is injective: a cocycle with invariant `0` is a coboundary. -/
theorem h2Lift_injective (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : Function.Injective (h2Lift hc2) := by
  classical
  have := discreteTopology_zpowers hc2
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    rw [h2Lift_mk] at hx
    rw [H2pi_eq_zero_iff, mem_B2_iff']
    have hf1 : ∀ g, (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, g) =
        (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1) :=
      map_one_fst_of_mem_Z2 f.2
    have hf2 : ∀ g, (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (g, 1) =
        (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1) :=
      fun g => map_one_snd_of_mem_Z2 f.2 g
    have hcc : (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (cC c, cC c) =
        (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1) := by
      linear_combination hx -
        zmod_two_add_self ((f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1))
    refine ⟨fun x => if x = 1 then (f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1)
      else 0, continuous_of_discreteTopology, fun g h => ?_⟩
    change (if h = 1 then _ else 0) - (if g * h = 1 then _ else 0) + (if g = 1 then _ else 0) = _
    have hne := cC_ne_one hc1
    have h22 := zmod_two_add_self ((f : Subgroup.zpowers c × Subgroup.zpowers c → ZMod 2) (1, 1))
    rcases zpowers_cases hc2 g with rfl | rfl <;> rcases zpowers_cases hc2 h with rfl | rfl
    · simp
    · simp [hne, hf1]
    · simp [hne, hf2]
    · simp only [hne, cC_mul_cC hc2, ite_eq_left, ite_false, hcc]
      linear_combination -h22

/-- **`H²(⟨c⟩, 𝔽₂) ≃ 𝔽₂`**, `[f] ↦ f(c, c) + f(1, 1)`. -/
def h2C (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) : H2 (Subgroup.zpowers c) (ZMod 2) ≃+ ZMod 2 :=
  AddEquiv.ofBijective (h2Lift hc2) ⟨h2Lift_injective hc2 hc1, h2Lift_surjective hc2 hc1⟩

theorem h2C_apply (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (x : H2 (Subgroup.zpowers c) (ZMod 2)) :
    h2C hc2 hc1 x = h2Lift hc2 x := rfl

end Cyclic

end ZInQ.Manuscript.RC.Even.E7
