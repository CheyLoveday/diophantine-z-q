import ZInQKernel.Contrib.OneProof.RC.Even.AppEResInd

/-!
# E8: Shapiro's lemma in degrees one and two, `H^q(G_S, Ind_n) ≅ H^q(H_n, 𝔽₂)` (explicit model)

* `shap1`, `shap2`: restriction to `H_n` followed by evaluation at the trivial coset (`evInd`), i.e.
  the world's `explicitMap{1,2}` along `H_n ↪ G_S` with coefficient map `evInd`.
* `ind1`, `ind2`: the explicit inverse on cocycles, through the coset cocycle `aE7`:
  `ind1 ψ (σ) (x) = ψ (aE7 x σ)` and `ind2 ψ (σ, τ) (x) = ψ (aE7 x σ, aE7 (σ⁻¹ • x) τ)`.
* `shap1 ∘ ind1 = id` on cocycles (`secE7 1 = 1`); `φ - ind (shap φ)` is the coboundary of
  `m x = φ ((secE7 x)⁻¹) 1` in degree one (`sub_ind1_shap_mem_B1`) and of
  `u σ x = F((secE7 x)⁻¹, σ) - F(aE7 x σ, (secE7 (σ⁻¹ • x))⁻¹)`, `F(g, h) = φ (g, h) 1`, in degree two
  (`sub_ind2_shap_mem_B2`); `ind` maps coboundaries to coboundaries.
* `shapiroE7_1`, `shapiroE7_2`: the resulting additive isomorphisms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT TauCeti.ContCohomology

attribute [local instance] HE7_normal discreteTopology_quotE7 finite_quotE7 indAddCommGroup
  indModule indTop indDiscrete indAction indSMulComm indContSMulR indContSMul indFinite trivZ2
  continuousSMul_trivZ2

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-! ### The Shapiro map -/

/-- Evaluation at the trivial coset. -/
def evInd : IndE7 h2 n →+ ZMod 2 where
  toFun f := indEv h2 n f 1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evInd_apply (f : IndE7 h2 n) : evInd h2 n f = indEv h2 n f 1 := rfl

theorem evInd_equiv (h : HE7 h2 n) (m : IndE7 h2 n) :
    evInd h2 n ((TauCeti.ContinuousMonoidHom.subgroupSubtype (HE7 h2 n)) h • m) =
      h • evInd h2 n m := by
  change indEv h2 n m ((h : GS S)⁻¹ • (1 : GS S ⧸ HE7 h2 n)) = indEv h2 n m 1
  rw [smul_quotE7_of_mem (inv_mem h.2)]

/-- **The Shapiro map in degree one.** -/
def shap1 : H1 (GS S) (IndE7 h2 n) →+ H1 (HE7 h2 n) (ZMod 2) :=
  explicitMap1 (GS S) (IndE7 h2 n) (HE7 h2 n) (ZMod 2)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (HE7 h2 n)) (evInd h2 n)
    continuous_of_discreteTopology (evInd_equiv h2 n)

/-- **The Shapiro map in degree two.** -/
def shap2 : H2 (GS S) (IndE7 h2 n) →+ H2 (HE7 h2 n) (ZMod 2) :=
  explicitMap2 (GS S) (IndE7 h2 n) (HE7 h2 n) (ZMod 2)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (HE7 h2 n)) (evInd h2 n)
    continuous_of_discreteTopology (evInd_equiv h2 n)

/-- The Shapiro cocycle map in degree one. -/
abbrev shapZ1 : Z1 (GS S) (IndE7 h2 n) →+ Z1 (HE7 h2 n) (ZMod 2) :=
  cocyclesMap1 (GS S) (IndE7 h2 n) (HE7 h2 n) (ZMod 2)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (HE7 h2 n)) (evInd h2 n)
    continuous_of_discreteTopology (evInd_equiv h2 n)

/-- The Shapiro cocycle map in degree two. -/
abbrev shapZ2 : Z2 (GS S) (IndE7 h2 n) →+ Z2 (HE7 h2 n) (ZMod 2) :=
  cocyclesMap2 (GS S) (IndE7 h2 n) (HE7 h2 n) (ZMod 2)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (HE7 h2 n)) (evInd h2 n)
    continuous_of_discreteTopology (evInd_equiv h2 n)

theorem shapZ1_apply (φ : Z1 (GS S) (IndE7 h2 n)) (h : HE7 h2 n) :
    (shapZ1 h2 n φ : HE7 h2 n → ZMod 2) h = indEv h2 n ((φ : GS S → IndE7 h2 n) h) 1 :=
  cocyclesMap1_apply _ _ _ _ _ _ _ _ φ h

theorem shapZ2_apply (φ : Z2 (GS S) (IndE7 h2 n)) (h k : HE7 h2 n) :
    (shapZ2 h2 n φ : HE7 h2 n × HE7 h2 n → ZMod 2) (h, k) =
      indEv h2 n ((φ : GS S × GS S → IndE7 h2 n) ((h : GS S), (k : GS S))) 1 :=
  cocyclesMap2_apply _ _ _ _ _ _ _ _ φ h k

theorem shap1_mk (φ : Z1 (GS S) (IndE7 h2 n)) :
    shap1 h2 n (φ : H1 (GS S) (IndE7 h2 n)) = (shapZ1 h2 n φ : H1 (HE7 h2 n) (ZMod 2)) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ φ

theorem shap2_mk (φ : Z2 (GS S) (IndE7 h2 n)) :
    shap2 h2 n (φ : H2 (GS S) (IndE7 h2 n)) = (shapZ2 h2 n φ : H2 (HE7 h2 n) (ZMod 2)) :=
  explicitMap2_mk _ _ _ _ _ _ _ _ φ

/-! ### Trivial-coefficient cocycle identities on `H_n` -/

theorem cocycle1_mul {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ψ : Z1 Γ (ZMod 2)) (a b : Γ) :
    (ψ : Γ → ZMod 2) (a * b) = (ψ : Γ → ZMod 2) a + (ψ : Γ → ZMod 2) b := by
  have h := (mem_Z1_iff.1 ψ.2).2 a b
  rw [h, add_comm]
  rfl

theorem cocycle2_id {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ψ : Z2 Γ (ZMod 2)) (a b c : Γ) :
    (ψ : Γ × Γ → ZMod 2) (a * b, c) + (ψ : Γ × Γ → ZMod 2) (a, b) =
      (ψ : Γ × Γ → ZMod 2) (b, c) + (ψ : Γ × Γ → ZMod 2) (a, b * c) :=
  (mem_Z2_iff.1 ψ.2).2 a b c

/-! ### The inverse on cocycles -/

/-- The induced `1`-cochain `σ ↦ (x ↦ ψ (aE7 x σ))`. -/
def indCoch1 (ψ : HE7 h2 n → ZMod 2) (σ : GS S) : IndE7 h2 n :=
  indMk h2 n fun x => ψ (aE7 h2 n x σ)

/-- The induced `2`-cochain `(σ, τ) ↦ (x ↦ ψ (aE7 x σ, aE7 (σ⁻¹ • x) τ))`. -/
def indCoch2 (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (p : GS S × GS S) : IndE7 h2 n :=
  indMk h2 n fun x => ψ (aE7 h2 n x p.1, aE7 h2 n (p.1⁻¹ • x) p.2)

theorem indEv_indCoch1 (ψ : HE7 h2 n → ZMod 2) (σ : GS S) (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (indCoch1 h2 n ψ σ) x = ψ (aE7 h2 n x σ) := rfl

theorem indEv_indCoch2 (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (p : GS S × GS S)
    (x : GS S ⧸ HE7 h2 n) :
    indEv h2 n (indCoch2 h2 n ψ p) x = ψ (aE7 h2 n x p.1, aE7 h2 n (p.1⁻¹ • x) p.2) := rfl

theorem continuous_indCoch1 {ψ : HE7 h2 n → ZMod 2} (hψ : Continuous ψ) :
    Continuous (indCoch1 h2 n ψ) :=
  continuous_toInd h2 n _ fun x => hψ.comp (continuous_aE7 h2 n x)

theorem continuous_indCoch2_coord {ψ : HE7 h2 n × HE7 h2 n → ZMod 2} (hψ : Continuous ψ)
    (x : GS S ⧸ HE7 h2 n) :
    Continuous fun p : GS S × GS S => ψ (aE7 h2 n x p.1, aE7 h2 n (p.1⁻¹ • x) p.2) := by
  have h1 : Continuous fun p : GS S × GS S => aE7 h2 n x p.1 :=
    (continuous_aE7 h2 n x).comp continuous_fst
  have hs1 : Continuous fun p : GS S × GS S => secE7 h2 n (p.1⁻¹ • x) :=
    (continuous_of_discreteTopology (f := secE7 h2 n)).comp
      ((continuous_inv_smul_quotE7 h2 n x).comp continuous_fst)
  have hs2 : Continuous fun p : GS S × GS S => secE7 h2 n (p.2⁻¹ • p.1⁻¹ • x) := by
    have he : (fun p : GS S × GS S => secE7 h2 n (p.2⁻¹ • p.1⁻¹ • x)) =
        fun p : GS S × GS S => secE7 h2 n ((p.1 * p.2)⁻¹ • x) := by
      funext p
      rw [mul_inv_rev, mul_smul]
    rw [he]
    exact (continuous_of_discreteTopology (f := secE7 h2 n)).comp
      ((continuous_inv_smul_quotE7 h2 n x).comp continuous_mul)
  have h4 : Continuous fun p : GS S × GS S => aE7 h2 n (p.1⁻¹ • x) p.2 :=
    Continuous.subtype_mk ((hs1.inv.mul continuous_snd).mul hs2) _
  exact hψ.comp (h1.prodMk h4)

theorem continuous_indCoch2 {ψ : HE7 h2 n × HE7 h2 n → ZMod 2} (hψ : Continuous ψ) :
    Continuous (indCoch2 h2 n ψ) :=
  continuous_toInd h2 n _ fun x => continuous_indCoch2_coord h2 n hψ x

theorem indCoch1_mem (ψ : Z1 (HE7 h2 n) (ZMod 2)) :
    indCoch1 h2 n (ψ : HE7 h2 n → ZMod 2) ∈ Z1 (GS S) (IndE7 h2 n) := by
  refine mem_Z1_iff.2 ⟨continuous_indCoch1 h2 n (mem_Z1_iff.1 ψ.2).1, fun σ τ => ?_⟩
  refine ind_ext h2 n fun x => ?_
  rw [indEv_add, indEv_smul, indEv_indCoch1, indEv_indCoch1, indEv_indCoch1, aE7_mul,
    cocycle1_mul, add_comm]

theorem indCoch2_mem (ψ : Z2 (HE7 h2 n) (ZMod 2)) :
    indCoch2 h2 n (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) ∈ Z2 (GS S) (IndE7 h2 n) := by
  refine mem_Z2_iff.2 ⟨continuous_indCoch2 h2 n (mem_Z2_iff.1 ψ.2).1, fun σ τ ρ => ?_⟩
  refine ind_ext h2 n fun x => ?_
  rw [indEv_add, indEv_add, indEv_smul, indEv_indCoch2, indEv_indCoch2, indEv_indCoch2,
    indEv_indCoch2]
  change (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (aE7 h2 n x (σ * τ), aE7 h2 n ((σ * τ)⁻¹ • x) ρ) +
      (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (aE7 h2 n x σ, aE7 h2 n (σ⁻¹ • x) τ) =
    (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (aE7 h2 n (σ⁻¹ • x) τ, aE7 h2 n (τ⁻¹ • σ⁻¹ • x) ρ) +
      (ψ : HE7 h2 n × HE7 h2 n → ZMod 2) (aE7 h2 n x σ, aE7 h2 n (σ⁻¹ • x) (τ * ρ))
  rw [aE7_mul, aE7_mul, mul_inv_rev, mul_smul]
  exact cocycle2_id ψ _ _ _

/-- **The inverse Shapiro map on `1`-cocycles.** -/
def ind1 : Z1 (HE7 h2 n) (ZMod 2) →+ Z1 (GS S) (IndE7 h2 n) where
  toFun ψ := ⟨indCoch1 h2 n ψ, indCoch1_mem h2 n ψ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The inverse Shapiro map on `2`-cocycles.** -/
def ind2 : Z2 (HE7 h2 n) (ZMod 2) →+ Z2 (GS S) (IndE7 h2 n) where
  toFun ψ := ⟨indCoch2 h2 n ψ, indCoch2_mem h2 n ψ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_ind1 (ψ : Z1 (HE7 h2 n) (ZMod 2)) :
    ((ind1 h2 n ψ : Z1 (GS S) (IndE7 h2 n)) : GS S → IndE7 h2 n) = indCoch1 h2 n ψ := rfl

theorem coe_ind2 (ψ : Z2 (HE7 h2 n) (ZMod 2)) :
    ((ind2 h2 n ψ : Z2 (GS S) (IndE7 h2 n)) : GS S × GS S → IndE7 h2 n) = indCoch2 h2 n ψ := rfl

/-! ### `shap ∘ ind = id` -/

theorem shapZ1_ind1 (ψ : Z1 (HE7 h2 n) (ZMod 2)) : shapZ1 h2 n (ind1 h2 n ψ) = ψ := by
  apply Subtype.ext
  funext h
  rw [shapZ1_apply, coe_ind1, indEv_indCoch1, aE7_one_left]

theorem shapZ2_ind2 (ψ : Z2 (HE7 h2 n) (ZMod 2)) : shapZ2 h2 n (ind2 h2 n ψ) = ψ := by
  apply Subtype.ext
  funext p
  rw [shapZ2_apply, coe_ind2, indEv_indCoch2]
  change (ψ : HE7 h2 n × HE7 h2 n → ZMod 2)
    (aE7 h2 n 1 p.1, aE7 h2 n ((p.1 : GS S)⁻¹ • (1 : GS S ⧸ HE7 h2 n)) p.2) = _
  rw [smul_quotE7_of_mem (inv_mem p.1.2), aE7_one_left, aE7_one_left]

/-! ### `ind ∘ shap ~ id` -/

/-- `g = (secE7 x)⁻¹` moves the trivial coset to `x`. -/
theorem secE7_inv_inv_smul_one (x : GS S ⧸ HE7 h2 n) :
    ((secE7 h2 n x)⁻¹)⁻¹ • (1 : GS S ⧸ HE7 h2 n) = x := by
  rw [inv_inv, smul_quotE7, mul_one, mk_secE7]

/-- `(secE7 x)⁻¹ σ = aE7 x σ · (secE7 (σ⁻¹ • x))⁻¹`. -/
theorem secE7_inv_mul (x : GS S ⧸ HE7 h2 n) (σ : GS S) :
    (secE7 h2 n x)⁻¹ * σ = (aE7 h2 n x σ : GS S) * (secE7 h2 n (σ⁻¹ • x))⁻¹ := by
  rw [coe_aE7]
  group

theorem sub_ind1_shap_mem_B1 (φ : Z1 (GS S) (IndE7 h2 n)) :
    (φ : GS S → IndE7 h2 n) - (ind1 h2 n (shapZ1 h2 n φ) : GS S → IndE7 h2 n) ∈
      B1 (GS S) (IndE7 h2 n) := by
  have hc := (mem_Z1_iff.1 φ.2).2
  refine mem_B1_iff.2
    ⟨indMk h2 n fun x => indEv h2 n ((φ : GS S → IndE7 h2 n) (secE7 h2 n x)⁻¹) 1, fun σ => ?_⟩
  refine ind_ext h2 n fun x => ?_
  rw [indEv_sub, indEv_smul, indEv_indMk, indEv_indMk, Pi.sub_apply, indEv_sub, coe_ind1,
    indEv_indCoch1, shapZ1_apply]
  -- the cocycle identity at `((secE7 x)⁻¹, σ)` and at `(aE7 x σ, (secE7 (σ⁻¹ • x))⁻¹)`, read at `1`
  have e1 := congrArg (fun f => indEv h2 n f 1) (hc (secE7 h2 n x)⁻¹ σ)
  have e2 := congrArg (fun f => indEv h2 n f 1)
    (hc (aE7 h2 n x σ : GS S) (secE7 h2 n (σ⁻¹ • x))⁻¹)
  simp only [indEv_add, indEv_smul] at e1 e2
  rw [secE7_inv_inv_smul_one, secE7_inv_mul] at e1
  rw [smul_quotE7_of_mem (inv_mem (aE7 h2 n x σ).2)] at e2
  linear_combination e1 - e2

theorem ind1_B1 (ψ : Z1 (HE7 h2 n) (ZMod 2))
    (hψ : ψ ∈ (B1 (HE7 h2 n) (ZMod 2)).addSubgroupOf (Z1 (HE7 h2 n) (ZMod 2))) :
    ind1 h2 n ψ ∈ (B1 (GS S) (IndE7 h2 n)).addSubgroupOf (Z1 (GS S) (IndE7 h2 n)) := by
  rw [AddSubgroup.mem_addSubgroupOf, mem_B1_iff] at hψ ⊢
  obtain ⟨m, hm⟩ := hψ
  have h0 : (ψ : HE7 h2 n → ZMod 2) = 0 := by
    funext h
    rw [← hm h]
    exact sub_self m
  refine ⟨0, fun σ => ?_⟩
  rw [smul_zero, sub_zero, coe_ind1]
  refine ind_ext h2 n fun x => ?_
  rw [indEv_zero, indEv_indCoch1, h0]
  rfl

theorem sub_ind2_shap_mem_B2 (φ : Z2 (GS S) (IndE7 h2 n)) :
    (φ : GS S × GS S → IndE7 h2 n) - (ind2 h2 n (shapZ2 h2 n φ) : GS S × GS S → IndE7 h2 n) ∈
      B2 (GS S) (IndE7 h2 n) := by
  obtain ⟨hcont, hc⟩ := mem_Z2_iff.1 φ.2
  have hφ1 : Continuous fun p : GS S × GS S => indEv h2 n ((φ : GS S × GS S → IndE7 h2 n) p) 1 :=
    (continuous_of_discreteTopology (f := fun f : IndE7 h2 n => indEv h2 n f 1)).comp hcont
  refine mem_B2_iff'.2 ⟨fun σ => indMk h2 n fun x =>
      indEv h2 n ((φ : GS S × GS S → IndE7 h2 n) ((secE7 h2 n x)⁻¹, σ)) 1 -
      indEv h2 n ((φ : GS S × GS S → IndE7 h2 n)
        ((aE7 h2 n x σ : GS S), (secE7 h2 n (σ⁻¹ • x))⁻¹)) 1, ?_, fun σ τ => ?_⟩
  · refine continuous_toInd h2 n _ fun x => ?_
    have hA : Continuous fun σ : GS S =>
        indEv h2 n ((φ : GS S × GS S → IndE7 h2 n) ((secE7 h2 n x)⁻¹, σ)) 1 :=
      hφ1.comp (continuous_const.prodMk continuous_id)
    have hB : Continuous fun σ : GS S => indEv h2 n ((φ : GS S × GS S → IndE7 h2 n)
        ((aE7 h2 n x σ : GS S), (secE7 h2 n (σ⁻¹ • x))⁻¹)) 1 :=
      hφ1.comp ((continuous_subtype_val.comp (continuous_aE7 h2 n x)).prodMk
        ((continuous_of_discreteTopology (f := fun y => (secE7 h2 n y)⁻¹)).comp
          (continuous_inv_smul_quotE7 h2 n x)))
    exact (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 - p.2)).comp
      (hA.prodMk hB)
  · refine ind_ext h2 n fun x => ?_
    rw [indEv_add, indEv_sub, indEv_smul, indEv_indMk, indEv_indMk, indEv_indMk, Pi.sub_apply,
      indEv_sub, coe_ind2, indEv_indCoch2, shapZ2_apply]
    have hz' : (σ * τ)⁻¹ • x = τ⁻¹ • σ⁻¹ • x := by rw [mul_inv_rev, mul_smul]
    rw [hz', aE7_mul, Subgroup.coe_mul]
    -- three instances of the cocycle identity, read at the trivial coset
    have e1 := congrArg (fun f => indEv h2 n f 1) (hc (secE7 h2 n x)⁻¹ σ τ)
    have e2 := congrArg (fun f => indEv h2 n f 1)
      (hc (aE7 h2 n x σ : GS S) (secE7 h2 n (σ⁻¹ • x))⁻¹ τ)
    have e3 := congrArg (fun f => indEv h2 n f 1)
      (hc (aE7 h2 n x σ : GS S) (aE7 h2 n (σ⁻¹ • x) τ : GS S) (secE7 h2 n (τ⁻¹ • σ⁻¹ • x))⁻¹)
    simp only [indEv_add, indEv_smul] at e1 e2 e3
    rw [secE7_inv_inv_smul_one, secE7_inv_mul] at e1
    rw [smul_quotE7_of_mem (inv_mem (aE7 h2 n x σ).2), secE7_inv_mul] at e2
    rw [smul_quotE7_of_mem (inv_mem (aE7 h2 n x σ).2)] at e3
    linear_combination e1 - e2 + e3

theorem ind2_B2 (ψ : Z2 (HE7 h2 n) (ZMod 2))
    (hψ : ψ ∈ (B2 (HE7 h2 n) (ZMod 2)).addSubgroupOf (Z2 (HE7 h2 n) (ZMod 2))) :
    ind2 h2 n ψ ∈ (B2 (GS S) (IndE7 h2 n)).addSubgroupOf (Z2 (GS S) (IndE7 h2 n)) := by
  rw [AddSubgroup.mem_addSubgroupOf, mem_B2_iff'] at hψ ⊢
  obtain ⟨v, hv, hvψ⟩ := hψ
  refine ⟨indCoch1 h2 n v, continuous_indCoch1 h2 n hv, fun σ τ => ?_⟩
  refine ind_ext h2 n fun x => ?_
  rw [indEv_add, indEv_sub, indEv_smul, indEv_indCoch1, indEv_indCoch1, indEv_indCoch1, coe_ind2,
    indEv_indCoch2, ← hvψ, aE7_mul]
  rfl

/-! ### The Shapiro isomorphisms -/

/-- The inverse Shapiro map on `H¹`. -/
def ind1bar : H1 (HE7 h2 n) (ZMod 2) →+ H1 (GS S) (IndE7 h2 n) :=
  QuotientAddGroup.map _ _ (ind1 h2 n) fun ψ hψ => ind1_B1 h2 n ψ hψ

/-- The inverse Shapiro map on `H²`. -/
def ind2bar : H2 (HE7 h2 n) (ZMod 2) →+ H2 (GS S) (IndE7 h2 n) :=
  QuotientAddGroup.map _ _ (ind2 h2 n) fun ψ hψ => ind2_B2 h2 n ψ hψ

theorem ind1bar_mk (ψ : Z1 (HE7 h2 n) (ZMod 2)) :
    ind1bar h2 n (ψ : H1 (HE7 h2 n) (ZMod 2)) = (ind1 h2 n ψ : H1 (GS S) (IndE7 h2 n)) := rfl

theorem ind2bar_mk (ψ : Z2 (HE7 h2 n) (ZMod 2)) :
    ind2bar h2 n (ψ : H2 (HE7 h2 n) (ZMod 2)) = (ind2 h2 n ψ : H2 (GS S) (IndE7 h2 n)) := rfl

theorem shap1_ind1bar (z : H1 (HE7 h2 n) (ZMod 2)) : shap1 h2 n (ind1bar h2 n z) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H ψ => rw [ind1bar_mk, shap1_mk, shapZ1_ind1]

theorem shap2_ind2bar (z : H2 (HE7 h2 n) (ZMod 2)) : shap2 h2 n (ind2bar h2 n z) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H ψ => rw [ind2bar_mk, shap2_mk, shapZ2_ind2]

theorem ind1bar_shap1 (z : H1 (GS S) (IndE7 h2 n)) : ind1bar h2 n (shap1 h2 n z) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H φ =>
    rw [shap1_mk, ind1bar_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, H1pi_eq_zero_iff,
      AddSubgroup.coe_sub]
    have h := sub_ind1_shap_mem_B1 h2 n φ
    rw [← neg_mem_iff, neg_sub] at h
    exact h

theorem ind2bar_shap2 (z : H2 (GS S) (IndE7 h2 n)) : ind2bar h2 n (shap2 h2 n z) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H φ =>
    rw [shap2_mk, ind2bar_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, H2pi_eq_zero_iff,
      AddSubgroup.coe_sub]
    have h := sub_ind2_shap_mem_B2 h2 n φ
    rw [← neg_mem_iff, neg_sub] at h
    exact h

/-- **Shapiro, degree one** (explicit model): `H¹(G_S, Ind_n) ≅ H¹(H_n, 𝔽₂)`. -/
def shapiroE7_1 : H1 (GS S) (IndE7 h2 n) ≃+ H1 (HE7 h2 n) (ZMod 2) where
  toFun := shap1 h2 n
  invFun := ind1bar h2 n
  left_inv := ind1bar_shap1 h2 n
  right_inv := shap1_ind1bar h2 n
  map_add' := map_add (shap1 h2 n)

/-- **Shapiro, degree two** (explicit model): `H²(G_S, Ind_n) ≅ H²(H_n, 𝔽₂)`. -/
def shapiroE7_2 : H2 (GS S) (IndE7 h2 n) ≃+ H2 (HE7 h2 n) (ZMod 2) where
  toFun := shap2 h2 n
  invFun := ind2bar h2 n
  left_inv := ind2bar_shap2 h2 n
  right_inv := shap2_ind2bar h2 n
  map_add' := map_add (shap2 h2 n)

theorem shapiroE7_1_symm_apply (z : H1 (HE7 h2 n) (ZMod 2)) :
    (shapiroE7_1 h2 n).symm z = ind1bar h2 n z := rfl

theorem shapiroE7_2_symm_apply (z : H2 (HE7 h2 n) (ZMod 2)) :
    (shapiroE7_2 h2 n).symm z = ind2bar h2 n z := rfl

end ZInQ.Manuscript.RC.Even.E7
