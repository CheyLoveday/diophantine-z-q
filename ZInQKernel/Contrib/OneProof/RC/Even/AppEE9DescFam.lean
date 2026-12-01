import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescX
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoFam
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsBase
import ZInQKernel.Contrib.OneProof.KatoDeltaComponent

/-!
# E9 L2: the descent of the family coefficients to `G_S`

For lane (b)'s family lattice `famTate nb E = T₂E ⊗ ℤ₂[G]` with `σ ↦ χ₀(σ)ρ_T(σ) ⊗ [ψ(σ)]` (`famRep χ₀ ψ`), its
level `A (k+1) = famTate/2^{k+1}` (`katoNATA`) and its coinduction `galCoindTensor (katoGBQ n) (A (k+1))` along
the cyclotomic tower descend to `G_S` (`S = k16S M`), given the family link `E9FamLink D E χ₀ ψ`:
* `φT_k : T₂E → T_k`, onto with kernel `2^{k+1} T₂E`, equivariant through `resKS`, compatible with `τ`;
* `χ₀ = D.χ₀ ∘ resKS`, `ψ = D.ψ ∘ resKS`, `κ_k ∘ resKS = κ^{cyc}_{k+1}`;
* `p_n : G_S → Gal(K_n/ℚ)`, continuous, with `p_n ∘ resKS = katoGBQ n` (`K_n ⊆ K_S`).

* `famS F k`: `famTate/2^{k+1}` with `G_S` acting through lifts along `resKS`. This is well defined because the
  kernel of `resKS` acts trivially (`E9FamLink.smul_eq_of_resKS_eq_one`). `famDisc` is the discrete module and
  `famIso` its inflation `≅ A (k+1)`, the identity on carriers; `famIso_trans` handles the reduction `katoNATτ`.
* `famCoindDisc F n k = galCoindTensorS p_n (famDisc F k)`, `famCoindIso`, and the transition squares
  `famCoindIso_proj` (`katoKOBProj n`) and `famCoindIso_trans` (`katoNATτ`).
* `famS_finite` and `famS_two_pow_smul`: `famS` is finite and killed by `2^{k+1}`. The coefficient map to
  `towM D k` and the specialization square are in `AppEE9DescCoeff` and `AppEE9DescSpec`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory TensorProduct ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16KatoModular

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {M nb : ℕ}

/-! ### The family link -/

/-- **The link of the tower with lane (b)'s family coefficients** (to be discharged at instantiation). -/
structure E9FamLink (D : PosTowerData (k16S M) nb) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)) where
  /-- `T₂E → T_k = T/2^{k+1}`. -/
  φT : ∀ k, ellTate E katoGTOmega →+ D.T k
  φT_surj : ∀ k, Function.Surjective (φT k)
  φT_ker : ∀ k t, φT k t = 0 ↔ ∃ u, t = (2 : ℤ_[2]) ^ (k + 1) • u
  φT_equiv : ∀ k σ t, φT k (ellTateRep E katoGTOmega σ t) = resKS (k16S M) σ • φT k t
  φT_compat : ∀ k t, D.τ k (φT (k + 1) t) = φT k t
  hχ₀ : ∀ σ, χ₀ σ = D.χ₀ (resKS (k16S M) σ)
  hψ : ∀ σ, ψ σ = D.ψ (resKS (k16S M) σ)
  hκ : ∀ k σ, D.κ k (resKS (k16S M) σ) = cycCharLevel Qb (k + 1) σ
  /-- `p_n : G_S → Gal(K_n/ℚ)`. -/
  p : ∀ n, GS (k16S M) →* katoTowG n
  p_cont : ∀ n, Continuous (p n)
  hp : ∀ n σ, p n (resKS (k16S M) σ) = katoGBQ n σ

variable {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (F : E9FamLink D E χ₀ ψ)

/-! ### The kernel of `resKS` acts trivially on `famTate/2^{k+1}` -/

namespace E9FamLink

theorem rep_sub (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E katoGTOmega)
    (hσ : resKS (k16S M) σ • F.φT k t = F.φT k t) :
    ∃ u, ellTateRep E katoGTOmega σ t - t = (2 : ℤ_[2]) ^ (k + 1) • u :=
  (F.φT_ker k _).1 (by rw [map_sub, F.φT_equiv, hσ, sub_self])

theorem smul_mk_tmul (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E katoGTOmega)
    (y : famGR nb) (hσ : resKS (k16S M) σ • F.φT k t = F.φT k t)
    (h0 : D.χ₀ (resKS (k16S M) σ) = 1) (h1 : D.ψ (resKS (k16S M) σ) = 1) :
    σ • katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) (t ⊗ₜ[ℤ_[2]] y) =
      katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) (t ⊗ₜ[ℤ_[2]] y) := by
  obtain ⟨u, hu⟩ := F.rep_sub k σ t hσ
  rw [katoNATLevel_smul_mk, famRep_tmul, katoRTTwistRep_apply, F.hχ₀, h0, F.hψ, h1, toAdd_one,
    famGRMul_zero, LinearMap.id_apply, katoNATMk_eq_iff]
  refine ⟨u ⊗ₜ y, ?_⟩
  simp only [Units.val_one, Int.cast_one, one_smul]
  rw [← TensorProduct.sub_tmul, hu, TensorProduct.smul_tmul']

include F in
theorem smul_eq_of_resKS_eq_one (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hσ : resKS (k16S M) σ = 1) (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) : σ • v = v := by
  obtain ⟨w, rfl⟩ := katoNATMk_surjective _ _ (k + 1) v
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    exact F.smul_mk_tmul k σ t y (by rw [hσ, one_smul]) (by rw [hσ, map_one]) (by rw [hσ, map_one])
  | add w w' hw hw' => rw [katoNATMk_add, smul_add, hw, hw']

include F in
theorem smul_eq_smul (k : ℕ) {σ₁ σ₂ : katoGTOmega ≃ₐ[ℚ] katoGTOmega}
    (h : resKS (k16S M) σ₁ = resKS (k16S M) σ₂)
    (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) : σ₁ • v = σ₂ • v := by
  have h' : resKS (k16S M) (σ₂⁻¹ * σ₁) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have h2 := F.smul_eq_of_resKS_eq_one k _ h' v
  rw [mul_smul] at h2
  calc σ₁ • v = σ₂ • (σ₂⁻¹ • σ₁ • v) := (smul_inv_smul σ₂ _).symm
    _ = σ₂ • v := by rw [h2]

end E9FamLink

/-! ### `famTate/2^{k+1}` as a discrete `G_S`-module -/

/-- `famTate/2^{k+1}`, to carry the `G_S`-action through lifts along `resKS`. -/
def famS (_F : E9FamLink D E χ₀ ψ) (k : ℕ) : Type := katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)

/-- The additive group of `famS` (a local instance). -/
@[instance_reducible] def famS.instAddCommGroup (k : ℕ) : AddCommGroup (famS F k) :=
  inferInstanceAs (AddCommGroup (katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)))

attribute [local instance] famS.instAddCommGroup

/-- `famS F k` read as `famTate/2^{k+1}` (the identity). -/
def famS.lvl {k : ℕ} (v : famS F k) : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1) := v

/-- The action of `σ' ∈ G_S` through a chosen lift along `resKS`. -/
def famSAct (k : ℕ) (σ' : GS (k16S M)) (v : famS F k) : famS F k :=
  (surjective_resKS (k16S M) σ').choose • famS.lvl F v

theorem famSAct_resKS (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (v : famS F k) :
    famSAct F k (resKS (k16S M) σ) v = σ • famS.lvl F v :=
  F.smul_eq_smul k (surjective_resKS (k16S M) (resKS (k16S M) σ)).choose_spec v

theorem famSAct_zero (k : ℕ) (σ' : GS (k16S M)) : famSAct F k σ' 0 = 0 :=
  smul_zero (A := katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) ((surjective_resKS (k16S M) σ').choose)

theorem famSAct_add (k : ℕ) (σ' : GS (k16S M)) (v w : famS F k) :
    famSAct F k σ' (v + w) = famSAct F k σ' v + famSAct F k σ' w :=
  smul_add ((surjective_resKS (k16S M) σ').choose) (famS.lvl F v) (famS.lvl F w)

/-- **The `G_S`-action on `famS`** (a local instance). -/
@[instance_reducible] def famS.instAction (k : ℕ) : DistribMulAction (GS (k16S M)) (famS F k) where
  smul σ' v := famSAct F k σ' v
  one_smul v := by
    have h := famSAct_resKS F k 1 v
    rw [map_one] at h
    exact h.trans (one_smul (katoGTOmega ≃ₐ[ℚ] katoGTOmega) (famS.lvl F v))
  mul_smul σ' τ' v := by
    obtain ⟨σ, rfl⟩ := surjective_resKS (k16S M) σ'
    obtain ⟨τ, rfl⟩ := surjective_resKS (k16S M) τ'
    change famSAct F k (resKS (k16S M) σ * resKS (k16S M) τ) v =
      famSAct F k (resKS (k16S M) σ) (famSAct F k (resKS (k16S M) τ) v)
    rw [← map_mul, famSAct_resKS, famSAct_resKS, famSAct_resKS, mul_smul]
    rfl
  smul_zero σ' := famSAct_zero F k σ'
  smul_add σ' v w := famSAct_add F k σ' v w

attribute [local instance] famS.instAction

theorem famS_smul_resKS (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (v : famS F k) :
    resKS (k16S M) σ • v = σ • famS.lvl F v :=
  famSAct_resKS F k σ v

theorem e9F_isOpen_ker_of_discrete {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [DiscreteTopology H] (f : G →* H) (hf : Continuous f) : IsOpen (f.ker : Set G) := by
  have h : (f.ker : Set G) = f ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [h]
  exact hf.isOpen_preimage _ (isOpen_discrete _)

theorem e9F_isOpen_ker_units {G : Type*} [Group G] [TopologicalSpace G] (f : G →* ℤˣ) (hf : Continuous f) :
    IsOpen (f.ker : Set G) := by
  have h : (f.ker : Set G) = (fun g => ((f g : ℤˣ) : ℤ)) ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker, Units.val_eq_one]
  rw [h]
  exact (Units.continuous_val.comp hf).isOpen_preimage _ (isOpen_discrete _)

include F in
theorem famS_exists_open (k : ℕ) (w : famTate nb E) :
    ∃ U : Subgroup (GS (k16S M)), IsOpen (U : Set (GS (k16S M))) ∧
      ∀ σ, resKS (k16S M) σ ∈ U → σ • katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) w =
        katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) w := by
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    refine ⟨MulAction.stabilizer (GS (k16S M)) (F.φT k t) ⊓ D.χ₀.ker ⊓ D.ψ.ker, ?_,
      fun σ hσ => F.smul_mk_tmul k σ t y hσ.1.1 hσ.1.2 hσ.2⟩
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact ((continuousSMul_iff_stabilizer_isOpen.1 (D.instContinuousSMul k) (F.φT k t)).inter
      (e9F_isOpen_ker_units D.χ₀ D.χ₀_cont)).inter (e9F_isOpen_ker_of_discrete D.ψ D.ψ_cont)
  | add w w' hw hw' =>
    obtain ⟨U, hU, hUw⟩ := hw
    obtain ⟨U', hU', hU'w⟩ := hw'
    refine ⟨U ⊓ U', by rw [Subgroup.coe_inf]; exact hU.inter hU', fun σ hσ => ?_⟩
    rw [katoNATMk_add, smul_add, hUw σ hσ.1, hU'w σ hσ.2]

theorem famS_stab_open (k : ℕ) (v : famS F k) :
    IsOpen (MulAction.stabilizer (GS (k16S M)) v : Set (GS (k16S M))) := by
  obtain ⟨w, hw⟩ := katoNATMk_surjective (famTate nb E) (famRep χ₀ ψ) (k + 1) (famS.lvl F v)
  obtain ⟨U, hU, hUw⟩ := famS_exists_open F k w
  refine Subgroup.isOpen_mono (H₁ := U) (fun σ' hσ' => ?_) hU
  obtain ⟨σ, rfl⟩ := surjective_resKS (k16S M) σ'
  rw [MulAction.mem_stabilizer_iff, famS_smul_resKS]
  change σ • famS.lvl F v = famS.lvl F v
  rw [← hw]
  exact hUw σ hσ'

/-- **`famTate/2^{k+1}` as a discrete `G_S`-module.** -/
def famDisc (k : ℕ) : DiscreteModCat (GS (k16S M)) :=
  discModOfAction (famS F k) (famS_stab_open F k)

/-! ### Finiteness of `famS` -/

omit [E.IsElliptic] in
theorem famTate_tmul_eq_sum (x : ellTate E katoGTOmega) (y : famGR nb) :
    ∃ t : (Fin nb → ZMod 2) → ellTate E katoGTOmega,
      x ⊗ₜ[ℤ_[2]] y = ∑ g, t g ⊗ₜ[ℤ_[2]] AddMonoidAlgebra.single g (1 : ℤ_[2]) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add y y' hy hy' =>
    obtain ⟨t, ht⟩ := hy
    obtain ⟨t', ht'⟩ := hy'
    refine ⟨t + t', ?_⟩
    rw [TensorProduct.tmul_add, ht, ht', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.add_apply, TensorProduct.add_tmul]
  | single m r =>
    refine ⟨Pi.single m (r • x), ?_⟩
    rw [Fintype.sum_eq_single m (fun g hg => by rw [Pi.single_eq_of_ne hg, TensorProduct.zero_tmul]),
      Pi.single_eq_same, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

omit [E.IsElliptic] in
theorem famTate_eq_sum (w : famTate nb E) :
    ∃ t : (Fin nb → ZMod 2) → ellTate E katoGTOmega,
      w = ∑ g, t g ⊗ₜ[ℤ_[2]] AddMonoidAlgebra.single g (1 : ℤ_[2]) := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact famTate_tmul_eq_sum x y
  | add w w' hw hw' =>
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨t', rfl⟩ := hw'
    refine ⟨t + t', ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.add_apply, TensorProduct.add_tmul]

/-- A lift of `T_k` to `T₂E` along `φT_k`. -/
def famLift (k : ℕ) (u : D.T k) : ellTate E katoGTOmega := Function.surjInv (F.φT_surj k) u

/-- `(G → T_k) → famS`, `h ↦ [∑_g lift(h g) ⊗ [g]]`. -/
def famSOfFun (k : ℕ) (h : (Fin nb → ZMod 2) → D.T k) : famS F k :=
  katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1)
    (∑ g, famLift F k (h g) ⊗ₜ[ℤ_[2]] AddMonoidAlgebra.single g (1 : ℤ_[2]))

theorem famSOfFun_surjective (k : ℕ) : Function.Surjective (famSOfFun F k) := by
  intro v
  obtain ⟨w, hw⟩ := katoNATMk_surjective (famTate nb E) (famRep χ₀ ψ) (k + 1) (famS.lvl F v)
  obtain ⟨t, rfl⟩ := famTate_eq_sum w
  have hu : ∀ g, ∃ u, famLift F k (F.φT k (t g)) - t g = (2 : ℤ_[2]) ^ (k + 1) • u := fun g =>
    (F.φT_ker k _).1 (by rw [map_sub, famLift, Function.surjInv_eq (F.φT_surj k), sub_self])
  choose u hu using hu
  refine ⟨fun g => F.φT k (t g), ?_⟩
  change katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) _ = famS.lvl F v
  rw [← hw, katoNATMk_eq_iff]
  refine ⟨∑ g, u g ⊗ₜ[ℤ_[2]] AddMonoidAlgebra.single g (1 : ℤ_[2]), ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← TensorProduct.sub_tmul, hu g, TensorProduct.smul_tmul']

/-- **`famS` is finite.** -/
theorem famS_finite (k : ℕ) : Finite (famS F k) :=
  Finite.of_surjective _ (famSOfFun_surjective F k)

variable (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))

include hc in
/-- **`famS` is killed by `2^{k+1}`.** -/
theorem famS_two_pow_smul (k : ℕ) (v : famS F k) : (2 ^ (k + 1) : ℕ) • v = 0 :=
  katoNATA_tors (famTate nb E) (famRep χ₀ ψ) hc (k + 1) v

/-- `famS F k ≃+ famTate/2^{k+1}`, the identity. -/
def famS.lvlEquiv (k : ℕ) : famS F k ≃+ katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1) where
  toFun := famS.lvl F
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **The descent isomorphism** `(k16Infl M).obj (famDisc F k) ≅ A (k+1)`, the identity on carriers. -/
def famIso (k : ℕ) :
    (k16Infl M).obj (famDisc F k) ≅ katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1) :=
  ObjectProperty.isoMk _ (Action.mkIso (famS.lvlEquiv F k).toAddCommGrpIso (fun σ => by
    ext v
    exact famS_smul_resKS F k σ v))

omit [E.IsElliptic] in
theorem e9F_katoNATLevelRed_smul (m : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (x : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (m + 1)) :
    katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) m (σ • x) =
      σ • katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) m x := by
  obtain ⟨w, rfl⟩ := katoNATMk_surjective (famTate nb E) (famRep χ₀ ψ) (m + 1) x
  rw [katoNATLevel_smul_mk, katoNATLevelRed_mk, katoNATLevelRed_mk, katoNATLevel_smul_mk]

/-- The reduction `famTate/2^{k+2} → famTate/2^{k+1}`, as a morphism of discrete `G_S`-modules. -/
def famTrans (k : ℕ) : famDisc F (k + 1) ⟶ famDisc F k :=
  discModHomOfEquivariant _ _ (katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1)) (fun σ' v => by
    obtain ⟨σ, rfl⟩ := surjective_resKS (k16S M) σ'
    rw [famS_smul_resKS, famS_smul_resKS]
    exact e9F_katoNATLevelRed_smul (k + 1) σ (famS.lvl F v))

/-- **The reduction square** against `katoNATτ`. -/
theorem famIso_trans (k : ℕ) :
    (k16Infl M).map (famTrans F k) ≫ (famIso F hc k).hom =
      (famIso F hc (k + 1)).hom ≫ katoNATτ (famTate nb E) (famRep χ₀ ψ) hc (k + 1) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  rfl

/-! ### Coinduction along the cyclotomic tower -/

/-- `p_{n+1}` followed by restriction is `p_n`. -/
theorem E9FamLink.res_comp_p (n : ℕ) : (katoTowRes n).comp (F.p (n + 1)) = F.p n := by
  ext σ'
  obtain ⟨σ, rfl⟩ := surjective_resKS (k16S M) σ'
  rw [MonoidHom.comp_apply, F.hp, F.hp, ← MonoidHom.comp_apply, katoKOB_res_comp_q]

/-- **`famTate/2^{k+1} ⊗ ℤ[G_n]` over `G_S`**: functions `G_n → famS` with `(σ' f) x = σ' f (x p_n(σ'))`. -/
def famCoindDisc (n k : ℕ) : DiscreteModCat (GS (k16S M)) :=
  (galCoindTensorS (F.p n) (F.p_cont n)).obj (famDisc F k)

/-- The pointwise identity `(G_n → famS) ≃+ (G_n → famTate/2^{k+1})`. -/
def famCoindEquiv (n k : ℕ) :
    (katoTowG n → famS F k) ≃+ (katoTowG n → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) where
  toFun f x := famS.lvl F (f x)
  invFun g := g
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **The descent isomorphism for the coinduced family coefficients**, the identity on carriers. -/
def famCoindIso (n k : ℕ) :
    (k16Infl M).obj (famCoindDisc F n k) ≅
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
        (katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1)) :=
  ObjectProperty.isoMk _ (Action.mkIso (famCoindEquiv F n k).toAddCommGrpIso (fun σ => by
    ext f
    funext x
    change famS.lvl F (resKS (k16S M) σ • f (x * F.p n (resKS (k16S M) σ))) =
      σ • famS.lvl F (f (x * katoGBQ n σ))
    rw [F.hp]
    exact famS_smul_resKS F k σ _))

theorem famCoindIso_hom_apply (n k : ℕ) (f : katoTowG n → famS F k) (x : katoTowG n) :
    (famCoindIso F hc n k).hom.hom.hom.hom f x = famS.lvl F (f x) := rfl

/-- Decidable equality on `G_n` (local instance). -/
@[instance_reducible] def e9FamDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

attribute [local instance] e9FamDecEq

/-- **The projection in `n`**, `f ↦ (γ ↦ ∑_{res δ = γ} f δ)`, over `G_S`. -/
def famCoindProj (n k : ℕ) : famCoindDisc F (n + 1) k ⟶ famCoindDisc F n k :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom (katoTowRes n) (famDisc F k).obj)
      comm := fun σ' => by
        ext f
        have h := deltaCFibSumHom_shift (F.p (n + 1)) (katoTowRes n) (famDisc F k).obj σ' f
        rw [F.res_comp_p] at h
        exact h }

/-- **The square of the projection in `n`** against `katoKOBProj n`. -/
theorem famCoindIso_proj (n k : ℕ) :
    (k16Infl M).map (famCoindProj F n k) ≫ (famCoindIso F hc n k).hom =
      (famCoindIso F hc (n + 1) k).hom ≫
        (katoKOBProj n).app (katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1)) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  funext γ
  rfl

/-- **The reduction in `k`** on the coinduced family coefficients. -/
def famCoindTrans (n k : ℕ) : famCoindDisc F n (k + 1) ⟶ famCoindDisc F n k :=
  (galCoindTensorS (F.p n) (F.p_cont n)).map (famTrans F k)

/-- **The square of the reduction in `k`** against `galCoindTensor`'s image of `katoNATτ`. -/
theorem famCoindIso_trans (n k : ℕ) :
    (k16Infl M).map (famCoindTrans F n k) ≫ (famCoindIso F hc n k).hom =
      (famCoindIso F hc n (k + 1)).hom ≫ (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
        (katoNATτ (famTate nb E) (famRep χ₀ ψ) hc (k + 1)) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  funext x
  rfl

end ZInQ.Manuscript.RC.Even.AppE
