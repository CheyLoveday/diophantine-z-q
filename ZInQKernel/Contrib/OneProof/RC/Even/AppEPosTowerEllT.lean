import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTower
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllShape
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainTensor

/-!
# Appendix E: the levels `T_k = E[2^{k+1}](K_S)` of the coefficient tower, and its residual module

For `E = E_ℓ` (`Ecurve ℓ`):
* `ellT S ℓ k`: the carrier of `towerA S E (k + 1)`, with the local instances of the field `T` of
  `PosTowerData` (additive group, `ℤ/2^{k+1}`-module, discrete topology, the action `ρ` of `G_S`
  and its smoothness, finiteness); `ellT_free`, `ellT_rank` (free of rank two).
* `ellTau S ℓ k : T_{k+1} → T_k`, `P ↦ 2P` (the map of `towerU`), with `ellTau_smul`,
  `ellTau_gsmul`, `ellTau_surjective`, `ellTau_ker` in the shape of the fields `τ_*`.
* `ellT_modTwo : T_k ⊗ ℤ/2 ≃+ E[2](K_S)`, induced by `P ↦ 2^k P`, `G_S`-equivariant; with
  `E7.towerAOneIso`, `ellT_modTwo_triv : T_k ⊗ ℤ/2 ≃+ (ℤ/2)²` with trivial action.
* `ellTatePhi S ℓ … k : T₂E → T_k` (projection, then the inverse of `ksTorsEquiv`): surjective,
  kernel `2^{k+1} T₂E`, equivariant along `resKS S`, compatible with `ellTau`.
* For any `D : PosTowerData S nb`: `towM_residue_equiv D k : M_k ⊗_{R_k} k ≃+ T_k ⊗ ℤ/2`
  (`G_S` on the first factors; `R_k` acts through the residue map), and
  `towSigmaEquiv D k : M_k ⊗_{R_k} ℤ/2^{k+1} ≃ₗ T_k` for an algebra map `σ₀ : R_k → ℤ/2^{k+1}`
  (`towSigma x k` = augmentation ∘ `charTow x k`), with the `χ`-twisted action.

Hypotheses: `[(Ecurve ℓ).IsElliptic]`; those of `ksTorsEquiv` (`MilneEC2Prop81C (Ecurve ℓ) S`, a model
`W`, `2 ∈ S`, good reduction outside `S`) for freeness, `τ_surjective`, `τ_ker`, the mod-2 level and
`ellTatePhi`; `ℓ ≠ 0` for `ellT_modTwo_triv`. Instantiation of `PosTowerData`: `T := ellT S ℓ`, the
instance fields `ellT.inst… S ℓ`, `T_free := ellT_free S ℓ hM W hW h2 hgood`, `T_rank := ellT_rank …`,
`τ := ellTau S ℓ`, `τ_smul`, `τ_gsmul`, `τ_surjective`, `τ_ker` := the `ellTau_…` lemmas.

No instance is declared globally. Consumers activate the instances of this file (together with the
line of `AppEPosTower`) with

```
attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq
attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.ellT.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.ellT.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellT.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.ellT.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.ellT.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.ellT.instFinite
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModuleTow
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instIsScalarTower
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towAug
  ZInQ.Manuscript.RC.Even.AppE.towM_smulCommClass
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction
```
(`ksDecEq` needs the high priority: `ℚ̄` carries its own decidable equality.)
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 TensorProduct

attribute [local instance high] ksDecEq

attribute [local instance] fact_one_lt_two_pow tensorDistribMulAction

/-- `2 ∣ 2^{k+1}`. -/
theorem towTwoDvd (k : ℕ) : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)

/-- `ℤ/2` as an algebra over `ℤ/2^{k+1}`, by reduction (a local instance). -/
@[instance_reducible] def zmodTwoAlgebra (k : ℕ) : Algebra (ZMod (2 ^ (k + 1))) (ZMod 2) :=
  ZMod.algebra' (ZMod 2) 2 (towTwoDvd k)

attribute [local instance] zmodTwoAlgebra

section Carrier

variable (S : Finset ℕ) (ℓ : ℕ)

/-- `T_k = E_ℓ[2^{k+1}](K_S)`: the carrier of `towerA S (Ecurve ℓ) (k + 1)`. -/
def ellT (k : ℕ) : Type := (towerA S (Ecurve ℓ) (k + 1)).obj.V

/-- The additive group of `T_k` (a local instance). -/
@[instance_reducible] def ellT.instAddCommGroup (k : ℕ) : AddCommGroup (ellT S ℓ k) :=
  inferInstanceAs (AddCommGroup (ellTorsion (Ecurve ℓ) (KS S) (k + 1)))

attribute [local instance] ellT.instAddCommGroup

variable {S ℓ} in
/-- The point of `E(K_S)` underlying an element of `T_k`. -/
def ellT.pt {k : ℕ} (P : ellT S ℓ k) : ellPoints (Ecurve ℓ) (KS S) :=
  (show ellTorsion (Ecurve ℓ) (KS S) (k + 1) from P).1

/-- An element of `T_k` from a point of `E[2^{k+1}]`. -/
def ellT.mk {k : ℕ} (P : ellPoints (Ecurve ℓ) (KS S)) (h : P ∈ ellTorsion (Ecurve ℓ) (KS S) (k + 1)) :
    ellT S ℓ k :=
  (⟨P, h⟩ : ellTorsion (Ecurve ℓ) (KS S) (k + 1))

variable {S ℓ} in
theorem ellT.ext {k : ℕ} {P Q : ellT S ℓ k} (h : P.pt = Q.pt) : P = Q := Subtype.ext h

variable {S ℓ} in
theorem ellT.mem {k : ℕ} (P : ellT S ℓ k) : P.pt ∈ ellTorsion (Ecurve ℓ) (KS S) (k + 1) :=
  (show ellTorsion (Ecurve ℓ) (KS S) (k + 1) from P).2

theorem ellT.two_pow_nsmul (k : ℕ) (P : ellT S ℓ k) : (2 ^ (k + 1) : ℕ) • P = 0 := by
  apply ellT.ext
  show (2 ^ (k + 1) : ℕ) • P.pt = 0
  rw [← natCast_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).mp P.mem

/-- `T_k` is a `ℤ/2^{k+1}`-module (a local instance). -/
@[instance_reducible] def ellT.instModule (k : ℕ) : Module (ZMod (2 ^ (k + 1))) (ellT S ℓ k) :=
  AddCommGroup.zmodModule (ellT.two_pow_nsmul S ℓ k)

/-- The discrete topology on `T_k` (a local instance). -/
@[instance_reducible] def ellT.instTopologicalSpace (k : ℕ) : TopologicalSpace (ellT S ℓ k) := ⊥

attribute [local instance] ellT.instTopologicalSpace

theorem ellT.instDiscreteTopology (k : ℕ) : DiscreteTopology (ellT S ℓ k) := ⟨rfl⟩

/-- The Galois action `ρ` on `T_k` (a local instance). -/
@[instance_reducible] def ellT.instDistribMulAction (k : ℕ) : DistribMulAction (GS S) (ellT S ℓ k) where
  smul σ P := ksGalTors S (Ecurve ℓ) (k + 1) σ P
  one_smul P := DFunLike.congr_fun (ksGalTors_one' S (Ecurve ℓ) (k + 1)) P
  mul_smul σ τ P := DFunLike.congr_fun (ksGalTors_mul' S (Ecurve ℓ) (k + 1) σ τ) P
  smul_zero σ := map_zero (ksGalTors S (Ecurve ℓ) (k + 1) σ)
  smul_add σ P Q := map_add (ksGalTors S (Ecurve ℓ) (k + 1) σ) P Q

attribute [local instance] ellT.instModule ellT.instDiscreteTopology ellT.instDistribMulAction

theorem ellT.smul_eq_ρ {k : ℕ} (σ : GS S) (P : ellT S ℓ k) :
    σ • P = ((towerA S (Ecurve ℓ) (k + 1)).obj.ρ σ).asHom.hom P := rfl

theorem ellT.pt_smul {k : ℕ} (σ : GS S) (P : ellT S ℓ k) : (σ • P).pt = σ • P.pt := rfl

theorem ellT.pt_natCast_smul {k : ℕ} (n : ℕ) (P : ellT S ℓ k) :
    ((n : ZMod (2 ^ (k + 1))) • P).pt = (n : ℤ) • P.pt := by
  rw [Nat.cast_smul_eq_nsmul, natCast_zsmul]
  rfl

theorem ellT.instSMulCommClass (k : ℕ) : SMulCommClass (GS S) (ZMod (2 ^ (k + 1))) (ellT S ℓ k) where
  smul_comm σ c P := (AddMonoidHom.toZModLinearMap (2 ^ (k + 1))
    (show ellT S ℓ k →+ ellT S ℓ k from ksGalTors S (Ecurve ℓ) (k + 1) σ)).map_smul c P

theorem ellT.instContinuousSMul (k : ℕ) : ContinuousSMul (GS S) (ellT S ℓ k) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun P => ksTorsAction_isDiscrete S (Ecurve ℓ) (k + 1) P

theorem ellT.instFinite [(Ecurve ℓ).IsElliptic] (k : ℕ) : Finite (ellT S ℓ k) :=
  inferInstanceAs (Finite (ellTorsion (Ecurve ℓ) (KS S) (k + 1)))

attribute [local instance] ellT.instSMulCommClass ellT.instContinuousSMul ellT.instFinite

end Carrier

attribute [local instance] ellT.instAddCommGroup ellT.instModule ellT.instTopologicalSpace
  ellT.instDiscreteTopology ellT.instDistribMulAction ellT.instSMulCommClass
  ellT.instContinuousSMul ellT.instFinite

/-! ### Free of rank two, and the transitions -/

section Levels

variable (S : Finset ℕ) (ℓ : ℕ)

/-- **The transition `τ_k : T_{k+1} → T_k`, `P ↦ 2P`**: the underlying map of `towerU`. -/
def ellTau (k : ℕ) : ellT S ℓ (k + 1) →+ ellT S ℓ k :=
  towerMap S (Ecurve ℓ) (towerU S (Ecurve ℓ) (k + 1))

theorem ellTau_pt (k : ℕ) (P : ellT S ℓ (k + 1)) : (ellTau S ℓ k P).pt = (2 : ℤ) • P.pt := rfl

/-- `τ_k` is semilinear over the reduction `ℤ/2^{k+2} → ℤ/2^{k+1}` (PROVED). -/
theorem ellTau_smul (k : ℕ) (c : ZMod (2 ^ (k + 1 + 1))) (t : ellT S ℓ (k + 1)) :
    ellTau S ℓ k (c • t) = IwasawaLimit.cycCoeffReduction (k + 1) c • ellTau S ℓ k t := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, map_natCast,
    Nat.cast_smul_eq_nsmul]

/-- `τ_k` is `G_S`-equivariant (PROVED). -/
theorem ellTau_gsmul (k : ℕ) (σ : GS S) (t : ellT S ℓ (k + 1)) :
    ellTau S ℓ k (σ • t) = σ • ellTau S ℓ k t :=
  ellT.ext (show (2 : ℤ) • (σ • t.pt) = σ • ((2 : ℤ) • t.pt) from
    (map_zsmul (ellPointMap (Ecurve ℓ) (KS S) σ) (2 : ℤ) t.pt).symm)

end Levels

section Milne

variable (S : Finset ℕ) (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) S)
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0)

include hM hW h2 hgood

/-- `T_k ≃+ (ℤ/2^{k+1})²`: the inclusion into `E[2^{k+1}](ℚ̄)` (`ksTorsEquiv`), then a basis. -/
def ellTAddEquiv (k : ℕ) :
    ellT S ℓ k ≃+ ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) :=
  (ksTorsEquiv S (Ecurve ℓ) hM W hW h2 hgood (k + 1)).trans
    (nonempty_addEquiv_ellTorsion (Ecurve ℓ) Qbar (k + 1)).some.symm

/-- `T_k ≃ₗ (ℤ/2^{k+1})²` (additive maps of `ℤ/2^{k+1}`-modules are linear). -/
def ellTLinearEquiv (k : ℕ) :
    ellT S ℓ k ≃ₗ[ZMod (2 ^ (k + 1))] ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) :=
  { AddMonoidHom.toZModLinearMap (2 ^ (k + 1)) (ellTAddEquiv S ℓ hM W hW h2 hgood k).toAddMonoidHom with
    invFun := (ellTAddEquiv S ℓ hM W hW h2 hgood k).symm
    left_inv := (ellTAddEquiv S ℓ hM W hW h2 hgood k).left_inv
    right_inv := (ellTAddEquiv S ℓ hM W hW h2 hgood k).right_inv }

/-- **`T_k` is free over `ℤ/2^{k+1}`** (PROVED). -/
theorem ellT_free (k : ℕ) :
    Module.Free (ZMod (2 ^ (k + 1))) (ellT S ℓ k) :=
  Module.Free.of_equiv (ellTLinearEquiv S ℓ hM W hW h2 hgood k).symm

/-- **`T_k` has rank two over `ℤ/2^{k+1}`** (PROVED). -/
theorem ellT_rank (k : ℕ) :
    Module.finrank (ZMod (2 ^ (k + 1))) (ellT S ℓ k) = 2 := by
  rw [(ellTLinearEquiv S ℓ hM W hW h2 hgood k).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- **`τ_k` is surjective** (PROVED, from `towerU_surjective`). -/
theorem ellTau_surjective (k : ℕ) :
    Function.Surjective (ellTau S ℓ k) :=
  towerU_surjective S (Ecurve ℓ) hM W hW h2 hgood (k + 1)

/-- **The kernel of `τ_k` is `2^{k+1} T_{k+1}`** (PROVED): a point killed by `2` is `2^{k+1}`
times a point of `E[2^{k+2}](K_S)` (`uIter_surjective`). -/
theorem ellTau_ker (k : ℕ)
    (t : ellT S ℓ (k + 1)) (ht : ellTau S ℓ k t = 0) :
    ∃ u : ellT S ℓ (k + 1), t = (2 ^ (k + 1) : ZMod (2 ^ (k + 1 + 1))) • u := by
  have h2t : (2 : ℤ) • t.pt = 0 := by
    have h := congrArg ellT.pt ht
    exact h
  have hmem : t.pt ∈ ellTorsion (Ecurve ℓ) (KS S) 1 := by
    rw [Submodule.mem_torsionBy_iff]
    simpa using h2t
  obtain ⟨⟨Q, hQ⟩, hP⟩ := uIter_surjective S (Ecurve ℓ) hM W hW h2 hgood (k + 1) 1 ⟨t.pt, hmem⟩
  have hPt : ((2 ^ (k + 1) : ℕ) : ℤ) • Q = t.pt := by
    rw [← coe_uIter_apply S (Ecurve ℓ) (k + 1) 1 ⟨Q, hQ⟩, hP]
  have hPmem : Q ∈ ellTorsion (Ecurve ℓ) (KS S) (k + 1 + 1) := by
    have h := (Submodule.mem_torsionBy_iff _ _).mp hQ
    rw [show 1 + (k + 1) = k + 1 + 1 by omega] at h
    exact (Submodule.mem_torsionBy_iff _ _).mpr h
  refine ⟨ellT.mk S ℓ Q hPmem, ellT.ext ?_⟩
  have hc : (2 ^ (k + 1) : ZMod (2 ^ (k + 1 + 1))) = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1 + 1))) := by
    norm_cast
  rw [hc, ellT.pt_natCast_smul]
  exact hPt.symm

end Milne

/-! ### The level mod `2`: `T_k ⊗ ℤ/2 ≅ E[2] ≅ (ℤ/2)²` with trivial action -/

section ModTwo

variable (S : Finset ℕ)

/-- `E[2](K_S)` as an `ℤ/2`-module (a local instance). -/
@[instance_reducible] def ellTorsionOne.instModule (E : WeierstrassCurve ℚ) :
    Module (ZMod 2) (ellTorsion E (KS S) 1) :=
  AddCommGroup.zmodModule (E7.two_nsmul_ellTorsion_one S (E := E))

attribute [local instance] ellTorsionOne.instModule

/-- `E[2](K_S)` as a `ℤ/2^{k+1}`-module through `ℤ/2` (a local instance). -/
@[instance_reducible] def ellTorsionOne.instModuleTow (E : WeierstrassCurve ℚ) (k : ℕ) :
    Module (ZMod (2 ^ (k + 1))) (ellTorsion E (KS S) 1) :=
  Module.compHom (ellTorsion E (KS S) 1) (algebraMap (ZMod (2 ^ (k + 1))) (ZMod 2))

attribute [local instance] ellTorsionOne.instModuleTow

theorem ellTorsionOne.instIsScalarTower (E : WeierstrassCurve ℚ) (k : ℕ) :
    IsScalarTower (ZMod (2 ^ (k + 1))) (ZMod 2) (ellTorsion E (KS S) 1) :=
  ⟨fun z c P => by rw [Algebra.smul_def, mul_smul]; rfl⟩

attribute [local instance] ellTorsionOne.instIsScalarTower

variable (ℓ : ℕ)

/-- `T_k → E[2]`, `P ↦ 2^k P`. -/
def ellTModTwoHom (k : ℕ) : ellT S ℓ k →+ ellTorsion (Ecurve ℓ) (KS S) 1 where
  toFun P := ⟨((2 ^ k : ℕ) : ℤ) • P.pt, by
    rw [Submodule.mem_torsionBy_iff, smul_smul, ← Nat.cast_mul, ← pow_add, Nat.add_comm 1 k]
    exact (Submodule.mem_torsionBy_iff _ _).mp P.mem⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' P Q := Subtype.ext (smul_add _ P.pt Q.pt)

theorem ellTModTwoHom_pt (k : ℕ) (P : ellT S ℓ k) :
    (ellTModTwoHom S ℓ k P : ellPoints (Ecurve ℓ) (KS S)) = ((2 ^ k : ℕ) : ℤ) • P.pt := rfl

theorem ellTModTwoHom_gsmul (k : ℕ) (σ : GS S) (P : ellT S ℓ k) :
    ellTModTwoHom S ℓ k (σ • P) = ksGalTors S (Ecurve ℓ) 1 σ (ellTModTwoHom S ℓ k P) :=
  Subtype.ext (show ((2 ^ k : ℕ) : ℤ) • (σ • P.pt) = σ • (((2 ^ k : ℕ) : ℤ) • P.pt) from
    (map_zsmul (ellPointMap (Ecurve ℓ) (KS S) σ) _ P.pt).symm)

/-- The map `T_k ⊗ ℤ/2 → E[2]`, `t ⊗ c ↦ c • 2^k t`. -/
def ellTModTwoMap (k : ℕ) :
    TensorProduct (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2) →+ ellTorsion (Ecurve ℓ) (KS S) 1 :=
  (LinearMap.liftBaseChange (ZMod 2)
      (AddMonoidHom.toZModLinearMap (2 ^ (k + 1)) (ellTModTwoHom S ℓ k))).toAddMonoidHom.comp
    (TensorProduct.comm (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2)).toAddEquiv.toAddMonoidHom

theorem ellTModTwoMap_tmul (k : ℕ) (t : ellT S ℓ k) (c : ZMod 2) :
    ellTModTwoMap S ℓ k (t ⊗ₜ c) = c • ellTModTwoHom S ℓ k t :=
  LinearMap.liftBaseChange_tmul _ _ c t

/-- `#(M ⊗ ℤ/2) = 4` for `M` free of rank two over `ℤ/2^{k+1}`. -/
theorem natCard_tensor_zmodTwo (k : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (2 ^ (k + 1))) M]
    [Module.Free (ZMod (2 ^ (k + 1))) M] [Module.Finite (ZMod (2 ^ (k + 1))) M]
    (hM : Module.finrank (ZMod (2 ^ (k + 1))) M = 2) :
    Finite (TensorProduct (ZMod (2 ^ (k + 1))) M (ZMod 2)) ∧
      Nat.card (TensorProduct (ZMod (2 ^ (k + 1))) M (ZMod 2)) = 4 := by
  let e := (TensorProduct.comm (ZMod (2 ^ (k + 1))) M (ZMod 2)).toEquiv.trans
    (Algebra.TensorProduct.basis (ZMod 2) (Module.finBasisOfFinrankEq _ M hM)).equivFun.toEquiv
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  norm_num

/-- The additive equivalence `E[2](K_S) ≅ (ℤ/2)²` underlying `E7.towerAOneIso`. -/
def towerAOneAddEquiv (hℓ : ℓ ≠ 0) : (towerA S (Ecurve ℓ) 1).obj.V ≃+ ZMod 2 × ZMod 2 where
  toFun x := (E7.towerAOneIso S (Ecurve_eq_E7 ℓ) (Nat.cast_ne_zero.2 hℓ)).hom.hom.hom.hom x
  invFun y := (E7.towerAOneIso S (Ecurve_eq_E7 ℓ) (Nat.cast_ne_zero.2 hℓ)).inv.hom.hom.hom y
  left_inv x := by
    have h := congrArg (fun f => f.hom.hom.hom x)
      (E7.towerAOneIso S (Ecurve_eq_E7 ℓ) (Nat.cast_ne_zero.2 hℓ)).hom_inv_id
    exact h
  right_inv y := by
    have h := congrArg (fun f => f.hom.hom.hom y)
      (E7.towerAOneIso S (Ecurve_eq_E7 ℓ) (Nat.cast_ne_zero.2 hℓ)).inv_hom_id
    exact h
  map_add' x y := map_add _ x y

section Milne

variable [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0)

include hM hW h2 hgood

/-- `T_k ⊗ ℤ/2 → E[2]` is bijective (PROVED): it is onto (`uIter_surjective`), and both sides have
four elements. -/
theorem ellTModTwoMap_bijective (k : ℕ) :
    Function.Bijective (ellTModTwoMap S ℓ k) := by
  have := ellT_free S ℓ hM W hW h2 hgood k
  have : Module.Finite (ZMod (2 ^ (k + 1))) (ellT S ℓ k) := Module.Finite.of_finite
  obtain ⟨hfin, hcard⟩ := natCard_tensor_zmodTwo k (ellT S ℓ k) (ellT_rank S ℓ hM W hW h2 hgood k)
  refine Function.Surjective.bijective_of_nat_card_le (fun Q => ?_) ?_
  · obtain ⟨⟨P, hP⟩, hPQ⟩ := uIter_surjective S (Ecurve ℓ) hM W hW h2 hgood k 1 Q
    have hPmem : P ∈ ellTorsion (Ecurve ℓ) (KS S) (k + 1) := by
      have h := (Submodule.mem_torsionBy_iff _ _).mp hP
      rw [Nat.add_comm 1 k] at h
      exact (Submodule.mem_torsionBy_iff _ _).mpr h
    refine ⟨ellT.mk S ℓ P hPmem ⊗ₜ 1, ?_⟩
    rw [ellTModTwoMap_tmul, one_smul]
    apply Subtype.ext
    rw [ellTModTwoHom_pt, ← hPQ, coe_uIter_apply]
    rfl
  · have h := natCard_towerA S (Ecurve ℓ) hM W hW h2 hgood 1
    rw [pow_one] at h
    rw [hcard]
    exact h.ge

/-- **`T_k ⊗_{ℤ/2^{k+1}} ℤ/2 ≅ E[2](K_S)`**, induced by `P ↦ 2^k P` (`ellT_modTwo_tmul`),
`G_S`-equivariantly (`ellT_modTwo_gsmul`) (PROVED). -/
def ellT_modTwo (k : ℕ) :
    TensorProduct (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2) ≃+ (towerA S (Ecurve ℓ) 1).obj.V :=
  AddEquiv.ofBijective (ellTModTwoMap S ℓ k) (ellTModTwoMap_bijective S ℓ hM W hW h2 hgood k)

theorem ellT_modTwo_tmul (k : ℕ)
    (t : ellT S ℓ k) (c : ZMod 2) :
    ellT_modTwo S ℓ hM W hW h2 hgood k (t ⊗ₜ c) = c • ellTModTwoHom S ℓ k t :=
  ellTModTwoMap_tmul S ℓ k t c

theorem ellT_modTwo_gsmul (k : ℕ) (σ : GS S)
    (x : TensorProduct (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2)) :
    ellT_modTwo S ℓ hM W hW h2 hgood k (σ • x) =
      ((towerA S (Ecurve ℓ) 1).obj.ρ σ).asHom.hom (ellT_modTwo S ℓ hM W hW h2 hgood k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t c =>
    rw [tensor_smul_tmul, ellT_modTwo_tmul, ellT_modTwo_tmul, ellTModTwoHom_gsmul]
    exact ((AddMonoidHom.toZModLinearMap 2 (ksGalTors S (Ecurve ℓ) 1 σ)).map_smul c _).symm
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add]

/-- **`T_k ⊗ ℤ/2 ≅ (ℤ/2)²`** (PROVED): `ellT_modTwo` followed by `E7.towerAOneIso`. -/
def ellT_modTwo_triv (hℓ : ℓ ≠ 0) (k : ℕ) :
    TensorProduct (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2) ≃+ ZMod 2 × ZMod 2 :=
  (ellT_modTwo S ℓ hM W hW h2 hgood k).trans (towerAOneAddEquiv S ℓ hℓ)

/-- **The action on `T_k ⊗ ℤ/2` is trivial** (PROVED). -/
theorem ellT_modTwo_triv_gsmul (hℓ : ℓ ≠ 0) (k : ℕ)
    (σ : GS S) (x : TensorProduct (ZMod (2 ^ (k + 1))) (ellT S ℓ k) (ZMod 2)) :
    ellT_modTwo_triv S ℓ hM W hW h2 hgood hℓ k (σ • x) =
      ellT_modTwo_triv S ℓ hM W hW h2 hgood hℓ k x := by
  show towerAOneAddEquiv S ℓ hℓ (ellT_modTwo S ℓ hM W hW h2 hgood k (σ • x)) =
    towerAOneAddEquiv S ℓ hℓ (ellT_modTwo S ℓ hM W hW h2 hgood k x)
  rw [ellT_modTwo_gsmul]
  exact congrArg (towerAOneAddEquiv S ℓ hℓ)
    (E7.ksGalTors_eq_self S (Ecurve_eq_E7 ℓ) σ (ellT_modTwo S ℓ hM W hW h2 hgood k x))

end Milne

end ModTwo

/-! ### The Tate module and the levels -/

section Tate

variable (S : Finset ℕ) (ℓ : ℕ)

/-- The inclusion `E[2^n](K_S) → E[2^n](ℚ̄)` is equivariant along `resKS S` (PROVED). -/
theorem ksTorsMap_resKS_gsmul (n : ℕ) (σ : Gal(Qbar/ℚ)) (P : ellTorsion (Ecurve ℓ) (KS S) n) :
    ksTorsMap S (Ecurve ℓ) n (ksGalTors S (Ecurve ℓ) n (resKS S σ) P) =
      σ • ksTorsMap S (Ecurve ℓ) n P := by
  apply Subtype.ext
  obtain ⟨Q, hQ⟩ := P
  rcases Q with _ | ⟨x, y, hxy⟩
  · rfl
  · change WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ) (KS S).val
        (WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ) (resKS S σ).toAlgHom
          (WeierstrassCurve.Affine.Point.some x y hxy)) =
      WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ) (σ : Gal(Qbar/ℚ)).toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := Ecurve ℓ) (KS S).val
          (WeierstrassCurve.Affine.Point.some x y hxy))
    simp only [WeierstrassCurve.Affine.Point.map_some, AlgEquiv.coe_toAlgHom]
    congr 1 <;> exact coe_resKS_apply S σ _

variable [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **`φ_k : T₂E → T_k`**: the projection to `E[2^{k+1}](ℚ̄)`, then the inverse of `ksTorsEquiv`. -/
def ellTatePhi (k : ℕ) : ellTate (Ecurve ℓ) Qbar →+ ellT S ℓ k :=
  (ksTorsEquiv S (Ecurve ℓ) hM W hW h2 hgood (k + 1)).symm.toAddMonoidHom.comp
    (ellTateProj (Ecurve ℓ) Qbar (k + 1))

theorem ksTorsMap_ellTatePhi (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    ksTorsMap S (Ecurve ℓ) (k + 1) (ellTatePhi S ℓ hM W hW h2 hgood k t) =
      ellTateProj (Ecurve ℓ) Qbar (k + 1) t :=
  (ksTorsEquiv S (Ecurve ℓ) hM W hW h2 hgood (k + 1)).apply_symm_apply _

theorem ellTatePhi_surjective (k : ℕ) : Function.Surjective (ellTatePhi S ℓ hM W hW h2 hgood k) :=
  (ksTorsEquiv S (Ecurve ℓ) hM W hW h2 hgood (k + 1)).symm.surjective.comp
    (ellTateProj_surjective (Ecurve ℓ) Qbar (k + 1))

theorem ellTatePhi_ker (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    ellTatePhi S ℓ hM W hW h2 hgood k t = 0 ↔ ∃ u, t = (2 ^ (k + 1) : ℤ_[2]) • u :=
  ((ksTorsEquiv S (Ecurve ℓ) hM W hW h2 hgood (k + 1)).symm.map_eq_zero_iff).trans
    ((ellTateProj_eq_zero_iff (Ecurve ℓ) Qbar (k + 1) t).trans
      (by simp only [ell_two_pow_smul_eq_nsmul]))

theorem ellTatePhi_equivariant (k : ℕ) (σ : Gal(Qbar/ℚ)) (t : ellTate (Ecurve ℓ) Qbar) :
    ellTatePhi S ℓ hM W hW h2 hgood k (ellTateRep (Ecurve ℓ) Qbar σ t) =
      resKS S σ • ellTatePhi S ℓ hM W hW h2 hgood k t := by
  apply ksTorsMap_injective S (Ecurve ℓ) (k + 1)
  have h3 := ksTorsMap_ellTatePhi S ℓ hM W hW h2 hgood k t
  exact (ksTorsMap_ellTatePhi S ℓ hM W hW h2 hgood k _).trans
    ((ellTateProj_ellTateRep (Ecurve ℓ) Qbar σ t (k + 1)).trans ((congrArg (σ • ·) h3).symm.trans
      (ksTorsMap_resKS_gsmul S ℓ (k + 1) σ (ellTatePhi S ℓ hM W hW h2 hgood k t)).symm))

theorem ellTau_ellTatePhi (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    ellTau S ℓ k (ellTatePhi S ℓ hM W hW h2 hgood (k + 1) t) = ellTatePhi S ℓ hM W hW h2 hgood k t := by
  apply ksTorsMap_injective S (Ecurve ℓ) (k + 1)
  have h : ∀ P : ellT S ℓ (k + 1), ksTorsMap S (Ecurve ℓ) (k + 1) (ellTau S ℓ k P) =
      ellTorsionTransition (Ecurve ℓ) Qbar (k + 1) (ksTorsMap S (Ecurve ℓ) (k + 1 + 1) P) :=
    fun P => Subtype.ext (ksPtMap_smul S (Ecurve ℓ) 2 P.pt)
  rw [h, ksTorsMap_ellTatePhi, ksTorsMap_ellTatePhi, ellTorsionTransition_ellTateProj]

end Tate

/-! ### The residual module of a tower: `M_k ⊗_{R_k} k ≅ T_k ⊗ ℤ/2` -/

section Residue

attribute [local instance] TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  TwTensor.instDistribMulAction TwTensor.instSMulCommClass isLocalRing_towR
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass

/-- The augmentation `ℤ/2^{k+1}[Γ_{k+1}] → ℤ/2`: `[γ] ↦ 1`, coefficients reduced mod `2`. -/
def cycAugTwo (k : ℕ) : IwasawaLimit.cycLevel (k + 1) →+* ZMod 2 :=
  MonoidAlgebra.liftNCRingHom (ZMod.castHom (towTwoDvd k) (ZMod 2)) 1 fun _ _ => Commute.all _ _

/-- The augmentation `R_k → ℤ/2`: `[g] ↦ 1`, then `cycAugTwo` on the coefficients. -/
def towAug (nb k : ℕ) : towR nb k →+* ZMod 2 :=
  AddMonoidAlgebra.liftNCRingHom (cycAugTwo k) 1 fun _ _ => Commute.all _ _

theorem cycAugTwo_of (k : ℕ) (γ : IwasawaLimit.CycGroup (k + 1)) :
    cycAugTwo k (MonoidAlgebra.of _ _ γ) = 1 := by
  simp [cycAugTwo, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.of_apply, MonoidAlgebra.liftNC_single]

theorem towAug_of (nb k : ℕ) (g : Multiplicative (Fin nb → ZMod 2)) :
    towAug nb k (AddMonoidAlgebra.of _ _ g) = 1 := by
  simp [towAug, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.liftNC_single]

theorem towAug_algebraMap' (nb k : ℕ) (a : IwasawaLimit.cycLevel (k + 1)) :
    towAug nb k (algebraMap _ (towR nb k) a) = cycAugTwo k a := by
  simp [towAug, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.coe_algebraMap,
    AddMonoidAlgebra.liftNC_single]

theorem towAug_algebraMap (nb k : ℕ) (c : ZMod (2 ^ (k + 1))) :
    towAug nb k (algebraMap _ (towR nb k) c) = algebraMap _ (ZMod 2) c := by
  rw [IsScalarTower.algebraMap_apply (ZMod (2 ^ (k + 1))) (IwasawaLimit.cycLevel (k + 1)),
    towAug_algebraMap']
  simp [cycAugTwo, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.coe_algebraMap,
    MonoidAlgebra.liftNC_single]
  rfl

/-- **The weight maps to `1`** under the augmentation (PROVED): group-likes go to `1`, `χ₀ = ±1`. -/
theorem towAug_wt {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (k : ℕ) (σ : GS S) :
    towAug nb k (D.wt k σ) = 1 := by
  rw [PosTowerData.wt_apply, map_mul, map_mul, map_intCast, towAug_of, towAug_algebraMap',
    cycAugTwo_of, mul_one, mul_one]
  rcases Int.units_eq_one_or (D.χ₀ σ) with h | h <;> rw [h] <;> decide

theorem towAug_surjective (nb k : ℕ) : Function.Surjective (towAug nb k) :=
  fun c => ⟨(c.val : towR nb k), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem isLocalHom_towAug (nb k : ℕ) : IsLocalHom (towAug nb k) :=
  IsLocalHom.of_surjective _ (towAug_surjective nb k)

attribute [local instance] isLocalHom_towAug

/-- **The residue field of `R_k` is `ℤ/2`** (PROVED), through the augmentation. -/
def towResEquiv (nb k : ℕ) : IsLocalRing.ResidueField (towR nb k) ≃+* ZMod 2 :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.lift (towAug nb k))
    ⟨RingHom.injective _, fun c => by
      obtain ⟨r, rfl⟩ := towAug_surjective nb k c
      exact ⟨IsLocalRing.residue _ r, IsLocalRing.ResidueField.lift_residue_apply _ r⟩⟩

theorem towResEquiv_residue (nb k : ℕ) (r : towR nb k) :
    towResEquiv nb k (IsLocalRing.residue _ r) = towAug nb k r :=
  IsLocalRing.ResidueField.lift_residue_apply (towAug nb k) r

/-- `towResEquiv` as a `ℤ/2^{k+1}`-algebra isomorphism. -/
def towResAlgEquiv (nb k : ℕ) :
    IsLocalRing.ResidueField (towR nb k) ≃ₐ[ZMod (2 ^ (k + 1))] ZMod 2 :=
  AlgEquiv.ofRingEquiv (f := towResEquiv nb k) fun c => by
    rw [IsScalarTower.algebraMap_apply (ZMod (2 ^ (k + 1))) (towR nb k),
      IsLocalRing.ResidueField.algebraMap_eq, towResEquiv_residue, towAug_algebraMap]

variable {S : Finset ℕ} {nb : ℕ}

/-- **The residual module** `M_k ⊗_{R_k} k ≅ T_k ⊗_{ℤ/2^{k+1}} ℤ/2` (PROVED):
`(t ⊗ r) ⊗ x ↦ t ⊗ ε(r) x` (`towM_residue_equiv_tmul`), `G_S`-equivariant for the action on the
first factors (`towM_residue_equiv_gsmul`) and `R_k`-semilinear through the residue map
(`towM_residue_equiv_smul`). -/
def towM_residue_equiv (D : PosTowerData S nb) (k : ℕ) :
    TensorProduct (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k)) ≃+
      TensorProduct (ZMod (2 ^ (k + 1))) (D.T k) (ZMod 2) :=
  ((TensorProduct.comm (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k))).trans
      (TensorProduct.congr (LinearEquiv.refl _ _)
        (TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k)))).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod (2 ^ (k + 1))) (towR nb k)
        (IsLocalRing.ResidueField (towR nb k)) (IsLocalRing.ResidueField (towR nb k))
        (D.T k)).toAddEquiv.trans
      ((TensorProduct.comm (ZMod (2 ^ (k + 1))) (IsLocalRing.ResidueField (towR nb k)) (D.T k)).trans
        (TensorProduct.congr (LinearEquiv.refl _ (D.T k))
          (towResAlgEquiv nb k).toLinearEquiv)).toAddEquiv)

theorem towM_residue_equiv_tmul (D : PosTowerData S nb) (k : ℕ) (t : D.T k) (r : towR nb k)
    (x : IsLocalRing.ResidueField (towR nb k)) :
    towM_residue_equiv D k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r ⊗ₜ x) =
      t ⊗ₜ (towAug nb k r * towResEquiv nb k x) := by
  have h1 : TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k)
      (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r) = r ⊗ₜ t :=
    TensorProduct.comm_tmul _ _ _ t r
  show (TensorProduct.congr (LinearEquiv.refl _ (D.T k)) (towResAlgEquiv nb k).toLinearEquiv)
    (TensorProduct.comm (ZMod (2 ^ (k + 1))) (IsLocalRing.ResidueField (towR nb k)) (D.T k)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod (2 ^ (k + 1))) (towR nb k)
        (IsLocalRing.ResidueField (towR nb k)) (IsLocalRing.ResidueField (towR nb k)) (D.T k)
        (TensorProduct.congr (LinearEquiv.refl _ _) (TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k))
          (TensorProduct.comm (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k))
            (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r ⊗ₜ x))))) = _
  rw [TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, h1,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply,
    Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
  show t ⊗ₜ towResEquiv nb k (IsLocalRing.residue _ r * x) = _
  rw [map_mul, towResEquiv_residue]

/-- **`G_S`-equivariance** (PROVED): the weight maps to `1` in the residue field. -/
theorem towM_residue_equiv_gsmul (D : PosTowerData S nb) (k : ℕ) (σ : GS S)
    (y : TensorProduct (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k))) :
    towM_residue_equiv D k (σ • y) = σ • towM_residue_equiv D k y := by
  induction y using TensorProduct.inductionOn with
  | tmul m x =>
    induction m using TwTensor.induction with
    | tmul t r =>
      rw [tensor_smul_tmul, TwTensor.gsmul_tmul, towM_residue_equiv_tmul, towM_residue_equiv_tmul,
        tensor_smul_tmul, map_mul, towAug_wt, one_mul]
    | add m₁ m₂ h₁ h₂ => rw [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂, map_add, smul_add]
  | add y₁ y₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

/-- **`R_k` acts through the residue map** (PROVED): `e (r • y) = ε(r) • e y`, with `ε(r) ∈ {0, 1}`. -/
theorem towM_residue_equiv_smul (D : PosTowerData S nb) (k : ℕ) (r : towR nb k)
    (y : TensorProduct (towR nb k) (towM D k) (IsLocalRing.ResidueField (towR nb k))) :
    towM_residue_equiv D k (r • y) = (towAug nb k r).val • towM_residue_equiv D k y := by
  induction y using TensorProduct.inductionOn with
  | tmul m x =>
    induction m using TwTensor.induction with
    | tmul t s =>
      rw [TensorProduct.smul_tmul', TwTensor.smul_tmul, towM_residue_equiv_tmul,
        towM_residue_equiv_tmul]
      show _ = (towAug nb k r).val • TensorProduct.mk (ZMod (2 ^ (k + 1))) (D.T k) (ZMod 2) t _
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul, mul_assoc]
      rfl
    | add m₁ m₂ h₁ h₂ => rw [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂, map_add, smul_add]
  | add y₁ y₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

/-! ### The level `ℤ/2^{k+1}` at a character: `M_k ⊗_{R_k, σ₀} ℤ/2^{k+1} ≅ T_k` -/

/-- `R_k` and `ℤ/2^{k+1}` commute on `M_k` (a local instance). -/
theorem towM_smulCommClass (D : PosTowerData S nb) (k : ℕ) :
    SMulCommClass (towR nb k) (ZMod (2 ^ (k + 1))) (towM D k) where
  smul_comm r c m := by
    induction m using TwTensor.induction with
    | tmul t a => rw [TwTensor.smul_tmul, TwTensor.zsmul_tmul, TwTensor.zsmul_tmul, TwTensor.smul_tmul]
    | add m₁ m₂ h₁ h₂ => rw [smul_add, smul_add, h₁, h₂, smul_add, smul_add]

attribute [local instance] towM_smulCommClass

/-- `M_k ⊗_{R_k} ℤ/2^{k+1} ≃+ T_k`, `(t ⊗ r) ⊗ s ↦ (σ₀ r * s) • t`, for any `R_k`-algebra structure
`σ₀` on `ℤ/2^{k+1}` over `ℤ/2^{k+1}`. -/
def towSigmaAddEquiv (D : PosTowerData S nb) (k : ℕ) [Algebra (towR nb k) (ZMod (2 ^ (k + 1)))]
    [IsScalarTower (ZMod (2 ^ (k + 1))) (towR nb k) (ZMod (2 ^ (k + 1)))] :
    TensorProduct (towR nb k) (towM D k) (ZMod (2 ^ (k + 1))) ≃+ D.T k :=
  ((TensorProduct.comm (towR nb k) (towM D k) (ZMod (2 ^ (k + 1)))).trans
      (TensorProduct.congr (LinearEquiv.refl _ _)
        (TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k)))).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod (2 ^ (k + 1))) (towR nb k)
      (ZMod (2 ^ (k + 1))) (ZMod (2 ^ (k + 1))) (D.T k)).trans
        (TensorProduct.lid (ZMod (2 ^ (k + 1))) (D.T k))).toAddEquiv

theorem towSigmaAddEquiv_tmul (D : PosTowerData S nb) (k : ℕ) [Algebra (towR nb k) (ZMod (2 ^ (k + 1)))]
    [IsScalarTower (ZMod (2 ^ (k + 1))) (towR nb k) (ZMod (2 ^ (k + 1)))] (t : D.T k)
    (r : towR nb k) (s : ZMod (2 ^ (k + 1))) :
    towSigmaAddEquiv D k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r ⊗ₜ s) =
      (algebraMap (towR nb k) (ZMod (2 ^ (k + 1))) r * s) • t := by
  have h1 : TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k)
      (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r) = r ⊗ₜ t :=
    TensorProduct.comm_tmul _ _ _ t r
  show TensorProduct.lid (ZMod (2 ^ (k + 1))) (D.T k)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod (2 ^ (k + 1))) (towR nb k)
      (ZMod (2 ^ (k + 1))) (ZMod (2 ^ (k + 1))) (D.T k)
      (TensorProduct.congr (LinearEquiv.refl _ _) (TwTensor.commEquiv (ZMod (2 ^ (k + 1))) (D.wt k))
        (TensorProduct.comm (towR nb k) (towM D k) (ZMod (2 ^ (k + 1)))
          (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r ⊗ₜ s)))) = _
  rw [TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, h1,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.lid_tmul,
    Algebra.smul_def]

/-- **`M_k ⊗_{R_k, σ₀} ℤ/2^{k+1} ≅ T_k`** (PROVED), `ℤ/2^{k+1}`-linearly; `σ₀` is the algebra map
`R_k → ℤ/2^{k+1}` (`towSigmaEquiv_tmul`, `towSigmaEquiv_gsmul`). -/
def towSigmaEquiv (D : PosTowerData S nb) (k : ℕ) [Algebra (towR nb k) (ZMod (2 ^ (k + 1)))]
    [IsScalarTower (ZMod (2 ^ (k + 1))) (towR nb k) (ZMod (2 ^ (k + 1)))] :
    TensorProduct (towR nb k) (towM D k) (ZMod (2 ^ (k + 1))) ≃ₗ[ZMod (2 ^ (k + 1))] D.T k :=
  { towSigmaAddEquiv D k with
    map_smul' := fun c y => by
      induction y using TensorProduct.inductionOn with
      | tmul m s =>
        induction m using TwTensor.induction with
        | tmul t r =>
          rw [RingHom.id_apply, TensorProduct.smul_tmul', TwTensor.zsmul_tmul]
          change towSigmaAddEquiv D k _ = c • towSigmaAddEquiv D k _
          rw [towSigmaAddEquiv_tmul, towSigmaAddEquiv_tmul, smul_comm]
        | add m₁ m₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul, smul_add, AddEquiv.toFun_eq_coe, map_add, map_add]
          rw [AddEquiv.toFun_eq_coe] at h₁ h₂
          rw [h₁, h₂, smul_add]
      | add y₁ y₂ h₁ h₂ =>
        rw [smul_add, AddEquiv.toFun_eq_coe, map_add, map_add]
        rw [AddEquiv.toFun_eq_coe] at h₁ h₂
        rw [h₁, h₂, smul_add] }

theorem towSigmaEquiv_tmul (D : PosTowerData S nb) (k : ℕ) [Algebra (towR nb k) (ZMod (2 ^ (k + 1)))]
    [IsScalarTower (ZMod (2 ^ (k + 1))) (towR nb k) (ZMod (2 ^ (k + 1)))] (t : D.T k)
    (r : towR nb k) (s : ZMod (2 ^ (k + 1))) :
    towSigmaEquiv D k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r ⊗ₜ s) =
      (algebraMap (towR nb k) (ZMod (2 ^ (k + 1))) r * s) • t :=
  towSigmaAddEquiv_tmul D k t r s

/-- **The twisted action** (PROVED): if `σ₀(wt σ) = χ(σ)`, then
`e ((σ • m) ⊗ s) = χ(σ) • σ • e (m ⊗ s)`. -/
theorem towSigmaEquiv_gsmul (D : PosTowerData S nb) (k : ℕ) [Algebra (towR nb k) (ZMod (2 ^ (k + 1)))]
    [IsScalarTower (ZMod (2 ^ (k + 1))) (towR nb k) (ZMod (2 ^ (k + 1)))] (χ : GS S →* ℤˣ)
    (hwt : ∀ σ, algebraMap (towR nb k) (ZMod (2 ^ (k + 1))) (D.wt k σ) = ((χ σ : ℤ) : ZMod (2 ^ (k + 1))))
    (σ : GS S) (m : towM D k) (s : ZMod (2 ^ (k + 1))) :
    towSigmaEquiv D k ((σ • m) ⊗ₜ s) = ((χ σ : ℤˣ) : ℤ) • (σ • towSigmaEquiv D k (m ⊗ₜ s)) := by
  induction m using TwTensor.induction with
  | tmul t r =>
    rw [TwTensor.gsmul_tmul, towSigmaEquiv_tmul, towSigmaEquiv_tmul, map_mul, hwt, mul_assoc,
      mul_smul, smul_comm σ, Int.cast_smul_eq_zsmul]
  | add m₁ m₂ h₁ h₂ => rw [smul_add, TensorProduct.add_tmul, map_add, h₁, h₂,
      TensorProduct.add_tmul, map_add, smul_add, smul_add]

/-- The augmentation `ℤ/2^{k+1}[Γ_{k+1}] → ℤ/2^{k+1}`, `[γ] ↦ 1`. -/
def cycAugTow (k : ℕ) : IwasawaLimit.cycLevel (k + 1) →+* ZMod (2 ^ (k + 1)) :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) 1 fun _ _ => Commute.all _ _

/-- `σ₀_k = (augmentation) ∘ charTow x k : R_k → ℤ/2^{k+1}`. -/
def towSigma (x : Fin nb → ZMod 2) (k : ℕ) : towR nb k →+* ZMod (2 ^ (k + 1)) :=
  (cycAugTow k).comp (charTow x k)

theorem towSigma_algebraMap (x : Fin nb → ZMod 2) (k : ℕ) (c : ZMod (2 ^ (k + 1))) :
    towSigma x k (algebraMap _ (towR nb k) c) = c := by
  rw [towSigma, RingHom.comp_apply, IsScalarTower.algebraMap_apply (ZMod (2 ^ (k + 1)))
    (IwasawaLimit.cycLevel (k + 1)), charTow_algebraMap]
  simp [cycAugTow, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.coe_algebraMap,
    MonoidAlgebra.liftNC_single]

/-- **`σ₀_k` on the weight** (PROVED): `σ₀(χ₀(σ)[ψ σ][κ σ]⁻¹) = χ₀(σ)·(−1)^{x·ψ σ}`. -/
theorem towSigma_wt (D : PosTowerData S nb) (x : Fin nb → ZMod 2) (k : ℕ) (σ : GS S) :
    towSigma x k (D.wt k σ) = (((D.χ₀ σ * sgnChar x (D.ψ σ) : ℤˣ) : ℤ) : ZMod (2 ^ (k + 1))) := by
  rw [towSigma, RingHom.comp_apply]
  change cycAugTow k (D.wtx x k σ) = _
  rw [PosTowerData.wtx_apply, map_mul, map_mul, map_intCast, map_intCast, Units.val_mul,
    Int.cast_mul]
  simp [cycAugTow, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.of_apply, MonoidAlgebra.liftNC_single]

end Residue

end ZInQ.Manuscript.RC.Even.AppE
