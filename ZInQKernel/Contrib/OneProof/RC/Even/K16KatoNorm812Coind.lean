import ZInQKernel.Contrib.OneProof.K16KatoShapiro
import ZInQKernel.Contrib.TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-! # The Shapiro model `T ⊗ ℤ₂[(ℤ/D)ˣ]` mod `2^k` is the coinduced module

For the twisted coefficient `katoShapT T D = T ⊗ ℤ₂[(ℤ/D)ˣ]` with `σ (t ⊗ y) = ρ(σ) t ⊗ κ_D(σ)⁻¹ y`
(`katoShapRho`), reduction mod `2^k` is the coinduced module `galCoindTensorObj κ_D (T/2^k)`
(functions `(ℤ/D)ˣ → T/2^k`, `(σ f)(x) = σ f(x κ_D(σ))`), via `t ⊗ y ↦ (x ↦ y(x) [t])`.
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16CoeffSheaf
open TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- `T/2^k` (the carrier of `katoNATLevel`). -/
abbrev katoLv (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (k : ℕ) : Type := T ⧸ katoNATPow T k

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (D : ℕ) [NeZero D] (k : ℕ)

/-- `T/2^k` is killed by `2^k`. -/
theorem katoLv_two_pow_smul (v : katoLv T k) : (2 : ℤ_[2]) ^ k • v = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- `t ⊗ y ↦ y(x) [t]`, for a fixed `x : (ℤ/D)ˣ`. -/
def katoCoindEval (x : (ZMod D)ˣ) : katoShapT T D →ₗ[ℤ_[2]] katoLv T k :=
  TensorProduct.lift (LinearMap.mk₂ ℤ_[2] (fun (t : T) (y : katoShapGR D) =>
      y.coeff x • (katoNATPow T k).mkQ t)
    (fun t t' y => by rw [map_add, smul_add])
    (fun c t y => by rw [LinearMap.map_smul, smul_comm])
    (fun t y y' => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul])
    (fun c t y => by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]))

omit [NeZero D] in
theorem katoCoindEval_tmul (x : (ZMod D)ˣ) (t : T) (y : katoShapGR D) :
    katoCoindEval T D k x (t ⊗ₜ y) = y.coeff x • (katoNATPow T k).mkQ t := by
  rw [katoCoindEval, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- The forward map `T ⊗ ℤ₂[(ℤ/D)ˣ] ⟶ ((ℤ/D)ˣ → T/2^k)`. -/
def katoCoindFwd : katoShapT T D →ₗ[ℤ_[2]] ((ZMod D)ˣ → katoLv T k) :=
  LinearMap.pi (fun x => katoCoindEval T D k x)

omit [NeZero D] in
theorem katoCoindFwd_le :
    katoNATPow (katoShapT T D) k ≤ LinearMap.ker (katoCoindFwd T D k) := by
  intro v hv
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  rw [LinearMap.mem_ker, LinearMap.map_smul]
  funext x
  exact katoLv_two_pow_smul T k _

/-- The forward map on `(T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k`. -/
def katoCoindFwdQ : katoLv (katoShapT T D) k →ₗ[ℤ_[2]] ((ZMod D)ˣ → katoLv T k) :=
  (katoNATPow (katoShapT T D) k).liftQ (katoCoindFwd T D k) (katoCoindFwd_le T D k)

omit [NeZero D] in
theorem katoCoindFwdQ_mk (t : T) (y : katoShapGR D) (x : (ZMod D)ˣ) :
    katoCoindFwdQ T D k ((katoNATPow (katoShapT T D) k).mkQ (t ⊗ₜ y)) x =
      y.coeff x • (katoNATPow T k).mkQ t := by
  rw [katoCoindFwdQ, Submodule.mkQ_apply, Submodule.liftQ_apply, katoCoindFwd, LinearMap.pi_apply, katoCoindEval_tmul]

/-- `[t] ↦ [t ⊗ x]`, for a fixed `x`. -/
def katoCoindIn (x : (ZMod D)ˣ) : katoLv T k →ₗ[ℤ_[2]] katoLv (katoShapT T D) k :=
  (katoNATPow T k).liftQ ((katoNATPow (katoShapT T D) k).mkQ ∘ₗ
      (TensorProduct.mk ℤ_[2] T (katoShapGR D)).flip (MonoidAlgebra.single x 1))
    (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      rw [LinearMap.mem_ker, LinearMap.map_smul]
      exact katoLv_two_pow_smul (katoShapT T D) k _)

omit [NeZero D] in
theorem katoCoindIn_mk (x : (ZMod D)ˣ) (t : T) :
    katoCoindIn T D k x ((katoNATPow T k).mkQ t) =
      (katoNATPow (katoShapT T D) k).mkQ (t ⊗ₜ MonoidAlgebra.single x 1) := by
  rw [katoCoindIn, Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

/-- The inverse map `((ℤ/D)ˣ → T/2^k) ⟶ (T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k`, `F ↦ Σ_x [F(x) ⊗ x]`. -/
def katoCoindInv : ((ZMod D)ˣ → katoLv T k) →ₗ[ℤ_[2]] katoLv (katoShapT T D) k :=
  ∑ x : (ZMod D)ˣ, katoCoindIn T D k x ∘ₗ LinearMap.proj x

theorem katoCoindInv_apply (F : (ZMod D)ˣ → katoLv T k) :
    katoCoindInv T D k F = ∑ x : (ZMod D)ˣ, katoCoindIn T D k x (F x) := by
  rw [katoCoindInv, LinearMap.sum_apply]
  rfl

theorem katoCoindInv_fwd (v : katoLv (katoShapT T D) k) :
    katoCoindInv T D k (katoCoindFwdQ T D k v) = v := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    rw [katoCoindInv_apply]
    simp_rw [katoCoindFwdQ_mk, LinearMap.map_smul, katoCoindIn_mk, ← LinearMap.map_smul,
      ← map_sum, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
    congr 2
    rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_sum]
    simp_rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    exact Finsupp.univ_sum_single y.coeff
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]

theorem katoCoindFwd_inv (F : (ZMod D)ˣ → katoLv T k) :
    katoCoindFwdQ T D k (katoCoindInv T D k F) = F := by
  classical
  have key : katoCoindFwdQ T D k ∘ₗ katoCoindInv T D k = LinearMap.id := by
    refine LinearMap.pi_ext fun y v => ?_
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ v
    rw [LinearMap.comp_apply, katoCoindInv_apply, LinearMap.id_apply,
      Finset.sum_eq_single y (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero])
        (fun h => absurd (Finset.mem_univ y) h),
      Pi.single_eq_same, katoCoindIn_mk]
    funext x
    rw [katoCoindFwdQ_mk, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hxy : y = x
    · subst hxy
      simp
    · simp [hxy]
  exact congrArg (fun f => f F) key

/-- The linear isomorphism `(T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k ≃ ((ℤ/D)ˣ → T/2^k)`. -/
def katoCoindEquiv : katoLv (katoShapT T D) k ≃ₗ[ℤ_[2]] ((ZMod D)ˣ → katoLv T k) :=
  LinearEquiv.ofLinearMap (katoCoindFwdQ T D k) (katoCoindInv T D k)
    (LinearMap.ext (katoCoindFwd_inv T D k)) (LinearMap.ext (katoCoindInv_fwd T D k))

omit [NeZero D] in
/-- A linear endomorphism preserves `2^k T`. -/
theorem katoNATPow_le_comap {V : Type} [AddCommGroup V] [Module ℤ_[2] V] (f : V →ₗ[ℤ_[2]] V) :
    katoNATPow V k ≤ (katoNATPow V k).comap f := by
  intro v hv
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  rw [Submodule.mem_comap, LinearMap.map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

omit [NeZero D] in
/-- The induced map on `V/2^k`. -/
abbrev katoLvMap {V : Type} [AddCommGroup V] [Module ℤ_[2] V] (f : V →ₗ[ℤ_[2]] V) :
    katoLv V k →ₗ[ℤ_[2]] katoLv V k :=
  (katoNATPow V k).mapQ (katoNATPow V k) f (katoNATPow_le_comap k f)

variable (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)

/-- **Equivariance**: the forward map intertwines `katoShapRho` with the coinduced action
`(σ f)(x) = σ f(x κ_D(σ))`. -/
theorem katoCoindFwdQ_equivariant (σ : Gal(katoGTOmega/ℚ)) (v : katoLv (katoShapT T D) k)
    (x : (ZMod D)ˣ) :
    katoCoindFwdQ T D k (katoLvMap k (katoShapRho T ρ D σ) v) x =
      katoLvMap k (ρ σ) (katoCoindFwdQ T D k v (x * katoCycD D σ)) := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, katoShapRho_tmul, ← Submodule.mkQ_apply,
      katoCoindFwdQ_mk, ← Submodule.mkQ_apply, katoCoindFwdQ_mk, katoShapGRMul_apply,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv,
      LinearMap.map_smul, mul_comm x]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Pi.add_apply, ha, hb, map_add (katoCoindFwdQ T D k),
      Pi.add_apply, map_add]

/-- `κ_D` is continuous (open kernel). -/
theorem katoCycD_continuous : Continuous (katoCycD D) :=
  MonoidHom.continuous_of_isOpen_ker (katoCycD D) (isOpen_ker_katoCycD D)

variable (hc : KatoContinuous T ρ)

/-- **`(T ⊗ ℤ₂[(ℤ/D)ˣ])/2^k ≅ galCoindTensor κ_D (T/2^k)`** as discrete `Gal(Ω/ℚ)`-modules. -/
def katoCoindIsoQ :
    katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k ≅
      (galCoindTensor (katoCycD D) (katoCycD_continuous D)).obj (katoNATA T ρ hc k) :=
  ObjectProperty.isoMk _ (Action.mkIso (katoCoindEquiv T D k).toAddEquiv.toAddCommGrpIso
    (fun σ => by
      ext v
      funext x
      exact katoCoindFwdQ_equivariant T D k ρ σ v x))

end ZInQ.Manuscript.RC.KatoSupport
