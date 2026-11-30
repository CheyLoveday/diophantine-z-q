import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTower

/-!
# E9 X2: the transitions of the `x`-specialized tower, and its `2`-power torsion

For lane (c)'s tower data `D : PosTowerData S nb` and a character `x`, the specialized module is
`X_{x,k} = towMx D x k = T_k ⊗ ℤ/2^{k+1}[Γ_{k+1}]`.

* `towMxMu D x k : X_{x,k+1} → X_{x,k}`, `t ⊗ a ↦ τ t ⊗ cycTransition a`. It is
  `cycTransition`-semilinear (`towMxMu_smul`) and `G_S`-equivariant (`towMxMu_gsmul`), and it is
  compatible with lane (c)'s `towMu` through the specialization (`towSpec_towMu`).
* `towMxMuIter D x k j : X_{x,k+j} → X_{x,k}`, the composite of `j` transitions, with
  `towMxMuIter_of_compatible` for compatible families.
* `X_{x,k}` is free over `ℤ/2^{k+1}` (`free_towMx`) and killed by `2^{k+1}` (`towMx_two_pow_smul`).
  In a free `ℤ/2^N`-module, `2^j v = 0` forces `v ∈ 2^{N-j} M` (`exists_eq_two_pow_smul`).
* `towMxMuIter_two_pow_smul`: the transitions down to level `k` kill `2^{k+1} M`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.RealX2

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even.AppE TensorProduct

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
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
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

/-! ### Torsion in free `ℤ/2^N`-modules -/

section Torsion

theorem zmod_two_pow_dvd_val {N j : ℕ} (hj : j ≤ N) (c : ZMod (2 ^ N)) (h : (2 : ZMod (2 ^ N)) ^ j * c = 0) :
    2 ^ (N - j) ∣ c.val := by
  have h1 : ((2 ^ j * c.val : ℕ) : ZMod (2 ^ N)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact h
  rw [CharP.cast_eq_zero_iff (ZMod (2 ^ N)) (2 ^ N)] at h1
  have h3 : 2 ^ j * 2 ^ (N - j) ∣ 2 ^ j * c.val := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
    exact h1
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos j) h3

theorem zmod_eq_two_pow_mul {N j : ℕ} (hj : j ≤ N) (c : ZMod (2 ^ N))
    (h : (2 : ZMod (2 ^ N)) ^ j * c = 0) :
    c = (2 : ZMod (2 ^ N)) ^ (N - j) * ((c.val / 2 ^ (N - j) : ℕ) : ZMod (2 ^ N)) := by
  have hd := zmod_two_pow_dvd_val hj c h
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.mul_div_cancel' hd]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **In a free `ℤ/2^N`-module, `2^j v = 0` forces `v ∈ 2^{N-j} M`.** -/
theorem exists_eq_two_pow_smul {N j : ℕ} (hj : j ≤ N) {M : Type*} [AddCommGroup M]
    [Module (ZMod (2 ^ N)) M] [Module.Free (ZMod (2 ^ N)) M] (v : M)
    (h : (2 ^ j : ℕ) • v = 0) : ∃ w : M, v = (2 ^ (N - j) : ℕ) • w := by
  classical
  let b := Module.Free.chooseBasis (ZMod (2 ^ N)) M
  have hc : ∀ i, (2 : ZMod (2 ^ N)) ^ j * b.repr v i = 0 := by
    intro i
    have h1 := congrArg (fun m => b.repr m i) h
    simp only [map_nsmul, Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    exact h1
  refine ⟨b.repr.symm ((b.repr v).mapRange
    (fun c => ((c.val / 2 ^ (N - j) : ℕ) : ZMod (2 ^ N))) (by simp)), ?_⟩
  apply b.repr.injective
  rw [map_nsmul, LinearEquiv.apply_symm_apply]
  ext i
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact zmod_eq_two_pow_mul hj _ (hc i)

end Torsion

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2)

/-! ### The transitions -/

theorem cycTransition_smul_coeff (k : ℕ) (c : ZMod (2 ^ (k + 1 + 1)))
    (a : IwasawaLimit.cycLevel (k + 1 + 1)) :
    IwasawaLimit.cycTransition (k + 1) (c • a) =
      IwasawaLimit.cycCoeffReduction (k + 1) c • IwasawaLimit.cycTransition (k + 1) a := by
  rw [Algebra.smul_def, map_mul, cycTransition_algebraMap, ← Algebra.smul_def]

theorem cycTransition_wtx (k : ℕ) (σ : GS S) :
    IwasawaLimit.cycTransition (k + 1) (D.wtx x (k + 1) σ) = D.wtx x k σ := by
  have hκ : IwasawaLimit.cycGroupReduction (k + 1) (D.κ (k + 1) σ) = D.κ k σ :=
    DFunLike.congr_fun (D.κ_comp k) σ
  rw [PosTowerData.wtx_apply, PosTowerData.wtx_apply, map_mul, map_mul, map_intCast, map_intCast,
    cycTransition_of, map_inv, hκ]

/-- **The transition of the specialized tower**: `t ⊗ a ↦ τ t ⊗ cycTransition a`. -/
def towMxMu (k : ℕ) : towMx D x (k + 1) →+ towMx D x k :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun a => TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (D.τ k t)
          (IwasawaLimit.cycTransition (k + 1) a))
        (fun a b => by rw [map_add, TwTensor.tmul_add]))
      (fun t u => AddMonoidHom.ext fun a => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TwTensor.add_tmul]))
    (fun c t a => by
      simp only [AddMonoidHom.mk'_apply]
      rw [D.τ_smul, cycTransition_smul_coeff]
      exact TwTensor.tmul_zsmul _ _ _ _ _)

theorem towMxMu_tmul (k : ℕ) (t : D.T (k + 1)) (a : IwasawaLimit.cycLevel (k + 1 + 1)) :
    towMxMu D x k (TwTensor.tmul (ZMod (2 ^ (k + 1 + 1))) (D.wtx x (k + 1)) t a) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (D.τ k t)
        (IwasawaLimit.cycTransition (k + 1) a) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- `towMxMu` is `cycTransition`-semilinear. -/
theorem towMxMu_smul (k : ℕ) (a : IwasawaLimit.cycLevel (k + 1 + 1)) (v : towMx D x (k + 1)) :
    towMxMu D x k (a • v) = IwasawaLimit.cycTransition (k + 1) a • towMxMu D x k v := by
  induction v using TwTensor.induction with
  | tmul t b => rw [TwTensor.smul_tmul, towMxMu_tmul, towMxMu_tmul, map_mul, TwTensor.smul_tmul]
  | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add]

/-- `towMxMu` is `G_S`-equivariant. -/
theorem towMxMu_gsmul (k : ℕ) (σ : GS S) (v : towMx D x (k + 1)) :
    towMxMu D x k (σ • v) = σ • towMxMu D x k v := by
  induction v using TwTensor.induction with
  | tmul t b =>
    rw [TwTensor.gsmul_tmul, towMxMu_tmul, towMxMu_tmul, map_mul, cycTransition_wtx, D.τ_gsmul,
      TwTensor.gsmul_tmul]
  | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add]

theorem charTow_towRho (k : ℕ) (r : towR nb (k + 1)) :
    charTow x k (towRho nb k r) = IwasawaLimit.cycTransition (k + 1) (charTow x (k + 1) r) := by
  have h : (charTow x k).comp (towRho nb k) =
      (IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)) := by
    refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun g => ?_)
    · simp only [RingHom.comp_apply, towRho_single]
      change charTow x k (algebraMap _ (towR nb k) (IwasawaLimit.cycTransition (k + 1) c)) =
        IwasawaLimit.cycTransition (k + 1) (charTow x (k + 1) (algebraMap _ (towR nb (k + 1)) c))
      rw [charTow_algebraMap, charTow_algebraMap]
    · simp only [RingHom.comp_apply]
      rw [show AddMonoidAlgebra.single g (1 : IwasawaLimit.cycLevel (k + 1 + 1)) =
          AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) from rfl, towRho_of, charTow_of,
        charTow_of, map_intCast]
  exact DFunLike.congr_fun h r

/-- **Compatibility with lane (c)'s `towMu`**: `towSpec ∘ towMu = towMxMu ∘ towSpec`. -/
theorem towSpec_towMu (k : ℕ) (m : towM D (k + 1)) :
    towSpec D x k (towMu D k m) = towMxMu D x k (towSpec D x (k + 1) m) := by
  induction m using TwTensor.induction with
  | tmul t r => rw [towMu_tmul, towSpec_tmul, towSpec_tmul, towMxMu_tmul, charTow_towRho]
  | add m n hm hn => rw [map_add, map_add, map_add, map_add, hm, hn]

/-! ### Iterated transitions and compatible families -/

/-- The composite of `j` transitions, `X_{x,k+j} → X_{x,k}`. -/
def towMxMuIter (k : ℕ) : (j : ℕ) → towMx D x (k + j) →+ towMx D x k
  | 0 => AddMonoidHom.id _
  | j + 1 => (towMxMuIter k j).comp (towMxMu D x (k + j))

theorem towMxMuIter_zero (k : ℕ) (v : towMx D x (k + 0)) : towMxMuIter D x k 0 v = v := rfl

theorem towMxMuIter_succ (k j : ℕ) (v : towMx D x (k + (j + 1))) :
    towMxMuIter D x k (j + 1) v = towMxMuIter D x k j (towMxMu D x (k + j) v) := rfl

/-- A compatible family is recovered from any later level. -/
theorem towMxMuIter_of_compatible (v : ∀ k, towMx D x k)
    (hv : ∀ k, towMxMu D x k (v (k + 1)) = v k) (k j : ℕ) :
    towMxMuIter D x k j (v (k + j)) = v k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [towMxMuIter_succ]
    change towMxMuIter D x k j (towMxMu D x (k + j) (v (k + j + 1))) = v k
    rw [hv (k + j), ih]

/-- `X_{x,k}` is killed by `2^{k+1}`. -/
theorem towMx_two_pow_smul (k : ℕ) (m : towMx D x k) : (2 ^ (k + 1) : ℕ) • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_self, zero_smul]

/-- The transitions down to level `k` kill `2^{k+1} M`. -/
theorem towMxMuIter_two_pow_smul (k j : ℕ) (w : towMx D x (k + j)) :
    towMxMuIter D x k j ((2 ^ (k + 1) : ℕ) • w) = 0 := by
  rw [map_nsmul, towMx_two_pow_smul]

/-- `X_{x,k}` is free over `ℤ/2^{k+1}`. -/
theorem free_towMx (k : ℕ) : Module.Free (ZMod (2 ^ (k + 1))) (towMx D x k) :=
  inferInstanceAs (Module.Free (ZMod (2 ^ (k + 1)))
    (TensorProduct (ZMod (2 ^ (k + 1))) (D.T k) (IwasawaLimit.cycLevel (k + 1))))

end ZInQ.Manuscript.RC.Even.RealX2
