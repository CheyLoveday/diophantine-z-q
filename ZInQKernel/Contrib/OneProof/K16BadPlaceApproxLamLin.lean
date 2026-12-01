import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxLam

/-!
# K16 bad places: `Λ`-linear packaging of the approximate twisted levels

Setting of `K16BadPlaceApproxTwist` (towers) with right multiplications
`rmul k : Γ_k → (P k ⟶ P k)`, `eP k (rmul k g p) = eP k p * [g]`, and a `Λ`-module structure on
every level `W(N k ⊗ P k)` (an instance argument, not a declared instance) whose scalar
multiplication is the one induced by the coefficient endomorphisms (`hsmul`):
`l • x = levelLamSmul (rmul k) l x = Σ_g (proj_k l)_g.val • W(1 ⊗ rmul k g) x`.
The target `cycConeLevel` carries lane L3's coordinatewise `Λ`-module structure. Notation:
`Λ = cycIwasawaRing`.

## Level maps and `Φ - 1`
* **`badTwistLevelLam k : W(N k ⊗ P k) →ₗ[Λ] cycConeLevel (badFreeIdx W) k`**, underlying map
  `badTwistLevel` (`badTwistLevelLam_apply`).
* **`badFrobSubLam k`**: `Φ - 1` as a `Λ`-linear endomorphism (underlying map `badTwistFrobSub`).

## Kernels and cokernels (lane L3's target types)
* **`badTwistKerLam k : ker (badFrobSubLam k) →ₗ[Λ] ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k)`**,
  `badTwistKerLam_coe` (underlying map `badTwistLevel`), `badTwistKerLam_eq_kerMap` (it is the snake
  map `kerMap` of `badTwistApprox`).
* **`badTwistCokLam k : W(N k ⊗ P k) ⧸ range (badFrobSubLam k) →ₗ[Λ] cokFam (cycConeN …) k`**,
  `badTwistCokLam_mk`; it is induced by the same map as the snake map `cokMap`.
* Bounds: `badTwistKerLam_ker_two_pow`, `badTwistKerLam_coker_two_pow`,
  `badTwistCokLam_ker_two_pow` (all with `2 ^ torsExp W`), `badTwistCokLam_surjective`; and
  lane L3's form with any exponent `m ≥ torsExp W`: `badTwistKerLam_l3_hker`,
  `badTwistKerLam_l3_hcok`, `badTwistCokLam_l3_hker`, `badTwistCokLam_l3_hcok`.

## Naturality
* Pointwise (no `Λ`-structure on the transitions needed): `badTwistLevelLam_natural`,
  `badTwistKerLam_natural`, `badTwistCokLam_natural`.
* For `Λ`-linear transitions `vL k` with underlying map `badTwistTrans k` (`hvL`):
  `badTwistLevelLam_isSeqHom`, `badFrobSubLam_isSeqHom`, **`badTwistKerLam_isSeqHom`** (for
  lane L3's `kerTrans`) and **`badTwistCokLam_isSeqHom`** (for `cokTrans`).
-/

universe u

noncomputable section

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Lin

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (P : ℕ → DiscMod (D ⧸ I)) [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V]
  (N : ℕ → DiscMod D) (πN : ∀ k, N (k + 1) ⟶ N k) (πP : ∀ k, P (k + 1) ⟶ P k)
  (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]
  (h1 : ∀ k, (subgroupCoh I 1 (N k)).obj.V ≃+ W ⧸ pw W k)
  (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
  (rmul : ∀ k, CycGroup k → (P k ⟶ P k))
  (hrmul : ∀ k g p, eP k ((rmul k g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
  [∀ k, Module cycIwasawaRing (badTwistMod I P N k)]
  (hsmul : ∀ k (l : cycIwasawaRing) (x : badTwistMod I P N k),
    l • x = levelLamSmul I (P k) k (N k) (rmul k) l x)

/-- **The twisted level map, `Λ`-linearly.** -/
def badTwistLevelLam (k : ℕ) :
    badTwistMod I P N k →ₗ[cycIwasawaRing] cycConeLevel (badFreeIdx W) k where
  toFun := badTwistLevel I (P k) k (N k) (h1 k) (eP k)
  map_add' := map_add _
  map_smul' l x := by
    rw [hsmul, badTwistLevel_lamSmul I (P k) k (N k) (h1 k) (eP k) (rmul k) (hrmul k)]
    rfl

theorem badTwistLevelLam_apply (k : ℕ) (x : badTwistMod I P N k) :
    badTwistLevelLam I P N W h1 eP rmul hrmul hsmul k x =
      badTwistLevel I (P k) k (N k) (h1 k) (eP k) x := rfl

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- **`Φ - 1`, `Λ`-linearly** (it commutes with every `W(1 ⊗ rmul g)`). -/
def badFrobSubLam (k : ℕ) : badTwistMod I P N k →ₗ[cycIwasawaRing] badTwistMod I P N k where
  toFun := badTwistFrobSub I P N Φ k
  map_add' := map_add _
  map_smul' l x := by
    rw [RingHom.id_apply, hsmul, hsmul, levelLamSmul, levelLamSmul, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [map_nsmul]
    congr 1
    exact levelGroupAct_frob_comm I (P k) k (N k) (rmul k) g (Φ : D ⧸ I) x

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badFrobSubLam_apply (k : ℕ) (x : badTwistMod I P N k) :
    badFrobSubLam I P N Φ rmul hsmul k x = badTwistFrobSub I P N Φ k x := rfl

/-- Naturality of the level maps, pointwise. -/
theorem badTwistLevelLam_natural
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (x : badTwistMod I P N (k + 1)) :
    badTwistLevelLam I P N W h1 eP rmul hrmul hsmul k (badTwistTrans I P N πN πP k x) =
      cycConeTrans (badFreeIdx W) k (badTwistLevelLam I P N W h1 eP rmul hrmul hsmul (k + 1) x) :=
  badTwistLevel_trans I k (πN k) (πP k) (h1 k) (h1 (k + 1)) (eP k) (eP (k + 1)) (hh1 k) (hcP k) x

variable (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
  (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
    h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo FrW.toAddMonoidHom k (h1 k w))
  (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
    seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
      intToLevel k (eP k p))

omit [∀ k, Module cycIwasawaRing (badTwistMod I P N k)] in
include hFrob hP in
/-- The twisted level map sends `ker (Φ - 1)` into `ker cycConeN`. -/
theorem badTwistLevel_mem_ker (k : ℕ) (x : badTwistMod I P N k)
    (hx : badTwistFrobSub I P N Φ k x = 0) :
    badTwistLevel I (P k) k (N k) (h1 k) (eP k) x ∈
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k) := by
  have h := badTwistLevel_frob_sub I (P k) k (N k) (h1 k) (eP k) Φ FrW σ (hFrob k) (hP k) x
  have hx' : ((subgroupCoh I 1 (levelTwist I (P k) (N k))).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x =
    0 := hx
  rw [hx', map_zero] at h
  rw [LinearMap.mem_ker]
  exact neg_eq_zero.mp h.symm

/-- **The kernel map, `Λ`-linearly**: `ker (Φ - 1) →ₗ[Λ] ker cycConeN` (lane L3's target). -/
def badTwistKerLam (k : ℕ) :
    LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k) →ₗ[cycIwasawaRing]
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k) :=
  (badTwistLevelLam I P N W h1 eP rmul hrmul hsmul k).restrict fun x hx =>
    badTwistLevel_mem_ker I P N W h1 eP Φ FrW σ hFrob hP k x (LinearMap.mem_ker.mp hx)

theorem badTwistKerLam_coe (k : ℕ) (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k)) :
    ((badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x :
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k)) :
        cycConeLevel (badFreeIdx W) k) =
      badTwistLevel I (P k) k (N k) (h1 k) (eP k) x := rfl

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem mem_ker_badTwistFrobSub_of_lam (k : ℕ)
    (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k)) :
    (x : badTwistMod I P N k) ∈ LinearMap.ker (badTwistFrobSub I P N Φ k) :=
  LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)

/-- **`badTwistKerLam` is the snake map `kerMap` of `badTwistApprox`.** -/
theorem badTwistKerLam_eq_kerMap
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k)) :
    ((badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x :
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k)) :
        cycConeLevel (badFreeIdx W) k) =
      (((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k
        ⟨x, mem_ker_badTwistFrobSub_of_lam I P N Φ rmul hsmul k x⟩ :
          LinearMap.ker (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ k)) :
            cycConeLevel (badFreeIdx W) k) := rfl

/-- The kernel of `badTwistKerLam` is killed by `2 ^ torsExp W`. -/
theorem badTwistKerLam_ker_two_pow (k : ℕ) (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k))
    (hx : badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x = 0) :
    2 ^ torsExp W • x = 0 :=
  Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]
    exact badTwistLevel_ker I (P k) k (N k) (h1 k) (eP k) x (congrArg Subtype.val hx))

/-- The cokernel of `badTwistKerLam` is killed by `2 ^ torsExp W`. -/
theorem badTwistKerLam_coker_two_pow
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (y : LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k)) :
    ∃ x, badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x =
      2 ^ torsExp W • y := by
  obtain ⟨x, hx⟩ := (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap_coker_two_pow
    k ⟨y, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2)⟩
  refine ⟨⟨x, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩, Subtype.ext ?_⟩
  have hx' := congrArg Subtype.val hx
  rw [Submodule.coe_smul_of_tower] at hx'
  rw [Submodule.coe_smul_of_tower, badTwistKerLam_coe]
  exact hx'

/-- **The cokernel map, `Λ`-linearly**:
`W(N k ⊗ P k) ⧸ range (Φ - 1) →ₗ[Λ] cokFam (cycConeN …) k` (lane L3's target). -/
def badTwistCokLam (k : ℕ) :
    (badTwistMod I P N k ⧸ LinearMap.range (badFrobSubLam I P N Φ rmul hsmul k)) →ₗ[cycIwasawaRing]
      cokFam (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ) k :=
  Submodule.mapQ _ _ (badTwistLevelLam I P N W h1 eP rmul hrmul hsmul k) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨-badTwistLevel I (P k) k (N k) (h1 k) (eP k) x, ?_⟩
    rw [map_neg]
    exact (badTwistLevel_frob_sub I (P k) k (N k) (h1 k) (eP k) Φ FrW σ (hFrob k) (hP k) x).symm)

theorem badTwistCokLam_mk (k : ℕ) (x : badTwistMod I P N k) :
    badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (badTwistLevel I (P k) k (N k) (h1 k) (eP k) x) := rfl

/-- `badTwistCokLam` is surjective. -/
theorem badTwistCokLam_surjective (k : ℕ) :
    Function.Surjective (badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k) := by
  intro w
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨x, hx⟩ := badTwistLevel_surjective I (P k) k (N k) (h1 k) (eP k) y
  exact ⟨Submodule.Quotient.mk x, by rw [badTwistCokLam_mk, hx]; rfl⟩

/-- The kernel of `badTwistCokLam` is killed by `2 ^ torsExp W`. -/
theorem badTwistCokLam_ker_two_pow
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (z : badTwistMod I P N k ⧸ LinearMap.range (badFrobSubLam I P N Φ rmul hsmul k))
    (hz : badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k z = 0) :
    2 ^ torsExp W • z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, badTwistCokLam_mk, Submodule.Quotient.mk_eq_zero] at hz
  have hz' : (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k
      (Submodule.Quotient.mk x) = 0 := by
    rw [ApproxConeIso.cokMap_mk, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, hy⟩
  have h := (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap_ker_two_pow k _ hz'
  rw [Nat.add_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy⟩

/-- Lane L3's `hker` for `badTwistKerLam`, with any exponent `m ≥ torsExp W`. -/
theorem badTwistKerLam_l3_hker {m : ℕ} (hm : torsExp W ≤ m) :
    ∀ k x, badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x = 0 →
      (2 ^ m : ℕ) • x = 0 :=
  fun k x hx => ApproxLevelIso.two_pow_nsmul_of_le hm
    (badTwistKerLam_ker_two_pow I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x hx)

/-- Lane L3's `hcok` for `badTwistKerLam`, with any exponent `m ≥ torsExp W`. -/
theorem badTwistKerLam_l3_hcok
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    {m : ℕ} (hm : torsExp W ≤ m) :
    ∀ k y, ∃ x, badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k x =
      (2 ^ m : ℕ) • y := by
  intro k y
  obtain ⟨x, hx⟩ := badTwistKerLam_coker_two_pow I P N πN πP W h1 eP Φ rmul hrmul hsmul FrW σ
    hFrob hP hh1 hcP k y
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(2 ^ d : ℕ) • x, ?_⟩
  rw [map_nsmul, hx, ← mul_smul, ← pow_add, add_comm]

/-- Lane L3's `hker` for `badTwistCokLam`, with any exponent `m ≥ torsExp W`. -/
theorem badTwistCokLam_l3_hker
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    {m : ℕ} (hm : torsExp W ≤ m) :
    ∀ k z, badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k z = 0 →
      (2 ^ m : ℕ) • z = 0 :=
  fun k z hz => ApproxLevelIso.two_pow_nsmul_of_le hm
    (badTwistCokLam_ker_two_pow I P N πN πP W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP hh1 hcP
      k z hz)

/-- Lane L3's `hcok` for `badTwistCokLam`, with any exponent `m`. -/
theorem badTwistCokLam_l3_hcok (m : ℕ) :
    ∀ k w, ∃ z, badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k z =
      (2 ^ m : ℕ) • w := by
  intro k w
  obtain ⟨z, hz⟩ := badTwistCokLam_surjective I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k
    ((2 ^ m : ℕ) • w)
  exact ⟨z, hz⟩

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- `W(πN ⊗ πP)` maps `ker (Φ - 1)` to `ker (Φ - 1)`. -/
theorem badTwistTrans_mem_ker (k : ℕ) (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul (k + 1))) :
    badTwistTrans I P N πN πP k x ∈ LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul k) := by
  rw [LinearMap.mem_ker, badFrobSubLam_apply, badTwistFrobSub_isSeqHom I P N πN πP Φ k x]
  have hx : badTwistFrobSub I P N Φ (k + 1) x = 0 := LinearMap.mem_ker.mp x.2
  rw [hx, map_zero]

/-- Naturality of the kernel maps, pointwise. -/
theorem badTwistKerLam_natural
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (x : LinearMap.ker (badFrobSubLam I P N Φ rmul hsmul (k + 1))) :
    ((badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k
        ⟨badTwistTrans I P N πN πP k x, badTwistTrans_mem_ker I P N πN πP Φ rmul hsmul k x⟩ :
          LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ k)) :
            cycConeLevel (badFreeIdx W) k) =
      cycConeTrans (badFreeIdx W) k
        (badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP (k + 1) x) :=
  badTwistLevelLam_natural I P N πN πP W h1 eP rmul hrmul hsmul hh1 hcP k x

/-- Naturality of the cokernel maps, pointwise. -/
theorem badTwistCokLam_natural
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))
    (k : ℕ) (x : badTwistMod I P N (k + 1)) :
    badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP k
        (Submodule.Quotient.mk (badTwistTrans I P N πN πP k x)) =
      Submodule.Quotient.mk (cycConeTrans (badFreeIdx W) k
        (badTwistLevel I (P (k + 1)) (k + 1) (N (k + 1)) (h1 (k + 1)) (eP (k + 1)) x)) := by
  rw [badTwistCokLam_mk]
  exact congrArg Submodule.Quotient.mk
    (badTwistLevelLam_natural I P N πN πP W h1 eP rmul hrmul hsmul hh1 hcP k x)

variable (vL : ∀ k, badTwistMod I P N (k + 1) →ₗ[cycIwasawaRing] badTwistMod I P N k)
  (hvL : ∀ k x, vL k x = badTwistTrans I P N πN πP k x)

include hvL in
/-- For `Λ`-linear transitions, the level maps form a map of systems. -/
theorem badTwistLevelLam_isSeqHom
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    IsSeqHom vL (cycConeTrans (badFreeIdx W)) (badTwistLevelLam I P N W h1 eP rmul hrmul hsmul) := by
  intro k x
  rw [hvL]
  exact badTwistLevelLam_natural I P N πN πP W h1 eP rmul hrmul hsmul hh1 hcP k x

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
include hvL in
/-- For `Λ`-linear transitions, `Φ - 1` is a map of systems. -/
theorem badFrobSubLam_isSeqHom : IsSeqHom vL vL (badFrobSubLam I P N Φ rmul hsmul) := by
  intro k x
  rw [hvL, hvL, badFrobSubLam_apply, badFrobSubLam_apply]
  exact badTwistFrobSub_isSeqHom I P N πN πP Φ k x

/-- **The kernel maps form a map of systems** for lane L3's `kerTrans`. -/
theorem badTwistKerLam_isSeqHom
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    IsSeqHom
      (kerTrans vL (badFrobSubLam I P N Φ rmul hsmul)
        (badFrobSubLam_isSeqHom I P N πN πP Φ rmul hsmul vL hvL))
      (kerTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ))
      (badTwistKerLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP) :=
  fun k x => Subtype.ext
    (badTwistLevelLam_isSeqHom I P N πN πP W h1 eP rmul hrmul hsmul vL hvL hh1 hcP k x)

/-- **The cokernel maps form a map of systems** for lane L3's `cokTrans`. -/
theorem badTwistCokLam_isSeqHom
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    IsSeqHom
      (cokTrans vL (badFrobSubLam I P N Φ rmul hsmul)
        (badFrobSubLam_isSeqHom I P N πN πP Φ rmul hsmul vL hvL))
      (cokTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ))
      (badTwistCokLam I P N W h1 eP Φ rmul hrmul hsmul FrW σ hFrob hP) := by
  intro k z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg Submodule.Quotient.mk
    (badTwistLevelLam_isSeqHom I P N πN πP W h1 eP rmul hrmul hsmul vL hvL hh1 hcP k x)

end Lin

end ZInQ.Contrib.K16LocalCone
