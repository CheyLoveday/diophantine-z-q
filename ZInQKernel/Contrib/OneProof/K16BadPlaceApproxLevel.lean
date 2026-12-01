import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxCore
import ZInQKernel.Contrib.OneProof.K16BadPlaceLevel
import ZInQKernel.Contrib.OneProof.K16BadPlaceLevelCone
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycAlgebra

/-!
# K16 bad places: approximate level identifications through the free quotient (A1)

A Frobenius-stable splitting `W = W_free ⊕ W_tors` need not exist (`K16BadPlaceStructure`). The
canonical replacement is the free quotient `W̄ = badFree W = W ⧸ W_tors` (already a quotient in
the base tree, with basis `badFreeBasis W` and induced Frobenius `badFreeFr W Fr`): the map
`W → W̄` is Frobenius-equivariant, and at every finite level it is surjective with kernel killed
by `2 ^ torsExp W`, uniformly in `n`.

## The levels `W ⧸ 2ⁿW` (any universe; coordinates for `W : Type`)
* `pwEndo g n`: the endomorphism of `X ⧸ 2ⁿX` induced by an additive `g : X →+ X`.
* **`freePwMap W n : W ⧸ 2ⁿW →+ W̄ ⧸ 2ⁿW̄`** (`π_n`), with `freePwMap_frob` (equivariance for
  `Fr` and `badFreeFr W Fr`), `freePwMap_trans` (compatibility with `pwTrans`),
  `freePwMap_surjective`, and **`freePwMap_ker`**: its kernel is killed by `2 ^ torsExp W`.
* `freePwApprox W Fr : ApproxConeIso` over `ℤ` packaging these (exponents `torsExp W` and `0`).
* Coordinates: **`freeCoord W n : W̄ ⧸ 2ⁿW̄ →+ (badFreeIdx W → ZMod (2 ^ n))`** (coordinates in
  `badFreeBasis W`, reduced mod `2ⁿ`), bijective (`freeCoord_injective`,
  `freeCoord_surjective`), with `freeCoord_frob` (the induced Frobenius is the matrix
  `frModMatrix (badFreeBasis W) (badFreeFr W Fr) n`) and `freeCoord_trans`
  (`cycCoeffReduction`). **`badCoordLevel W n = freeCoord ∘ freePwMap`**: surjective, kernel killed
  by `2 ^ torsExp W` (`badCoordLevel_ker`), Frobenius in matrix form (`badCoordLevel_frob`),
  transitions (`badCoordLevel_trans`).

## The `Λ`-levels (`W : Type`)
On the base tree's bad-place level `ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W)` with level cone `badCone W Fr σ n`
and transitions `badTrans W`:
* `freeLam W = (W → W̄).baseChange Λ`, `torsLamIncl W = (W_tors → W).baseChange Λ`
  (`freeLam_exact`: right exactness).
* **`badQuotLevel W n : ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W) →ₗ[Λ] cycConeLevel (badFreeIdx W) n`**: the map
  induced by `W → W̄` followed by the base tree's `freeLevelEquiv (badFreeBasis W) n`.
  `badQuotLevel_cone`: it carries `badCone W Fr σ n` exactly to
  `cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n`; `badQuotLevel_trans`: it carries
  `badTrans W` to `cycConeTrans`; `badQuotLevel_surjective`; **`badQuotLevel_ker`**: its kernel
  is killed by `2 ^ torsExp W` (it is the image of `torsLevel W n`, `badQuotLevel_ker_mem`).
* **`badQuotApprox W Fr σ : ApproxConeIso (badTrans W) (cycConeTrans _) (badCone W Fr σ)
  (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) 1 (torsExp W) 0`**, and the snake-lemma
  consequences **`badQuotKerApprox`** (`ker (badCone n) → ker (cycConeN n)`, exponents
  `torsExp W`, `torsExp W`, compatible with `kerTrans`) and **`badQuotCokApprox`**
  (`coker (badCone n) → coker (cycConeN n)`, exponents `torsExp W`, `0`, compatible with
  `cokTrans`). No splitting hypothesis (`TorsSplit`) is used.
-/

universe u v

noncomputable section

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section PwEndo

variable {X : Type v} [AddCommGroup X]

theorem pw_le_comap (g : X →+ X) (n : ℕ) : pw X n ≤ (pw X n).comap g := by
  rintro _ ⟨y, rfl⟩
  exact ⟨g y, map_nsmul g _ _⟩

/-- The endomorphism of `X ⧸ 2ⁿX` induced by `g`. -/
def pwEndo (g : X →+ X) (n : ℕ) : X ⧸ pw X n →+ X ⧸ pw X n :=
  QuotientAddGroup.map _ _ g (pw_le_comap g n)

theorem pwEndo_mk (g : X →+ X) (n : ℕ) (x : X) :
    pwEndo g n (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x) := rfl

theorem pwEndo_trans (g : X →+ X) (n : ℕ) (z : X ⧸ pw X (n + 1)) :
    pwEndo g n (pwTrans X n z) = pwTrans X n (pwEndo g (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

end PwEndo

section PwLevel

variable (W : Type v) [AddCommGroup W] [Module ℤ_[2] W]

theorem pw_le_comap_mkQ (n : ℕ) :
    pw W n ≤ (pw (badFree W) n).comap (badTors W).mkQ.toAddMonoidHom := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(badTors W).mkQ y, map_nsmul (badTors W).mkQ.toAddMonoidHom _ _⟩

/-- **`π_n : W ⧸ 2ⁿW → W̄ ⧸ 2ⁿW̄`**, induced by `W → W̄ = W ⧸ W_tors`. -/
def freePwMap (n : ℕ) : W ⧸ pw W n →+ badFree W ⧸ pw (badFree W) n :=
  QuotientAddGroup.map _ _ (badTors W).mkQ.toAddMonoidHom (pw_le_comap_mkQ W n)

theorem freePwMap_mk (n : ℕ) (w : W) :
    freePwMap W n (QuotientAddGroup.mk w) =
      QuotientAddGroup.mk (Submodule.Quotient.mk w : badFree W) := rfl

theorem freePwMap_surjective (n : ℕ) : Function.Surjective (freePwMap W n) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨QuotientAddGroup.mk w, rfl⟩

/-- `π_n` is compatible with the transitions. -/
theorem freePwMap_trans (n : ℕ) (z : W ⧸ pw W (n + 1)) :
    freePwMap W n (pwTrans W n z) = pwTrans (badFree W) n (freePwMap W (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H w => rfl

/-- `π_n` is Frobenius-equivariant. -/
theorem freePwMap_frob (Fr : W →ₗ[ℤ_[2]] W) (n : ℕ) (z : W ⧸ pw W n) :
    freePwMap W n (pwEndo Fr.toAddMonoidHom n z) =
      pwEndo (badFreeFr W Fr).toAddMonoidHom n (freePwMap W n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H w => rfl

/-- **The kernel of `π_n` is killed by `2 ^ torsExp W`**, uniformly in `n`. -/
theorem freePwMap_ker [Module.Finite ℤ_[2] W] (n : ℕ) (z : W ⧸ pw W n)
    (hz : freePwMap W n z = 0) : 2 ^ torsExp W • z = 0 := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [freePwMap_mk, QuotientAddGroup.eq_zero_iff] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ y
  have h1 : (badTors W).mkQ (w - 2 ^ n • y') = 0 := by
    rw [map_sub, map_nsmul, sub_eq_zero]
    exact hy
  have h2 := two_pow_torsExp_nsmul W ((Submodule.Quotient.mk_eq_zero _).mp h1)
  rw [smul_sub, sub_eq_zero] at h2
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨2 ^ torsExp W • y', by rw [h2, ← mul_smul, ← mul_smul, mul_comm]⟩

/-- **A1 packaged**: `π_n` as an approximate identification of cones over `ℤ`
(with `Fr` and `badFreeFr W Fr`), surjective with kernels killed by `2 ^ torsExp W`. -/
def freePwApprox [Module.Finite ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W) :
    ApproxConeIso (O := ℤ) (A := fun n => W ⧸ pw W n)
      (B := fun n => badFree W ⧸ pw (badFree W) n)
      (fun n => (pwTrans W n).toIntLinearMap) (fun n => (pwTrans (badFree W) n).toIntLinearMap)
      (fun n => (pwEndo Fr.toAddMonoidHom n).toIntLinearMap)
      (fun n => (pwEndo (badFreeFr W Fr).toAddMonoidHom n).toIntLinearMap) 1 (torsExp W) 0 where
  toApproxLevelIso := ApproxLevelIso.ofSurjective (fun n => (freePwMap W n).toIntLinearMap)
    (fun n z => freePwMap_trans W n z) (fun n z hz => freePwMap_ker W n z hz)
    (fun n => freePwMap_surjective W n)
  cone n z := by
    rw [Units.val_one, one_smul]
    exact freePwMap_frob W Fr n z

end PwLevel

section Coord

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]

/-- The coordinates of `W̄` in `badFreeBasis W`, reduced mod `2ⁿ`. -/
def freeCoordFun (n : ℕ) : badFree W →+ (badFreeIdx W → ZMod (2 ^ n)) where
  toFun x i := PadicInt.toZModPow n ((badFreeBasis W).repr x i)
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp

theorem freeCoordFun_apply (n : ℕ) (x : badFree W) (i : badFreeIdx W) :
    freeCoordFun W n x i = PadicInt.toZModPow n ((badFreeBasis W).repr x i) := rfl

theorem freeCoordFun_pw (n : ℕ) : pw (badFree W) n ≤ (freeCoordFun W n).ker := by
  rintro _ ⟨y, rfl⟩
  rw [AddMonoidHom.mem_ker]
  funext i
  rw [map_nsmul, Pi.smul_apply, freeCoordFun_apply, nsmul_eq_mul, Pi.zero_apply]
  rw [show ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 from ZMod.natCast_self _, zero_mul]

/-- **The coordinates** `W̄ ⧸ 2ⁿW̄ → (badFreeIdx W → ZMod (2 ^ n))`. -/
def freeCoord (n : ℕ) : badFree W ⧸ pw (badFree W) n →+ (badFreeIdx W → ZMod (2 ^ n)) :=
  QuotientAddGroup.lift _ (freeCoordFun W n) (freeCoordFun_pw W n)

theorem freeCoord_mk (n : ℕ) (x : badFree W) :
    freeCoord W n (QuotientAddGroup.mk x) = freeCoordFun W n x := rfl

theorem freeCoord_surjective (n : ℕ) : Function.Surjective (freeCoord W n) := by
  intro v
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  refine ⟨QuotientAddGroup.mk ((badFreeBasis W).equivFun.symm
    (fun i => (((v i).val : ℕ) : ℤ_[2]))), ?_⟩
  funext i
  rw [freeCoord_mk, freeCoordFun_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]

theorem freeCoord_injective (n : ℕ) : Function.Injective (freeCoord W n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [freeCoord_mk] at hz
  have hc : ∀ i, ∃ a : ℤ_[2], (badFreeBasis W).repr x i = (2 : ℤ_[2]) ^ n * a := by
    intro i
    have h := congrFun hz i
    rw [freeCoordFun_apply, Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← ha, mul_comm, Nat.cast_ofNat]⟩
  choose a ha using hc
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨∑ i, a i • badFreeBasis W i, ?_⟩
  conv_lhs => rw [← (badFreeBasis W).sum_repr x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, ← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul, Nat.cast_pow, Nat.cast_ofNat]

/-- The Frobenius in coordinates: the matrix of `badFreeFr W Fr` mod `2ⁿ`. -/
theorem freeCoord_frob (Fr : W →ₗ[ℤ_[2]] W) (n : ℕ) (z : badFree W ⧸ pw (badFree W) n) :
    freeCoord W n (pwEndo (badFreeFr W Fr).toAddMonoidHom n z) =
      (frModMatrix (badFreeBasis W) (badFreeFr W Fr) n).mulVec (freeCoord W n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    funext i
    rw [pwEndo_mk, freeCoord_mk, freeCoord_mk, freeCoordFun_apply]
    change PadicInt.toZModPow n ((badFreeBasis W).repr (badFreeFr W Fr x) i) = _
    rw [← LinearMap.toMatrix_mulVec_repr (badFreeBasis W) (badFreeBasis W), RingHom.map_mulVec]
    rfl

/-- The coordinates are compatible with the transitions. -/
theorem freeCoord_trans (n : ℕ) (z : badFree W ⧸ pw (badFree W) (n + 1)) (i : badFreeIdx W) :
    freeCoord W n (pwTrans (badFree W) n z) i = cycCoeffReduction n (freeCoord W (n + 1) z i) := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [pwTrans_mk, freeCoord_mk, freeCoord_mk, freeCoordFun_apply, freeCoordFun_apply]
    exact (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))
      ((badFreeBasis W).repr x i)).symm

/-- **The coordinate level map** `W ⧸ 2ⁿW → (badFreeIdx W → ZMod (2 ^ n))`. -/
def badCoordLevel (n : ℕ) : W ⧸ pw W n →+ (badFreeIdx W → ZMod (2 ^ n)) :=
  (freeCoord W n).comp (freePwMap W n)

theorem badCoordLevel_mk (n : ℕ) (w : W) (i : badFreeIdx W) :
    badCoordLevel W n (QuotientAddGroup.mk w) i =
      PadicInt.toZModPow n ((badFreeBasis W).repr (Submodule.Quotient.mk w) i) := rfl

theorem badCoordLevel_surjective (n : ℕ) : Function.Surjective (badCoordLevel W n) :=
  (freeCoord_surjective W n).comp (freePwMap_surjective W n)

/-- **The kernel of the coordinate level map is killed by `2 ^ torsExp W`.** -/
theorem badCoordLevel_ker (n : ℕ) (z : W ⧸ pw W n) (hz : badCoordLevel W n z = 0) :
    2 ^ torsExp W • z = 0 :=
  freePwMap_ker W n z ((freeCoord_injective W n).eq_iff.mp (hz.trans (map_zero _).symm))

theorem badCoordLevel_frob (Fr : W →ₗ[ℤ_[2]] W) (n : ℕ) (z : W ⧸ pw W n) :
    badCoordLevel W n (pwEndo Fr.toAddMonoidHom n z) =
      (frModMatrix (badFreeBasis W) (badFreeFr W Fr) n).mulVec (badCoordLevel W n z) := by
  rw [badCoordLevel, AddMonoidHom.comp_apply, freePwMap_frob, freeCoord_frob]
  rfl

theorem badCoordLevel_trans (n : ℕ) (z : W ⧸ pw W (n + 1)) (i : badFreeIdx W) :
    badCoordLevel W n (pwTrans W n z) i = cycCoeffReduction n (badCoordLevel W (n + 1) z i) := by
  rw [badCoordLevel, AddMonoidHom.comp_apply, freePwMap_trans, freeCoord_trans]
  rfl

end Coord

section LamLevel

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W]

/-- `Λ ⊗ W → Λ ⊗ W̄`. -/
def freeLam : TensorProduct ℤ_[2] cycIwasawaRing W →ₗ[cycIwasawaRing]
    TensorProduct ℤ_[2] cycIwasawaRing (badFree W) :=
  (badTors W).mkQ.baseChange cycIwasawaRing

/-- `Λ ⊗ W_tors → Λ ⊗ W`. -/
def torsLamIncl : torsLam W →ₗ[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W :=
  (badTors W).subtype.baseChange cycIwasawaRing

theorem freeLam_surjective : Function.Surjective (freeLam W) :=
  LinearMap.baseChange_surjective _ (Submodule.mkQ_surjective _)

/-- Right exactness: `Λ ⊗ W_tors → Λ ⊗ W → Λ ⊗ W̄` is exact. -/
theorem freeLam_exact : Function.Exact (torsLamIncl W) (freeLam W) := by
  have h := lTensor_exact cycIwasawaRing (LinearMap.exact_subtype_mkQ (badTors W))
    (Submodule.mkQ_surjective _)
  rw [torsLamIncl, freeLam, LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact h

variable (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

theorem freeLam_cone (x : TensorProduct ℤ_[2] cycIwasawaRing W) :
    freeLam W (cycCone Fr σ x) = cycCone (badFreeFr W Fr) σ (freeLam W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l w =>
    simp only [cycCone, freeLam, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      map_sub, map_smul, LinearMap.baseChange_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

variable [Module.Finite ℤ_[2] W]

/-- **The bad-place level map through the free quotient**:
`ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W) → ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W̄) ≃ cycConeLevel (badFreeIdx W) n`. -/
def badQuotLevel (n : ℕ) :
    cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W →ₗ[cycIwasawaRing]
      cycConeLevel (badFreeIdx W) n :=
  (freeLevelEquiv (badFreeBasis W) n).toLinearMap ∘ₗ (freeLam W).lTensor (cycLevel n)

theorem badQuotLevel_apply (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    badQuotLevel W n z = freeLevelEquiv (badFreeBasis W) n ((freeLam W).lTensor (cycLevel n) z) :=
  rfl

/-- **The level cone is carried exactly to `cycConeN` of the free quotient.** -/
theorem badQuotLevel_cone (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    badQuotLevel W n (badCone W Fr σ n z) =
      cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n (badQuotLevel W n z) := by
  have h : freeLam W ∘ₗ cycCone Fr σ = cycCone (badFreeFr W Fr) σ ∘ₗ freeLam W :=
    LinearMap.ext (freeLam_cone W Fr σ)
  rw [badQuotLevel_apply, badQuotLevel_apply, ← freeLevelEquiv_cone (badFreeBasis W)
    (badFreeFr W Fr) σ n]
  congr 1
  change ((freeLam W).lTensor (cycLevel n) ∘ₗ (cycCone Fr σ).lTensor (cycLevel n)) z =
    ((cycCone (badFreeFr W Fr) σ).lTensor (cycLevel n) ∘ₗ (freeLam W).lTensor (cycLevel n)) z
  rw [← LinearMap.lTensor_comp, h, LinearMap.lTensor_comp]

/-- **The transitions are carried to `cycConeTrans`.** -/
theorem badQuotLevel_trans (n : ℕ)
    (z : cycLevel (n + 1) ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    badQuotLevel W n (badTrans W n z) =
      cycConeTrans (badFreeIdx W) n (badQuotLevel W (n + 1) z) := by
  rw [badQuotLevel_apply, badQuotLevel_apply, ← freeLevelEquiv_trans (badFreeBasis W) n]
  congr 1
  change ((freeLam W).lTensor (cycLevel n) ∘ₗ (cycTransLin n).rTensor _) z =
    ((cycTransLin n).rTensor _ ∘ₗ (freeLam W).lTensor (cycLevel (n + 1))) z
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

theorem badQuotLevel_surjective (n : ℕ) : Function.Surjective (badQuotLevel W n) :=
  (freeLevelEquiv (badFreeBasis W) n).surjective.comp
    (LinearMap.lTensor_surjective _ (freeLam_surjective W))

/-- The kernel of `badQuotLevel` is the image of the torsion level `torsLevel W n`. -/
theorem badQuotLevel_ker_mem (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W)
    (hz : badQuotLevel W n z = 0) :
    ∃ t : torsLevel W n, (torsLamIncl W).lTensor (cycLevel n) t = z := by
  have hex := lTensor_exact (cycLevel n) (freeLam_exact W) (freeLam_surjective W)
  have h0 : (freeLam W).lTensor (cycLevel n) z = 0 := by
    apply (freeLevelEquiv (badFreeBasis W) n).injective
    rw [map_zero]
    exact hz
  exact (hex z).mp h0

/-- **The kernel of `badQuotLevel` is killed by `2 ^ torsExp W`**, uniformly in `n`. -/
theorem badQuotLevel_ker (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W)
    (hz : badQuotLevel W n z = 0) : 2 ^ torsExp W • z = 0 := by
  obtain ⟨t, rfl⟩ := badQuotLevel_ker_mem W n z hz
  rw [← map_nsmul, torsLevel_two_pow_nsmul, map_zero]

/-- **The approximate identification of the bad-place level cones with the free cones**
(no splitting hypothesis): surjective, kernels killed by `2 ^ torsExp W`. -/
def badQuotApprox :
    ApproxConeIso (badTrans W) (cycConeTrans (badFreeIdx W)) (badCone W Fr σ)
      (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) 1 (torsExp W) 0 where
  toApproxLevelIso := ApproxLevelIso.ofSurjective (badQuotLevel W)
    (fun n z => badQuotLevel_trans W n z) (badQuotLevel_ker W) (badQuotLevel_surjective W)
  cone n z := by
    rw [Units.val_one, one_smul]
    exact badQuotLevel_cone W Fr σ n z

theorem badQuotApprox_f (n : ℕ) : (badQuotApprox W Fr σ).f n = badQuotLevel W n := rfl

/-- **Kernels**: `ker (badCone n) → ker (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n)`,
kernels and cokernels killed by `2 ^ torsExp W`, compatible with `kerTrans`. -/
def badQuotKerApprox :
    ApproxLevelIso (A := fun n => LinearMap.ker (badCone W Fr σ n))
      (B := fun n => LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n))
      (kerTrans (badTrans W) (badCone W Fr σ) (badCone_isSeqHom W Fr σ))
      (kerTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ)
        (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ)) (torsExp W) (torsExp W) :=
  ((badQuotApprox W Fr σ).kerApprox (badCone_isSeqHom W Fr σ)
    (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ)).mono le_rfl (Nat.add_zero _).le

/-- **Cokernels**: `coker (badCone n) → coker (cycConeN … n)`, surjective with kernels killed by
`2 ^ torsExp W`, compatible with `cokTrans`. -/
def badQuotCokApprox :
    ApproxLevelIso (A := cokFam (badCone W Fr σ))
      (B := cokFam (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ))
      (cokTrans (badTrans W) (badCone W Fr σ) (badCone_isSeqHom W Fr σ))
      (cokTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ)
        (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ)) (torsExp W) 0 :=
  ((badQuotApprox W Fr σ).cokApprox (badCone_isSeqHom W Fr σ)
    (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ)).mono (Nat.add_zero _).le le_rfl

theorem badQuotKerApprox_coe (n : ℕ) (z : LinearMap.ker (badCone W Fr σ n)) :
    (((badQuotKerApprox W Fr σ).f n z :
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n)) :
        cycConeLevel (badFreeIdx W) n) = badQuotLevel W n z := rfl

theorem badQuotCokApprox_mk (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    (badQuotCokApprox W Fr σ).f n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (badQuotLevel W n z) := rfl

end LamLevel

end ZInQ.Contrib.K16LocalCone
