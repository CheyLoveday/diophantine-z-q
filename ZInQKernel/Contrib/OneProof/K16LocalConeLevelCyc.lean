import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCohFinite
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycAlgebra
import ZInQKernel.Contrib.OneProof.K16CycFrobLink

/-!
# K16 local cones at finite level, in lane L3's coordinates

Setting of `K16LocalConeLevelCoh`: `D` profinite, `I ⊴ D` with `HasTwoAdicFrobenius N' F`,
`N : DiscMod D` with trivial `I`-action, `P : DiscMod (D ⧸ I)` finite free over `ℤ`, and
`W(M) = subgroupCoh I 1 M`. At level `n`:

* `N` comes with coordinates `eN : N ≃+ (ι → ZMod (2 ^ n))` (for `N = T/2ⁿT`, the coordinates
  in a basis `b` of `T`); in particular `N` is killed by `2ⁿ` (`two_pow_smul_eq_zero_of_coord`).
* `P` comes with `eP : P ≃+ ℤ[Γ_n]` (`ℤ[Γ_n] = MonoidAlgebra ℤ (CycGroup n)`).

Results.
* `levelCycEquiv : W(N ⊗ P) ≃+ cycConeLevel ι n`, the composite of `levelCohEquiv` and
  `cycTensEquiv`.
* `levelCycEquiv_frob`: if `eN` carries `qinv • Φ` to a matrix `M` and `Φ` acts on `P` (mod
  `2ⁿ`) by multiplication by `s`, then `Φ` acts on `W(N ⊗ P)` as `y ↦ s • [M] y`.
* `levelCycEquiv_frob_sub`, `levelCycEquiv_frob_eq`: with `M = frModMatrix b Fr n` (the per-place
  Galois input: `qinv • Φ` acts on `T/2ⁿT` by the matrix of `Fr` mod `2ⁿ`) and `s = proj_n σ⁻¹`,
  `Φ - 1 ↦ -cycConeN b Fr σ n`, i.e. `Φ ↦ 1 - cycConeN b Fr σ n`.
* `levelCycKerEquiv`, `levelCycCokerEquiv` (subgroups / quotients) and `levelCycKerIso`,
  `levelCycCokerIso` (categorical kernel / cokernel of `frobSub`, targets lifted by `ULift`): `ker(Φ - 1) ≃ ker cycConeN`,
  `coker(Φ - 1) ≃ coker cycConeN`.
* `IsIntInverseDeckAction`: the inverse deck action of `Γ`-valued `γ` on `ℤ[Γ_n]` (the
  integral form of `IsInverseDeckAction`, tex 6842–6843); a named hypothesis on `P`.
  `levelCycEquiv_frob_sub_cycFrobUnit` and `levelCycKerIso_cycFrobUnit`,
  `levelCycCokerIso_cycFrobUnit`: the case `σ = cycFrobUnit q hq`, when the Galois action on
  `P` is the inverse deck action and `γ Φ = cycFrob q hq n`.
-/

universe u w v₁ v₂

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Algebra

variable {ι : Type} {A : Type u} [AddCommGroup A]

/-- A group with coordinates in `ZMod (2 ^ n)` is killed by `2 ^ n`. -/
theorem two_pow_smul_eq_zero_of_coord (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n))) (a : A) :
    2 ^ n • a = 0 := by
  apply eN.injective
  rw [map_nsmul, map_zero]
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- `qinv * q` acts as the identity as soon as it is `1` in `ZMod (2 ^ n)`. -/
theorem qinv_smul_of_coord (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n))) (q qinv : ℕ)
    (h : ((qinv * q : ℕ) : ZMod (2 ^ n)) = 1) (a : A) : (qinv * q) • a = a := by
  apply eN.injective
  rw [map_nsmul]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, h, one_mul]

variable {X : Type v₁} {Y : Type v₂} [AddCommGroup X] [AddCommGroup Y]

/-- Kernels correspond under an additive equivalence carrying `f` to `-g`. -/
def kerEquivOfConjNeg (e : X ≃+ Y) (f : X →+ X) (g : Y →+ Y) (h : ∀ x, e (f x) = -g (e x)) :
    f.ker ≃+ g.ker where
  toFun x := ⟨e x.1, by
    rw [AddMonoidHom.mem_ker, ← neg_eq_zero, ← h, (AddMonoidHom.mem_ker.mp x.2), map_zero]⟩
  invFun y := ⟨e.symm y, by
    rw [AddMonoidHom.mem_ker]
    apply e.injective
    rw [h, e.apply_symm_apply, AddMonoidHom.mem_ker.mp y.2, neg_zero, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

lemma range_map_of_conjNeg (e : X ≃+ Y) (f : X →+ X) (g : Y →+ Y)
    (h : ∀ x, e (f x) = -g (e x)) : f.range.map e.toAddMonoidHom = g.range := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨-(e x), by rw [map_neg]; exact (h x).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨f (-(e.symm z)), ⟨_, rfl⟩, ?_⟩
    change e (f (-(e.symm z))) = g z
    rw [h, map_neg, e.apply_symm_apply, map_neg, neg_neg]

/-- Cokernels correspond under an additive equivalence carrying `f` to `-g`. -/
def cokerEquivOfConjNeg (e : X ≃+ Y) (f : X →+ X) (g : Y →+ Y) (h : ∀ x, e (f x) = -g (e x)) :
    (X ⧸ f.range) ≃+ (Y ⧸ g.range) :=
  QuotientAddGroup.congr f.range g.range e (range_map_of_conjNeg e f g h)

end Algebra

section Abstract

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {ι : Type} [Fintype ι] (n : ℕ)

/-- **`W(N ⊗ P) ≃+ ι → ℤ/2ⁿ[Γ_n]`**: `levelCohEquiv` followed by `cycTensEquiv`. -/
def levelCycEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D)
    (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n)))
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) :
    (subgroupCoh I 1 (levelTwist I P N)).obj.V ≃+ cycConeLevel ι n :=
  (levelCohEquiv I P hq N htriv
    (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN))).trans
    (cycTensEquiv n eN eP)

/-- **Frobenius in coordinates**: if `eN` carries `qinv • Φ` to the matrix `M` and `Φ mod I`
acts on `P` (after `eP` and reduction mod `2ⁿ`) by multiplication by `s`, then the action of
`Φ mod I` on `W(N ⊗ P)` is `y ↦ s • [M] y` in the coordinates `levelCycEquiv`. -/
theorem levelCycEquiv_frob {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (M : Matrix ι ι (ZMod (2 ^ n))) (s : cycLevel n)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = M.mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      s * intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x) =
      s • (M.map (levelScalar n)).mulVec (levelCycEquiv I P n hq N htriv eN eP x) := by
  simp only [levelCycEquiv, AddEquiv.trans_apply]
  rw [levelCohEquiv_frob_inv I P hq N htriv _ Φ q qinv htame hqinv x]
  exact cycTensEquiv_map n eN eP (qinv • rhoL N.obj Φ) (rhoL P.obj (Φ : D ⧸ I)) M s
    (fun m => by rw [LinearMap.smul_apply, rhoL_apply]; exact hFr m)
    (fun p => by rw [rhoL_apply]; exact hP p) _

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **`Φ - 1 ↦ -cycConeN`**: with the per-place Galois input `hFr` (`qinv • Φ` acts on `N`
by the matrix of `Fr` mod `2ⁿ` in the coordinates `eN`) and `Φ` acting on `P` by the level image
of `σ⁻¹`, the endomorphism `Φ - 1` of `W(N ⊗ P)` corresponds to `-cycConeN b Fr σ n`. -/
theorem levelCycEquiv_frob_sub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x) =
      -cycConeN b Fr σ n (levelCycEquiv I P n hq N htriv eN eP x) := by
  rw [map_sub, levelCycEquiv_frob I P n hq N htriv eN eP Φ q qinv htame hqinv _ _ hFr hP x,
    cycConeN_apply', neg_sub]

/-- **`Φ ↦ 1 - cycConeN`**, the same statement for `Φ` itself. -/
theorem levelCycEquiv_frob_eq {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x) =
      (1 - cycConeN b Fr σ n) (levelCycEquiv I P n hq N htriv eN eP x) := by
  have h := levelCycEquiv_frob_sub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP x
  rw [map_sub, sub_eq_iff_eq_add] at h
  rw [h, LinearMap.sub_apply, Module.End.one_apply]
  abel

/-- `(Φ - 1)` on `W(N ⊗ P)` corresponds to `-cycConeN`, in the form used for kernels. -/
theorem levelCycEquiv_frobSub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))).hom x) =
      -(cycConeN b Fr σ n).toAddMonoidHom (levelCycEquiv I P n hq N htriv eN eP x) :=
  levelCycEquiv_frob_sub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP x

/-- **`ker(Φ - 1 | W(N ⊗ P)) ≃+ ker(cycConeN b Fr σ n)`** (as subgroups). -/
def levelCycKerEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))).hom.ker ≃+
      (cycConeN b Fr σ n).toAddMonoidHom.ker :=
  kerEquivOfConjNeg (levelCycEquiv I P n hq N htriv eN eP) _ _
    (levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP)

/-- **`coker(Φ - 1 | W(N ⊗ P)) ≃+ coker(cycConeN b Fr σ n)`** (as quotients). -/
def levelCycCokerEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    ((subgroupCoh I 1 (levelTwist I P N)).obj.V ⧸
        ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))).hom.range) ≃+
      (cycConeLevel ι n ⧸ (cycConeN b Fr σ n).toAddMonoidHom.range) :=
  cokerEquivOfConjNeg (levelCycEquiv I P n hq N htriv eN eP) _ _
    (levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP)

/-- **Categorical kernel**: `kernel (Φ - 1 | W(N ⊗ P)) ≅ ker(cycConeN b Fr σ n)`. -/
def levelCycKerIso {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    kernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of (ULift.{u} (cycConeN b Fr σ n).toAddMonoidHom.ker) :=
  AddCommGrpCat.kernelIsoKer _ ≪≫
    ((levelCycKerEquiv I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP).trans
      AddEquiv.ulift.symm).toAddCommGrpIso

/-- **Categorical cokernel**: `cokernel (Φ - 1 | W(N ⊗ P)) ≅ coker(cycConeN b Fr σ n)`. -/
def levelCycCokerIso {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    cokernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of (ULift.{u} (cycConeLevel ι n ⧸ (cycConeN b Fr σ n).toAddMonoidHom.range)) :=
  AddCommGrpCat.cokernelIsoQuotient _ ≪≫
    ((levelCycCokerEquiv I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP).trans
      AddEquiv.ulift.symm).toAddCommGrpIso

end Abstract

section Deck

/-- The Galois action on `ℤ[Γ_n]` is the inverse deck action through `γ : G → Γ_n`:
`g • x = [γ g]⁻¹ x` (tex 6842–6843; the integral form of `IsInverseDeckAction`). This
`G`-structure is an input from the coefficient module. -/
def IsIntInverseDeckAction {G : Type w} (n : ℕ)
    (act : G → MonoidAlgebra ℤ (CycGroup n) → MonoidAlgebra ℤ (CycGroup n))
    (γ : G → CycGroup n) : Prop :=
  ∀ g x, act g x = MonoidAlgebra.single (γ g)⁻¹ 1 * x

/-- Under the inverse deck action with `γ Φ = cycFrob q hq n`, `Φ` acts on `ℤ[Γ_n]` (mod `2ⁿ`)
by the level image of `σ_q⁻¹ = (cycFrobUnit q hq)⁻¹`. -/
theorem intToLevel_deck {G : Type w} (n : ℕ)
    (act : G → MonoidAlgebra ℤ (CycGroup n) → MonoidAlgebra ℤ (CycGroup n))
    (γ : G → CycGroup n) (hact : IsIntInverseDeckAction n act γ) (Φ : G) (q : ℤ) (hq : Odd q)
    (hγ : γ Φ = (ZInQ.Manuscript.RC.Even.cycFrob q hq n : CycGroup n))
    (x : MonoidAlgebra ℤ (CycGroup n)) :
    intToLevel n (act Φ x) =
      seqRingLimProj cycTransition n (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n x := by
  rw [hact, map_mul, intToLevel_single, hγ, proj_cycFrobUnit_inv, Int.cast_one]

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {ι : Type} [Fintype ι] (n : ℕ)

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D]
  [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] in
/-- The hypothesis `hP` of `levelCycEquiv_frob_sub` for `σ = cycFrobUnit q hq`, from the inverse
deck action on `P ≅ ℤ[Γ_n]` and `γ Φ = cycFrob q hq n`. -/
theorem levelCyc_hP_of_deck (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (γ : D ⧸ I → CycGroup n)
    (hdeck : IsIntInverseDeckAction n
      (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (Φ : D) (q : ℤ) (hq : Odd q)
    (hγ : γ (Φ : D ⧸ I) = (ZInQ.Manuscript.RC.Even.cycFrob q hq n : CycGroup n))
    (p : P.obj.V) :
    intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n (((cycFrobUnit q hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p) := by
  have h := intToLevel_deck n _ γ hdeck (Φ : D ⧸ I) q hq hγ (eP p)
  simp only [AddEquiv.symm_apply_apply] at h
  exact h

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)

/-- **The odd-place level cone, `σ = σ_q`**: for the inverse deck action on `P ≅ ℤ[Γ_n]` with
`γ Φ = cycFrob q n`, and the per-place input `hFr`, `Φ - 1` on `W(N ⊗ P)` corresponds to
`-cycConeN b Fr (cycFrobUnit q hq) n` under `levelCycEquiv`. -/
theorem levelCycEquiv_frob_sub_cycFrobUnit {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (γ : D ⧸ I → CycGroup n)
    (hdeck : IsIntInverseDeckAction n
      (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (hγ : γ (Φ : D ⧸ I) = (ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hqodd n : CycGroup n))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x) =
      -cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n (levelCycEquiv I P n hq N htriv eN eP x) :=
  levelCycEquiv_frob_sub I P n b Fr _ hq N htriv eN eP Φ q qinv htame hqinv hFr
    (levelCyc_hP_of_deck I P n eP γ hdeck Φ q hqodd hγ) x

/-- **Kernel at `σ_q`**: `kernel(Φ - 1 | W(N ⊗ P)) ≅ ker(cycConeN b Fr σ_q n)`. -/
def levelCycKerIso_cycFrobUnit {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (γ : D ⧸ I → CycGroup n)
    (hdeck : IsIntInverseDeckAction n
      (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (hγ : γ (Φ : D ⧸ I) = (ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hqodd n : CycGroup n)) :
    kernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of (ULift.{u} (cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n).toAddMonoidHom.ker) :=
  levelCycKerIso I P n b Fr _ hq N htriv eN eP Φ q qinv htame hqinv hFr
    (levelCyc_hP_of_deck I P n eP γ hdeck Φ q hqodd hγ)

/-- **Cokernel at `σ_q`**: `cokernel(Φ - 1 | W(N ⊗ P)) ≅ coker(cycConeN b Fr σ_q n)`. -/
def levelCycCokerIso_cycFrobUnit {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (γ : D ⧸ I → CycGroup n)
    (hdeck : IsIntInverseDeckAction n
      (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (hγ : γ (Φ : D ⧸ I) = (ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hqodd n : CycGroup n)) :
    cokernel ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))) ≅
      AddCommGrpCat.of (ULift.{u}
        (cycConeLevel ι n ⧸ (cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n).toAddMonoidHom.range)) :=
  levelCycCokerIso I P n b Fr _ hq N htriv eN eP Φ q qinv htame hqinv hFr
    (levelCyc_hP_of_deck I P n eP γ hdeck Φ q hqodd hγ)

end Deck

end ZInQ.Contrib.K16LocalCone
