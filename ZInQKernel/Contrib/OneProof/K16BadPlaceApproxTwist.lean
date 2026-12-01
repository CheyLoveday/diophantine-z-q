import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxLevel
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycTrans

/-!
# K16 bad places: the twisted levels at an old bad prime (A2, A3)

Setting of the base tree's `K16LocalConeLevelCoh`: `D` profinite, `I ⊴ D` (inertia),
`P : DiscMod (D ⧸ I)` finite free over `ℤ` with coordinates `eP : P ≃+ ℤ[Γ_n]` (inflated to `D`,
so `I` acts trivially: the family character is unramified at an old bad prime), and
`W(M) = subgroupCoh I 1 M`. The difference with the unramified case is that the level
coefficient `N = T/2ⁿ` (a `DiscMod D`) carries a **nontrivial** inertia action, and `W(N)` is
identified with `W ⧸ 2ⁿW` for the bad-place module `W = coker (F_I - 1 | T^N)` (the base tree's
`badLevelH1Equiv`, exact under `InvLift`), which is not free. That identification enters here
as an explicit input `h1 : W(N) ≃+ W ⧸ 2ⁿW` (`badLevelCohEquiv` is the concrete one).

## Generic algebra
* `twistCoordMap n L eP : A ⊗[ℤ] B →+ cycConeLevel ι n` for `L : A →+ (ι → ZMod (2 ^ n))`:
  `L ⊗ 1` followed by the base tree's `cycTensEquiv`; on pure tensors
  `a ⊗ b ↦ ([L a i] · (eP b mod 2ⁿ))_i` (`twistCoordMap_tmul`). Surjective when `L` is
  (`twistCoordMap_surjective`); kernel killed by `2 ^ k` when that of `L` is
  (`twistCoordMap_ker`, right exactness); Frobenius (`twistCoordMap_map`, `twistCoordMap_map_sub`)
  and transitions (`twistCoordMap_trans`).

## The twisted level map (A2)
* **`badTwistLevel I P n h1 eP : W(N ⊗ P) →+ cycConeLevel (badFreeIdx W) n`**:
  `W(N ⊗ P) ≅ W(N) ⊗ P` (`subgroupCohTensIsoN`), then `h1 ⊗ 1`, then the coordinate level map
  `badCoordLevel W n` (through the free quotient `W̄`) tensored with `P`, then `cycTensEquiv`.
* **`badTwistLevel_frob_sub`**: if `h1` carries `Φ mod I` to the map induced by a `ℤ₂`-linear
  `FrW` on `W ⧸ 2ⁿW` and `Φ` acts on `P` by `proj_n σ⁻¹`, then
  `Φ - 1 ↦ -cycConeN (badFreeBasis W) (badFreeFr W FrW) σ n`.
* **`badTwistLevel_surjective`**, **`badTwistLevel_ker`** (kernel killed by `2 ^ torsExp W`).
* **`badTwistLevel_trans`**: compatibility with `W(πN ⊗ πP)` and `cycConeTrans`, given the
  compatibility of `h1` with `pwTrans` and the coordinate reductions of `eP`.
* `h1Frob_of_qform`: the `q`-form `q • h1 (Φ w) = Fr̄ (h1 w)` (the shape of the base tree's
  `badH1Equiv_frob`) gives the exact form with `qinv • FrW` when `qinv * q` acts as `1`.

## Towers (A3)
For families `N k`, `P k` with reductions `πN k`, `πP k`, identifications `h1 k`, `eP k` and the
level-wise hypotheses: **`badTwistApprox`** is an `ApproxConeIso` over `ℤ` from
`(W(N k ⊗ P k), W(πN ⊗ πP), Φ - 1)` to `(cycConeLevel, cycConeTrans, cycConeN)` with unit `-1`
and exponents `torsExp W`, `0`; **`badTwistKerApprox`** (`ker (Φ - 1) → ker cycConeN`,
exponents `torsExp W`, `torsExp W`, compatible with `kerTrans`) and **`badTwistCokApprox`**
(`coker (Φ - 1) → coker cycConeN`, exponents `torsExp W`, `0`, compatible with `cokTrans`).

## The concrete `h1` (bridge)
* `badLevelCohEquiv`: `W(N) ≃+ badCoker N' F T ⧸ 2ⁿ` as `(frobComparison I N)⁻¹` followed by
  `badLevelH1Equiv` (hypotheses `InvLift` etc. kept explicit).
* `conjH1_eq_frobH1Tw`, `levelCokerEquiv_frob`, **`badLevelCohEquiv_frob`**: the `q`-form
  Frobenius compatibility `q • e(Φ · w) = Fr̄_T (e w)` with `Fr̄_T` induced by a Frobenius lift
  `Fr_T` on `T` compatible with the reduction.
-/

universe u

noncomputable section

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section TwistAlgebra

variable {ι : Type} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- `L` with values lifted to `Type u`. -/
def liftCoord {n : ℕ} (L : A →+ (ι → ZMod (2 ^ n))) : A →ₗ[ℤ] ULift.{u} (ι → ZMod (2 ^ n)) :=
  ((AddEquiv.ulift.symm : (ι → ZMod (2 ^ n)) ≃+ ULift.{u} (ι → ZMod (2 ^ n))).toAddMonoidHom.comp
    L).toIntLinearMap

theorem liftCoord_down {n : ℕ} (L : A →+ (ι → ZMod (2 ^ n))) (a : A) :
    (liftCoord L a).down = L a := rfl

/-- **The twisted coordinate map** `A ⊗ B → ι → ℤ/2ⁿ[Γ_n]`. -/
def twistCoordMap (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) : A ⊗[ℤ] B →+ cycConeLevel ι n :=
  (cycTensEquiv n AddEquiv.ulift eP).toAddMonoidHom.comp ((liftCoord L).rTensor B).toAddMonoidHom

theorem twistCoordMap_apply (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (t : A ⊗[ℤ] B) :
    twistCoordMap n L eP t = cycTensEquiv n AddEquiv.ulift eP ((liftCoord L).rTensor B t) := rfl

theorem twistCoordMap_tmul (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (a : A) (b : B) (i : ι) :
    twistCoordMap n L eP (a ⊗ₜ b) i = levelScalar n (L a i) * intToLevel n (eP b) := by
  rw [twistCoordMap_apply, LinearMap.rTensor_tmul, cycTensEquiv_tmul]
  rfl

theorem twistCoordMap_surjective (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (hL : Function.Surjective L) :
    Function.Surjective (twistCoordMap n L eP) := by
  have hL' : Function.Surjective (liftCoord L) := fun y => by
    obtain ⟨a, ha⟩ := hL y.down
    exact ⟨a, ULift.ext ha⟩
  exact (cycTensEquiv n AddEquiv.ulift eP).surjective.comp (LinearMap.rTensor_surjective B hL')

/-- **Right exactness**: if `2 ^ k` kills the kernel of `L` and `L` is surjective, then `2 ^ k`
kills the kernel of `twistCoordMap`. -/
theorem twistCoordMap_ker (n k : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (hL : Function.Surjective L)
    (hk : ∀ a, L a = 0 → 2 ^ k • a = 0) (t : A ⊗[ℤ] B) (ht : twistCoordMap n L eP t = 0) :
    2 ^ k • t = 0 := by
  have hL' : Function.Surjective (liftCoord L) := fun y => by
    obtain ⟨a, ha⟩ := hL y.down
    exact ⟨a, ULift.ext ha⟩
  have hex := rTensor_exact B (LinearMap.exact_subtype_ker_map (liftCoord L)) hL'
  have h0 : (liftCoord L).rTensor B t = 0 := by
    apply (cycTensEquiv n AddEquiv.ulift eP).injective
    rw [map_zero]
    exact ht
  obtain ⟨s, rfl⟩ := (hex t).mp h0
  have hs : ∀ s : LinearMap.ker (liftCoord L) ⊗[ℤ] B, 2 ^ k • s = 0 := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul x b =>
      have hx : 2 ^ k • x = 0 := Subtype.ext (by
        rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]
        exact hk x (congrArg ULift.down (LinearMap.mem_ker.mp x.2)))
      rw [nsmul_tmul_left, hx, zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  rw [← map_nsmul, hs, map_zero]

variable [Fintype ι]

/-- The matrix action on lifted coordinates. -/
def liftMulVec {n : ℕ} (M : Matrix ι ι (ZMod (2 ^ n))) :
    ULift.{u} (ι → ZMod (2 ^ n)) →ₗ[ℤ] ULift.{u} (ι → ZMod (2 ^ n)) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => ⟨M.mulVec a.down⟩
      map_zero' := ULift.ext (Matrix.mulVec_zero M)
      map_add' := fun a b => ULift.ext (Matrix.mulVec_add M a.down b.down) }

/-- **Endomorphisms**: if `L (fA a) = M (L a)` and `fB` acts (mod `2ⁿ`) by `s`, then
`fA ⊗ fB ↦ s • [M]`. -/
theorem twistCoordMap_map (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (fA : A →ₗ[ℤ] A) (fB : B →ₗ[ℤ] B)
    (M : Matrix ι ι (ZMod (2 ^ n))) (s : cycLevel n) (hA : ∀ a, L (fA a) = M.mulVec (L a))
    (hB : ∀ b, intToLevel n (eP (fB b)) = s * intToLevel n (eP b)) (t : A ⊗[ℤ] B) :
    twistCoordMap n L eP (TensorProduct.map fA fB t) =
      s • (M.map (levelScalar n)).mulVec (twistCoordMap n L eP t) := by
  have h : (liftCoord L).rTensor B (TensorProduct.map fA fB t) =
      TensorProduct.map (liftMulVec M) fB ((liftCoord L).rTensor B t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      congr 1
      exact ULift.ext (hA a)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  rw [twistCoordMap_apply, twistCoordMap_apply, h]
  exact cycTensEquiv_map n AddEquiv.ulift eP (liftMulVec M) fB M s (fun _ => rfl) hB _

variable [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
  (b : Module.Basis ι ℤ_[2] V) (Fr : V →ₗ[ℤ_[2]] V)

/-- **`fA ⊗ fB - 1 ↦ -cycConeN`**. -/
theorem twistCoordMap_map_sub (σ : cycIwasawaRingˣ) (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (fA : A →ₗ[ℤ] A) (fB : B →ₗ[ℤ] B)
    (hA : ∀ a, L (fA a) = (frModMatrix b Fr n).mulVec (L a))
    (hB : ∀ y, intToLevel n (eP (fB y)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP y))
    (t : A ⊗[ℤ] B) :
    twistCoordMap n L eP (TensorProduct.map fA fB t - t) =
      -cycConeN b Fr σ n (twistCoordMap n L eP t) := by
  rw [map_sub, twistCoordMap_map n L eP fA fB _ _ hA hB, cycConeN_apply', neg_sub]

end TwistAlgebra

section TwistTrans

variable {ι : Type} {A B A' B' : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B']

/-- Coordinatewise reduction on lifted coordinates. -/
def liftReduction (n : ℕ) :
    ULift.{u} (ι → ZMod (2 ^ (n + 1))) →ₗ[ℤ] ULift.{u} (ι → ZMod (2 ^ n)) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => ⟨fun i => cycCoeffReduction n (a.down i)⟩
      map_zero' := ULift.ext (funext fun _ => map_zero _)
      map_add' := fun a b => ULift.ext (funext fun i => map_add _ (a.down i) (b.down i)) }

/-- **Transitions**: `twistCoordMap` intertwines `πA ⊗ πB` with `cycConeTrans`. -/
theorem twistCoordMap_trans (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (L' : A' →+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : B' ≃+ MonoidAlgebra ℤ (CycGroup (n + 1))) (πA : A' →ₗ[ℤ] A) (πB : B' →ₗ[ℤ] B)
    (hA : ∀ a i, L (πA a) i = cycCoeffReduction n (L' a i))
    (hB : ∀ y, eP (πB y) = intGroupReduction n (eP' y)) (t : A' ⊗[ℤ] B') :
    twistCoordMap n L eP (TensorProduct.map πA πB t) =
      cycConeTrans ι n (twistCoordMap (n + 1) L' eP' t) := by
  have h : (liftCoord L).rTensor B (TensorProduct.map πA πB t) =
      TensorProduct.map (liftReduction (ι := ι) n) πB ((liftCoord L').rTensor B' t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      congr 1
      exact ULift.ext (funext fun i => hA a i)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  rw [twistCoordMap_apply, twistCoordMap_apply, h]
  exact cycTensEquiv_trans n AddEquiv.ulift eP AddEquiv.ulift eP' _ πB (fun _ _ => rfl) hB _

end TwistTrans

section Twist

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W] (n : ℕ)

/-- `W(N ⊗ P) ≃+ W(N) ⊗ P` (the base tree's `subgroupCohTensIsoN`, underlying groups). -/
def badTensIso (N : DiscMod D) :
    (subgroupCoh I 1 (levelTwist I P N)).obj.V ≃+ (subgroupCoh I 1 N).obj.V ⊗[ℤ] P.obj.V :=
  ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P 1 N)).addCommGroupIsoToAddEquiv

theorem badTensIso_apply (N : DiscMod D) (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTensIso I P N x = (subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom x := rfl

/-- **The twisted level map at an old bad prime**:
`W(N ⊗ P) ≅ W(N) ⊗ P → (W ⧸ 2ⁿW) ⊗ P → (badFreeIdx W → ZMod 2ⁿ) ⊗ P ≅ cycConeLevel _ n`. -/
def badTwistLevel (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) :
    (subgroupCoh I 1 (levelTwist I P N)).obj.V →+ cycConeLevel (badFreeIdx W) n :=
  (twistCoordMap n ((badCoordLevel W n).comp h1.toAddMonoidHom) eP).comp
    (badTensIso I P N).toAddMonoidHom

theorem badTwistLevel_apply (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTwistLevel I P n N h1 eP x =
      twistCoordMap n ((badCoordLevel W n).comp h1.toAddMonoidHom) eP (badTensIso I P N x) :=
  rfl

theorem badTwistLevel_surjective (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) :
    Function.Surjective (badTwistLevel I P n N h1 eP) :=
  (twistCoordMap_surjective n _ eP
    ((badCoordLevel_surjective W n).comp h1.surjective)).comp (badTensIso I P N).surjective

/-- **The kernel of the twisted level map is killed by `2 ^ torsExp W`**, uniformly in `n`. -/
theorem badTwistLevel_ker (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) (hx : badTwistLevel I P n N h1 eP x = 0) :
    2 ^ torsExp W • x = 0 := by
  have hk : ∀ a, ((badCoordLevel W n).comp h1.toAddMonoidHom) a = 0 → 2 ^ torsExp W • a = 0 := by
    intro a ha
    have h := badCoordLevel_ker W n (h1 a) ha
    apply h1.injective
    rw [map_nsmul, h, map_zero]
  have h : 2 ^ torsExp W • badTensIso I P N x = 0 :=
    twistCoordMap_ker n (torsExp W) _ eP ((badCoordLevel_surjective W n).comp h1.surjective) hk _ hx
  apply (badTensIso I P N).injective
  rw [map_nsmul, h, map_zero]

/-- **`Φ - 1 ↦ -cycConeN` at an old bad prime** (the free part `W̄` of `W`): if `h1` carries the
action of `Φ mod I` on `W(N)` to the map induced by `FrW` on `W ⧸ 2ⁿW`, and `Φ` acts on `P` by
`proj_n σ⁻¹`. -/
theorem badTwistLevel_frob_sub (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (Φ : D) (FrW : W →ₗ[ℤ_[2]] W)
    (σ : cycIwasawaRingˣ)
    (hFrob : ∀ w : (subgroupCoh I 1 N).obj.V,
      h1 (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom n (h1 w))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTwistLevel I P n N h1 eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x) =
      -cycConeN (badFreeBasis W) (badFreeFr W FrW) σ n (badTwistLevel I P n N h1 eP x) := by
  have hA : ∀ a, ((badCoordLevel W n).comp h1.toAddMonoidHom)
      (rhoL (subgroupCoh I 1 N).obj (Φ : D ⧸ I) a) =
        (frModMatrix (badFreeBasis W) (badFreeFr W FrW) n).mulVec
          (((badCoordLevel W n).comp h1.toAddMonoidHom) a) := by
    intro a
    have e1 : ((badCoordLevel W n).comp h1.toAddMonoidHom)
        (rhoL (subgroupCoh I 1 N).obj (Φ : D ⧸ I) a) =
          badCoordLevel W n (pwEndo FrW.toAddMonoidHom n (h1 a)) :=
      congrArg (badCoordLevel W n) (hFrob a)
    rw [e1, badCoordLevel_frob]
    rfl
  have key := twistCoordMap_map_sub (badFreeBasis W) (badFreeFr W FrW) σ n
    ((badCoordLevel W n).comp h1.toAddMonoidHom) eP (rhoL (subgroupCoh I 1 N).obj (Φ : D ⧸ I))
    (rhoL P.obj (Φ : D ⧸ I)) hA hP (badTensIso I P N x)
  rw [badTwistLevel_apply, badTwistLevel_apply, map_sub, badTensIso_apply, badTensIso_apply,
    subgroupCohTensIsoN_frob, ← badTensIso_apply, ← key, map_sub]

omit [Module.Finite ℤ_[2] W] in
/-- The `q`-form of the Frobenius compatibility gives the exact form with `qinv • FrW`. -/
theorem h1Frob_of_qform {X : Type*} [AddCommGroup X] (h1 : X ≃+ W ⧸ pw W n) (ρ : X →+ X)
    (FrW : W →ₗ[ℤ_[2]] W) (q qinv : ℕ)
    (hq : ∀ w, q • h1 (ρ w) = pwEndo FrW.toAddMonoidHom n (h1 w))
    (hqinv : ∀ z : W ⧸ pw W n, (qinv * q) • z = z) (w : X) :
    h1 (ρ w) = pwEndo (qinv • FrW).toAddMonoidHom n (h1 w) := by
  rw [← hqinv (h1 (ρ w)), mul_smul, hq]
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (h1 w)
  rw [← hy, pwEndo_mk, pwEndo_mk, ← QuotientAddGroup.mk_nsmul]
  rfl

variable {P}

/-- **Transitions**: for reductions `πN : N' ⟶ N`, `πP : P' ⟶ P` with `h1 ∘ W(πN) = pwTrans ∘ h1'`
and `eP ∘ πP = (Γ_{n+1} → Γ_n) ∘ eP'`, the twisted level maps intertwine `W(πN ⊗ πP)` with
`cycConeTrans`. -/
theorem badTwistLevel_trans {P' : DiscMod (D ⧸ I)} [Module.Free ℤ P'.obj.V]
    [Module.Finite ℤ P'.obj.V] {N N' : DiscMod D} (πN : N' ⟶ N) (πP : P' ⟶ P)
    (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (h1' : (subgroupCoh I 1 N').obj.V ≃+ W ⧸ pw W (n + 1))
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (eP' : P'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (hh1 : ∀ w, h1 (((subgroupCohFunctor I 1).map πN).hom.hom.hom w) = pwTrans W n (h1' w))
    (hcP : ∀ p, eP (πP.hom.hom.hom p) = intGroupReduction n (eP' p))
    (x : (subgroupCoh I 1 (levelTwist I P' N')).obj.V) :
    badTwistLevel I P n N h1 eP
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x) =
      cycConeTrans (badFreeIdx W) n (badTwistLevel I P' (n + 1) N' h1' eP' x) := by
  have hstep : ((subgroupCohFunctor I 1).map (levelTwistMap I πN πP)).hom.hom.hom x =
      ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map πP))).hom.hom.hom
        (((subgroupCohFunctor I 1).map (tensMap πN ((inflationFunctor I).obj P'))).hom.hom.hom
          x) := by
    rw [levelTwistMap, Functor.map_comp]
    rfl
  have hnat := congrArg (fun φ => φ.hom.hom.hom x) (subgroupCohTensIsoN_naturality I P' 1 πN)
  simp only at hnat
  rw [badTwistLevel_apply, badTwistLevel_apply, badTensIso_apply, badTensIso_apply, hstep,
    tensIsoNaturalRight_ed4 I N πP]
  change twistCoordMap n _ eP (TensorProduct.map LinearMap.id _
      (((subgroupCohFunctor I 1).map (tensMap πN ((inflationFunctor I).obj P')) ≫
        (subgroupCohTensIsoN I P' 1 N).hom).hom.hom.hom x)) = _
  rw [hnat]
  change twistCoordMap n _ eP (TensorProduct.map LinearMap.id πP.hom.hom.hom.toIntLinearMap
      (TensorProduct.map ((subgroupCohFunctor I 1).map πN).hom.hom.hom.toIntLinearMap
        LinearMap.id ((subgroupCohTensIsoN I P' 1 N').hom.hom.hom.hom x))) = _
  generalize (subgroupCohTensIsoN I P' 1 N').hom.hom.hom.hom x = t
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    exact twistCoordMap_trans n _ eP _ eP'
      ((subgroupCohFunctor I 1).map πN).hom.hom.hom.toIntLinearMap
      πP.hom.hom.hom.toIntLinearMap
      (fun a i => by
        change badCoordLevel W n (h1 (((subgroupCohFunctor I 1).map πN).hom.hom.hom a)) i = _
        rw [hh1, badCoordLevel_trans]
        rfl) hcP (a ⊗ₜ p)
  | add y z hy hz => simp only [map_add, hy, hz]

end Twist

section Tower

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (P : ℕ → DiscMod (D ⧸ I)) [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V]
  (N : ℕ → DiscMod D) (πN : ∀ k, N (k + 1) ⟶ N k) (πP : ∀ k, P (k + 1) ⟶ P k)
  (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]
  (h1 : ∀ k, (subgroupCoh I 1 (N k)).obj.V ≃+ W ⧸ pw W k)
  (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)

/-- The twisted level modules `W(N k ⊗ P k)`. -/
abbrev badTwistMod (k : ℕ) : Type u := (subgroupCoh I 1 (levelTwist I (P k) (N k))).obj.V

/-- Their transitions `W(πN ⊗ πP)`. -/
def badTwistTrans (k : ℕ) : badTwistMod I P N (k + 1) →ₗ[ℤ] badTwistMod I P N k :=
  ((subgroupCohFunctor I 1).map (levelTwistMap I (πN k) (πP k))).hom.hom.hom.toIntLinearMap

/-- `Φ - 1` on the twisted level modules. -/
def badTwistFrobSub (k : ℕ) : badTwistMod I P N k →ₗ[ℤ] badTwistMod I P N k :=
  ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I (P k) (N k)))).hom.toIntLinearMap

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badTwistFrobSub_apply (k : ℕ) (x : badTwistMod I P N k) :
    badTwistFrobSub I P N Φ k x =
      ((subgroupCoh I 1 (levelTwist I (P k) (N k))).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x := rfl

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badTwistFrobSub_isSeqHom :
    IsSeqHom (badTwistTrans I P N πN πP) (badTwistTrans I P N πN πP) (badTwistFrobSub I P N Φ) := by
  intro k x
  rw [badTwistFrobSub_apply, badTwistFrobSub_apply, map_sub]
  congr 1
  exact (hom_ρ_apply ((subgroupCohFunctor I 1).map (levelTwistMap I (πN k) (πP k))).hom
    (Φ : D ⧸ I) x).symm

/-- `cycConeTrans` as a `ℤ`-linear map. -/
def cycConeTransZ (κ : Type) (k : ℕ) : cycConeLevel κ (k + 1) →ₗ[ℤ] cycConeLevel κ k :=
  (cycConeTrans κ k).toAddMonoidHom.toIntLinearMap

/-- `cycConeN` as a `ℤ`-linear map. -/
def cycConeNZ {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V]
    [Module ℤ_[2] V] (b : Module.Basis κ ℤ_[2] V) (Fr : V →ₗ[ℤ_[2]] V) (σ : cycIwasawaRingˣ)
    (k : ℕ) : cycConeLevel κ k →ₗ[ℤ] cycConeLevel κ k :=
  (cycConeN b Fr σ k).toAddMonoidHom.toIntLinearMap

theorem cycConeNZ_isSeqHom {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V]
    [Module ℤ_[2] V] (b : Module.Basis κ ℤ_[2] V) (Fr : V →ₗ[ℤ_[2]] V) (σ : cycIwasawaRingˣ) :
    IsSeqHom (cycConeTransZ κ) (cycConeTransZ κ) (cycConeNZ b Fr σ) :=
  cycConeN_isSeqHom b Fr σ

/-- **The twisted tower as an approximate identification of cones over `ℤ`**: from
`(W(N k ⊗ P k), W(πN ⊗ πP), Φ - 1)` to `(cycConeLevel, cycConeTrans, cycConeN)` of the free
quotient, with unit `-1` (`Φ - 1 ↦ -cycConeN`), surjective, kernels killed by
`2 ^ torsExp W`. -/
def badTwistApprox (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    ApproxConeIso (O := ℤ) (A := badTwistMod I P N) (B := cycConeLevel (badFreeIdx W))
      (badTwistTrans I P N πN πP) (cycConeTransZ (badFreeIdx W)) (badTwistFrobSub I P N Φ)
      (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ) (-1) (torsExp W) 0 where
  toApproxLevelIso := ApproxLevelIso.ofSurjective
    (fun k => (badTwistLevel I (P k) k (N k) (h1 k) (eP k)).toIntLinearMap)
    (fun k x => badTwistLevel_trans I k (πN k) (πP k) (h1 k) (h1 (k + 1)) (eP k) (eP (k + 1))
      (hh1 k) (hcP k) x)
    (fun k x hx => badTwistLevel_ker I (P k) k (N k) (h1 k) (eP k) x hx)
    (fun k => badTwistLevel_surjective I (P k) k (N k) (h1 k) (eP k))
  cone k x := by
    rw [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact badTwistLevel_frob_sub I (P k) k (N k) (h1 k) (eP k) Φ FrW σ (hFrob k) (hP k) x

/-- **Kernels of `Φ - 1` versus kernels of `cycConeN`** (snake lemma): kernels and cokernels killed
by `2 ^ torsExp W`, compatible with `kerTrans`. -/
def badTwistKerApprox (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    ApproxLevelIso (O := ℤ) (A := fun k => LinearMap.ker (badTwistFrobSub I P N Φ k))
      (B := fun k => LinearMap.ker (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ k))
      (kerTrans (badTwistTrans I P N πN πP) (badTwistFrobSub I P N Φ)
        (badTwistFrobSub_isSeqHom I P N πN πP Φ))
      (kerTrans (cycConeTransZ (badFreeIdx W)) (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)) (torsExp W) (torsExp W) :=
  ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerApprox
    (badTwistFrobSub_isSeqHom I P N πN πP Φ)
    (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)).mono le_rfl (Nat.add_zero _).le

/-- **Cokernels of `Φ - 1` versus cokernels of `cycConeN`** (snake lemma): surjective, kernels
killed by `2 ^ torsExp W`, compatible with `cokTrans`. -/
def badTwistCokApprox (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    ApproxLevelIso (O := ℤ) (A := cokFam (badTwistFrobSub I P N Φ))
      (B := cokFam (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ))
      (cokTrans (badTwistTrans I P N πN πP) (badTwistFrobSub I P N Φ)
        (badTwistFrobSub_isSeqHom I P N πN πP Φ))
      (cokTrans (cycConeTransZ (badFreeIdx W)) (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)) (torsExp W) 0 :=
  ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokApprox
    (badTwistFrobSub_isSeqHom I P N πN πP Φ)
    (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)).mono (Nat.add_zero _).le le_rfl

end Tower

end ZInQ.Contrib.K16LocalCone
