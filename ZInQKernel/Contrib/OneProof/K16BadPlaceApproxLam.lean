import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxTwist
import ZInQKernel.Contrib.OneProof.K16LocalConeCoeffEnd

/-!
# K16 bad places: coefficient endomorphisms and the approximate twisted levels

Setting of `K16BadPlaceApproxTwist`. For a coefficient endomorphism `f : P ⟶ P` acting on
`P ≅ ℤ[Γ_n]` by right multiplication with `c` (`eP (f p) = eP p * c`), the induced endomorphism
`levelCoeffEnd I P N f = W(1 ⊗ f)` of `W(N ⊗ P)` is carried by the twisted level map
`badTwistLevel` to multiplication by `c mod 2ⁿ` in every coordinate of `cycConeLevel`.

## Level maps (L1)
* `twistCoordMap_rightMulElt`: the generic algebra (`id ⊗ r ↦ c ·`).
* **`badTwistLevel_coeffEnd`**: `badTwistLevel (W(1 ⊗ f) x) = fun i => intToLevel n c * badTwistLevel x i`
  (the form of `levelCycEquiv_coeffEnd`).
* **`badTwistLevel_groupAct`**: for `f = rmul g`, `badTwistLevel (levelGroupAct g x) = [g] · badTwistLevel x`
  (the form of `levelCycLinEquivN_groupAct`).
* **`badTwistLevel_lamSmul`**: `badTwistLevel (levelLamSmul l x) = l • badTwistLevel x`.

## Kernels and cokernels of `Φ - 1` (L2)
* `levelCoeffEnd_frob_comm`, `badTwistFrobSub_coeffEnd`: `W(1 ⊗ f)` commutes with the action of
  `D ⧸ I`, hence with `Φ - 1`; `badCoeffEndKer`, `badCoeffEndCok`: the induced endomorphisms of
  `ker (Φ - 1)` and `coker (Φ - 1)`.
* `cycConeN_levelMul`: coordinatewise multiplication by `s ∈ ℤ/2ⁿ[Γ_n]` commutes with
  `cycConeN`; `cycLevelMulKer`, `cycLevelMulCok`: the induced endomorphisms of `ker cycConeN` and
  `coker cycConeN`.
* **`badTwistKerMap_coeffEnd`**, **`badTwistCokMap_coeffEnd`**: the snake maps `kerMap` / `cokMap`
  of `badTwistApprox` (equivalently `badTwistKerApprox.f`, `badTwistCokApprox.f`) intertwine
  `W(1 ⊗ f)` with multiplication by `intToLevel k c`; `badTwistKerMap_groupAct`,
  `badTwistCokMap_groupAct`: the case `f = rmul g`, multiplication by `[g]`.
-/

universe u

noncomputable section

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Algebra

variable {ι : Type} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- `twistCoordMap` carries `id ⊗ r` (right multiplication by `c` on the second factor) to
coordinatewise multiplication by `c mod 2ⁿ`. -/
theorem twistCoordMap_rightMulElt (n : ℕ) (L : A →+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (r : B →ₗ[ℤ] B) (c : MonoidAlgebra ℤ (CycGroup n))
    (hr : ∀ b, eP (r b) = eP b * c) (t : A ⊗[ℤ] B) :
    twistCoordMap n L eP (TensorProduct.map LinearMap.id r t) =
      fun i => intToLevel n c * twistCoordMap n L eP t i := by
  rw [twistCoordMap_apply, twistCoordMap_apply]
  have h : (liftCoord L).rTensor B (TensorProduct.map LinearMap.id r t) =
      TensorProduct.map LinearMap.id r ((liftCoord L).rTensor B t) :=
    tens_map_id_comm (liftCoord L) r t
  rw [h]
  exact cycTensEquiv_rightMulElt n AddEquiv.ulift eP r c hr _

end Algebra

section Level

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W] (n : ℕ)

/-- **L1, coefficient endomorphisms**: for `f : P ⟶ P` acting on `P ≅ ℤ[Γ_n]` by right
multiplication with `c`, the twisted level map carries `W(1 ⊗ f)` to multiplication by
`c mod 2ⁿ` in every coordinate. -/
theorem badTwistLevel_coeffEnd (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (f : P ⟶ P)
    (c : MonoidAlgebra ℤ (CycGroup n)) (hf : ∀ p, eP (f.hom.hom.hom p) = eP p * c)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTwistLevel I P n N h1 eP (levelCoeffEnd I P N f x) =
      fun i => intToLevel n c * badTwistLevel I P n N h1 eP x i := by
  rw [badTwistLevel_apply, badTwistLevel_apply, badTensIso_apply, badTensIso_apply]
  have h : (subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom (levelCoeffEnd I P N f x) =
      TensorProduct.map LinearMap.id f.hom.hom.hom.toIntLinearMap
        ((subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom x) := tensIsoNaturalRight_ed4 I N f x
  rw [h]
  exact twistCoordMap_rightMulElt n _ eP _ c hf _

/-- **L1, group elements**: `badTwistLevel (W(1 ⊗ rmul g) x) = [g] · badTwistLevel x`. -/
theorem badTwistLevel_groupAct (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (g : CycGroup n) (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTwistLevel I P n N h1 eP (levelGroupAct I P n N rmul g x) =
      fun i => MonoidAlgebra.single g 1 * badTwistLevel I P n N h1 eP x i := by
  rw [← levelCoeffEnd_rmul I P n N rmul g,
    badTwistLevel_coeffEnd I P n N h1 eP (rmul g) _ (hrmul g), intToLevel_single, Int.cast_one]

/-- **L1, scalars**: `badTwistLevel (levelLamSmul l x) = l • badTwistLevel x`. -/
theorem badTwistLevel_lamSmul (N : DiscMod D) (h1 : (subgroupCoh I 1 N).obj.V ≃+ W ⧸ pw W n)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (l : cycIwasawaRing) (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    badTwistLevel I P n N h1 eP (levelLamSmul I P n N rmul l x) =
      l • badTwistLevel I P n N h1 eP x := by
  rw [levelLamSmul, map_finsuppSum, cycConeLevel_smul_eq_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_nsmul, badTwistLevel_groupAct I P n N h1 eP rmul hrmul g x]

omit [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] in
/-- `W(1 ⊗ f)` commutes with the action of `D ⧸ I` on `W(N ⊗ P)`. -/
theorem levelCoeffEnd_frob_comm (N : DiscMod D) (f : P ⟶ P) (Φ : D ⧸ I)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    ((subgroupCoh I 1 (levelTwist I P N)).obj.ρ Φ).asHom.hom (levelCoeffEnd I P N f x) =
      levelCoeffEnd I P N f (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ Φ).asHom.hom x) :=
  (hom_ρ_apply ((subgroupCohFunctor I 1).map
    (tensMapRight N ((inflationFunctor I).map f))).hom Φ x).symm

end Level

section LevelMul

/-- Coordinatewise multiplication by `s ∈ ℤ/2ⁿ[Γ_n]` on `cycConeLevel κ n`, `ℤ`-linearly. -/
def cycLevelMulZ (κ : Type) (n : ℕ) (s : cycLevel n) : cycConeLevel κ n →ₗ[ℤ] cycConeLevel κ n :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun y i => s * y i
      map_zero' := funext fun _ => mul_zero s
      map_add' := fun y y' => funext fun i => mul_add s (y i) (y' i) }

theorem cycLevelMulZ_apply (n : ℕ) (s : cycLevel n) {κ : Type} (y : cycConeLevel κ n) :
    cycLevelMulZ κ n s y = fun i => s * y i := rfl

end LevelMul

section ConeMul

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
  (b : Module.Basis κ ℤ_[2] V) (Fr : V →ₗ[ℤ_[2]] V) (σ : cycIwasawaRingˣ)

/-- **Coordinatewise multiplication commutes with `cycConeN`.** -/
theorem cycConeN_levelMul (n : ℕ) (s : cycLevel n) (y : cycConeLevel κ n) :
    cycConeN b Fr σ n (fun i => s * y i) = fun i => s * cycConeN b Fr σ n y i := by
  have hy : (fun i => s * y i) = s • y := rfl
  funext i
  rw [hy, cycConeN, cycLevelCone_apply, cycLevelCone_apply, Matrix.mulVec_smul]
  change s * y i - _ * (s * _) = s * (y i - _ * _)
  ring

/-- Multiplication by `s` on `ker cycConeN`. -/
def cycLevelMulKer (n : ℕ) (s : cycLevel n) :
    LinearMap.ker (cycConeNZ b Fr σ n) →ₗ[ℤ] LinearMap.ker (cycConeNZ b Fr σ n) :=
  (cycLevelMulZ κ n s).restrict fun y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    change cycConeN b Fr σ n (fun i => s * y i) = 0
    have hy' : cycConeN b Fr σ n y = 0 := hy
    rw [cycConeN_levelMul, hy']
    funext i
    exact mul_zero s

theorem cycLevelMulKer_coe (n : ℕ) (s : cycLevel n) (y : LinearMap.ker (cycConeNZ b Fr σ n)) :
    ((cycLevelMulKer b Fr σ n s y : LinearMap.ker (cycConeNZ b Fr σ n)) : cycConeLevel κ n) =
      fun i => s * (y : cycConeLevel κ n) i := rfl

/-- Multiplication by `s` on `coker cycConeN`. -/
def cycLevelMulCok (n : ℕ) (s : cycLevel n) :
    cokFam (cycConeNZ b Fr σ) n →ₗ[ℤ] cokFam (cycConeNZ b Fr σ) n :=
  Submodule.mapQ _ _ (cycLevelMulZ κ n s) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨fun i => s * y i, (cycConeN_levelMul b Fr σ n s y)⟩)

theorem cycLevelMulCok_mk (n : ℕ) (s : cycLevel n) (y : cycConeLevel κ n) :
    cycLevelMulCok b Fr σ n s (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i => s * y i) := rfl

end ConeMul

section Tower

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (P : ℕ → DiscMod (D ⧸ I)) [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V]
  (N : ℕ → DiscMod D) (πN : ∀ k, N (k + 1) ⟶ N k) (πP : ∀ k, P (k + 1) ⟶ P k)
  (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]
  (h1 : ∀ k, (subgroupCoh I 1 (N k)).obj.V ≃+ W ⧸ pw W k)
  (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- **`W(1 ⊗ f)` commutes with `Φ - 1`.** -/
theorem badTwistFrobSub_coeffEnd (k : ℕ) (f : P k ⟶ P k) (x : badTwistMod I P N k) :
    badTwistFrobSub I P N Φ k (levelCoeffEnd I (P k) (N k) f x) =
      levelCoeffEnd I (P k) (N k) f (badTwistFrobSub I P N Φ k x) := by
  rw [badTwistFrobSub_apply, badTwistFrobSub_apply, map_sub,
    levelCoeffEnd_frob_comm I (P k) (N k) f (Φ : D ⧸ I) x]

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- `W(1 ⊗ f)` on the level `k` as a `ℤ`-linear map. -/
def badCoeffEndZ (k : ℕ) (f : P k ⟶ P k) : badTwistMod I P N k →ₗ[ℤ] badTwistMod I P N k :=
  (levelCoeffEnd I (P k) (N k) f).toIntLinearMap

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badCoeffEndZ_apply (k : ℕ) (f : P k ⟶ P k) (x : badTwistMod I P N k) :
    badCoeffEndZ I P N k f x = levelCoeffEnd I (P k) (N k) f x := rfl

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- `W(1 ⊗ f)` on `ker (Φ - 1)`. -/
def badCoeffEndKer (k : ℕ) (f : P k ⟶ P k) :
    LinearMap.ker (badTwistFrobSub I P N Φ k) →ₗ[ℤ] LinearMap.ker (badTwistFrobSub I P N Φ k) :=
  (badCoeffEndZ I P N k f).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [badCoeffEndZ_apply, badTwistFrobSub_coeffEnd, hx, map_zero]

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badCoeffEndKer_coe (k : ℕ) (f : P k ⟶ P k)
    (x : LinearMap.ker (badTwistFrobSub I P N Φ k)) :
    ((badCoeffEndKer I P N Φ k f x : LinearMap.ker (badTwistFrobSub I P N Φ k)) :
      badTwistMod I P N k) = levelCoeffEnd I (P k) (N k) f x := rfl

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
/-- `W(1 ⊗ f)` on `coker (Φ - 1)`. -/
def badCoeffEndCok (k : ℕ) (f : P k ⟶ P k) :
    cokFam (badTwistFrobSub I P N Φ) k →ₗ[ℤ] cokFam (badTwistFrobSub I P N Φ) k :=
  Submodule.mapQ _ _ (badCoeffEndZ I P N k f) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨badCoeffEndZ I P N k f x, badTwistFrobSub_coeffEnd I P N Φ k f x⟩)

omit [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] in
theorem badCoeffEndCok_mk (k : ℕ) (f : P k ⟶ P k) (x : badTwistMod I P N k) :
    badCoeffEndCok I P N Φ k f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (levelCoeffEnd I (P k) (N k) f x) := rfl

variable (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
  (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
    h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo FrW.toAddMonoidHom k (h1 k w))
  (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
    seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
      intToLevel k (eP k p))
  (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
    pwTrans W k (h1 (k + 1) w))
  (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p))

/-- The level maps of `badTwistApprox` are the twisted level maps. -/
theorem badTwistApprox_f (k : ℕ) (x : badTwistMod I P N k) :
    (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).f k x =
      badTwistLevel I (P k) k (N k) (h1 k) (eP k) x := rfl

/-- The kernel maps of `badTwistKerApprox` are the snake maps `kerMap` of `badTwistApprox`. -/
theorem badTwistKerApprox_f (k : ℕ) :
    (badTwistKerApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).f k =
      (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k := rfl

/-- The cokernel maps of `badTwistCokApprox` are the snake maps `cokMap` of `badTwistApprox`. -/
theorem badTwistCokApprox_f (k : ℕ) :
    (badTwistCokApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).f k =
      (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k := rfl

/-- **L2, kernels**: the kernel map intertwines `W(1 ⊗ f)` on `ker (Φ - 1)` with multiplication
by `intToLevel k c` on `ker cycConeN`. -/
theorem badTwistKerMap_coeffEnd (k : ℕ) (f : P k ⟶ P k) (c : MonoidAlgebra ℤ (CycGroup k))
    (hf : ∀ p, eP k (f.hom.hom.hom p) = eP k p * c)
    (x : LinearMap.ker (badTwistFrobSub I P N Φ k)) :
    (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k
        (badCoeffEndKer I P N Φ k f x) =
      cycLevelMulKer (badFreeBasis W) (badFreeFr W FrW) σ k (intToLevel k c)
        ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k x) :=
  Subtype.ext (badTwistLevel_coeffEnd I (P k) k (N k) (h1 k) (eP k) f c hf x)

/-- **L2, cokernels**: the cokernel map intertwines `W(1 ⊗ f)` on `coker (Φ - 1)` with
multiplication by `intToLevel k c` on `coker cycConeN`. -/
theorem badTwistCokMap_coeffEnd (k : ℕ) (f : P k ⟶ P k) (c : MonoidAlgebra ℤ (CycGroup k))
    (hf : ∀ p, eP k (f.hom.hom.hom p) = eP k p * c)
    (z : cokFam (badTwistFrobSub I P N Φ) k) :
    (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k
        (badCoeffEndCok I P N Φ k f z) =
      cycLevelMulCok (badFreeBasis W) (badFreeFr W FrW) σ k (intToLevel k c)
        ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k z) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, badCoeffEndCok_mk, ApproxConeIso.cokMap_mk, ApproxConeIso.cokMap_mk,
    cycLevelMulCok_mk]
  exact congrArg Submodule.Quotient.mk
    (badTwistLevel_coeffEnd I (P k) k (N k) (h1 k) (eP k) f c hf x)

/-- **L2, group elements, kernels**: `W(1 ⊗ rmul g)` corresponds to multiplication by `[g]`. -/
theorem badTwistKerMap_groupAct (k : ℕ) (rmul : CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ g p, eP k ((rmul g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    (g : CycGroup k) (x : LinearMap.ker (badTwistFrobSub I P N Φ k)) :
    (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k
        (badCoeffEndKer I P N Φ k (rmul g) x) =
      cycLevelMulKer (badFreeBasis W) (badFreeFr W FrW) σ k (MonoidAlgebra.single g 1)
        ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).kerMap k x) := by
  rw [badTwistKerMap_coeffEnd I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP k (rmul g) _
    (hrmul g), intToLevel_single, Int.cast_one]

/-- **L2, group elements, cokernels**: `W(1 ⊗ rmul g)` corresponds to multiplication by `[g]`. -/
theorem badTwistCokMap_groupAct (k : ℕ) (rmul : CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ g p, eP k ((rmul g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    (g : CycGroup k) (z : cokFam (badTwistFrobSub I P N Φ) k) :
    (badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k
        (badCoeffEndCok I P N Φ k (rmul g) z) =
      cycLevelMulCok (badFreeBasis W) (badFreeFr W FrW) σ k (MonoidAlgebra.single g 1)
        ((badTwistApprox I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP).cokMap k z) := by
  rw [badTwistCokMap_coeffEnd I P N πN πP W h1 eP Φ FrW σ hFrob hP hh1 hcP k (rmul g) _
    (hrmul g), intToLevel_single, Int.cast_one]

end Tower

end ZInQ.Contrib.K16LocalCone
