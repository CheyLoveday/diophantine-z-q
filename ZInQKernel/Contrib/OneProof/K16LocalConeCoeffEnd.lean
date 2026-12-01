import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamN

/-!
# K16 lane L4, edition 5: local compatibility of coefficient endomorphisms `1 ⊗ f`

For a coefficient endomorphism `f : P ⟶ P` of discrete `D ⧸ I`-modules acting on
`P ≅ ℤ[Γ_n]` by right multiplication with an element `c` (`eP (f p) = eP p * c`), the induced
endomorphism `1 ⊗ f` of the coefficient `N ⊗ P` induces on `W(N ⊗ P) = subgroupCoh I 1 (N ⊗ P)`
the map `W(1 ⊗ f)`; under the level identification it is multiplication by `c mod 2ⁿ` in every
coordinate of `cycConeLevel ι n` (`levelCycEquiv_coeffEnd`). This is the local half of the
`[g]`-compatibility: the global half (naturality of the cofiber splitting and of the étale-to-local
identification in coefficient maps) is stated for the same coefficient endomorphism.

* `levelCoeffEnd I P N f := (subgroupCohFunctor I 1).map (tensMapRight N (infl f))`: the induced map.
* `levelCycEquiv_coeffEnd`: `levelCycEquiv (W(1 ⊗ f) x) = c · levelCycEquiv x`.
* `levelCycEquiv_coeffEnd_of_eq`: the same for any endomorphism `φ` of `N ⊗ P` with
  `φ = tensMapRight N (infl f)`.
* `levelCycLinEquivN_coeffEnd`: the `Λ`-linear form, for `levelCycLinEquivN`.
* `levelCycLinEquivN_groupAct`: for `f = rmul g`, `W(1 ⊗ rmul g) = levelGroupAct g` (by definition)
  corresponds to multiplication by `[g]`; `levelCycLinEquivN_lamSmul_eq`: hence the `Λ`-action on
  `W(N ⊗ P)` is the one induced by the coefficient endomorphisms.
No naturality hypothesis remains (`tensIsoNaturalRight_ed4`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory TensorProduct ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.DiscreteTensor ZInQ.Manuscript.RC.IwasawaLimit

section Algebra

variable {ι : Type} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- `cycTensEquiv` carries `1 ⊗ r` (right multiplication by `c` on the second factor) to
coordinatewise multiplication by `c mod 2ⁿ`. -/
theorem cycTensEquiv_rightMulElt (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (r : B →ₗ[ℤ] B) (c : MonoidAlgebra ℤ (CycGroup n))
    (hr : ∀ b, eP (r b) = eP b * c) (t : A ⊗[ℤ] B) :
    cycTensEquiv n eN eP (TensorProduct.map LinearMap.id r t) =
      fun i => intToLevel n c * cycTensEquiv n eN eP t i := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    funext i
    rw [TensorProduct.map_tmul, LinearMap.id_apply, cycTensEquiv_tmul, cycTensEquiv_tmul, hr,
      map_mul]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    funext i
    simp only [Pi.add_apply, mul_add]

end Algebra

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {ι : Type} (n : ℕ)

/-- The endomorphism of `W(N ⊗ P)` induced by the coefficient endomorphism `1 ⊗ f`. -/
def levelCoeffEnd (N : DiscMod D) (f : P ⟶ P) :
    (subgroupCoh I 1 (levelTwist I P N)).obj.V →+ (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map f))).hom.hom.hom

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D]
  [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] in
theorem levelCoeffEnd_rmul (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P)) (g : CycGroup n) :
    levelCoeffEnd I P N (rmul g) = levelGroupAct I P n N rmul g :=
  rfl

/-- **Local `[g]`-compatibility, general form.** For a coefficient endomorphism `f` of `P`
acting on `P ≅ ℤ[Γ_n]` by right multiplication with `c`, the map induced by `1 ⊗ f` on
`W(N ⊗ P)` corresponds under `levelCycEquiv` to multiplication by `c mod 2ⁿ`. -/
theorem levelCycEquiv_coeffEnd {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (f : P ⟶ P) (c : MonoidAlgebra ℤ (CycGroup n))
    (hf : ∀ p, eP (f.hom.hom.hom p) = eP p * c)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP (levelCoeffEnd I P N f x) =
      fun i => intToLevel n c * levelCycEquiv I P n hq N htriv eN eP x i := by
  simp only [levelCycEquiv, AddEquiv.trans_apply]
  rw [levelCohEquiv_apply, levelCohEquiv_apply]
  have h1 : (subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom (levelCoeffEnd I P N f x) =
      TensorProduct.map LinearMap.id f.hom.hom.hom.toIntLinearMap
        ((subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom x) := tensIsoNaturalRight_ed4 I N f x
  rw [h1]
  refine (congrArg (cycTensEquiv n eN eP) (tens_map_id_comm _ _ _)).trans ?_
  exact cycTensEquiv_rightMulElt n eN eP _ c hf _

/-- The same for any coefficient endomorphism `φ` of `N ⊗ P` of the form `1 ⊗ f`. -/
theorem levelCycEquiv_coeffEnd_of_eq {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (f : P ⟶ P) (c : MonoidAlgebra ℤ (CycGroup n))
    (hf : ∀ p, eP (f.hom.hom.hom p) = eP p * c)
    (φ : levelTwist I P N ⟶ levelTwist I P N)
    (hφ : φ = tensMapRight N ((inflationFunctor I).map f))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP (((subgroupCohFunctor I 1).map φ).hom.hom.hom x) =
      fun i => intToLevel n c * levelCycEquiv I P n hq N htriv eN eP x i := by
  subst hφ
  exact levelCycEquiv_coeffEnd I P n hq N htriv eN eP f c hf x

/-- **Local `[g]`-compatibility, `Λ`-linear identification**: the same statement for
`levelCycLinEquivN`. -/
theorem levelCycLinEquivN_coeffEnd {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (f : P ⟶ P) (c : MonoidAlgebra ℤ (CycGroup n))
    (hf : ∀ p, eP (f.hom.hom.hom p) = eP p * c)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycLinEquivN I P n hq N htriv eN eP rmul hrmul (levelCoeffEnd I P N f x) =
      fun i => intToLevel n c * levelCycLinEquivN I P n hq N htriv eN eP rmul hrmul x i :=
  levelCycEquiv_coeffEnd I P n hq N htriv eN eP f c hf x

/-- For `f = rmul g`: `W(1 ⊗ rmul g) = levelGroupAct g` corresponds to multiplication by `[g]`. -/
theorem levelCycLinEquivN_groupAct {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (g : CycGroup n) (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycLinEquivN I P n hq N htriv eN eP rmul hrmul (levelCoeffEnd I P N (rmul g) x) =
      fun i => MonoidAlgebra.single g 1 *
        levelCycLinEquivN I P n hq N htriv eN eP rmul hrmul x i := by
  rw [levelCycLinEquivN_coeffEnd I P n hq N htriv eN eP rmul hrmul (rmul g) _ (hrmul g),
    intToLevel_single, Int.cast_one]

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D]
  [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] in
/-- **The `Λ`-action is the one induced by coefficient endomorphisms**: if a family of additive
endomorphisms `act` of `W(N ⊗ P)` (e.g. the restriction of the étale action of `[g]`) agrees with
`W(1 ⊗ rmul g)` for every `g`, then the `Λ`-module structure `levelLamModuleN` is
`l • x = Σ_g (proj_n l)_g · act g x`. -/
theorem levelLamSmulN_eq_of_coeffEnd (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P))
    (act : CycGroup n → (subgroupCoh I 1 (levelTwist I P N)).obj.V →+
      (subgroupCoh I 1 (levelTwist I P N)).obj.V)
    (hact : ∀ g, act g = levelCoeffEnd I P N (rmul g)) (l : cycIwasawaRing)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelLamSmul I P n N rmul l x =
      (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val • act g x := by
  rw [levelLamSmul]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [hact, levelCoeffEnd_rmul]

end ZInQ.Contrib.K16LocalCone
