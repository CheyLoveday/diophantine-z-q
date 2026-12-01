import ZInQKernel.Contrib.OneProof.AppEK1.LimH1Lambda

/-!
# The primitive inverse limit, evaluation at a constituent, and `y_{2^∞}`

At a constituent `x` of a family (`d = |h(x)|`), the primitive classes `y_{n,i}` (`yLev`) live in
`H¹(G_{ℚ,S}, ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i])`. This file

* defines the primitive inverse limit `PrimLimH1` (compatible families for the precision and the
  level maps) and its `ℤ₂[[Γ]]`- and `Λ`-module structures (`Γ_n` acting by group elements);
* defines the evaluation at `x` on the limit, `evalLim : LimH1 → PrimLimH1`, a map of
  `ℤ₂[[Γ]]`-modules, and its `Λ`-linear form `evalLimLambda`;
* proves that the `y_{n,i}` are compatible (`yLev_prec`: Kato's classes form one inverse system;
  `yLev_level`: Prop. 8.12 with no new prime along the `2`-tower at the primitive level) and
  defines `y_{2^∞} = yInf ∈ PrimLimH1`.

Only finite torsion coefficients and their inverse limits occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### Level maps of the constituent group rings -/

/-- `ℤ[Γ_{n+1}] → ℤ[Γ_n]`. -/
def levelRingG (n : ℕ) : MonoidAlgebra ℤ (GammaLevel (n + 1)) →+* MonoidAlgebra ℤ (GammaLevel n) :=
  MonoidAlgebra.mapDomainRingHom ℤ (gammaRed n)

theorem levelRingG_single (n : ℕ) (a : GammaLevel (n + 1)) (r : ℤ) :
    levelRingG n (MonoidAlgebra.single a r) = MonoidAlgebra.single (gammaRed n a) r := by
  simp [levelRingG]

section Constituent

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

theorem levelRingG_primAction (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    levelRingG (k + 2) (primAction fam hN x (k + 1) g : MonoidAlgebra ℤ _) =
      (primAction fam hN x k g : MonoidAlgebra ℤ _) := by
  rw [primAction_apply, primAction_apply, levelRingG_single, map_inv,
    gammaRed_kappaLevel (k + 2) _ (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2)))]

variable (E) in
/-- Precision transition at the primitive level. -/
abbrev precH1P (k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k (i + 1)) 1 ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _) (precMap E (primAction fam hN x k) i)
    continuous_of_discreteTopology (precMap_smul E (primAction fam hN x k) i) 1

variable (E) in
/-- Level transition at the primitive level, induced by `ℤ[Γ_{n+1}] → ℤ[Γ_n]`. -/
abbrev levelH1P (k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x (k + 1) i) 1 ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _)
    (coefChange (levelRingG (k + 2)) (primAction fam hN x (k + 1)) (primAction fam hN x k))
    continuous_of_discreteTopology
    (coefChange_smul _ _ _ (levelRingG_primAction fam hN x k)) 1

variable (E) in
/-- **The primitive inverse limit** `lim_{n,i} H¹(G_{ℚ,S}, ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i])`. -/
def PrimLimH1 : AddSubgroup (∀ k i : ℕ,
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1) where
  carrier := {y | ∀ k i, (precH1P E fam hN x k i).hom (y k (i + 1)) = y k i ∧
    (levelH1P E fam hN x k i).hom (y (k + 1) i) = y k i}
  add_mem' {y z} hy hz k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hy k i).1, (hz k i).1],
     by simp only [Pi.add_apply, map_add, (hy k i).2, (hz k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  neg_mem' {y} hy k i :=
    ⟨by simp only [Pi.neg_apply, map_neg, (hy k i).1], by simp only [Pi.neg_apply, map_neg, (hy k i).2]⟩

/-! ### The `Λ`-module structure on the primitive limit -/

/-- `Γ_n → ℤ[Γ_n]`. -/
abbrev primGamma (k : ℕ) : GammaLevel (k + 2) →* MonoidAlgebra ℤ (GammaLevel (k + 2)) :=
  MonoidAlgebra.of ℤ _

variable (E) in
/-- The action of `(ℤ/2^i)[Γ_n]` at the primitive level. -/
abbrev primGH1 (k i : ℕ) : GRing k i →+* Module.End ℤ (CoefH1 E (primAction fam hN x k) i) :=
  gammaH1 E (primAction fam hN x k) i (primGamma k)

theorem precMapP_coefMul (k i : ℕ) (b : MonoidAlgebra ℤ (GammaLevel (k + 2))) :
    precMap E (primAction fam hN x k) i ∘ₗ coefMul (primAction fam hN x k) b =
      coefMul (primAction fam hN x k) b ∘ₗ precMap E (primAction fam hN x k) i := by
  apply TensorProduct.ext'
  intro a t
  change precMap E (primAction fam hN x k) i (coefMul (primAction fam hN x k) b
      (CoefMod.equiv _ (primAction fam hN x k) _ (a ⊗ₜ t))) =
    coefMul (primAction fam hN x k) b (precMap E (primAction fam hN x k) i
      (CoefMod.equiv _ (primAction fam hN x k) _ (a ⊗ₜ t)))
  rw [coefMul_tmul, precMap_tmul, precMap_tmul, coefMul_tmul]

theorem precH1P_gamma (k i : ℕ) (r : GRing k (i + 1)) :
    (precH1P E fam hN x k i).hom ∘ₗ primGH1 E fam hN x k (i + 1) r =
      primGH1 E fam hN x k i (precRed k i r) ∘ₗ (precH1P E fam hN x k i).hom := by
  refine gammaH1_intertwine _ _ _ (MonoidHom.id _) _ (fun γ m => ?_) (fun γ => ?_) r
  · rw [precRed_single, map_intCast]
    rfl
  · exact cohMap_comm_mulH1 _ (precMap_smul E (primAction fam hN x k) i) _ _
      (precMapP_coefMul fam hN x k i _)

theorem levelH1P_gamma (k i : ℕ) (r : GRing (k + 1) i) :
    (levelH1P E fam hN x k i).hom ∘ₗ primGH1 E fam hN x (k + 1) i r =
      primGH1 E fam hN x k i (levRed k i r) ∘ₗ (levelH1P E fam hN x k i).hom := by
  refine gammaH1_intertwine _ _ _ (gammaRed (k + 2)) _ (fun γ m => levRed_single k i γ _)
    (fun γ => ?_) r
  refine cohMap_comm_mulH1 _ (coefChange_smul _ _ _ (levelRingG_primAction fam hN x k)) _ _ ?_
  rw [coefChange_coefMul]
  congr 2
  change levelRingG (k + 2) (MonoidAlgebra.single γ 1) = MonoidAlgebra.single (gammaRed (k + 2) γ) 1
  rw [levelRingG_single]

instance : SMul CGR (PrimLimH1 E fam hN x) where
  smul r y := ⟨fun k i => primGH1 E fam hN x k i ((r : ∀ k i, GRing k i) k i) (y.1 k i),
    fun k i =>
    ⟨by
      rw [← LinearMap.comp_apply, precH1P_gamma, LinearMap.comp_apply, (r.2 k i).1, (y.2 k i).1],
     by
      rw [← LinearMap.comp_apply, levelH1P_gamma, LinearMap.comp_apply, (r.2 k i).2, (y.2 k i).2]⟩⟩

theorem cgr_smul_apply_prim (r : CGR) (y : PrimLimH1 E fam hN x) (k i : ℕ) :
    (r • y).1 k i = primGH1 E fam hN x k i ((r : ∀ k i, GRing k i) k i) (y.1 k i) :=
  rfl

/-- The primitive limit is a `ℤ₂[[Γ]]`-module. -/
instance : Module CGR (PrimLimH1 E fam hN x) where
  one_smul y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim]
    change primGH1 E fam hN x k i 1 _ = _
    rw [map_one]
    rfl
  mul_smul r s y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim, cgr_smul_apply_prim, cgr_smul_apply_prim]
    change primGH1 E fam hN x k i ((r : ∀ k i, GRing k i) k i * (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_mul]
    rfl
  smul_zero r := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim]
    exact map_zero _
  smul_add r y z := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim]
    exact map_add _ _ _
  add_smul r s y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim]
    change primGH1 E fam hN x k i ((r : ∀ k i, GRing k i) k i + (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_add]
    rfl
  zero_smul y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply_prim]
    change primGH1 E fam hN x k i 0 _ = _
    rw [map_zero]
    rfl

/-- The primitive limit is a `Λ`-module (`t ↦ [γ₀] - 1`). -/
instance : Module Lambda (PrimLimH1 E fam hN x) := Module.compHom _ lamCGR

theorem lambda_smul_apply_prim (f : Lambda) (y : PrimLimH1 E fam hN x) (k i : ℕ) :
    (f • y).1 k i = primGH1 E fam hN x k i (lamLevel k i f) (y.1 k i) :=
  rfl

/-! ### Evaluation at `x` on the limit -/

theorem evalRing_famGamma (k : ℕ) (γ : GammaLevel (k + 2)) :
    (evalRing fam x).toRingHom (famGamma fam k γ) = primGamma k γ := by
  change evalRing fam x (MonoidAlgebra.single (γ, 1) 1) = MonoidAlgebra.single γ 1
  rw [weightedMap_single]
  simp

theorem evalH1_prec (k i : ℕ) :
    (precH1P E fam hN x k i).hom ∘ₗ (evalH1 E fam hN x k (i + 1)).hom =
      (evalH1 E fam hN x k i).hom ∘ₗ (precH1 E fam hN k i).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  refine congrArg ModuleCat.Hom.hom (cohMap_comp_eq _ _ _ _ _ _ _ _ ?_ 1)
  apply TensorProduct.ext'
  intro a t
  change precMap E (primAction fam hN x k) i (coefChange (evalRing fam x).toRingHom
      (famAction fam hN k) (primAction fam hN x k)
      (CoefMod.equiv _ (famAction fam hN k) _ (a ⊗ₜ t))) =
    coefChange (evalRing fam x).toRingHom (famAction fam hN k) (primAction fam hN x k)
      (precMap E (famAction fam hN k) i (CoefMod.equiv _ (famAction fam hN k) _ (a ⊗ₜ t)))
  rw [coefChange_tmul, precMap_tmul, precMap_tmul, coefChange_tmul]

theorem levelRingG_evalRing (k : ℕ) :
    (levelRingG (k + 2)).comp (evalRing fam x).toRingHom =
      (evalRing fam x).toRingHom.comp (levelRing (k + 2) (FamG fam)) := by
  refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
  · change levelRingG (k + 2) (evalRing fam x (MonoidAlgebra.single 1 r)) =
      evalRing fam x (levelRing (k + 2) (FamG fam) (MonoidAlgebra.single 1 r))
    rw [levelRing_single, weightedMap_single, weightedMap_single, levelRingG_single]
    simp
  · obtain ⟨γ, g⟩ := m
    change levelRingG (k + 2) (evalRing fam x (MonoidAlgebra.single (γ, g) 1)) =
      evalRing fam x (levelRing (k + 2) (FamG fam) (MonoidAlgebra.single (γ, g) 1))
    rw [levelRing_single, weightedMap_single, weightedMap_single, levelRingG_single]
    rfl

theorem evalH1_level (k i : ℕ) :
    (levelH1P E fam hN x k i).hom ∘ₗ (evalH1 E fam hN x (k + 1) i).hom =
      (evalH1 E fam hN x k i).hom ∘ₗ (levelH1 E fam hN k i).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  refine congrArg ModuleCat.Hom.hom (cohMap_comp_eq _ _ _ _ _ _ _ _ ?_ 1)
  rw [coefChange_comp, coefChange_comp, levelRingG_evalRing]

theorem evalH1_gamma (k i : ℕ) (r : GRing k i) :
    (evalH1 E fam hN x k i).hom ∘ₗ famGH1 E fam hN k i r =
      primGH1 E fam hN x k i r ∘ₗ (evalH1 E fam hN x k i).hom := by
  refine gammaH1_intertwine _ _ _ (MonoidHom.id _) (RingHom.id _) (fun γ m => rfl)
    (fun γ => ?_) r
  refine cohMap_comm_mulH1 _ (coefChange_smul _ _ _ (evalRing_famAction fam hN x k)) _ _ ?_
  rw [coefChange_coefMul, evalRing_famGamma]
  rfl

/-- **Evaluation at `x` on the inverse limit**, a map of `ℤ₂[[Γ]]`-modules. -/
def evalLim : LimH1 E fam hN →ₗ[CGR] PrimLimH1 E fam hN x where
  toFun z := ⟨fun k i => (evalH1 E fam hN x k i).hom (z.1 k i), fun k i =>
    ⟨by
      rw [← LinearMap.comp_apply, evalH1_prec, LinearMap.comp_apply, (z.2 k i).1],
     by
      rw [← LinearMap.comp_apply, evalH1_level, LinearMap.comp_apply, (z.2 k i).2]⟩⟩
  map_add' z w := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _
  map_smul' r z := Subtype.ext <| funext fun k => funext fun i => by
    change (evalH1 E fam hN x k i).hom (famGH1 E fam hN k i _ (z.1 k i)) =
      primGH1 E fam hN x k i _ ((evalH1 E fam hN x k i).hom (z.1 k i))
    rw [← LinearMap.comp_apply, evalH1_gamma, LinearMap.comp_apply]
    rfl

theorem evalLim_apply (z : LimH1 E fam hN) (k i : ℕ) :
    (evalLim fam hN x z).1 k i = (evalH1 E fam hN x k i).hom (z.1 k i) :=
  rfl

/-- Evaluation at `x` is `Λ`-linear. -/
def evalLimLambda : LimH1 E fam hN →ₗ[Lambda] PrimLimH1 E fam hN x where
  toFun := evalLim fam hN x
  map_add' := map_add _
  map_smul' f z := (evalLim fam hN x).map_smul (lamCGR f) z

/-! ### The primitive classes form one compatible system -/

variable (P : KatoRetainedPrint E N) {e : ℕ}

include hN in
/-- The omitted support does not grow along the `2`-tower at the primitive level. -/
theorem omitted_primLevel_succ (n : ℕ) :
    omitted N (primLevel fam x (n + 1)) = omitted N (primLevel fam x n) := by
  have hd : oddConductor fam x ≠ 0 := NeZero.ne _
  have hx0 : 2 * primLevel fam x n * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hd (pow_ne_zero n two_ne_zero))) hN
  have hx : 2 * primLevel fam x (n + 1) * N = (2 * primLevel fam x n * N) * 2 := by
    simp only [primLevel, pow_succ]; ring
  have h2 : 2 ∈ (2 * primLevel fam x n * N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_right 2 _) _, hx0⟩
  rw [omitted, omitted, hx, Nat.primeFactors_mul hx0 two_ne_zero, Nat.prime_two.primeFactors]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h2)

/-- **The primitive classes are compatible with the precision reduction.** -/
theorem yLev_prec (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (precH1P E fam hN x k i).hom (yLev E fam hN x P e k (i + 1)) = yLev E fam hN x P e k i := by
  set U := (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker
  have hU := primIsOpen fam hN x k
  set R := primTransversal fam hN x k
  set z' := P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
    (primLevel fam x (k + 2)) (primLevel_places fam hN x (k + 2))
    (omitted N (primLevel fam x (k + 2))) (i + 1)
  have hadm := admissible_family fam hN he hv (primLevel_primes fam x (k + 2))
  have hred : (reduceH1 U i).hom z' = P.z (familyPlaces fam) (famSmoothing fam e)
      (famSmoothing fam e) (primLevel fam x (k + 2)) (primLevel_places fam hN x (k + 2))
      (omitted N (primLevel fam x (k + 2))) i :=
    P.reduce _ _ _ _ (primLevel_places fam hN x (k + 2)) _ i hadm
  rw [yLev_eq_cor, yLev_eq_cor, ← hred]
  have hβ := primAction_trivial fam hN x k
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ ((primUnitH1 E fam hN x k (i + 1)).hom z'))
    (corCohomology_coefficient U hU R (precMap E (primAction fam hN x k) i)
      (precMap_smul E (primAction fam hN x k) i) 1)
  have h4 : (resCoeff (subgroupIncl U) (precMap E (primAction fam hN x k) i)) ∘ₗ
        unitCoef (Lev ℚ (familyPlaces fam) E (i + 1)) U (primAction fam hN x k) =
      unitCoef (Lev ℚ (familyPlaces fam) E i) U (primAction fam hN x k) ∘ₗ
        ((transLev ℚ (familyPlaces fam) E i).toIntLinearMap :
          ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E (i + 1)) →ₗ[ℤ]
            ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E i)) := by
    ext m
    exact precMap_tmul E (primAction fam hN x k) i 1 m
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z')
    (cohMap_comp_eq (G := U)
      (unitCoef (Lev ℚ (familyPlaces fam) E (i + 1)) U (primAction fam hN x k))
      (resCoeff (subgroupIncl U) (precMap E (primAction fam hN x k) i))
      ((transLev ℚ (familyPlaces fam) E i).toIntLinearMap :
        ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E (i + 1)) →ₗ[ℤ]
          ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E i))
      (unitCoef (Lev ℚ (familyPlaces fam) E i) U (primAction fam hN x k))
      (unitCoef_compat hβ)
      (resCoeff_compat (subgroupIncl U) _ (precMap_smul E (primAction fam hN x k) i))
      (fun u P => transLev_smul E i (u : GKS ℚ (familyPlaces fam)) P) (unitCoef_compat hβ) h4 1)
  exact h1.trans (congrArg (ModuleCat.Hom.hom (R.corCohomology (k := ℤ)
    (M := PrimMod E fam hN x k i) hU 1)) h2)

/-- **The primitive classes are compatible with the level map** `n + 1 → n` (Prop. 8.12 with no
new prime, and transitivity of corestriction). -/
theorem yLev_level (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (levelH1P E fam hN x k i).hom (yLev E fam hN x P e (k + 1) i) = yLev E fam hN x P e k i := by
  set U := (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker
  set U' := (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 1 + 2)))).ker
  have hU := primIsOpen fam hN x k
  have hU' := primIsOpen fam hN x (k + 1)
  have hm : primLevel fam x (k + 2) ∣ primLevel fam x (k + 1 + 2) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
  have hle : U' ≤ U := ker_cycS_le hm _ _
  have hβ := primAction_trivial fam hN x k
  have hβ' : ∀ u ∈ U', primAction fam hN x k u = 1 := fun u hu => hβ u (hle hu)
  set z' := P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
    (primLevel fam x (k + 1 + 2)) (primLevel_places fam hN x (k + 1 + 2))
    (omitted N (primLevel fam x (k + 1 + 2))) i
  have hnorm := P.norm (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
    (primLevel fam x (k + 2)) (primLevel fam x (k + 1 + 2)) (primLevel_places fam hN x (k + 2))
    (primLevel_places fam hN x (k + 1 + 2)) hm (omitted N (primLevel fam x (k + 2)))
    (omitted N (primLevel fam x (k + 1 + 2))) (omitted_primLevel_succ fam hN x (k + 2)).ge
    (admissible_family fam hN he hv (primLevel_primes fam x (k + 2)))
    (admissible_family fam hN he hv (primLevel_primes fam x (k + 1 + 2))) i
    (RightTransversal.ofFiniteIndex _)
  have hE : katoEulerProduct E (primLevel fam x (k + 2)) (omitted N (primLevel fam x (k + 2)))
      (omitted N (primLevel fam x (k + 1 + 2))) = 1 := by
    rw [katoEulerProduct, omitted_primLevel_succ fam hN x (k + 2), Finset.sdiff_self,
      Finset.prod_empty]
  rw [hE, padicGroupAct_one] at hnorm
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ ((primUnitH1 E fam hN x (k + 1) i).hom z'))
    (corCohomology_coefficient U' hU' (primTransversal fam hN x (k + 1))
      (coefChange (T := Lev ℚ (familyPlaces fam) E i) (levelRingG (k + 2))
        (primAction fam hN x (k + 1)) (primAction fam hN x k))
      (coefChange_smul _ _ _ (levelRingG_primAction fam hN x k)) 1)
  have hcomp : (resCoeff (subgroupIncl U') (coefChange (T := Lev ℚ (familyPlaces fam) E i)
        (levelRingG (k + 2)) (primAction fam hN x (k + 1)) (primAction fam hN x k))) ∘ₗ
        unitCoef (Lev ℚ (familyPlaces fam) E i) U' (primAction fam hN x (k + 1)) =
      unitCoef (Lev ℚ (familyPlaces fam) E i) U' (primAction fam hN x k) := by
    ext m
    change coefChange (T := Lev ℚ (familyPlaces fam) E i) (levelRingG (k + 2))
        (primAction fam hN x (k + 1)) (primAction fam hN x k)
        (CoefMod.equiv _ (primAction fam hN x (k + 1)) (Lev ℚ (familyPlaces fam) E i)
          (1 ⊗ₜ (show Lev ℚ (familyPlaces fam) E i from m))) =
      CoefMod.equiv _ (primAction fam hN x k) (Lev ℚ (familyPlaces fam) E i)
        (1 ⊗ₜ (show Lev ℚ (familyPlaces fam) E i from m))
    rw [coefChange_tmul, map_one]
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z')
    ((cohMap_comp (G := U')
      (unitCoef (Lev ℚ (familyPlaces fam) E i) U' (primAction fam hN x (k + 1)))
      (resCoeff (subgroupIncl U') (coefChange (T := Lev ℚ (familyPlaces fam) E i)
        (levelRingG (k + 2)) (primAction fam hN x (k + 1)) (primAction fam hN x k)))
      (unitCoef_compat (primAction_trivial fam hN x (k + 1)))
      (resCoeff_compat (subgroupIncl U') _
        (coefChange_smul _ _ _ (levelRingG_primAction fam hN x k))) 1).trans
      (cohMap_congr (G := U') hcomp _ (unitCoef_compat hβ') 1))
  have h3 := cor_unitCoef_nested (M := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k) hle
    hU hU' hβ (RightTransversal.ofFiniteIndex _) (primTransversal fam hN x k)
    (primTransversal fam hN x (k + 1)) z'
  have e1 := congrArg (ModuleCat.Hom.hom (levelH1P E fam hN x k i))
    (yLev_eq_cor fam hN x P e (k + 1) i)
  have e2 := yLev_eq_cor fam hN x P e k i
  exact e1.trans (h1.trans ((congrArg (ModuleCat.Hom.hom
    ((primTransversal fam hN x (k + 1)).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i) hU'
      1)) h2).trans (h3.trans ((congrArg (fun w =>
        ((primTransversal fam hN x k).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i) hU
          1).hom ((primUnitH1 E fam hN x k i).hom w)) hnorm).trans e2.symm))))

variable (E) in
/-- **`y_{2^∞}`**: the compatible system of primitive classes `y_{n,i}`. -/
def yInf (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) : PrimLimH1 E fam hN x :=
  ⟨fun k i => yLev E fam hN x P e k i, fun k i =>
    ⟨yLev_prec fam hN x P he hv k i, yLev_level fam hN x P he hv k i⟩⟩

theorem yInf_apply (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (yInf E fam hN x P he hv).1 k i = yLev E fam hN x P e k i :=
  rfl

end Constituent

end ZInQ.Manuscript.AppEK1
