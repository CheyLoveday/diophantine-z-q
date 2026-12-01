import ZInQKernel.Contrib.OneProof.AppEK1.LimitPrimitive

/-!
# (E.1) at the inverse limit, as an identity of `Λ`-modules

At a constituent `x` of a family (`d = |h(x)|`):

* `primWeightZ k i : ℤ₂[(ℤ/d2^n)ˣ] → (ℤ/2^i)[Γ_n]` is the weighted map `[s] ↦ χ_x(s)[s̄]` of (K9)
  with coefficients reduced modulo `2^i`; the finite-level action `weightedAct` used in the
  finite-level (E.1) is the action of its image (`weightedAct_eq`);
* `eulerCGR ∈ ℤ₂[[Γ]]` is the Euler product `∏_{q ∈ unused} E_q(χ_x)`: at level `(n, i)` the image
  of `∏_q P_q(q⁻¹σ_q⁻¹)` under `primWeightZ`; these images are compatible in `n` and `i`, because
  the Frobenius elements and the constituent character are (`primRes_eulerProd`,
  `levRed_primWeightZ`);
* **(E.1) at the limit** (`k1_e1_limit`): in the `ℤ₂[[Γ]]`-module, hence `Λ`-module,
  `PrimLimH1`,
  `eval_x(Z'_F) = (∏_{q ∣ F, q ∤ h(x)} E_q(χ_x)) · y_{2^∞}`;
* its rational form (`k1_e1_rat`) in `ℚ ⊗_ℤ PrimLimH1`, for `Z_F = 2^{-cE} ⊗ Z'_F`.

The Euler product is an element of `ℤ₂[[Γ]]`. Writing it as an element of the repository's
`Λ = ℤ₂[[t]]` needs the identification `ℤ₂[[t]] ≅ ℤ₂[[Γ]]`, i.e. the bijectivity of `lamCGR`; that
statement is recorded as `LambdaGammaIso` (not proved here), and `k1_e1_limit_lambda` gives (E.1)
with a unique Euler element of `Λ` under it.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### Generic facts on the group-ring actions -/

section Generic

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {E : WeierstrassCurve ℚ}

theorem padicRep_cast (i : ℕ) (a : ℤ_[2]) :
    ((padicRep i a : ℕ) : ZMod (2 ^ i)) = PadicInt.toZModPow i a := by
  rw [padicRep, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, map_sub, map_one, sub_add_cancel]

variable {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) [IsOpenKer β] (i : ℕ)

theorem padicRep_smul (a : ℤ_[2]) (z : CoefH1 E β i) :
    padicRep i a • z = zmodRingHom (2 ^ i) (natCast_two_pow_end E β i) (PadicInt.toZModPow i a) z := by
  rw [← padicRep_cast, map_natCast, Module.End.natCast_apply]

theorem gammaH1_algebraMap {Γ : Type} [CommGroup Γ] (j : Γ →* B) (c : ZMod (2 ^ i)) :
    gammaH1 E β i j (algebraMap (ZMod (2 ^ i)) (MonoidAlgebra (ZMod (2 ^ i)) Γ) c) =
      zmodRingHom (2 ^ i) (natCast_two_pow_end E β i) c := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    gammaH1, MonoidAlgebra.liftNCRingHom_single, MonoidHom.comp_apply, map_one, map_one, mul_one]

omit [IsOpenKer β] in
theorem mulH1_single_int {Γ : Type} [CommGroup Γ] (β' : GKS ℚ S →* (MonoidAlgebra ℤ Γ)ˣ)
    [IsOpenKer β'] (γ : Γ) (m : ℤ) :
    mulH1 E β' i (MonoidAlgebra.single γ m) =
      (m : Module.End ℤ (CoefH1 E β' i)) * mulH1 E β' i (MonoidAlgebra.single γ 1) := by
  have h : MonoidAlgebra.single γ m = (m : MonoidAlgebra ℤ Γ) * MonoidAlgebra.single γ 1 := by
    rw [MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single, one_mul, mul_one, Int.cast_id]
  rw [h, map_mul, map_intCast]

end Generic

/-- `P(ℓ⁻¹σ⁻¹)` is natural in the group. -/
theorem mapDomain_eulerFactor {O G G' : Type*} [CommRing O] [CommGroup G] [CommGroup G']
    (f : G →* G') (P : Polynomial O) (l : O) (σ : G) :
    MonoidAlgebra.mapDomainRingHom O f (eulerFactor P l σ) = eulerFactor P l (f σ) := by
  simp only [eulerFactor, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_pow, map_inv]

theorem unitsMap_val {n m : ℕ} (h : n ∣ m) (u : (ZMod m)ˣ) :
    ((ZMod.unitsMap h u : (ZMod n)ˣ) : ZMod n) = ZMod.castHom h (ZMod n) (u : ZMod m) :=
  rfl

/-- The arithmetic Frobenius is compatible with `(ℤ/m')ˣ → (ℤ/m)ˣ` when `m, m'` have the same
prime-to-`q` condition. -/
theorem unitsMap_frobUnit {m m' : ℕ} (h : m ∣ m') (q : ℕ)
    (hcop : Nat.Coprime q m' ↔ Nat.Coprime q m) :
    ZMod.unitsMap h (frobUnit m' q) = frobUnit m q := by
  by_cases hq : Nat.Coprime q m'
  · rw [frobUnit, frobUnit, dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true (hcop.mp hq))]
    apply Units.ext
    rw [unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
  · rw [frobUnit, frobUnit, dite_eq_right_of_eq_false (eq_false hq),
      dite_eq_right_of_eq_false (eq_false (mt hcop.mpr hq)), map_one]

section Constituent

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-! ### The weighted map with `ℤ₂` coefficients -/

/-- `s ↦ χ_x(s)[s̄] ∈ (ℤ/2^i)[Γ_n]`. -/
def primWeightHom (k i : ℕ) : (ZMod (primLevel fam x (k + 2)))ˣ →* GRing k i where
  toFun s := MonoidAlgebra.single (barMap (oddConductor fam x) (k + 2) s)
    (((primChar fam hN x (Nat.le_add_left 2 k) s : ℤˣ) : ℤ) : ZMod (2 ^ i))
  map_one' := by
    rw [map_one, map_one, Units.val_one, Int.cast_one, MonoidAlgebra.one_def]
  map_mul' s t := by
    rw [MonoidAlgebra.single_mul_single, map_mul, map_mul, Units.val_mul, Int.cast_mul]

/-- **The weighted map (K9) with `ℤ₂` coefficients**, `ℤ₂[(ℤ/d2^n)ˣ] → (ℤ/2^i)[Γ_n]`,
`[s] ↦ χ_x(s)[s̄]`. -/
def primWeightZ (k i : ℕ) :
    MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 2)))ˣ →+* GRing k i :=
  MonoidAlgebra.liftNCRingHom (coefLevel k i) (primWeightHom fam hN x k i) fun _ _ => Commute.all _ _

theorem primWeightZ_single (k i : ℕ) (s : (ZMod (primLevel fam x (k + 2)))ˣ) (a : ℤ_[2]) :
    primWeightZ fam hN x k i (MonoidAlgebra.single s a) =
      coefLevel k i a * primWeightHom fam hN x k i s :=
  MonoidAlgebra.liftNCRingHom_single _ _ _ _ _

/-- **The finite-level action of (E.1) is the action of the weighted image**: `weightedAct r`
(coefficients represented by `padicRep`) is the action of `primWeightZ r ∈ (ℤ/2^i)[Γ_n]`. -/
theorem weightedAct_eq (k i : ℕ) (r : MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 2)))ˣ)
    (y : contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1) :
    weightedAct E fam hN x k i r y = primGH1 E fam hN x k i (primWeightZ fam hN x k i r) y := by
  set h2 := natCast_two_pow_end E (primAction fam hN x k) i
  let F : (ZMod (primLevel fam x (k + 2)))ˣ → ℤ_[2] →
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
    fun s a => zmodRingHom (2 ^ i) h2 (PadicInt.toZModPow i a)
      (mulH1 E (primAction fam hN x k) i (primWeight fam hN x k (MonoidAlgebra.single s 1)) y)
  have hF0 : ∀ s, F s 0 = 0 := fun s => by simp [F]
  have hFadd : ∀ s a b, F s (a + b) = F s a + F s b := fun s a b => by
    simp only [F, map_add, LinearMap.add_apply]
  have key : weightedAct E fam hN x k i r y = r.coeff.sum F :=
    Finsupp.sum_congr fun s _ => padicRep_smul (primAction fam hN x k) i _ _
  rw [key]
  clear key
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs =>
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' hF0 hFadd, hr, hs, map_add, map_add,
      LinearMap.add_apply]
  | single s a =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (hF0 s), primWeightZ_single, map_mul,
      Module.End.mul_apply]
    simp only [F]
    rw [coefLevel, RingHom.comp_apply, gammaH1_algebraMap]
    congr 1
    change _ = gammaH1 E (primAction fam hN x k) i (primGamma k) (MonoidAlgebra.single _ _) y
    rw [gammaH1_single, weightedMap_single, one_mul,
      mulH1_single_int i (primAction fam hN x k)]
    rfl

/-! ### Compatibility of the weighted maps -/

theorem precRed_primWeightZ (k i : ℕ) :
    (precRed k i).comp (primWeightZ fam hN x k (i + 1)) = primWeightZ fam hN x k i := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) (fun s => ?_)
  · rw [RingHom.comp_apply, primWeightZ_single, primWeightZ_single, map_one, map_one, mul_one,
      mul_one]
    exact RingHom.congr_fun (precRed_coefLevel k i) a
  · rw [RingHom.comp_apply, primWeightZ_single, primWeightZ_single, map_one, map_one, one_mul,
      one_mul]
    change precRed k i (MonoidAlgebra.single _ _) = MonoidAlgebra.single _ _
    rw [precRed_single, map_intCast]

theorem primLevel_dvd_succ (k : ℕ) : primLevel fam x (k + 2) ∣ primLevel fam x (k + 1 + 2) :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))

/-- Restriction `ℤ₂[(ℤ/d2^{n+1})ˣ] → ℤ₂[(ℤ/d2^n)ˣ]`. -/
abbrev primRes (k : ℕ) :
    MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 1 + 2)))ˣ →+*
      MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 2)))ˣ :=
  MonoidAlgebra.mapDomainRingHom ℤ_[2] (ZMod.unitsMap (primLevel_dvd_succ fam x k))

theorem unitsRed_val (n : ℕ) (u : (ZMod (2 ^ (n + 1)))ˣ) :
    ((unitsRed n u : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) =
      ZMod.castHom (two_pow_dvd_succ n) (ZMod (2 ^ n)) (u : ZMod (2 ^ (n + 1))) :=
  rfl

theorem gammaRed_barMap (k : ℕ) (s : (ZMod (primLevel fam x (k + 1 + 2)))ˣ) :
    gammaRed (k + 2) (barMap (oddConductor fam x) (k + 1 + 2) s) =
      barMap (oddConductor fam x) (k + 2) (ZMod.unitsMap (primLevel_dvd_succ fam x k) s) := by
  simp only [barMap, MonoidHom.comp_apply, gammaRed_gammaProj]
  congr 1
  apply Units.ext
  rw [unitsRed_val, unitsMap_val, unitsMap_val, unitsMap_val, ← RingHom.comp_apply, ZMod.castHom_comp, ← RingHom.comp_apply, ZMod.castHom_comp]

theorem primChar_res (k : ℕ) (s : (ZMod (primLevel fam x (k + 1 + 2)))ˣ) :
    primChar fam hN x (Nat.le_add_left 2 (k + 1)) s =
      primChar fam hN x (Nat.le_add_left 2 k) (ZMod.unitsMap (primLevel_dvd_succ fam x k) s) := by
  obtain ⟨σ, rfl⟩ := cycS_surjective (primLevel_places fam hN x (k + 1 + 2))
    (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 1 + 2))) s
  rw [unitsMap_cycS (primLevel_dvd_succ fam x k)
    (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))), primChar_cycS, primChar_cycS]

theorem levRed_primWeightZ (k i : ℕ) :
    (levRed k i).comp (primWeightZ fam hN x (k + 1) i) =
      (primWeightZ fam hN x k i).comp (primRes fam x k) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) (fun s => ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, primWeightZ_single, map_one, mul_one]
    rw [show primRes fam x k (MonoidAlgebra.single 1 a) = MonoidAlgebra.single 1 a by simp,
      primWeightZ_single, map_one, mul_one]
    exact RingHom.congr_fun (levRed_coefLevel k i) a
  · rw [RingHom.comp_apply, RingHom.comp_apply, primWeightZ_single, map_one, one_mul]
    rw [show primRes fam x k (MonoidAlgebra.single s 1) =
        MonoidAlgebra.single (ZMod.unitsMap (primLevel_dvd_succ fam x k) s) 1 by simp,
      primWeightZ_single, map_one, one_mul]
    change levRed k i (MonoidAlgebra.single _ _) = MonoidAlgebra.single _ _
    rw [levRed_single, gammaRed_barMap, primChar_res fam hN x k s]

/-! ### The Euler product in `ℤ₂[[Γ]]` -/

variable (E) in
/-- `∏_{q ∣ F, q ∤ h(x)} P_q(q⁻¹σ_q⁻¹) ∈ ℤ₂[(ℤ/d2^n)ˣ]`, `n = k + 2`. -/
abbrev eulerProd (k : ℕ) : MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 2)))ˣ :=
  ∏ q ∈ unusedPrimes fam.support (fam.h x),
    eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit (primLevel fam x (k + 2)) q)

theorem coprime_primLevel_succ (k q : ℕ) :
    Nat.Coprime q (primLevel fam x (k + 1 + 2)) ↔ Nat.Coprime q (primLevel fam x (k + 2)) := by
  simp only [primLevel, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < k + 1 + 2),
    Nat.coprime_pow_right_iff (by omega : 0 < k + 2)]

theorem primRes_eulerProd (k : ℕ) :
    primRes fam x k (eulerProd E fam x (k + 1)) = eulerProd E fam x k := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [mapDomain_eulerFactor, unitsMap_frobUnit _ q (coprime_primLevel_succ fam x k q)]

variable (E) in
/-- **The Euler product `∏_{q ∈ unused} E_q(χ_x)` as an element of `ℤ₂[[Γ]]`.** -/
def eulerCGR : CGR :=
  ⟨fun k i => primWeightZ fam hN x k i (eulerProd E fam x k), fun k i =>
    ⟨RingHom.congr_fun (precRed_primWeightZ fam hN x k i) _, by
      rw [← RingHom.comp_apply, levRed_primWeightZ, RingHom.comp_apply, primRes_eulerProd]⟩⟩

theorem eulerCGR_apply (k i : ℕ) :
    (eulerCGR E fam hN x : ∀ k i, GRing k i) k i = primWeightZ fam hN x k i (eulerProd E fam x k) :=
  rfl

/-! ### (E.1) at the limit -/

variable (P : KatoRetainedPrint E N) {e : ℕ}

/-- **(E.1) at the inverse limit** ((K1) step 14; manuscript (E.1), tex 7085–7093): in the
`ℤ₂[[Γ]]`-module (hence `Λ`-module) `lim_{n,i} H¹(G_{ℚ,S}, ℤ[Γ_n](χ_xκ⁻¹) ⊗ E[2^i])`,
`eval_x(Z'_F) = (∏_{q ∣ F, q ∤ h(x)} E_q(χ_x)) · y_{2^∞}`. Same smoothing integers on both sides,
no group-order denominator. -/
theorem k1_e1_limit (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    evalLim fam hN x (ZF' E fam hN P he hv) = eulerCGR E fam hN x • yInf E fam hN x P he hv :=
  Subtype.ext <| funext fun k => funext fun i => by
    show (evalH1 E fam hN x k i).hom (ZFlev E fam hN P e k i) =
      primGH1 E fam hN x k i (primWeightZ fam hN x k i (eulerProd E fam x k))
        (yLev E fam hN x P e k i)
    rw [k1_e1_unused fam hN x P he hv k i, weightedAct_eq]

/-- (E.1) at the limit, read through the `Λ`-linear evaluation: for every `f ∈ Λ`,
`f · eval_x(Z'_F) = (∏ E_q(χ_x)) · (f · y_{2^∞})`. -/
theorem k1_e1_limit_smul (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (f : Lambda) :
    evalLimLambda fam hN x (f • ZF' E fam hN P he hv) =
      eulerCGR E fam hN x • (f • yInf E fam hN x P he hv) := by
  change evalLim fam hN x (lamCGR f • ZF' E fam hN P he hv) =
    eulerCGR E fam hN x • (lamCGR f • yInf E fam hN x P he hv)
  rw [map_smul, k1_e1_limit, smul_smul, smul_smul, mul_comm]

/-- **The identification `Λ = ℤ₂[[t]] ≅ ℤ₂[[Γ]]`** (`t ↦ [γ₀] - 1`, `γ₀` the class of `5`):
bijectivity of `lamCGR`. Remaining statement, not proved here. -/
def LambdaGammaIso : Prop := Function.Bijective lamCGR

/-- **(E.1) at the limit with the Euler element in `Λ`**, under `LambdaGammaIso`: there is a
unique `E_x ∈ Λ` mapping to `∏ E_q(χ_x)`, and `eval_x(Z'_F) = E_x · y_{2^∞}` as `Λ`-modules. -/
theorem k1_e1_limit_lambda (hiso : LambdaGammaIso) (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    ∃! Ex : Lambda, lamCGR Ex = eulerCGR E fam hN x ∧
      evalLimLambda fam hN x (ZF' E fam hN P he hv) = Ex • yInf E fam hN x P he hv := by
  obtain ⟨Ex, hEx⟩ := hiso.2 (eulerCGR E fam hN x)
  refine ⟨Ex, ⟨hEx, ?_⟩, fun μ hμ => hiso.1 (hμ.1.trans hEx.symm)⟩
  change evalLim fam hN x _ = lamCGR Ex • _
  rw [hEx, k1_e1_limit]

/-! ### The rational form: `ℚ ⊗_ℤ (lim)` -/

/-- `ℤ₂[[Γ]]` acting on `ℚ ⊗_ℤ M` through the second factor. -/
def ratAct (M : Type) [AddCommGroup M] [Module CGR M] : CGR →+* Module.End ℤ (ℚ ⊗[ℤ] M) where
  toFun r := LinearMap.lTensor ℚ (DistribSMul.toAddMonoidHom M r).toIntLinearMap
  map_one' := by
    have h : (DistribSMul.toAddMonoidHom M (1 : CGR)).toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun m => one_smul CGR m
    rw [h, LinearMap.lTensor_id]
    rfl
  map_mul' r s := by
    have h : (DistribSMul.toAddMonoidHom M (r * s)).toIntLinearMap =
        (DistribSMul.toAddMonoidHom M r).toIntLinearMap ∘ₗ
          (DistribSMul.toAddMonoidHom M s).toIntLinearMap :=
      LinearMap.ext fun m => mul_smul r s m
    rw [h, LinearMap.lTensor_comp]
    rfl
  map_zero' := by
    have h : (DistribSMul.toAddMonoidHom M (0 : CGR)).toIntLinearMap = 0 :=
      LinearMap.ext fun m => zero_smul CGR m
    rw [h, LinearMap.lTensor_zero]
    rfl
  map_add' r s := by
    have h : (DistribSMul.toAddMonoidHom M (r + s)).toIntLinearMap =
        (DistribSMul.toAddMonoidHom M r).toIntLinearMap +
          (DistribSMul.toAddMonoidHom M s).toIntLinearMap :=
      LinearMap.ext fun m => add_smul r s m
    rw [h, LinearMap.lTensor_add]
    rfl

theorem ratAct_tmul (M : Type) [AddCommGroup M] [Module CGR M] (r : CGR) (q : ℚ) (m : M) :
    ratAct M r (q ⊗ₜ m) = q ⊗ₜ (r • m) :=
  LinearMap.lTensor_tmul _ _ _ _

instance : Module CGR (RatLimH1 E fam hN) := Module.compHom _ (ratAct (LimH1 E fam hN))

/-- `ℚ ⊗_ℤ lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})` is a `Λ`-module. -/
instance : Module Lambda (RatLimH1 E fam hN) := Module.compHom _ lamCGR

variable (E) in
/-- Rational primitive classes: `ℚ ⊗_ℤ PrimLimH1`. -/
abbrev RatPrimLimH1 : Type := ℚ ⊗[ℤ] PrimLimH1 E fam hN x

instance : Module CGR (RatPrimLimH1 E fam hN x) := Module.compHom _ (ratAct (PrimLimH1 E fam hN x))

instance : Module Lambda (RatPrimLimH1 E fam hN x) := Module.compHom _ lamCGR

/-- Evaluation at `x` on rational classes, `ℚ ⊗ eval_x`. -/
def ratEval : RatLimH1 E fam hN →ₗ[ℤ] RatPrimLimH1 E fam hN x :=
  LinearMap.lTensor ℚ (evalLim fam hN x).toAddMonoidHom.toIntLinearMap

theorem ratEval_tmul (q : ℚ) (z : LimH1 E fam hN) :
    ratEval fam hN x (q ⊗ₜ[ℤ] z) = q ⊗ₜ[ℤ] evalLim fam hN x z :=
  rfl

theorem ratEval_ratAct (r : CGR) (w : RatLimH1 E fam hN) :
    ratEval fam hN x (ratAct _ r w) = ratAct _ r (ratEval fam hN x w) := by
  have h : ratEval fam hN x ∘ₗ ratAct (LimH1 E fam hN) r =
      ratAct (PrimLimH1 E fam hN x) r ∘ₗ ratEval fam hN x :=
    TensorProduct.ext' fun q z => congrArg (q ⊗ₜ[ℤ] ·) ((evalLim fam hN x).map_smul r z)
  exact LinearMap.congr_fun h w

theorem ratEval_smul (r : CGR) (w : RatLimH1 E fam hN) :
    ratEval fam hN x (r • w) = r • ratEval fam hN x w :=
  ratEval_ratAct fam hN x r w

/-- `ℚ ⊗ eval_x` is `Λ`-linear. -/
theorem ratEval_lambda_smul (f : Lambda) (w : RatLimH1 E fam hN) :
    ratEval fam hN x (f • w) = f • ratEval fam hN x w :=
  ratEval_smul fam hN x (lamCGR f) w

/-- **(E.1) for the rational retained class** `Z_F = 2^{-cE} ⊗ Z'_F ∈ ℚ ⊗_ℤ lim H¹`:
`(ℚ ⊗ eval_x)(Z_F) = (∏ E_q(χ_x)) · (2^{-cE} ⊗ y_{2^∞})`. -/
theorem k1_e1_rat (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    ratEval fam hN x (ZF E fam hN P he hv) =
      eulerCGR E fam hN x • (((2 : ℚ) ^ P.cE)⁻¹ ⊗ₜ[ℤ] yInf E fam hN x P he hv) := by
  change LinearMap.lTensor ℚ _ (((2 : ℚ) ^ P.cE)⁻¹ ⊗ₜ[ℤ] ZF' E fam hN P he hv) =
    ratAct _ (eulerCGR E fam hN x) _
  rw [LinearMap.lTensor_tmul, ratAct_tmul]
  change _ ⊗ₜ evalLim fam hN x (ZF' E fam hN P he hv) = _
  rw [k1_e1_limit]

end Constituent

end ZInQ.Manuscript.AppEK1
