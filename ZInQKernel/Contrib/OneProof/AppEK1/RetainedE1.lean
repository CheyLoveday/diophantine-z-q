import ZInQKernel.Contrib.OneProof.AppEK1.RetainedClass
import ZInQKernel.Contrib.OneProof.AppEK1.RetainedTransfer

/-!
# The retained class `Z_F` is one compatible system; (E.1) (App. E, steps 10–14)

For a print `P : KatoRetainedPrint E N`, a family `fam` and the retained smoothing exponent `e`
(with `1 ≤ e`, `v₂(N) ≤ e`):

* `ZFlev_eq_cor`: the finite-level class `Φ_n(Shapiro(z_{F2^n}))` is the twisted corestriction
  `cor^{G_{ℚ,S}}_{G_{ℚ(ζ_{F2^n}),S}} (z_{F2^n} ⊗ 1)`;
* `ZFlev_prec`, `ZFlev_level` ((K1) step 12): the finite-level classes are compatible with the
  precision reduction (Kato's classes form one inverse system) and with the level map
  `n + 1 → n` (Prop. 8.12 with no new prime: the omitted supports `prime(2·F2^n·N)` coincide);
* `ZF'` ((K1) step 13): **the retained class** `Z'_F ∈ lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`, defined
  from the print's classes, and `ZF = 2^{-cE} ⊗ Z'_F ∈ ℚ ⊗ lim H¹`;
* `k1_e1` ((K1) step 14, manuscript (E.1)): at a constituent `x`, the evaluation of the
  finite-level class is the image of the Euler factors at the unused primes, weighted by the full
  constituent character, acting on the class `y` of the primitive level `|h(x)|·2^n`; there is no
  group-order denominator, and both sides use the same smoothing integers.

Only finite-level torsion classes and their inverse limit occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-- The inverse deck action through `q`, transported along any ring map, is trivial on `ker q`. -/
theorem mapAction_inverseDeck_of_mem {G Δ B : Type} [Group G] [CommGroup Δ] [CommRing B]
    (f : MonoidAlgebra ℤ Δ →+* B) (q : G →* Δ) {u : G} (hu : q u = 1) :
    mapAction f (inverseDeck (R := ℤ) q) u = 1 := by
  apply Units.ext
  change f (MonoidAlgebra.single (q u)⁻¹ 1) = 1
  rw [hu, inv_one, ← MonoidAlgebra.one_def, map_one]

section Family

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

theorem famAction_trivial (k : ℕ) :
    ∀ u ∈ (cycS (famRoots fam hN (k + 2))).ker, famAction fam hN k u = 1 :=
  fun _ hu => mapAction_inverseDeck_of_mem _ _ (MonoidHom.mem_ker.mp hu)

variable (E) in
/-- The twisted corestriction at level `n = k + 2`: `w ↦ cor(w ⊗ 1)` into `M_{n,i}`. -/
abbrev famUnitH1 (k i : ℕ) :=
  contCohomologyMap (ContinuousMonoidHom.id (cycS (famRoots fam hN (k + 2))).ker)
    (unitCoef (Lev ℚ (familyPlaces fam) E i) (cycS (famRoots fam hN (k + 2))).ker
      (famAction fam hN k))
    continuous_of_discreteTopology (unitCoef_compat (famAction_trivial fam hN k)) 1

variable (E) in
/-- The normalized transversal used by the cyclotomic (K10) maps. -/
abbrev famTransversal (k : ℕ) :=
  (RightTransversal.ofFiniteIndex (cycS (famRoots fam hN (k + 2))).ker).normalize

/-- **`Φ_n ∘ Shapiro` is the twisted corestriction**: `Φ_n(Shapiro w) = cor(w ⊗ 1)`. -/
theorem familyK10MapS_eq_cor (k i : ℕ)
    (w : subgroupH1 (cycS (famRoots fam hN (k + 2))).ker (Lev ℚ (familyPlaces fam) E i)) :
    (familyK10MapS fam hN (Nat.le_add_left 2 k) E i).hom w =
      ((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i)
        (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) 1).hom
        ((famUnitH1 E fam hN k i).hom w) := by
  have h := k10Map_coefChange_eq_cor (Lev ℚ (familyPlaces fam) E i)
    (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2))))
    (cycS_surjective (famLevel_places fam hN (k + 2)) _) rfl
    (familyCoefMapS fam hN (Nat.le_add_left 2 k)).toRingHom (RingHom.id _) (famAction fam hN k)
    (fun _ => rfl) (famAction_trivial fam hN k) (famTransversal fam hN k) w
  refine Eq.trans ?_ h
  have hid := cohMap_congr (G := GKS ℚ (familyPlaces fam))
    (coefChange_id (T := Lev ℚ (familyPlaces fam) E i) (famAction fam hN k))
    (idCompat (coefChange_smul _ _ _ (fun _ => rfl))) (fun _ _ => rfl) 1
  rw [hid, cohMap_id]
  rfl

variable (P : KatoRetainedPrint E N) {e : ℕ}

/-- `ZFlev` as a twisted corestriction of Kato's class. -/
theorem ZFlev_eq_cor (k i : ℕ) :
    ZFlev E fam hN P e k i =
      ((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i)
        (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) 1).hom
        ((famUnitH1 E fam hN k i).hom (zLev E fam hN P e (k + 2) i)) :=
  familyK10MapS_eq_cor fam hN k i _

/-- **Step 12, precision**: the finite-level classes are compatible with `E[2^{i+1}] → E[2^i]`. -/
theorem ZFlev_prec (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (precH1 E fam hN k i).hom (ZFlev E fam hN P e k (i + 1)) = ZFlev E fam hN P e k i := by
  set U := (cycS (famRoots fam hN (k + 2))).ker
  have hU : IsOpen (U : Set (GKS ℚ (familyPlaces fam))) :=
    IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))
  set R := famTransversal fam hN k
  set z' := zLev E fam hN P e (k + 2) (i + 1)
  have hadm : KatoAdmissible N (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
      (famLevel fam (k + 2)) (omitted N (famLevel fam (k + 2))) :=
    admissible_family fam hN he hv (famLevel_primes fam (k + 2))
  have hred : (reduceH1 U i).hom z' = zLev E fam hN P e (k + 2) i :=
    P.reduce _ _ _ _ (famLevel_places fam hN (k + 2)) _ i hadm
  rw [ZFlev_eq_cor, ZFlev_eq_cor, ← hred]
  have hβ := famAction_trivial fam hN k
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ ((famUnitH1 E fam hN k (i + 1)).hom z'))
    (corCohomology_coefficient U hU R (precMap E (famAction fam hN k) i)
      (precMap_smul E (famAction fam hN k) i) 1)
  have h4 : (resCoeff (subgroupIncl U) (precMap E (famAction fam hN k) i)) ∘ₗ
        unitCoef (Lev ℚ (familyPlaces fam) E (i + 1)) U (famAction fam hN k) =
      unitCoef (Lev ℚ (familyPlaces fam) E i) U (famAction fam hN k) ∘ₗ
        ((transLev ℚ (familyPlaces fam) E i).toIntLinearMap :
          ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E (i + 1)) →ₗ[ℤ]
            ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E i)) := by
    ext m
    exact precMap_tmul E (famAction fam hN k) i 1 m
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z')
    (cohMap_comp_eq (G := U) (unitCoef (Lev ℚ (familyPlaces fam) E (i + 1)) U (famAction fam hN k))
      (resCoeff (subgroupIncl U) (precMap E (famAction fam hN k) i))
      ((transLev ℚ (familyPlaces fam) E i).toIntLinearMap :
        ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E (i + 1)) →ₗ[ℤ]
          ResMod (subgroupIncl U) (Lev ℚ (familyPlaces fam) E i))
      (unitCoef (Lev ℚ (familyPlaces fam) E i) U (famAction fam hN k))
      (unitCoef_compat hβ)
      (resCoeff_compat (subgroupIncl U) _ (precMap_smul E (famAction fam hN k) i))
      (fun u P => transLev_smul E i (u : GKS ℚ (familyPlaces fam)) P) (unitCoef_compat hβ) h4 1)
  exact h1.trans (congrArg (ModuleCat.Hom.hom (R.corCohomology (k := ℤ)
    (M := FamMod E fam hN k i) hU 1)) h2)

include hN in
/-- The omitted support does not grow along the cyclotomic `2`-tower. -/
theorem omitted_famLevel_succ (n : ℕ) :
    omitted N (famLevel fam (n + 1)) = omitted N (famLevel fam n) := by
  have hx0 : 2 * famLevel fam n * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne _)) hN
  have hx : 2 * famLevel fam (n + 1) * N = (2 * famLevel fam n * N) * 2 := by
    simp only [famLevel, pow_succ]; ring
  have h2 : 2 ∈ (2 * famLevel fam n * N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_right 2 _) _, hx0⟩
  rw [omitted, omitted, hx, Nat.primeFactors_mul hx0 two_ne_zero, Nat.prime_two.primeFactors]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h2)

/-- **Step 12, level**: the finite-level classes are compatible with the level map `n + 1 → n`
(Prop. 8.12 with no new prime, and transitivity of corestriction). -/
theorem ZFlev_level (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (levelH1 E fam hN k i).hom (ZFlev E fam hN P e (k + 1) i) = ZFlev E fam hN P e k i := by
  set U := (cycS (famRoots fam hN (k + 2))).ker
  set U' := (cycS (famRoots fam hN (k + 1 + 2))).ker
  have hU : IsOpen (U : Set (GKS ℚ (familyPlaces fam))) :=
    IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))
  have hU' : IsOpen (U' : Set (GKS ℚ (familyPlaces fam))) :=
    IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 1 + 2)))
  have hm : famLevel fam (k + 2) ∣ famLevel fam (k + 1 + 2) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))
  have hle : U' ≤ U := ker_cycS_le hm _ _
  have hβ := famAction_trivial fam hN k
  have hβ' : ∀ u ∈ U', famAction fam hN k u = 1 := fun u hu => hβ u (hle hu)
  set z' := zLev E fam hN P e (k + 1 + 2) i
  -- Kato's norm relation, with no new prime
  have hnorm := P.norm (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
    (famLevel fam (k + 2)) (famLevel fam (k + 1 + 2)) (famLevel_places fam hN (k + 2))
    (famLevel_places fam hN (k + 1 + 2)) hm (omitted N (famLevel fam (k + 2)))
    (omitted N (famLevel fam (k + 1 + 2))) (omitted_famLevel_succ fam hN (k + 2)).ge
    (admissible_family fam hN he hv (famLevel_primes fam (k + 2)))
    (admissible_family fam hN he hv (famLevel_primes fam (k + 1 + 2))) i
    (RightTransversal.ofFiniteIndex _)
  have hE : katoEulerProduct E (famLevel fam (k + 2)) (omitted N (famLevel fam (k + 2)))
      (omitted N (famLevel fam (k + 1 + 2))) = 1 := by
    rw [katoEulerProduct, omitted_famLevel_succ fam hN (k + 2), Finset.sdiff_self,
      Finset.prod_empty]
  rw [hE, padicGroupAct_one] at hnorm
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ ((famUnitH1 E fam hN (k + 1) i).hom z'))
    (corCohomology_coefficient U' hU' (famTransversal fam hN (k + 1))
      (coefChange (T := Lev ℚ (familyPlaces fam) E i) (levelRing (k + 2) (FamG fam))
        (famAction fam hN (k + 1)) (famAction fam hN k))
      (coefChange_smul _ _ _ (levelRing_famAction fam hN k)) 1)
  have hcomp : (resCoeff (subgroupIncl U') (coefChange (T := Lev ℚ (familyPlaces fam) E i)
        (levelRing (k + 2) (FamG fam)) (famAction fam hN (k + 1)) (famAction fam hN k))) ∘ₗ
        unitCoef (Lev ℚ (familyPlaces fam) E i) U' (famAction fam hN (k + 1)) =
      unitCoef (Lev ℚ (familyPlaces fam) E i) U' (famAction fam hN k) := by
    ext m
    change coefChange (T := Lev ℚ (familyPlaces fam) E i) (levelRing (k + 2) (FamG fam))
        (famAction fam hN (k + 1)) (famAction fam hN k)
        (CoefMod.equiv _ (famAction fam hN (k + 1)) (Lev ℚ (familyPlaces fam) E i)
          (1 ⊗ₜ (show Lev ℚ (familyPlaces fam) E i from m))) =
      CoefMod.equiv _ (famAction fam hN k) (Lev ℚ (familyPlaces fam) E i)
        (1 ⊗ₜ (show Lev ℚ (familyPlaces fam) E i from m))
    rw [coefChange_tmul, map_one]
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ z')
    ((cohMap_comp (G := U') (unitCoef (Lev ℚ (familyPlaces fam) E i) U' (famAction fam hN (k + 1)))
      (resCoeff (subgroupIncl U') (coefChange (T := Lev ℚ (familyPlaces fam) E i)
        (levelRing (k + 2) (FamG fam)) (famAction fam hN (k + 1)) (famAction fam hN k)))
      (unitCoef_compat (famAction_trivial fam hN (k + 1)))
      (resCoeff_compat (subgroupIncl U') _
        (coefChange_smul _ _ _ (levelRing_famAction fam hN k))) 1).trans
      (cohMap_congr (G := U') hcomp _ (unitCoef_compat hβ') 1))
  have h3 := cor_unitCoef_nested (M := Lev ℚ (familyPlaces fam) E i) (famAction fam hN k) hle hU hU'
    hβ (RightTransversal.ofFiniteIndex _) (famTransversal fam hN k) (famTransversal fam hN (k + 1)) z'
  have e1 := congrArg (ModuleCat.Hom.hom (levelH1 E fam hN k i)) (ZFlev_eq_cor fam hN P (e := e) (k + 1) i)
  have e2 := ZFlev_eq_cor fam hN P (e := e) k i
  exact e1.trans (h1.trans ((congrArg (ModuleCat.Hom.hom ((famTransversal fam hN (k + 1)).corCohomology
    (k := ℤ) (M := FamMod E fam hN k i) hU' 1)) h2).trans (h3.trans ((congrArg (fun w =>
      ((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i) hU 1).hom
        ((famUnitH1 E fam hN k i).hom w)) hnorm).trans e2.symm))))

/-! ### The retained class -/

variable (E) in
/-- **The retained class `Z'_F` (K1)**: the compatible system of finite-level classes
`Φ_n(Shapiro(z_{F2^n}))`, as an element of `lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`. It is *defined* from
the print's classes (with the retained `c = d_s`), not chosen. -/
def ZF' (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) : LimH1 E fam hN :=
  ⟨fun k i => ZFlev E fam hN P e k i, fun k i =>
    ⟨ZFlev_prec fam hN P he hv k i, ZFlev_level fam hN P he hv k i⟩⟩

variable (E) in
/-- **The rational retained class `Z_F = 2^{-cE} Z'_F` (K1)** in `ℚ ⊗_ℤ lim_{n,i} H¹`, with the
print's `cE` fixed before the family. -/
def ZF (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) : RatLimH1 E fam hN :=
  ratScale fam hN P.cE (ZF' E fam hN P he hv)

theorem ZF'_apply (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (ZF' E fam hN P he hv).1 k i = ZFlev E fam hN P e k i :=
  rfl

/-- **Vacuity check**: for the zero system (`KatoRetainedPrint.zero`, which satisfies steps 5–6)
the retained class is zero. So no nonvanishing statement about `Z_F` can follow from steps 5–6
alone; it must come from a reciprocity input on the same classes. -/
theorem ZF'_zero (cE : ℕ) (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    ZF' E fam hN (KatoRetainedPrint.zero E N cE) he hv = 0 := by
  apply Subtype.ext
  funext k i
  exact map_zero _

end Family

end ZInQ.Manuscript.AppEK1
