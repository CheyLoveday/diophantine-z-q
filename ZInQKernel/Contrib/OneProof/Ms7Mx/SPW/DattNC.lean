import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.DattContr
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPDatU
import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainMu
import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace

/-!
# S2-datT: the moving-place `datT` at the no-chain frame

Manuscript `diophantine_zq.tex`, tex 3763–3766, 3686–3692: at a moving place `v ∣ r_s` (`r_s` split,
residue degree `1`, good reduction), the Frobenius contraction (`Datt.frobContractionC`) with
Cayley–Hamilton `φ² − c_φ a_r φ + c_φ² r = 0` on the dual module (from the Frobenius
characteristic polynomial on `T₂E`, D4's `act_charpoly_of_isArithFrobeniusLift`), whose constant
lifts to `d ∈ Λ` with central value `r (1 − ε a_r + r)²`, of `2`-adic order `≤ 2 cE` by the trace
bounds.

* `Datt.torsS_charpoly`, `Datt.famMD_charpoly_of`, `Datt.tate_charpoly` (PROVED);
* `Datt.liftU` (definition) and its stage image / central value (PROVED);
* `Datt.two_adic_split` (PROVED);
* `Datt.movingT` (definition): the `LocPlaceT` datum at a moving place;
* **`Datt.datT`** (definition): `∀ s' v, v.1 ∉ placesTwoN → LocPlaceT N b s' v`, `b = max 2 (2 cE)`;
  **`Datt.datTB`** (definition): the bundled `Σ b, …`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv stageIdeal stageMap)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion TateS projLev projLev_surjective projLev_smul)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQKernel.OneProof.R16.MovingTraceDet (act)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

namespace Datt

/-! ### Cayley–Hamilton on the torsion and on the dual module -/

/-- **Cayley–Hamilton on `E[2^n]`** from Cayley–Hamilton on the Tate module. PROVED. -/
theorem torsS_charpoly {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    {W : WeierstrassCurve K} [W.IsElliptic] [HasFullTwoTorsion K S W] (g : GKS K S) (a r : ℤ)
    (n : ℕ) (hT : ∀ P : TateS K S W,
      act S W g (act S W g P) - (a : ℤ_[2]) • act S W g P + (r : ℤ_[2]) • P = 0)
    (t : TorsS K S W ((2 ^ n : ℕ) : ℤ)) : g • g • t - a • g • t + r • t = 0 := by
  obtain ⟨P, rfl⟩ := projLev_surjective (K := K) (S := S) (W := W) n t
  have h := congrArg (projLev (K := K) (S := S) (W := W) n) (hT P)
  rw [map_add, map_sub, map_zero, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul,
    map_zsmul] at h
  have e : ∀ y : TateS K S W, act S W g y = g • y := fun _ => rfl
  simp only [e, projLev_smul] at h
  exact h

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)
  {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}

/-- **Cayley–Hamilton for `φ` on the dual module with integer trace `a` and norm `r`**, from
Cayley–Hamilton on `T₂E`. PROVED. -/
theorem famMD_charpoly_of (φ : Gloc C.K v.1) (a r : ℤ)
    (hT : ∀ P : TateS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K),
      act _ _ (OP.gφ N φ) (act _ _ (OP.gφ N φ) P) - (a : ℤ_[2]) • act _ _ (OP.gφ N φ) P +
        (r : ℤ_[2]) • P = 0)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    φ • φ • m - (stageEquiv (s' + 1)).symm
        ((alphaD N (s' + 1) (s' + 1) (OP.gφ N φ) : Acoef (s' + 1)) * (a : Acoef (s' + 1))) • φ • m +
      (stageEquiv (s' + 1)).symm
        ((alphaD N (s' + 1) (s' + 1) (OP.gφ N φ) : Acoef (s' + 1)) ^ 2 * (r : Acoef (s' + 1))) •
        m = 0 := by
  rw [OP.famMD_scalar_eq, OP.famMD_scalar_eq, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]
  exact OP.coefMod_charpoly (Acoef (s' + 1)) (alphaD N (s' + 1) (s' + 1))
    (TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ))
    (OP.gφ N φ) a r (torsS_charpoly (OP.gφ N φ) a r (s' + 1) hT) m

/-- **Cayley–Hamilton on `T₂E` for an arithmetic Frobenius lift** at a place of residue degree `1`
over an odd prime of good reduction (D4's `act_charpoly_of_isArithFrobeniusLift`). PROVED. -/
theorem tate_charpoly {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r)
    (hN : Ideal.absNorm v.1.asIdeal = r) (φ : Gloc C.K v.1)
    (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) φ)
    (P : TateS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K)) :
    act _ _ (OP.gφ N φ) (act _ _ (OP.gφ N φ) P) -
        (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) • act _ _ (OP.gφ N φ) P +
      (((r : ℤ) : ℤ) : ℤ_[2]) • P = 0 := by
  have h := ZInQ.Contrib.OneProof.Ms3StageInverseChain.act_charpoly_of_isArithFrobeniusLift
    (C := C) (S := N.S₀ (s' + 1)) (fun n => HasFullTwoTorsion.full n) v hr hr2 hgood hN φ hφ P
  simp only [OP.gφ, ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply]
  rw [Int.cast_natCast]
  exact h

/-! ### Λ-lifts -/

/-- `ε (1 + X)^e` as a unit of `Λ`. Definition. -/
def liftU (ε : ℤˣ) (e : ℕ) : Lambdaˣ :=
  Units.map (Int.castRingHom Lambda).toMonoidHom ε * ZInQ.Manuscript.RC.Wiring.onePlusT ^ e

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage image of `liftU ε e` is `ε (1 + t)^e`. PROVED. -/
theorem stageMap_liftU (s : ℕ) (ε : ℤˣ) (e : ℕ) :
    stageMap s (liftU ε e : Lambda) =
      ((intUnitsTo (Acoef s) ε : (Acoef s)ˣ) : Acoef s) * (onePlusT s : Acoef s) ^ e := by
  rw [liftU, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  congr 1
  · simp [intUnitsTo]
  · congr 1
    rw [OP.onePlusT_coe, ZInQ.Manuscript.RC.Wiring.onePlusT, IsUnit.unit_spec, map_add, map_one,
      OP.stageMap_X]

omit [(Ecurve ℓ).IsElliptic] in
/-- The central value of `(liftU ε e)⁻¹` is `ε`. PROVED. -/
theorem constantCoeff_liftU_inv (ε : ℤˣ) (e : ℕ) :
    PowerSeries.constantCoeff (((liftU ε e)⁻¹ : Lambdaˣ) : Lambda) = ((ε : ℤ) : ℤ_[2]) := by
  have h1 : PowerSeries.constantCoeff ((liftU ε e : Lambdaˣ) : Lambda) = ((ε : ℤ) : ℤ_[2]) := by
    rw [liftU, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
      ZInQ.Manuscript.RC.Wiring.onePlusT, IsUnit.unit_spec, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow, mul_one]
    simp
  have h2 := congrArg PowerSeries.constantCoeff (Units.mul_inv (liftU ε e))
  rw [map_mul, map_one, h1] at h2
  rcases Int.units_eq_one_or ε with hε | hε
  · rw [hε] at h2 ⊢
    push_cast at h2 ⊢
    linear_combination h2
  · rw [hε] at h2 ⊢
    push_cast at h2 ⊢
    linear_combination (-1 : ℤ_[2]) * h2

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α^{-1}(g)` is the stage image of `(liftU ε e)⁻¹`**, `ε = χ_{h_x}(g)`, `e = ψ_s(g)`. PROVED. -/
theorem alphaD_eq_stageMap (s : ℕ) (g : GKS C.K (N.S₀ s)) :
    (alphaD N s s g : Acoef s) = stageMap s
      (((liftU (quadChar (N.sh s) (N.hs s) (N.hs0 s) g)
        (Multiplicative.toAdd (N.ξ s g)).val)⁻¹ : Lambdaˣ) : Lambda) := by
  have hU : Units.map (stageMap s).toMonoidHom (liftU (quadChar (N.sh s) (N.hs s) (N.hs0 s) g)
      (Multiplicative.toAdd (N.ξ s g)).val) =
      intUnitsTo (Acoef s) (quadChar (N.sh s) (N.hs s) (N.hs0 s) g) * expU s (N.ξ s g) := by
    ext
    show stageMap s (liftU _ _ : Lambda) = _
    rw [stageMap_liftU, Units.val_mul]
    rfl
  rw [OP.alphaD_eq, ← hU, ← map_inv, Units.coe_map]
  rfl

/-! ### The `2`-adic split of a bounded integer -/

/-- **An integer not divisible by `2^{c+1}` is `2^j u` in `ℤ₂` with `j ≤ c`, `u` a unit.**
PROVED. -/
theorem two_adic_split (m : ℤ) (c : ℕ) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) :
    ∃ j ≤ c, ∃ u : ℤ_[2]ˣ, (m : ℤ_[2]) = 2 ^ j * ↑u := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero _)
  obtain ⟨e, k, hk, hmk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm0) 2
    (by norm_num)
  have hec : e ≤ c := by
    by_contra hce
    apply hm
    have h1 : (2 : ℤ) ^ (c + 1) ∣ (m.natAbs : ℤ) := by
      rw [hmk]
      push_cast
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    exact (Int.dvd_natAbs).mp (by exact_mod_cast h1)
  have hku : IsUnit ((k : ℤ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hk ?_)
    have h := (PadicInt.norm_int_lt_one_iff_dvd (k : ℤ)).mp hlt
    exact_mod_cast h
  refine ⟨e, hec, ?_⟩
  rcases Int.natAbs_eq m with hma | hma
  · refine ⟨hku.unit, ?_⟩
    rw [hma, hmk, IsUnit.unit_spec]
    push_cast
    ring
  · refine ⟨-hku.unit, ?_⟩
    rw [hma, hmk, Units.val_neg, IsUnit.unit_spec]
    push_cast
    ring

/-! ### The moving datum -/

/-- The `2`-adic order `j` of `two_adic_split`. Definition. -/
def jOf (m : ℤ) (c : ℕ) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) : ℕ :=
  Classical.choose (two_adic_split m c hm)

/-- The unit `u` of `two_adic_split`. Definition. -/
def uOf (m : ℤ) (c : ℕ) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) : ℤ_[2]ˣ :=
  Classical.choose (Classical.choose_spec (two_adic_split m c hm)).2

theorem jOf_le (m : ℤ) (c : ℕ) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) : jOf m c hm ≤ c :=
  (Classical.choose_spec (two_adic_split m c hm)).1

theorem eq_jOf (m : ℤ) (c : ℕ) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) :
    (m : ℤ_[2]) = 2 ^ jOf m c hm * ↑(uOf m c hm) :=
  Classical.choose_spec (Classical.choose_spec (two_adic_split m c hm)).2

/-- `f ((S² − S t + n)(1 − t + n))` for a ring hom. PROVED. -/
theorem map_dform {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (S t n : A) :
    f ((S ^ 2 - S * t + n) * (1 - t + n)) = (f S ^ 2 - f S * f t + f n) * (1 - f t + f n) := by
  simp only [map_mul, map_sub, map_add, map_pow, map_one]

/-- The trace scalar `t = α^{-1}(φ) a`. Definition. -/
abbrev tS (φ : Gloc C.K v.1) (a : ℤ) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm
    ((alphaD N (s' + 1) (s' + 1) (OP.gφ N φ) : Acoef (s' + 1)) * (a : Acoef (s' + 1)))

/-- The norm scalar `n = α^{-1}(φ)² r`. Definition. -/
abbrev nS (φ : Gloc C.K v.1) (r : ℤ) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm
    ((alphaD N (s' + 1) (s' + 1) (OP.gφ N φ) : Acoef (s' + 1)) ^ 2 * (r : Acoef (s' + 1)))

/-- The unit `(liftU ε e)⁻¹` lifting `α^{-1}(φ)`. Definition. -/
abbrev Lφ (φ : Gloc C.K v.1) : Lambda :=
  (((liftU (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (OP.gφ N φ))
    (Multiplicative.toAdd (N.ξ (s' + 1) (OP.gφ N φ))).val)⁻¹ : Lambdaˣ) : Lambda)

omit [(Ecurve ℓ).IsElliptic] in
theorem mk_Lφ_mul (φ : Gloc C.K v.1) (a : ℤ) :
    Ideal.Quotient.mk (stageIdeal (s' + 1)) (Lφ N φ * a) = tS N φ a := by
  apply (stageEquiv (s' + 1)).injective
  rw [ZInQ.Manuscript.RC.Limits.stageEquiv_mk, RingEquiv.apply_symm_apply, map_mul, map_intCast,
    ← alphaD_eq_stageMap]

omit [(Ecurve ℓ).IsElliptic] in
theorem mk_Lφ_sq_mul (φ : Gloc C.K v.1) (r : ℤ) :
    Ideal.Quotient.mk (stageIdeal (s' + 1)) (Lφ N φ ^ 2 * r) = nS N φ r := by
  apply (stageEquiv (s' + 1)).injective
  rw [ZInQ.Manuscript.RC.Limits.stageEquiv_mk, RingEquiv.apply_symm_apply, map_mul, map_pow,
    map_intCast, ← alphaD_eq_stageMap]

/-- The Λ-lift `d = (S_Λ² − S_Λ t_Λ + n_Λ)(1 − t_Λ + n_Λ)`. Definition. -/
abbrev dLift (φ : Gloc C.K v.1) (q : ℕ) (w : Lambda) (a r : ℤ) : Lambda :=
  ((∑ i ∈ Finset.range q, (1 + PowerSeries.X * w) ^ i) ^ 2 -
      (∑ i ∈ Finset.range q, (1 + PowerSeries.X * w) ^ i) * (Lφ N φ * a) + Lφ N φ ^ 2 * r) *
    (1 - Lφ N φ * a + Lφ N φ ^ 2 * r)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The central value of `d`**: `q (q − ε a + r)(1 − ε a + r)`-type, `= r (1 − ε a + r)²` at
`q = r`. PROVED. -/
theorem constantCoeff_dLift (φ : Gloc C.K v.1) (w : Lambda) (a : ℤ) (r : ℕ) :
    PowerSeries.constantCoeff (dLift N φ r w a r) =
      (r : ℤ_[2]) * ((1 - ((quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
        (OP.gφ N φ) : ℤˣ) : ℤ) * a + r : ℤ) : ℤ_[2]) ^ 2 := by
  have hL := constantCoeff_liftU_inv (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
    (OP.gφ N φ)) (Multiplicative.toAdd (N.ξ (s' + 1) (OP.gφ N φ))).val
  have hS : PowerSeries.constantCoeff (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i :
      Lambda) = (r : ℤ_[2]) := by
    rw [map_sum]
    simp
  simp only [dLift, Lφ, map_mul, map_sub, map_add, map_pow, map_one, map_intCast, hS, hL]
  rcases Int.units_eq_one_or (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
    (OP.gφ N φ)) with hε | hε <;> rw [hε] <;> push_cast <;> ring

/-- **The `LocPlaceT` datum at a moving place** (tex 3763–3766, 3686–3692). Definition. -/
def movingT (M : MovingData N s' v) (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) M.φ)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r)
    (hN : Ideal.absNorm v.1.asIdeal = r) (hq : M.q = r) (w : Lambda)
    (hcX : M.c - 1 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (PowerSeries.X * w))
    {cE : ℕ} (hTB : ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE r) :
    LocPlaceT N (max 2 (2 * cE)) s' v :=
  have hm : ¬ (2 : ℤ) ^ (cE + 1) ∣
      (1 - ((quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (OP.gφ N M.φ) : ℤˣ) : ℤ) *
        (Ecurve ℓ).LFunction r + r) := by
    rcases Int.units_eq_one_or (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (OP.gφ N M.φ)) with hε | hε
    · rw [hε, Units.val_one, one_mul]
      exact hTB.2.2.2
    · rw [hε, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]
      exact hTB.2.2.1
  { δ := ((∑ i ∈ Finset.range M.q, M.c ^ i) ^ 2 -
        (∑ i ∈ Finset.range M.q, M.c ^ i) * tS N M.φ ((Ecurve ℓ).LFunction r) +
          nS N M.φ (r : ℤ)) * (1 - tS N M.φ ((Ecurve ℓ).LFunction r) + nS N M.φ (r : ℤ))
    LC := frobContractionC M.φ M.σ M.I M.P M.q M.hgen M.hI M.hrel M.hP M.c M.hc
      (tS N M.φ ((Ecurve ℓ).LFunction r)) (nS N M.φ (r : ℤ))
      (famMD_charpoly_of N M.φ _ _ (tate_charpoly N hr hr2 hgood hN M.φ hφ))
    d := dLift N M.φ r w ((Ecurve ℓ).LFunction r) r
    hd := by
      have hc : Ideal.Quotient.mk (stageIdeal (s' + 1)) (1 + PowerSeries.X * w) = M.c := by
        rw [map_add, map_one, ← hcX, add_sub_cancel]
      have hS : Ideal.Quotient.mk (stageIdeal (s' + 1))
          (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) =
            ∑ i ∈ Finset.range M.q, M.c ^ i := by
        rw [map_sum, hq]
        simp only [map_pow, hc]
      rw [dLift, map_dform, hS, mk_Lφ_mul, mk_Lφ_sq_mul]
    k := 2 * jOf _ cE hm
    hk := by
      have := jOf_le _ cE hm
      omega
    u := (ZInQ.Manuscript.RC.Wiring.isUnit_natCast_zTwo (hr.odd_of_ne_two hr2)).unit *
      uOf _ cE hm ^ 2
    hcc := by
      rw [constantCoeff_dLift, eq_jOf _ cE hm, Units.val_mul, IsUnit.unit_spec,
        Units.val_pow_eq_pow_val]
      ring }

/-! ### `datT` -/

section Dat

open TauCeti ValuativeRel

/-- At a moving place, `dat`'s datum comes from an Iwasawa triple: `φ` is an arithmetic Frobenius
lift, `q = |k_v|`, and `v` is not active. PROVED. -/
theorem dat_inr_spec (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (h2N : v.1 ∉ placesTwoN C.K ℓ) {M : MovingData N s' v} (h : OP.dat I s' v h2N = Sum.inr M) :
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) M.φ ∧
      M.q = Nat.card 𝓀[v.1.adicCompletion C.K] ∧ ¬ OP.IsActive (N := N) v := by
  unfold OP.dat at h
  split_ifs at h with hA
  obtain rfl := Sum.inr_injective h
  exact ⟨(OP.exists_triple I v h2N).choose_spec.choose_spec.choose_spec.frob, rfl, hA⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **At a moving place, `|𝓞/v| = r_s`** (the moving prime splits, residue degree `1`).
PROVED. -/
theorem card_moving (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (hr : (Ψ.r (s' + 1)).Prime) (h2N : v.1 ∉ placesTwoN C.K ℓ)
    (hA : ¬ OP.IsActive (N := N) v) :
    Nat.card (𝓞 C.K ⧸ v.1.asIdeal) = Ψ.r (s' + 1) := by
  have hv := OP.moving_of_not_active I v h2N hA
  obtain ⟨w', hw', hne⟩ := Set.exists_ne_of_one_lt_ncard
    (s := placesOf C.K ((Ψ.r (s' + 1) : ℕ) : ℤ)) (by have := hsplit (s' + 1); omega) v.1
  simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast] at hv hw'
  exact ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places I.hdeg.le _ hr
    v.1 w' hv hw' hne.symm

end Dat

/-- **The `datT` of the no-chain frame** (tex 3756–3766): the inertia datum `.ofActive` at the
active places, the Frobenius datum `movingT` at the moving places; `b = max 2 (2 cE)`.
Definition. -/
def datT (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (hR : ∀ s, (Ψ.r s).Prime ∧ Ψ.r s ≠ 2 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (Ψ.r s))
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (Ψ.r s)) :
    ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ →
      LocPlaceT N (max 2 (2 * cE)) s' v := fun s' v h2N =>
  match h : OP.dat I s' v h2N with
  | .inl A => LocPlaceT.ofActive (le_max_left _ _) A
  | .inr M =>
    have hs := dat_inr_spec N I h2N h
    have hcard := card_moving N I hsplit (hR (s' + 1)).1 h2N hs.2.2
    movingT N M hs.1 (hR (s' + 1)).1 (hR (s' + 1)).2.1 (hR (s' + 1)).2.2
      (by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hcard)
      (by rw [hs.2.1, ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion]; exact hcard)
      (Classical.choose (OP.dat_hcX I v h2N h))
      (Classical.choose_spec (OP.dat_hcX I v h2N h)).2 (hTB (s' + 1))

/-- **The bundled `datT`** `⟨b, datT⟩` (the assembly's `DatTB` shape). Definition. -/
def datTB (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (hR : ∀ s, (Ψ.r s).Prime ∧ Ψ.r s ≠ 2 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (Ψ.r s))
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (Ψ.r s)) :
    Σ b : ℕ, ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → LocPlaceT N b s' v :=
  ⟨max 2 (2 * cE), datT N I hsplit hR cE hTB⟩

end Datt

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
