import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralScalar
import ZInQKernel.Contrib.OneProof.Ms2AppE.ExpStarGenuine
import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaDivisibility
import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration

/-!
# (K3) on the genuine retained central class

Manuscript App. E, Proposition `ex:app-kato-system`, (K3) (tex 6876–6888), proved in paragraph 6
(tex 7108–7204), and its use in (E.8) (tex 7755–7766): for the retained class `z = F_E(Z_F)_h`,
`v₂ exp* z = v₂ L_*(h) + Σ_{q unused} v₂ #E^h(𝔽_q) + ε_rec`, `|ε_rec| ≤ C_E`.

## The genuine objects

* `centralComp`: the central component `PrimLimH1 → H¹(ℚ_S, T) = HGlob 1` (the level `n = 2`,
  `Γ_2 = 1`, of the primitive limit; the components and compatibilities are those of
  `primTower`), with `centralComp (r · y) = centCGR r · centralComp y` and
  `kumLoc ι (centralComp y_{2^∞}) = centralLoc ι P` (the class of clause R2).
* `zRet`: the retained central class `F_E (Z'_F)_x(0)`, i.e. `2^{c_E} F_E (Z_F)_x(0)` for the
  rational class `Z_F = 2^{-c_E} ⊗ Z'_F` of (K1); it is integral (an element of `H¹(ℚ_S, T)`).
  By (E.1) (`k1_e1_limit`) and the central character, `zRet = (F_E(0) ∏_q E_q(χ_x)(0)) · y_x(0)`
  (`zRet_eq`), and `ex(loc₂ zRet) = (F_E(0) ∏_q E_q(0)) · u · r` (`ex_zRet`).

## The isolated inputs

* `LFunctionCoeffBound E` (in `CentralScalar.lean`): `|a_q| ≤ q`, so `E_q(0) ≠ 0`.
* `TwistCentralComparison E N L Ωp Ωm`: the normalization step tex 7175–7204 comparing
  `r = L_{prime(2N)}(E, χ_h, 1)/(Ω^{sgn h}√h)` of clause R2 with `L_*(h)`. See its docstring.

## Headline theorems

* `k3_core`: (K3) and the zero clause at one constituent from one instance of R2 and the comparison.
* `katoK3Estimate_genuine`: from `KatoRecipCentral P`, `D : FEData E N`, `L`, and the two leaves,
  with the retained exponent `e₀ = max 3 v₂(N)` ((K5)): one family of functionals `ex_τ` and ONE
  constant `C_E` such that for every family, constituent and central identification,
  `loc₂ zRet ∈ H¹_f ↔ L_*(h) = 0`, and for `L_*(h) ≠ 0`,
  `KatoK3Estimate (unused primes) (q ↦ v₂(q + 1 − χ(q) a_q)) (vexp …) (v₂ L_*(h)) ε_rec C_E`.
* `zRet_ne_zero_of_lstar`: non-vacuity — the class is nonzero whenever `L_*(h) ≠ 0`.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain
open ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.MsAppELengths
open ZInQ.Manuscript.RC.Uniform (Lambda)

/-! ### The central component -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The central component** `lim_{n,i} H¹(G_{ℚ,S}, M_{n,i}) → lim_i H¹(G_{ℚ,S}, M_{2,i})`
(`n = 2`, i.e. `k = 0`, where `Γ_2 = 1`): the specialization at `t = 0`. -/
def centralComp : PrimLimH1 E fam hN x →+ HGlob E fam hN x 1 where
  toFun y := ⟨fun i => y.1 0 i, fun i => (y.2 0 i).1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem centralComp_apply (y : PrimLimH1 E fam hN x) (i : ℕ) :
    ((centralComp E fam hN x y : HGlob E fam hN x 1) : ∀ j, (primTower E fam hN x).H 1 0 j) i =
      y.1 0 i :=
  rfl

/-- **The central component is semilinear along the central character**. PROVED. -/
theorem centralComp_smul (r : CGR) (y : PrimLimH1 E fam hN x) :
    centralComp E fam hN x (r • y) = centCGR r • centralComp E fam hN x y :=
  Subtype.ext (funext fun i => cgr_smul_central fam hN x r y i)

variable {E fam hN x} {τ : LocType2}

/-- `loc₂ (r · y)(0) = centCGR r · loc₂ y(0)`. PROVED. -/
theorem kumLoc_centralComp_smul (ι : CentralComparison E fam hN x τ) (r : CGR)
    (y : PrimLimH1 E fam hN x) :
    kumLoc ι (centralComp E fam hN x (r • y)) = centCGR r • kumLoc ι (centralComp E fam hN x y) := by
  rw [centralComp_smul, ← coe_kumLocZ2, map_smul]

/-- **The central component of `y_{2^∞}` localizes to the class of clause R2**:
`kumLoc ι (y_{2^∞}(0)) = centralLoc ι P`. PROVED. -/
theorem kumLoc_centralComp_yInf (ι : CentralComparison E fam hN x τ) (P : KatoRetainedPrint E N)
    {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    kumLoc ι (centralComp E fam hN x (yInf E fam hN x P he hv)) = centralLoc ι P he hv :=
  rfl

end Central

/-! ### The retained central class -/

section Retained

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The retained central class of (E.4)/(K3)**: `F_E · (Z'_F)_x` at `t = 0`. Since
`Z_F = 2^{-c_E} ⊗ Z'_F` (`ZF`), this is `2^{c_E} F_E (Z_F)_x(0)`; it is integral, an element of
`H¹(ℚ_S, T)`, `T = T₂E ⊗ χ_h` (manuscript (K1)–(K3), tex 6862–6888; the fixed power `2^{c_E}` is
absorbed into `ε_rec` at tex 7759–7760). -/
def zRet (D : FEData E N) (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) : HGlob E fam hN x 1 :=
  centralComp E fam hN x (lamCGR D.FE • evalLim fam hN x (ZF' E fam hN P he hv))

/-- The scalar `F_E(0) · ∏_{q unused} E_q(χ_x)(0) ∈ ℤ₂`. -/
def retScalar (D : FEData E N) : ℤ_[2] :=
  PowerSeries.constantCoeff D.FE *
    ∏ q ∈ unusedPrimes fam.support (fam.h x), eulerCentral E fam hN x q

/-- **`zRet = (F_E(0) ∏_q E_q(χ_x)(0)) · y_x(0)`**, from (E.1) at the limit (`k1_e1_limit`) and
the central character. PROVED. -/
theorem zRet_eq (D : FEData E N) (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) :
    zRet E fam hN x D P he hv =
      retScalar E fam hN x D • centralComp E fam hN x (yInf E fam hN x P he hv) := by
  rw [zRet, k1_e1_limit, smul_smul, centralComp_smul, map_mul, centCGR_lamCGR, centCGR_eulerCGR,
    retScalar]

variable {E fam hN x} {τ : LocType2}

theorem kumLoc_zRet (ι : CentralComparison E fam hN x τ) (D : FEData E N)
    (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    kumLoc ι (zRet E fam hN x D P he hv) = retScalar E fam hN x D • centralLoc ι P he hv := by
  rw [zRet_eq, ← coe_kumLocZ2, map_smul, coe_kumLocZ2, kumLoc_centralComp_yInf]

variable [E.IsElliptic]

/-- **`ex(loc₂ zRet mod H¹_f) = F_E(0) ∏_q E_q(0) · ex(loc₂ y_x(0) mod H¹_f)`**. PROVED. -/
theorem ex_zRet (ι : CentralComparison E fam hN x τ) (ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2])
    (D : FEData E N) (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) :
    ex (L2.mk E τ (kumLoc ι (zRet E fam hN x D P he hv))) =
      (retScalar E fam hN x D : ℚ_[2]) * ex (L2.mk E τ (centralLoc ι P he hv)) := by
  rw [kumLoc_zRet, map_smul, map_smul, smul_padic_eq]

end Retained

/-! ### Valuations -/

theorem valuation_coe_prod {s : Finset ℕ} {f : ℕ → ℤ_[2]} (hf : ∀ q ∈ s, f q ≠ 0) :
    ((∏ q ∈ s, f q : ℤ_[2]) : ℚ_[2]).valuation = ∑ q ∈ s, ((f q : ℤ_[2]) : ℚ_[2]).valuation := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, PadicInt.coe_one, Padic.valuation_one]
  | @insert a s ha ih =>
    have hs : ∀ q ∈ s, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PadicInt.coe_mul,
      Padic.valuation_mul (PadicInt.coe_ne_zero.mpr (hf a (Finset.mem_insert_self a s)))
        (PadicInt.coe_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hs)), ih hs]

section Valuation

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

theorem retScalar_ne_zero (hb : LFunctionCoeffBound E) (D : FEData E N) :
    retScalar E fam hN x D ≠ 0 :=
  mul_ne_zero D.FE_central (Finset.prod_ne_zero_iff.mpr fun _ hq =>
    eulerCentral_ne_zero E fam hN x hb (prime_odd_of_mem_unused fam x hq).1
      (prime_odd_of_mem_unused fam x hq).2)

/-- **`v₂(F_E(0) ∏_q E_q(0)) = v₂ F_E(0) + Σ_q v₂(q + 1 − χ(q) a_q)`**. PROVED. -/
theorem valuation_retScalar (hb : LFunctionCoeffBound E) (D : FEData E N) :
    ((retScalar E fam hN x D : ℤ_[2]) : ℚ_[2]).valuation =
      ((PowerSeries.constantCoeff D.FE).valuation : ℤ) +
        ∑ q ∈ unusedPrimes fam.support (fam.h x),
          (padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) : ℤ) := by
  have hq : ∀ q ∈ unusedPrimes fam.support (fam.h x), eulerCentral E fam hN x q ≠ 0 :=
    fun q hq => eulerCentral_ne_zero E fam hN x hb (prime_odd_of_mem_unused fam x hq).1
      (prime_odd_of_mem_unused fam x hq).2
  rw [retScalar, PadicInt.coe_mul,
    Padic.valuation_mul (PadicInt.coe_ne_zero.mpr D.FE_central)
      (PadicInt.coe_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hq)),
    PadicInt.valuation_coe, valuation_coe_prod hq]
  congr 1
  exact Finset.sum_congr rfl fun q hq' =>
    valuation_eulerCentral E fam hN x (prime_odd_of_mem_unused fam x hq').2

end Valuation

/-! ### The comparison with `L_*(h)` -/

/-- **Leaf — the twist comparison of the central values** (manuscript tex 7175–7204, the
normalization step of paragraph 6). For the periods `Ω⁺, |Ω⁻|` of clause R2: there is `C` such
that for every family and constituent, the normalized value
`r = L_{prime(2N)}(E, χ_h, 1)/(Ω^{sgn h}√h)` (`CentralLValue`) vanishes exactly when
`L_*(h) = √|h| L(E^{(h)}, 1)/|Ω^ε|` does, and otherwise `|v₂ r − v₂ L_*(h)| ≤ C`.

Why it is true (tex 7175–7204). Away from `2Nh`, `a_p(E^{(h)}) = χ_h(p) a_p(E)`; at `p ∣ h`,
`p ∤ 2N`, `χ_h(p) = 0` and `E^{(h)}` has additive reduction (local factor one) — for `N` divisible
by the conductor of `E`, the manuscript's convention; otherwise the finitely many bad primes of `E`
prime to `2N` add finitely many further factors of the same kind. Hence
`L(E^{(h)}, 1) = L_{prime(2N)}(E, χ_h, 1) · ∏_{p ∣ 2N} L_p(E^{(h)}, 1)`, and each omitted factor
`L_p(E^{(h)}, 1)⁻¹ ∈ {(p + 1 − a_p(E^{(h)}))/p, 1 ∓ 1/p, 1}` is nonzero and depends only on the
square class of `h` in `ℚ_p^×/ℚ_p^{×2}`, a finite set: a fixed finite nonzero list (tex 7199–7201).
With `Ω^{sgn h}√h = ±|Ω^ε|√|h|` (tex 7176–7181, `centralPeriod`) and `v₂(h) = 0`,
`r = ±(|Ω_L^ε|/Ω^ε) · ∏_{p ∣ 2N} L_p(E^{(h)},1)⁻¹ · L_*(h)/|h|`, where `Ω_L^ε` are the periods of
`L`. When `L_*(h) ≠ 0` and `r ∈ ℚ` exists, the period ratio is rational, and it is one fixed number
for each sign `ε`; so `C` is the maximum over the two signs of `|v₂(Ω_L^ε/Ω^ε)|` plus the bound of
the finite list. The zero clause uses one entire continuation of `L(E^{(h)}, s)` (modularity), to
which `L_*` is anchored. What is missing to prove it here: the twist identity
`a_p(E^{(h)}) = χ_h(p) a_p(E)` for Mathlib's `WeierstrassCurve.LFunction` of `qtwist E h`, the
local factors at `2N`, the Euler-product factorization of the two continuations at `s = 1`, and the
commensurability of the two period pairs (Birch–Manin, as for `CentralNormalization`). -/
def TwistCentralComparison (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalization E)
    (Ωp Ωm : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) (r : ℚ),
    CentralLValue E fam hN x Ωp Ωm r →
      (r = 0 ↔ L.Lstar (fam.h x) = 0) ∧
      (r ≠ 0 → |padicValRat 2 r - padicValRat 2 (L.Lstar (fam.h x))| ≤ C)

/-- The comparison for every pair of positive periods. By the argument in the docstring of
`TwistCentralComparison` this holds for all positive `Ω⁺, |Ω⁻|`: when a period is not a rational
multiple of the corresponding period of `L`, no rational `r` normalizes a nonzero value and the
constituents with `L_*(h) ≠ 0` of that sign impose nothing. -/
def TwistCentralComparisonAll (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalization E) :
    Prop :=
  ∀ Ωp Ωm : ℝ, 0 < Ωp → 0 < Ωm → TwistCentralComparison E N L Ωp Ωm

/-! ### (K3) at one constituent -/

section Core

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2}

/-- **(K3) and the zero clause at one constituent**, from one instance of clause R2
(`hu, hB, hc`: `ex(loc₂ y_x(0)) = u·r`, `|v₂u − 2e| ≤ B`) and the comparison (`hC0`, `hC`) for
the normalized value `r`. With
`ε_rec = v₂F_E(0) + v₂u + (v₂r − v₂L_*(h))` and `C_E = v₂F_E(0) + B + 2e + C`:
`loc₂ zRet ∈ H¹_f ↔ L_*(h) = 0`, and for `L_*(h) ≠ 0`,
`v₂ exp* zRet = v₂L_*(h) + Σ_{q unused} v₂(q + 1 − χ(q)a_q) + ε_rec` with `|ε_rec| ≤ C_E`. PROVED. -/
theorem k3_core (hb : LFunctionCoeffBound E) (L : CentralNormalization E) (D : FEData E N)
    (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    {τ : LocType2} (ι : CentralComparison E fam hN x τ) {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]}
    (hinj : Function.Injective ex) {u : ℚ_[2]} {r : ℚ} {B C : ℕ} (hu : u ≠ 0)
    (hB : |u.valuation - 2 * (e : ℤ)| ≤ B)
    (hc : ex (L2.mk E τ (centralLoc ι P he hv)) = u * (r : ℚ_[2]))
    (hC0 : r = 0 ↔ L.Lstar (fam.h x) = 0)
    (hC : r ≠ 0 → |padicValRat 2 r - padicValRat 2 (L.Lstar (fam.h x))| ≤ C) :
    ex (L2.mk E τ (kumLoc ι (zRet E fam hN x D P he hv))) =
        (retScalar E fam hN x D : ℚ_[2]) * (u * (r : ℚ_[2])) ∧
      (kumLoc ι (zRet E fam hN x D P he hv) ∈ H1f E τ ↔ L.Lstar (fam.h x) = 0) ∧
      (L.Lstar (fam.h x) ≠ 0 →
        KatoK3Estimate (unusedPrimes fam.support (fam.h x))
          (fun q => (padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) : ℤ))
          (vexp ι ex (zRet E fam hN x D P he hv)) (padicValRat 2 (L.Lstar (fam.h x)))
          (((PowerSeries.constantCoeff D.FE).valuation : ℤ) + u.valuation +
            (padicValRat 2 r - padicValRat 2 (L.Lstar (fam.h x))))
          (((PowerSeries.constantCoeff D.FE).valuation : ℤ) + B + 2 * (e : ℤ) + C)) := by
  have hex : ex (L2.mk E τ (kumLoc ι (zRet E fam hN x D P he hv))) =
      (retScalar E fam hN x D : ℚ_[2]) * (u * (r : ℚ_[2])) := by
    rw [ex_zRet, hc]
  have hs : ((retScalar E fam hN x D : ℤ_[2]) : ℚ_[2]) ≠ 0 :=
    PadicInt.coe_ne_zero.mpr (retScalar_ne_zero fam hN x hb D)
  refine ⟨hex, ?_, fun hL => ?_⟩
  · rw [← L2.mk_eq_zero_iff, ← hC0]
    constructor
    · intro h0
      rw [h0, map_zero] at hex
      have h1 := (mul_eq_zero.mp hex.symm).resolve_left hs
      exact_mod_cast (mul_eq_zero.mp h1).resolve_left hu
    · intro hr
      apply hinj
      rw [hex, map_zero, hr, Rat.cast_zero, mul_zero, mul_zero]
  · have hr : r ≠ 0 := fun h0 => hL (hC0.mp h0)
    have hr' : ((r : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hr
    have hv' : vexp ι ex (zRet E fam hN x D P he hv) =
        ((PowerSeries.constantCoeff D.FE).valuation : ℤ) +
          ∑ q ∈ unusedPrimes fam.support (fam.h x),
            (padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) : ℤ) +
          (u.valuation + padicValRat 2 r) := by
      rw [vexp, hex, Padic.valuation_mul hs (mul_ne_zero hu hr'), valuation_retScalar fam hN x hb D,
        Padic.valuation_mul hu hr', Padic.valuation_ratCast]
    refine ⟨by rw [hv']; ring, ?_⟩
    have h1 := abs_le.mp hB
    have h2 := abs_le.mp (hC hr)
    have h3 : (0 : ℤ) ≤ ((PowerSeries.constantCoeff D.FE).valuation : ℤ) := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ (e : ℤ) := Int.natCast_nonneg _
    rw [abs_le]
    constructor <;> linarith

end Core

/-! ### The headline theorem -/

/-- The retained exponent of (K5): `e₀ = max 3 v₂(N)`. -/
def eRet (N : ℕ) : ℕ := max 3 (N.factorization 2)

theorem one_le_eRet (N : ℕ) : 1 ≤ eRet N := le_trans (by norm_num) (le_max_left 3 _)

theorem factorization_le_eRet (N : ℕ) : N.factorization 2 ≤ eRet N := le_max_right 3 _

/-- **(K3) on the genuine retained class, with one constant** (manuscript (K3), tex 6876–6888,
paragraph 6, tex 7108–7204, as used in (E.8), tex 7755–7766). From clause R2 for the retained
print `P`, the data `D : FEData E N` (`F_E` with `F_E(0) ≠ 0`), the normalization `L`, and the
leaves `LFunctionCoeffBound E` and `TwistCentralComparisonAll E N L`, with the retained exponent
`e₀ = max 3 v₂(N)`: there are injective functionals `ex_τ : L₂(τ) → ℚ₂` (those of R2) and ONE
constant `C_E` (depending only on `E, N, P, D`, the R2 data and the comparison constant; not on
the family, the constituent or the support) such that for every family, constituent `x` and
central identification `ι`:
* `loc₂ zRet ∈ H¹_f ↔ L_*(h) = 0` (a zero central value gives zero dual exponential and
  conversely);
* if `L_*(h) ≠ 0`, then for some `ε_rec`,
  `KatoK3Estimate (unused primes) (q ↦ v₂(q + 1 − χ(q)a_q)) (v₂ exp* zRet) (v₂L_*(h)) ε_rec C_E`.
The explicit `ε_rec` is given in `k3_core`. PROVED from the two leaves and R2. -/
theorem katoK3Estimate_genuine {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {P : KatoRetainedPrint E N} (hR : KatoRecipCentral P) (D : FEData E N)
    (L : CentralNormalization E) (hb : LFunctionCoeffBound E)
    (hT : TwistCentralComparisonAll E N L) :
    ∃ (ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2]) (CE : ℤ), (∀ τ, Function.Injective (ex τ)) ∧
      ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)
        (ι : CentralComparison E fam hN x (famLocType fam x)),
        (kumLoc ι (zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N)) ∈
            H1f E (famLocType fam x) ↔ L.Lstar (fam.h x) = 0) ∧
        (L.Lstar (fam.h x) ≠ 0 → ∃ εrec : ℤ,
          KatoK3Estimate (unusedPrimes fam.support (fam.h x))
            (fun q => (padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) : ℤ))
            (vexp ι (ex _) (zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N)))
            (padicValRat 2 (L.Lstar (fam.h x))) εrec CE) := by
  obtain ⟨Ωp, Ωm, ex, B, hp, hm, hinj, h⟩ := hR
  obtain ⟨C, hC⟩ := hT Ωp Ωm hp hm
  refine ⟨ex, ((PowerSeries.constantCoeff D.FE).valuation : ℤ) + B + 2 * (eRet N : ℤ) + C, hinj,
    fun fam hN x ι => ?_⟩
  obtain ⟨u, r, hu, hB, hL, hc⟩ := h fam hN x (one_le_eRet N) (factorization_le_eRet N) ι
  obtain ⟨hC0, hC1⟩ := hC fam hN x r hL
  obtain ⟨-, hz, hk⟩ := k3_core hb L D P (one_le_eRet N) (factorization_le_eRet N) ι (hinj _) hu
    hB hc hC0 hC1
  exact ⟨hz, fun hl => ⟨_, hk hl⟩⟩

/-- **`ex(loc₂ zRet) = (F_E(0) ∏_q E_q(0)) · u · r`** for the data of clause R2, at every family,
constituent, retained exponent and central identification. PROVED. -/
theorem ex_zRet_of_recipCentral {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {P : KatoRetainedPrint E N} (hR : KatoRecipCentral P) (D : FEData E N) :
    ∃ (Ωp Ωm : ℝ) (ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2]) (B : ℕ),
      0 < Ωp ∧ 0 < Ωm ∧ (∀ τ, Function.Injective (ex τ)) ∧
      ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e) (ι : CentralComparison E fam hN x (famLocType fam x)),
        ∃ (u : ℚ_[2]) (r : ℚ), u ≠ 0 ∧ |u.valuation - 2 * (e : ℤ)| ≤ B ∧
          CentralLValue E fam hN x Ωp Ωm r ∧
          ex (famLocType fam x) (L2.mk E _ (kumLoc ι (zRet E fam hN x D P he hv))) =
            (PowerSeries.constantCoeff D.FE *
              ∏ q ∈ unusedPrimes fam.support (fam.h x), eulerCentral E fam hN x q : ℤ_[2]) *
              (u * (r : ℚ_[2])) := by
  obtain ⟨Ωp, Ωm, ex, B, hp, hm, hinj, h⟩ := hR
  refine ⟨Ωp, Ωm, ex, B, hp, hm, hinj, fun fam hN x e he hv ι => ?_⟩
  obtain ⟨u, r, hu, hB, hL, hc⟩ := h fam hN x he hv ι
  refine ⟨u, r, hu, hB, hL, ?_⟩
  rw [ex_zRet, hc]
  rfl

/-! ### Non-vacuity -/

/-- **Non-vacuity**: under R2, `LFunctionCoeffBound` and the comparison, the retained class is
nonzero (indeed `loc₂ zRet ∉ H¹_f`) at every constituent with `L_*(h) ≠ 0`; so the estimate is
asserted about a genuinely nonzero class, not a degenerate one. PROVED. -/
theorem zRet_ne_zero_of_lstar {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {P : KatoRetainedPrint E N} (hR : KatoRecipCentral P) (D : FEData E N)
    (L : CentralNormalization E) (hb : LFunctionCoeffBound E)
    (hT : TwistCentralComparisonAll E N L) (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (ι : CentralComparison E fam hN x (famLocType fam x))
    (hL : L.Lstar (fam.h x) ≠ 0) :
    zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N) ≠ 0 := by
  obtain ⟨ex, CE, -, h⟩ := katoK3Estimate_genuine hR D L hb hT
  intro h0
  have hz := (h fam hN x ι).1
  rw [h0, map_zero] at hz
  exact hL (hz.mp (zero_mem _))

end ZInQ.Manuscript.Ms2AppE
