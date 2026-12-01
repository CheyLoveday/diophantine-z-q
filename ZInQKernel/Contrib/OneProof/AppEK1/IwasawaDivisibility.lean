import ZInQKernel.Contrib.OneProof.AppEK1.KatoIwasawaPrint
import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaCochains

/-!
# (K2): the rational Iwasawa complex `C_{S,x}`, the multiplier `F_E`, and the divisibility

Manuscript App. E, proposition `ex:app-kato-system`, (K2) (tex 6871–6880), proved in paragraphs
7–8 (tex 7206–7359):

```text
ℓ_{A_𝔭} H²(C_{S,x})_𝔭 ≤ ℓ_{A_𝔭} (H¹(C_{S,x}) / A F_E (Z_F)_x)_𝔭,    A = Λ[1/2],
```

at every height-one prime `𝔭` of `A`.

**Objects.**
* `H^q(C_{S,x})` is the rational Iwasawa cohomology `ℚ ⊗_ℤ H^q_Iw(Tχ_x)` (`HCSx`): rational
  objects are inverse limits of torsion cohomology tensored with `ℚ`; no continuous cohomology
  of a discrete `ℚ`-module is formed. (The manuscript's `C_{S,x}` is the complex of compatible
  continuous cochains; its comparison with `ℚ ⊗ lim H^q` uses finiteness of the levels and the
  vanishing of `lim¹`, proved in degree one for the family modules in the (K1) package and not
  formalized in degree two. The (K2) statement is read on `ℚ ⊗ H^q_Iw`.)
* `(Z_F)_x ∈ H¹(C_{S,x})` is the evaluation at `x` of the retained class `Z_F = 2^{-c_E} Z'_F`
  (`ZFx`); by (E.1) at the limit it is `2^{-c_E} ⊗ E_x · y_{2^∞}` (`two_pow_smul_ZFx`).
* `F_E = F_2 F_bad ∈ Λ` with `F_E(0) ≠ 0`, fixed before the family (`FEData`). The manuscript
  chooses `F_2` divisible by the characteristic elements of the local `H²` at `2` for the
  finitely many allowed local types, and `F_bad` as the product of the determinants `D_q` at the
  old bad primes. The characteristic-element theory of finitely generated torsion `Λ`-modules is
  not available here, so `FEData` records exactly the property used in the length calculation:
  `F_2` and `F_bad` bound the localized lengths of the local Iwasawa `H²` at the places over `2`
  and at the old odd places, for every family and constituent.

**Heights.** The height-one primes of `A = Λ[1/2]` are the `𝔭A` for the height-one primes
`𝔭 ∌ 2` of `Λ`, and `A_{𝔭A} = Λ_𝔭`. The divisibility is therefore stated at height-one primes
`𝔭 ∌ 2` of `Λ`, with lengths over `Λ_𝔭`; since `2` is a unit in `Λ_𝔭`, the submodules generated
over `A` and over `Λ` have the same localization.

**Inputs of the proof** (`k2_divisibility`):
* the print `KatoThm13_4Iw` (Kato, Thm. 13.4(2), UNREAD), with its hypotheses (i) and (v);
* `FEData` (the choice of `F_E`, paragraph 8, tex 7277–7300);
* `GoodLocalBound`: at the good odd places of `S` the localized local `H²` is paid by the Euler
  factors `E_x` (paragraph 8, (K16): `D_q = E_q(χ)` at inactive good primes and `D_q = 1` at
  active ones, tex 7270–7276). This local Iwasawa computation is not formalized and is a
  hypothesis;
* `LocFreeDual`: `H¹_Iw` localized at `𝔭` is free of rank one with basis dual to a global
  `Λ`-homomorphism (tex 7239–7254: generic rank one, torsion-freeness, and localization commuting
  with `Hom` for the finitely presented `H¹_Iw`); a hypothesis;
* (E.1) at the limit (`k1_e1_limit_eulerLambda`, proved).
The length bookkeeping, the passage from the fine `H²` to `H²` through the localizations, the
index of a multiple, and the rational comparison are proved (`k2_core`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### Integers outside a prime not containing `2` -/

/-- **No nonzero integer lies in a prime `𝔭 ∌ 2` of `Λ = ℤ₂[[t]]`**: odd integers are units. -/
theorem natCast_notMem_of_two_notMem {𝔭 : Ideal Lambda} [h𝔭 : 𝔭.IsPrime] (h2 : (2 : Lambda) ∉ 𝔭)
    (n : ℕ) (hn : n ≠ 0) : (n : Lambda) ∉ 𝔭 := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hunit : IsUnit (u : Lambda) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast, PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    have h' : ‖((u : ℤ) : ℤ_[2])‖ < 1 := by exact_mod_cast hlt
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp h'))
  intro hmem
  push_cast at hmem
  rcases h𝔭.mem_or_mem hmem with h | h
  · exact h2 (h𝔭.mem_of_pow_mem a h)
  · exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)

section Complex

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`H^q(C_{S,x})`, the rational Iwasawa cohomology** `ℚ ⊗_ℤ H^q_Iw(Tχ_x)`; the integral
complex is `CSxInt`, compared with `H^q_Iw` by `CSxComparison`. -/
abbrev HCSx (q : ℕ) : Type := ℚ ⊗[ℤ] IwHPrim E fam hN x q

instance (q : ℕ) : Module CGR (HCSx E fam hN x q) := Module.compHom _ (ratAct (IwHPrim E fam hN x q))

/-- `H^q(C_{S,x})` is a `Λ`-module (through the second factor). -/
instance (q : ℕ) : Module Lambda (HCSx E fam hN x q) := Module.compHom _ lamCGR

theorem lambda_smul_HCSx_tmul (q : ℕ) (f : Lambda) (r : ℚ) (z : IwHPrim E fam hN x q) :
    f • (r ⊗ₜ[ℤ] z : HCSx E fam hN x q) = r ⊗ₜ[ℤ] (f • z) :=
  ratAct_tmul _ _ _ _

/-- The integral-to-rational map `z ↦ 1 ⊗ z`, `Λ`-linear. -/
def ratIncl (q : ℕ) : IwHPrim E fam hN x q →ₗ[Lambda] HCSx E fam hN x q where
  toFun z := (1 : ℚ) ⊗ₜ[ℤ] z
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' f z := (lambda_smul_HCSx_tmul E fam hN x q f 1 z).symm

variable {E}

/-- **`(Z_F)_x ∈ H¹(C_{S,x})`**: the evaluation at `x` of the retained class
`Z_F = 2^{-c_E} Z'_F`, read in `ℚ ⊗ H¹_Iw(Tχ_x)`. -/
def ZFx (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    HCSx E fam hN x 1 :=
  LinearMap.lTensor ℚ (iwHPrimOneEquiv E fam hN x).symm.toLinearMap.toAddMonoidHom.toIntLinearMap
    (ratEval fam hN x (ZF E fam hN P he hv))

/-- **(E.1) on `H¹(C_{S,x})`**: `(Z_F)_x = 2^{-c_E} ⊗ E_x · y_{2^∞}`. -/
theorem ZFx_eq (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    ZFx fam hN x P he hv =
      ((2 : ℚ) ^ P.cE)⁻¹ ⊗ₜ[ℤ] (eulerLambda E fam hN x • iwClass fam hN x P he hv) := by
  rw [ZFx, k1_e1_rat]
  change LinearMap.lTensor ℚ _ (ratAct _ (eulerCGR E fam hN x) _) = _
  rw [ratAct_tmul, LinearMap.lTensor_tmul, ← lamCGR_eulerLambda]
  change _ ⊗ₜ[ℤ] (iwHPrimOneEquiv E fam hN x).symm (eulerLambda E fam hN x • _) = _
  rw [map_smul]
  rfl

/-- `2^{c_E} · F (Z_F)_x = 1 ⊗ (F E_x) · y_{2^∞}`. -/
theorem two_pow_smul_ZFx (P : KatoRetainedPrint E N) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) (F : Lambda) :
    ((2 ^ P.cE : ℕ) : Lambda) • (F • ZFx fam hN x P he hv) =
      ratIncl E fam hN x 1 ((F * eulerLambda E fam hN x) • iwClass fam hN x P he hv) := by
  rw [ZFx_eq, lambda_smul_HCSx_tmul, lambda_smul_HCSx_tmul, Nat.cast_smul_eq_nsmul, ← mul_smul,
    ← natCast_zsmul, ← TensorProduct.smul_tmul]
  change _ = (1 : ℚ) ⊗ₜ[ℤ] _
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

end Complex

/-! ### The places of `S`, and the multiplier `F_E` -/

/-- A place over `2`. -/
def OverTwo (v : HeightOneSpectrum (𝓞 ℚ)) : Prop := ((2 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal

/-- A place over a prime of the family support `F`. -/
def OverSupport {N : ℕ} (fam : BinaryFamily N) (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∃ p ∈ (supportProduct fam).primeFactors, (p : 𝓞 ℚ) ∈ v.asIdeal

open Classical in
/-- `Σ_{v ∈ S, v ∣ 2} ℓ_𝔭(H²_{Iw,v})`. -/
def locLenTwo (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda) [𝔭.IsPrime] : ℕ∞ :=
  ∑ v ∈ (famPlaceSet fam).filter OverTwo, lenAt 𝔭 (IwHLoc E fam hN x v 2)

open Classical in
/-- `Σ ℓ_𝔭(H²_{Iw,v})` over the odd places of `S` above the family support (good primes). -/
def locLenGood (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda) [𝔭.IsPrime] : ℕ∞ :=
  ∑ v ∈ ((famPlaceSet fam).filter fun v => ¬ OverTwo v).filter (OverSupport fam),
    lenAt 𝔭 (IwHLoc E fam hN x v 2)

open Classical in
/-- `Σ ℓ_𝔭(H²_{Iw,v})` over the remaining (old) odd places of `S`. -/
def locLenOld (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda) [𝔭.IsPrime] : ℕ∞ :=
  ∑ v ∈ ((famPlaceSet fam).filter fun v => ¬ OverTwo v).filter fun v => ¬ OverSupport fam v,
    lenAt 𝔭 (IwHLoc E fam hN x v 2)

open Classical in
theorem sum_locLen (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda) [𝔭.IsPrime] :
    ∑ v ∈ famPlaceSet fam, lenAt 𝔭 (IwHLoc E fam hN x v 2) =
      locLenTwo E fam hN x 𝔭 + (locLenGood E fam hN x 𝔭 + locLenOld E fam hN x 𝔭) := by
  rw [locLenTwo, locLenGood, locLenOld, Finset.sum_filter_add_sum_filter_not,
    Finset.sum_filter_add_sum_filter_not]

/-- **The multiplier `F_E = F_2 F_bad`** (paragraph 8, tex 7277–7300), fixed before the family:
`F_2(0) ≠ 0`, `F_bad(0) ≠ 0`, and at every height-one prime `𝔭 ∌ 2`, for every family and
constituent, `F_2` pays for the local Iwasawa `H²` at the places over `2` and `F_bad` for the
old odd places. (Vacuity: `F_2 = 0` would satisfy the bounds, since `v_𝔭(0) = ⊤`; the central
conditions exclude it.) -/
structure FEData (E : WeierstrassCurve ℚ) (N : ℕ) where
  /-- The local multiplier at `2`. -/
  F2 : Lambda
  /-- The multiplier for the old bad primes. -/
  Fbad : Lambda
  F2_central : PowerSeries.constantCoeff F2 ≠ 0
  Fbad_central : PowerSeries.constantCoeff Fbad ≠ 0
  F2_bound : ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda)
    [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 → locLenTwo E fam hN x 𝔭 ≤ ordAt 𝔭 F2
  Fbad_bound : ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal Lambda)
    [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 → locLenOld E fam hN x 𝔭 ≤ ordAt 𝔭 Fbad

namespace FEData

variable {E : WeierstrassCurve ℚ} {N : ℕ} (D : FEData E N)

/-- `F_E = F_2 F_bad`. -/
def FE : Lambda := D.F2 * D.Fbad

/-- `F_E(0) ≠ 0`. -/
theorem FE_central : PowerSeries.constantCoeff D.FE ≠ 0 := by
  rw [FE, map_mul]
  exact mul_ne_zero D.F2_central D.Fbad_central

end FEData

/-- **The good odd places are paid by the Euler factors** (paragraph 8, (K16), tex 7270–7276):
at every height-one prime `𝔭 ∌ 2`, the localized local Iwasawa `H²` at the odd places of `S`
over the family support has total length at most `v_𝔭(E_x)` (`D_q = E_q(χ_x)` at inactive good
primes, `D_q = 1` at active ones). Not formalized; a hypothesis of `k2_divisibility`. -/
def GoodLocalBound (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) : Prop :=
  ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 →
    locLenGood E fam hN x 𝔭 ≤ ordAt 𝔭 (eulerLambda E fam hN x)

/-! ### (K2) -/

/-- **(K2), the height-one divisibility** (manuscript tex 6871–6874, proof tex 7206–7343): at
every height-one prime `𝔭 ∌ 2` of `Λ`,

`ℓ_{Λ_𝔭} H²(C_{S,x})_𝔭 ≤ ℓ_{Λ_𝔭} (H¹(C_{S,x}) / Λ F_E (Z_F)_x)_𝔭`,

from Kato's Thm. 13.4(2) on the genuine Iwasawa cohomology (`KatoThm13_4Iw`, with hypotheses (i)
and (v)), the choice of `F_E`, the good-prime local bound, local freeness of `H¹_Iw` at `𝔭`, and
(E.1) at the limit. -/
theorem k2_divisibility {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hK : KatoThm13_4Iw E N)
    (hE : HasNoCM E) (P : KatoRetainedPrint E N) (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    (hI : KatoHypI E fam hN x (iwClass fam hN x P he hv)) (hV : KatoHypV E fam hN x)
    (D : FEData E N) (hgood : GoodLocalBound E fam hN x)
    (𝔭 : Ideal Lambda) [𝔭.IsPrime] (hht : 𝔭.height = 1) (h2 : (2 : Lambda) ∉ 𝔭)
    {h : IwHPrim E fam hN x 1 →ₗ[Lambda] Lambda} (hfree : LocFreeDual (p := 𝔭) _ h) :
    lenAt 𝔭 (HCSx E fam hN x 2) ≤
      lenAt 𝔭 (HCSx E fam hN x 1 ⧸ Submodule.span Lambda {D.FE • ZFx fam hN x P he hv}) := by
  have hp : 𝔭.height ≠ 0 := by rw [hht]; exact one_ne_zero
  have hloc : ∑ v ∈ famPlaceSet fam, lenAt 𝔭 (IwHLoc E fam hN x v 2) ≤
      ordAt 𝔭 D.FE + ordAt 𝔭 (eulerLambda E fam hN x) := by
    rw [sum_locLen, FEData.FE, ordAt_mul 𝔭 hp]
    calc locLenTwo E fam hN x 𝔭 + (locLenGood E fam hN x 𝔭 + locLenOld E fam hN x 𝔭)
        ≤ ordAt 𝔭 D.F2 + (ordAt 𝔭 (eulerLambda E fam hN x) + ordAt 𝔭 D.Fbad) :=
          add_le_add (D.F2_bound fam hN x 𝔭 hht h2)
            (add_le_add (hgood 𝔭 hht h2) (D.Fbad_bound fam hN x 𝔭 hht h2))
      _ = _ := by ring
  classical
  exact k2_core hp (natCast_notMem_of_two_notMem h2) (fun v => IwHLoc E fam hN x v 2)
    (fun v => iwLoc E fam hN x v 2) (famPlaceSet fam) (iwClass fam hN x P he hv)
    (katoJ E fam hN x (iwClass fam hN x P he hv)) (apply_mem_katoJ E fam hN x _)
    ((hK hE P fam hN x he hv hI hV).2 𝔭 hht h2) hfree D.FE (eulerLambda E fam hN x) hloc
    (ratIncl E fam hN x 1) (fun _ => rfl) (ratIncl E fam hN x 2) (fun _ => rfl) P.cE _
    (two_pow_smul_ZFx fam hN x P he hv D.FE)

/-- **(K2) with hypothesis (v) discharged by Serre's theorem** (`kato_hyp_v`). -/
theorem k2_divisibility_of_serre {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (hK : KatoThm13_4Iw E N) (hS : SerreThm3) (hdet : DetTateTwoCyclotomic E) (hE : HasNoCM E)
    (P : KatoRetainedPrint E N) (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)
    {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    (hI : KatoHypI E fam hN x (iwClass fam hN x P he hv)) (D : FEData E N)
    (hgood : GoodLocalBound E fam hN x) (𝔭 : Ideal Lambda) [𝔭.IsPrime] (hht : 𝔭.height = 1)
    (h2 : (2 : Lambda) ∉ 𝔭) {h : IwHPrim E fam hN x 1 →ₗ[Lambda] Lambda}
    (hfree : LocFreeDual (p := 𝔭) _ h) :
    lenAt 𝔭 (HCSx E fam hN x 2) ≤
      lenAt 𝔭 (HCSx E fam hN x 1 ⧸ Submodule.span Lambda {D.FE • ZFx fam hN x P he hv}) :=
  k2_divisibility hK hE P fam hN x he hv hI (katoHypV_of_serre E fam hN x hS hE hdet) D hgood 𝔭
    hht h2 hfree

end ZInQ.Manuscript.AppEK1
