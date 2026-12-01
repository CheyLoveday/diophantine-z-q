import ZInQKernel.Contrib.OneProof.AppEK1.CyclotomicPrimeLambda
import ZInQKernel.Contrib.OneProof.AppEK1.KatoGammaCharacters

/-!
# Kato's reciprocity law (R1): cyclotomic nonvanishing of the retained Iwasawa class

The first clause of the reciprocity leaf for the retained Kato classes, stated in consequence form
on the same retained print `P` as the Iwasawa class `y_{2^∞}` (`iwClass`), and the derivation of
hypothesis (i) of Kato's Thm. 13.4 from it together with Kato's Thm. 13.5(2) (Rohrlich).

## The print

`KatoRecipCyc P`: for every binary family, constituent `x`, level `n` and even character `ρ`
modulo `2^{n+2}` of exact order `2ⁿ` with `L_S(E, χ_x ρ, 1) ≠ 0` (`S = prime(2NF)`), the image of
`y_{2^∞}` in `H¹(C_{S,x}) / 𝔭ₙ H¹(C_{S,x})` is nonzero, where `𝔭ₙ = (Φ_{2ⁿ}(1+t))` and
`H¹(C_{S,x}) = ℚ ⊗ H¹_Iw(Tχ_x)`.

**Source and page reading: READ (Numdam scan, page level).** K. Kato, *`p`-adic Hodge theory
and values of zeta functions of modular forms*, Astérisque 295 (2004), 117–290, read from the
open-access Numdam scan (volume page = scan index + 116, index from 0):
* Prop. 13.7 and its proof, p. 227 (read): for almost all finite-order `χ` of the right sign,
  the Iwasawa class is sent to a nonzero element by (13.7.1), the dual exponential followed by
  `a ↦ Σ_{σ ∈ G_n} σ(a) ⊗ χ(σ)`; this map factors through `𝐇¹(V)/𝔭𝐇¹(V)` with `𝔭` the kernel of
  `Λ → F̄_λ`, `σ ↦ κ(σ)⁻¹χ(σ)⁻¹`, "by Thm. 6.6, Thm. 9.7, and by Thm. 13.5". R1 is this
  statement, with the nonvanishing of `L` made explicit as the hypothesis.
* Thm. 6.6, p. 163 (read): the `χ`-weighted periods of the zeta elements are
  `L_S(f*, χ, r)` times explicit factors; for `E/ℚ`, `f* = f`.
* Prop. 8.12, p. 186 (read; the norm relation of the retained print) and Thm. 9.7, p. 189
  (read; the dual exponential of the zeta elements is the `S(f)`-valued zeta modular form).
R1 is a consequence-form print: the dual exponential and the period map are not formalized.

**Recorded departures.**
1. Kato states 13.7 for `Λ = O[[G_∞]]` and his own module `𝐇¹(V_{O_λ}(f))`; here `Λ = ℤ₂[[t]]` is
   the real-tower algebra and the module is `H¹_Iw(Tχ_x)` of the twisted system (K8), with the
   character `χ_x` in the coefficients (as in the manuscript's use of Thm. 13.4).
2. Kato's prime is the kernel of one character; for the real tower, all characters of `Γ` of
   exact order `2ⁿ` (and their inverses) have the same kernel `(Φ_{2ⁿ}(1+t))`, so R1 is stated with
   `𝔭ₙ` and quantifies over all `ρ` of that order. Since this set of `ρ` is stable under
   `ρ ↦ ρ⁻¹`, the choice between `χ` and `χ⁻¹` in the `L`-value is immaterial
   (`katoRecipCyc_iff_inv`).
3. `L_S` is formed with `S = prime(2NF)` instead of Kato's `prime(pN) ∪ prime(m)`; the extra Euler
   factors at `s = 1` do not vanish for unitary characters, so this changes no hypothesis.
4. The `κ` convention: the constituent tower carries `g ↦ χ_x(g)[κ_n g]⁻¹`
   (`primAction_apply`). At the trivial character of `Γ` (`t = 0`) the coefficients are exactly
   `T₂E ⊗ χ_x` (`augmentation_primAction`); since `T₂E ≅ V(f)(1)` for the weight-two newform of
   `E`, this is Kato's `V(1) ⊗ χ`, matching (13.7.1), where Kato identifies `𝐇¹(V(f))` with
   `𝐇¹(V(f)(1))` before specializing. At a character `ψ` of `Γ` the coefficients are
   `χ_x ψ⁻¹` (`specialize_primAction`); by departure 2 this does not affect R1.
5. `χ_x` is the complex Dirichlet character obtained from the Galois character of the Iwasawa
   modules through the cyclotomic character (`famDirChar`, `famDirChar_cycS`,
   `famDirChar_cycS_absolute`).
6. Kato's proof also needs the factor `γ^±` of Thm. 6.6 to be nonzero. For weight two,
   `r = r' = 1`, so `(u, v) = (1, 1)` by (4.2.4), p. 143 (read), and the smoothing part
   `(c² - c χ̄(c))(d² - d χ̄(d))` never vanishes for `c, d > 1`; the remaining factor
   `δ(f, 1, ξ)^±` is nonzero for the symbol `ξ` fixed with the retained print (Kato chooses it by
   Thm. 13.6, p. 227). R1 presumes this choice; it is part of what the print asserts.

## Non-vacuity

R1 is false for the zero retained print as soon as `N ≠ 0`, given Thm. 13.5(2)
(`not_recipCyc_zero`). A leaf quantified over all retained prints would therefore be refutable;
the leaf is bound existentially, on the same `P` that the Iwasawa print consumes
(`KatoAppEPrintRecip`).

## Results

* `katoHypI_of_recipCyc`: `KatoThm13_5_2 → KatoRecipCyc P → KatoHypI (iwClass P)`.
* `not_recipCyc_zero`: `KatoThm13_5_2 → ¬ KatoRecipCyc (KatoRetainedPrint.zero …)`.
* `KatoThm13_4IwAt P` (Kato 13.4 for one retained print), `KatoAppEPrintRecip E N =
  ∃ P, KatoRecipCyc P ∧ KatoThm13_4IwAt P`, and for that same `P`: hypothesis (i), Kato's
  conclusion, and (K2) (`appEPrintRecip_kato`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.PoleS12
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### The print -/

/-- **Kato's reciprocity law, clause R1 (cyclotomic nonvanishing)** for a retained print `P`
(PRINT; Kato, Astérisque 295 (2004), Prop. 13.7 and its proof, p. 227, via Thm. 6.6, p. 163,
Thm. 9.7, p. 189 and Prop. 8.12, p. 186; **page reading: READ** from the Numdam scan): for every
binary family, constituent `x`, `n` and `Γ`-character `ρ` of exact order `2ⁿ` with
`L_S(E, χ_x ρ, 1) ≠ 0`, the class `y_{2^∞}` is nonzero in `H¹(C_{S,x}) / 𝔭ₙ H¹(C_{S,x})`,
`𝔭ₙ = (Φ_{2ⁿ}(1+t))`. Departures are listed in the module docstring. -/
def KatoRecipCyc {E : WeierstrassCurve ℚ} {N : ℕ} (P : KatoRetainedPrint E N) : Prop :=
  ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) (n : ℕ) (ρ : DirichletCharacter ℂ (2 ^ (n + 2))),
    IsGammaChar n ρ → ¬ LSValueVanishes E (famPrimes fam) (famTwistChar fam hN x n ρ) →
      (Submodule.Quotient.mk (ratIncl E fam hN x 1 (iwClass fam hN x P he hv)) :
        HCSx E fam hN x 1 ⧸ cycPrime n • (⊤ : Submodule Lambda (HCSx E fam hN x 1))) ≠ 0

/-- R1 with the `L`-value at `χ_x ρ⁻¹` (the other convention for the specialization). -/
def KatoRecipCycInv {E : WeierstrassCurve ℚ} {N : ℕ} (P : KatoRetainedPrint E N) : Prop :=
  ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) (n : ℕ) (ρ : DirichletCharacter ℂ (2 ^ (n + 2))),
    IsGammaChar n ρ → ¬ LSValueVanishes E (famPrimes fam) (famTwistChar fam hN x n ρ⁻¹) →
      (Submodule.Quotient.mk (ratIncl E fam hN x 1 (iwClass fam hN x P he hv)) :
        HCSx E fam hN x 1 ⧸ cycPrime n • (⊤ : Submodule Lambda (HCSx E fam hN x 1))) ≠ 0

/-- **The convention `χ` versus `χ⁻¹` does not matter for R1.** -/
theorem katoRecipCyc_iff_inv {E : WeierstrassCurve ℚ} {N : ℕ} (P : KatoRetainedPrint E N) :
    KatoRecipCyc P ↔ KatoRecipCycInv P := by
  constructor
  · intro h fam hN x e he hv n ρ hρ hL
    exact h fam hN x he hv n ρ⁻¹ (isGammaChar_inv.mpr hρ) hL
  · intro h fam hN x e he hv n ρ hρ hL
    exact h fam hN x he hv n ρ⁻¹ (isGammaChar_inv.mpr hρ) (by rwa [inv_inv])

/-! ### The `κ` convention of the constituent tower -/

section Convention

variable {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)

/-- **At `t = 0` the constituent coefficients are `T₂E ⊗ χ_x`**: the augmentation of
`ℤ[Γ_n]` sends the action `g ↦ χ_x(g)[κ_n g]⁻¹` to `χ_x(g)`. -/
theorem augmentation_primAction (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    MonoidAlgebra.lift ℤ ℤ (GammaLevel (k + 2)) 1
        ((primAction fam hN x k g : (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ) :
          MonoidAlgebra ℤ (GammaLevel (k + 2))) =
      (famChar fam hN x g : ℤ) := by
  rw [primAction_apply, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
    map_inv, Int.units_inv_eq_self]

/-- **At a character `ψ` of `Γ` the constituent coefficients are `χ_x ψ⁻¹`** (the `κ⁻¹` of the
coinduced module). -/
theorem specialize_primAction (k : ℕ) (ψ : GammaLevel (k + 2) →* ℂˣ)
    (g : GKS ℚ (familyPlaces fam)) :
    MonoidAlgebra.lift ℤ ℂ (GammaLevel (k + 2)) ((Units.coeHom ℂ).comp ψ)
        ((primAction fam hN x k g : (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ) :
          MonoidAlgebra ℤ (GammaLevel (k + 2))) =
      ((famChar fam hN x g : ℤ) : ℂ) *
        ((ψ (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g))⁻¹ :
          ℂˣ) := by
  rw [primAction_apply, MonoidAlgebra.lift_single, MonoidHom.comp_apply, map_inv, map_inv,
    Int.units_inv_eq_self, zsmul_eq_mul]
  rfl

end Convention

/-! ### Hypothesis (i) from R1 and Thm. 13.5(2) -/

/-- **A class killed by `f ∉ 𝔭ₙ` vanishes rationally modulo `𝔭ₙ`**: if `f • z = 0` in
`H¹_Iw` and `f ∉ 𝔭ₙ`, then `1 ⊗ z ∈ 𝔭ₙ H¹(C_{S,x})`. -/
theorem mk_ratIncl_eq_zero_of_smul_eq_zero (E : WeierstrassCurve ℚ) {N : ℕ}
    (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {z : IwHPrim E fam hN x 1}
    {f : Lambda} (hfz : f • z = 0) {n : ℕ} (hf : f ∉ cycPrime n) :
    (Submodule.Quotient.mk (ratIncl E fam hN x 1 z) :
        HCSx E fam hN x 1 ⧸ cycPrime n • (⊤ : Submodule Lambda (HCSx E fam hN x 1))) = 0 := by
  obtain ⟨g, k, hmem⟩ := exists_mul_sub_two_pow_mem hf
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hmem
  have h2k : ((2 : Lambda) ^ k) • z = -(cycGen n • (h • z)) := by
    have e : (2 : Lambda) ^ k = g * f - h * cycGen n := by rw [hh]; ring
    rw [e, sub_smul, mul_smul, hfz, smul_zero, zero_sub, mul_comm, mul_smul]
  have hz : ratIncl E fam hN x 1 z =
      cycGen n • ((((2 : ℚ) ^ k)⁻¹ ⊗ₜ[ℤ] (-(h • z))) : HCSx E fam hN x 1) := by
    rw [lambda_smul_HCSx_tmul, smul_neg, ← h2k]
    change (1 : ℚ) ⊗ₜ[ℤ] z = _
    have e2 : ((2 : Lambda) ^ k) • z = ((2 : ℤ) ^ k) • z := by
      rw [← Int.cast_smul_eq_zsmul Lambda]
      push_cast
      rfl
    rw [e2, ← TensorProduct.smul_tmul]
    congr 1
    rw [zsmul_eq_mul]
    push_cast
    exact (mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)).symm
  rw [Submodule.Quotient.mk_eq_zero, hz]
  exact Submodule.smul_mem_smul (cycGen_mem_cycPrime n) Submodule.mem_top

/-- **Kato hypothesis (i) from the reciprocity clause R1 and Thm. 13.5(2)** (the argument of
Kato's proof of Prop. 13.7, p. 227): if `f ≠ 0` killed `y_{2^∞}`, then for all `n` outside the
finite set of `𝔭ₙ ∋ f` and the finite set of vanishing `L_S(E, χ_x ρₙ, 1)`, the class would be
zero modulo `𝔭ₙ`, contradicting R1. -/
theorem katoHypI_of_recipCyc (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hmod : IsModular E) {N : ℕ} {P : KatoRetainedPrint E N} (hR : KatoRecipCyc P)
    (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) : KatoHypI E fam hN x (iwClass fam hN x P he hv) := by
  intro f hf hfz
  have hA := finite_setOf_mem_cycPrime hf
  have hB := finite_setOf_LSValueVanishes fam hN x h135 E hmod gammaChar isGammaChar_gammaChar
  obtain ⟨n, hn⟩ := (hA.union hB).exists_notMem
  rw [Set.mem_union, not_or] at hn
  exact hR fam hN x he hv n (gammaChar n) (isGammaChar_gammaChar n) hn.2
    (mk_ratIncl_eq_zero_of_smul_eq_zero E fam hN x hfz hn.1)

/-! ### Non-vacuity -/

/-- The Iwasawa class of the zero retained print is zero. -/
theorem iwClass_zero (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (c : ℕ) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    iwClass fam hN x (KatoRetainedPrint.zero E N c) he hv = 0 := by
  have hy : yInf E fam hN x (KatoRetainedPrint.zero E N c) he hv = 0 := by
    apply Subtype.ext
    funext k i
    rw [yInf_apply]
    exact map_zero _
  rw [iwClass, hy]
  exact (iwHPrimOneEquiv E fam hN x).symm.map_zero

/-- **Non-vacuity of R1**: given Thm. 13.5(2), the zero retained print does not satisfy R1
(for `N ≠ 0`). -/
theorem not_recipCyc_zero (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hmod : IsModular E) {N : ℕ} (hN : N ≠ 0) (c : ℕ) :
    ¬ KatoRecipCyc (KatoRetainedPrint.zero E N c) := by
  intro hR
  let fam := BinaryFamily.single N 1 odd_one squarefree_one
  let x : Fin fam.b → ZMod 2 := 0
  obtain ⟨n, hn⟩ := (finite_setOf_LSValueVanishes fam hN x h135 E hmod gammaChar
    isGammaChar_gammaChar).exists_notMem
  apply hR fam hN x (le_max_left 1 (N.factorization 2)) (le_max_right 1 (N.factorization 2)) n
    (gammaChar n) (isGammaChar_gammaChar n) hn
  rw [iwClass_zero, map_zero, Submodule.Quotient.mk_zero]

/-! ### The existential App E bundle -/

/-- **Kato's Thm. 13.4(1)(2) for one retained print** `P` (the same statement as
`KatoThm13_4Iw`, which quantifies it over all `P`). -/
def KatoThm13_4IwAt {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (P : KatoRetainedPrint E N) : Prop :=
  HasNoCM E → ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ}
    (he : 1 ≤ e) (hv : N.factorization 2 ≤ e),
    KatoHypI E fam hN x (iwClass fam hN x P he hv) → KatoHypV E fam hN x →
      KatoIwConclusion E fam hN x (iwClass fam hN x P he hv)

theorem katoThm13_4IwAt_of_forall {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (hK : KatoThm13_4Iw E N) (P : KatoRetainedPrint E N) : KatoThm13_4IwAt P :=
  fun hE => hK hE P

/-- **The App E print bundle, existential form**: one retained print `P` carrying both the
reciprocity clause R1 and Kato's Thm. 13.4 on its Iwasawa classes. Unlike a statement over all
retained prints, this is not refuted by the zero print (`appEPrintRecip_ne_zero`). -/
def KatoAppEPrintRecip (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) : Prop :=
  ∃ P : KatoRetainedPrint E N, KatoRecipCyc P ∧ KatoThm13_4IwAt P

theorem katoAppEPrintRecip_of_forall {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (hK : KatoThm13_4Iw E N) {P : KatoRetainedPrint E N} (hR : KatoRecipCyc P) :
    KatoAppEPrintRecip E N :=
  ⟨P, hR, katoThm13_4IwAt_of_forall hK P⟩

/-- **The witness of the bundle is not the zero print** (for `N ≠ 0`, given Thm. 13.5(2)). -/
theorem appEPrintRecip_ne_zero (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hmod : IsModular E) {N : ℕ} (hN : N ≠ 0) {P : KatoRetainedPrint E N}
    (hR : KatoRecipCyc P) (c : ℕ) : P ≠ KatoRetainedPrint.zero E N c := by
  rintro rfl
  exact not_recipCyc_zero h135 hmod hN c hR

/-- **(K2) for one retained print**, from Kato's Thm. 13.4 for that print (the argument of
`k2_divisibility`, which assumes the print for all `P`). -/
theorem k2_divisibility_at {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {P : KatoRetainedPrint E N} (hK : KatoThm13_4IwAt P) (hE : HasNoCM E)
    (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) (hI : KatoHypI E fam hN x (iwClass fam hN x P he hv))
    (hV : KatoHypV E fam hN x) (D : FEData E N) (hgood : GoodLocalBound E fam hN x)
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
    ((hK hE fam hN x he hv hI hV).2 𝔭 hht h2) hfree D.FE (eulerLambda E fam hN x) hloc
    (ratIncl E fam hN x 1) (fun _ => rfl) (ratIncl E fam hN x 2) (fun _ => rfl) P.cE _
    (two_pow_smul_ZFx fam hN x P he hv D.FE)

/-- **Kato (i), Kato's conclusion and (K2) for the same retained print**: from the existential
bundle, Thm. 13.5(2), modularity, Serre's theorem and `det T₂E = κ`, for non-CM `E` there is one
retained print `P` (not the zero print, when `N ≠ 0`) with R1, whose Iwasawa classes satisfy
hypothesis (i) for every family and constituent, satisfy the conclusion of Thm. 13.4(1)(2), and
satisfy the (K2) divisibility at every height-one prime `𝔭 ∌ 2`, under the remaining
per-family hypotheses of `k2_divisibility` (`FEData`, `GoodLocalBound`, `LocFreeDual`). -/
theorem appEPrintRecip_kato (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hmod : IsModular E) (hS : SerreThm3) (hdet : DetTateTwoCyclotomic E) (hE : HasNoCM E)
    {N : ℕ} (hB : KatoAppEPrintRecip E N) :
    ∃ P : KatoRetainedPrint E N, KatoRecipCyc P ∧
      (∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e), KatoHypI E fam hN x (iwClass fam hN x P he hv) ∧
          KatoIwConclusion E fam hN x (iwClass fam hN x P he hv)) ∧
      (∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e) (D : FEData E N), GoodLocalBound E fam hN x →
        ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 →
          ∀ {h : IwHPrim E fam hN x 1 →ₗ[Lambda] Lambda}, LocFreeDual (p := 𝔭) _ h →
            lenAt 𝔭 (HCSx E fam hN x 2) ≤
              lenAt 𝔭 (HCSx E fam hN x 1 ⧸
                Submodule.span Lambda {D.FE • ZFx fam hN x P he hv})) := by
  obtain ⟨P, hR, hK⟩ := hB
  refine ⟨P, hR, fun fam hN x e he hv => ?_,
    fun fam hN x e he hv D hgood 𝔭 _ hht h2 h hfree => ?_⟩
  · have hI := katoHypI_of_recipCyc h135 hmod hR fam hN x he hv
    exact ⟨hI, hK hE fam hN x he hv hI (katoHypV_of_serre E fam hN x hS hE hdet)⟩
  · exact k2_divisibility_at hK hE fam hN x he hv
      (katoHypI_of_recipCyc h135 hmod hR fam hN x he hv)
      (katoHypV_of_serre E fam hN x hS hE hdet) D hgood 𝔭 hht h2 hfree

end ZInQ.Manuscript.AppEK1
