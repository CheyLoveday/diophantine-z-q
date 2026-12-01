import ZInQKernel.Contrib.OneProof.AppEK1.CentralKummerTwo

/-!
# Kato's reciprocity law (R2): the central de Rham line on the retained classes, and (K3)

The second clause of the reciprocity leaf for the retained Kato classes, stated in consequence
form on the same retained print `P` as the cyclotomic clause R1 (`KatoRecipCyc`) and Kato's
Thm. 13.4 (`KatoThm13_4IwAt`), and the manuscript's consequence (K3) for that print
(`diophantine_zq.tex`, App. E, Prop. `ex:app-kato-system`, tex 6876–6888, proved in paragraph 6,
tex 7108–7204).

## The print

`KatoRecipCentral P`: there are fixed real and imaginary periods `Ω⁺, |Ω⁻| > 0`, one injective
`ℤ₂`-linear functional `ex_τ : L2 τ → ℚ₂` for each local type `τ` at two (`L2 τ = H¹(ℚ₂, T_τ) ⧸
H¹_f`, defined in the companion local file), and a bound `B`, all fixed before any family, such that for every
binary family, constituent `x` (parameter `h = h(x)`), retained exponent `e` and every
identification `ι` of the central coefficients with `T₂B_τ` over `G_{ℚ₂}` (`CentralComparison`,
`τ` the local type of `h`), there are `u ∈ ℚ₂ˣ` with `|v₂(u) - 2e| ≤ B` and `r ∈ ℚ` with
`r = L_{prime(2N)}(E, χ_h, 1)/(Ω^{sgn h} √h)` (`CentralLValue`), and
`ex_τ(loc₂ y_x(0) mod H¹_f) = u · r`.

Here `y_x(0) = (y_{0,i})_i` is the central level (`n = 2`, `Γ_2 = 1`) of the primitive Iwasawa
class `y_{2^∞}` (`yInf`), i.e. the unnormalized corestriction of `z_{4|h|} ⊗ e_χ` to `ℚ`, and
`loc₂` is restriction along `locMap : G_{ℚ₂} → G_{ℚ,S}` followed by `ι` (`centralLoc`).

## Source and page reading

K. Kato, *`p`-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), 117–290, read from the open-access Numdam scan (volume page = scan index + 116, index
from 0). **Page reading: READ** for
* Thm. 9.7, p. 189: `exp*` sends the image of `_{c,d}z_m^{(p)}(f, r, r', ξ, S)` to the zeta modular
  form `_{c,d}z_m(f, r, r', ξ, S) ∈ S(f) ⊗ ℚ(ζ_m)` (for `1 ≤ r ≤ k - 1`, one of `r, r'` equal to
  `k - 1`; for `k = 2`, `r = r' = 1`; no restriction on `p`);
* Thm. 6.6, p. 163: `Σ_b χ(b) per_f(σ_b(_{c,d}z_m))^± = L_S(f*, χ, r)(2πi)^{k-r-1} γ^±` with
  `± = (-1)^{k-r-1} χ(-1)` and, for `ξ ∈ SL₂(ℤ)`,
  `γ = (c² - c^u χ̄(c))(d² - d^v χ̄(d)) δ(f, r', ξ)`;
* Prop. 8.12, p. 186: the norm relation of the `p`-adic zeta elements (used through (E.1));
* §14.13, p. 242: `exp*` kills `H¹_f(ℚ_p, V)` ([BK2, §3]) and `H¹(ℚ_p, V)/H¹_f` is one-dimensional;
  "if `L_{p}(f, k - r) ≠ 0`, the image of `z_γ^{(p)}` in `H¹(ℚ_p, V)/H¹_f` is not zero".
**Page reading: UNREAD** for Bloch–Kato (Grothendieck Festschrift I, 1990), §3 ("`exp*` kills
`H¹_f`", the converse `ker exp* = H¹_f` on the de Rham line) and Ex. 3.11 (`H¹_f` is the Kummer
image): the book is not open access and these numbers are recalled, not checked.

## Recorded departures

1. Consequence form: `exp*`, `per_f` and the de Rham comparison are not formalized. The composite
   "`exp*` on `H¹(ℚ₂, T_τ)/H¹_f` followed by the period on the Betti line" is the injective
   functional `ex_τ`; it exists because `exp*` kills `H¹_f` and `H¹/H¹_f` has rank one (p. 242),
   and it is injective because `ker exp* = H¹_f` (Bloch–Kato §3, UNREAD).
2. Kato's §14.13 treats his own `z_γ^{(p)}` for the newform with trivial character; R2 applies
   Thms. 9.7 and 6.6 at level `4|h|` with the character `χ_h` (manuscript (K12)–(K14)); there is no
   comparison of varying newforms.
3. `u` collects the retained smoothing factor `γ = (c² - cχ̄(c))(d² - dχ̄(d))δ(f, 1, ξ)` with
   `c = d = 1 + 2^e·3N_odd F` (`χ_h(c) = 1`, so each factor has valuation exactly `e`), the fixed
   symbol value `δ(f, 1, ξ)^±` (nonzero, chosen with the retained print), the fixed lattice and
   period comparisons, the Gauss-basis change `√(Δ_h/h)` and the change of local generator inside
   the square class (manuscript, tex 7186–7204). Hence `|v₂(u) - 2e| ≤ B` with `B` fixed.
4. `r` is normalized with the partial value `L_{prime(2N)}(E, χ_h, 1)` of the Dirichlet twist
   (`famDirChar`, level `4|h|`): for odd squarefree `h` the primes of `h` are ramified for `χ_h`,
   so `L_{prime(2Nd)} = L_{prime(2N)}`. The text's `L(E, χ_x, 1)` differs from it by the finitely
   many omitted Euler factors at `2N`, which are nonzero at `s = 1`; that comparison (and the one
   with `L_*(h)` of `CentralNormalization`) is not formalized here.
5. The local coefficients: `T_τ = T₂B_τ` for the twist `B_τ = E^{(r_τ)}` over `ℚ₂`
   (the local file of this development). The identification of the central global coefficients
   `ℤ[Γ_2](χ_x κ⁻¹) ⊗ E(ℚ_S)[2^i] = E[2^i](χ_h)` with `B_τ[2^i]` over `G_{ℚ₂}` (point embedding
   along the chosen decomposition embedding, twist by `√r_τ`) is not built; R2 quantifies over
   all such identifications (`CentralComparison`: equivariant additive isomorphisms compatible in
   `i`). Two of them differ by a `G_{ℚ₂}`-automorphism of `T₂B_τ`, which preserves `H¹_f` and acts
   on the rank-one `L2 τ` by a unit, so the clause for one identification gives it for all with the
   same `B`.
6. `Ω^{sgn h}√h` is `Ω⁺√h` for `h > 0` and `-|Ω⁻|√|h|` for `h < 0` (`Ω⁻ = i|Ω⁻|`, `√h = i√|h|`),
   tex 7176–7181 (`centralPeriod`).

## Results

* `centralLoc_mem_H1f_iff`, `k3_of_recipCentral`: **(K3)** for the same `P`:
  `loc₂ y_x(0) ∈ H¹_f ⇔ L_{prime(2N)}(E, χ_x, 1) = 0`, and when the value is nonzero
  `v₂ ex_τ(loc₂ y_x(0)) = v₂(L_{prime(2N)}(E, χ_x, 1)/(Ω^{sgn h}√h)) + 2e + ε_h` with
  `|ε_h| ≤ B`, `B` depending only on the fixed data.
* `not_recipCentral_zero`: **non-vacuity** — the zero print fails R2 as soon as one constituent with
  a central identification has `L_{prime(2N)}(E, χ_x, 1) ≠ 0`.
* `KatoAppEPrintRecipCentral E N = ∃ P, KatoRecipCyc P ∧ KatoRecipCentral P ∧ KatoThm13_4IwAt P`,
  and `appEPrintRecipCentral_kato`: Kato (i), Kato's conclusion, (K2) and (K3) for that same `P`.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.PoleS12
open ZInQ.Manuscript.RC.Uniform (Lambda)

attribute [local instance] levTop continuousSMul_lev

/-! ### Congruence of cochain maps -/

theorem contCochainsMap_congr {G H M N : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul ℤ M] [ContinuousSMul G M]
    [AddCommGroup N] [DistribMulAction H N] [TopologicalSpace N] [ContinuousAdd N]
    [ContinuousConstSMul ℤ N] [ContinuousSMul H N] {φ φ' : H →ₜ* G} {f f' : M →ₗ[ℤ] N}
    (hφ : φ = φ') (hf : f = f') (hc : Continuous f) (hc' : Continuous f')
    (h : ∀ (a : H) (m : M), f (φ a • m) = a • f m)
    (h' : ∀ (a : H) (m : M), f' (φ' a • m) = a • f' m) :
    contCochainsMap φ f hc h = contCochainsMap φ' f' hc' h' := by
  subst hφ hf
  rfl

/-! ### The local type of an odd parameter -/

theorem odd_sq_zmod8 (y : ZMod 8) : (2 * y + 1) * (2 * y + 1) = 1 := by
  revert y
  decide

theorem odd_mul_self_zmod8 {h : ℤ} (hodd : Odd h) : ((h : ZMod 8)) * (h : ZMod 8) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  push_cast
  exact odd_sq_zmod8 k

/-- The class modulo `8` of an odd integer, as a unit. -/
def oddUnit8 (h : ℤ) (hodd : Odd h) : LocType2 :=
  ⟨h, h, odd_mul_self_zmod8 hodd, odd_mul_self_zmod8 hodd⟩

/-- **The local type at two of the constituent `x`**: the class of `h(x)` modulo `8`, i.e. its
square class in `ℚ₂ˣ` (for odd `h`). Within a binary family it does not depend on `x`
(`BinaryFamily.local_sq` at `p = 2`). -/
def famLocType {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : LocType2 :=
  oddUnit8 (fam.h x) (fam.odd x)

/-! ### The central coefficients at two and the class `loc₂ y_x(0)` -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2) (τ : LocType2)

/-- **An identification of the central coefficients with `T₂B_τ` over `G_{ℚ₂}`**: for each
precision `i`, an additive isomorphism from the central constituent module
`ℤ[Γ_2](χ_x κ⁻¹) ⊗ E(ℚ_S)[2^i]` (`PrimMod … 0 i`, with `Γ_2 = 1`) onto `B_τ(ℚ̄₂)[2^i]`, equivariant
along `locMap : G_{ℚ₂} → G_{ℚ,S}`, and compatible with the precision maps (`P ↦ 2P` on the local
side). -/
structure CentralComparison where
  toEquiv : ∀ i : ℕ, PrimMod E fam hN x 0 i ≃+ TorsAlg QTwo (locCurve E τ) (2 ^ i)
  equivariant : ∀ (i : ℕ) (σ : GTwo) (m : PrimMod E fam hN x 0 i),
    toEquiv i (locMap ℚ (familyPlaces fam) placeTwo σ • m) = σ • toEquiv i m
  compat : ∀ (i : ℕ) (m : PrimMod E fam hN x 0 (i + 1)),
    toEquiv i (precMap E (primAction fam hN x 0) i m) =
      twoMulTors (locCurve E τ) i (toEquiv (i + 1) m)

variable {E fam hN x τ}

/-- The identification at precision `i`, as a `ℤ`-linear map. -/
def centralCoef (ι : CentralComparison E fam hN x τ) (i : ℕ) :
    PrimMod E fam hN x 0 i →ₗ[ℤ] TorsAlg QTwo (locCurve E τ) (2 ^ i) :=
  (ι.toEquiv i).toAddMonoidHom.toIntLinearMap

theorem centralCoef_equivariant (ι : CentralComparison E fam hN x τ) (i : ℕ) :
    ∀ (σ : GTwo) (m : PrimMod E fam hN x 0 i),
      centralCoef ι i (locMap ℚ (familyPlaces fam) placeTwo σ • m) = σ • centralCoef ι i m :=
  ι.equivariant i

/-- `loc₂` at precision `i`: restriction along `locMap` followed by the identification. -/
abbrev centralLocH1 (ι : CentralComparison E fam hN x τ) (i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x 0 i) 1 ⟶ LocH1 E τ i :=
  contCohomologyMap (locMap ℚ (familyPlaces fam) placeTwo) (centralCoef ι i)
    continuous_of_discreteTopology (centralCoef_equivariant ι i) 1

theorem centralLocH1_comp_prec (ι : CentralComparison E fam hN x τ) (i : ℕ) :
    centralLocH1 ι (i + 1) ≫ locTrans E τ i = precH1P E fam hN x 0 i ≫ centralLocH1 ι i := by
  simp only [centralLocH1, locTrans, precH1P]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  have e1 := contCochainsMap_comp (locMap ℚ (familyPlaces fam) placeTwo) (centralCoef ι (i + 1))
    continuous_of_discreteTopology (centralCoef_equivariant ι (i + 1))
    (ContinuousMonoidHom.id GTwo) (twoMulTors (locCurve E τ) i) continuous_of_discreteTopology
    (twoMulTors_smul (locCurve E τ) i)
  have e2 := contCochainsMap_comp (ContinuousMonoidHom.id (GKS ℚ (familyPlaces fam)))
    (precMap E (primAction fam hN x 0) i) continuous_of_discreteTopology
    (precMap_smul E (primAction fam hN x 0) i) (locMap ℚ (familyPlaces fam) placeTwo)
    (centralCoef ι i) continuous_of_discreteTopology (centralCoef_equivariant ι i)
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ 1)
    (e1.symm.trans ((contCochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl)
      (LinearMap.ext fun m => (ι.compat i m).symm) _ _ _ _).trans e2))

/-- **`loc₂ y_x(0) ∈ H¹(ℚ₂, T₂B_τ)`**: the central level of `y_{2^∞}` at every precision, restricted
to `G_{ℚ₂}` and identified with `T₂B_τ` by `ι`. -/
def centralLoc (ι : CentralComparison E fam hN x τ) (P : KatoRetainedPrint E N) {e : ℕ}
    (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) : LocLim E τ :=
  ⟨fun i => (centralLocH1 ι i).hom ((yInf E fam hN x P he hv).1 0 i), fun i => by
    change (centralLocH1 ι (i + 1) ≫ locTrans E τ i).hom _ = _
    rw [centralLocH1_comp_prec, ModuleCat.hom_comp, LinearMap.comp_apply,
      ((yInf E fam hN x P he hv).2 0 i).1]⟩

theorem centralLoc_apply (ι : CentralComparison E fam hN x τ) (P : KatoRetainedPrint E N)
    {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (i : ℕ) :
    (centralLoc ι P he hv : ∀ j, LocH1 E τ j) i = (centralLocH1 ι i).hom (yLev E fam hN x P e 0 i) := by
  rw [← yInf_apply fam hN x P he hv]
  rfl

end Central

/-! ### The normalized central value -/

/-- `Ω^{sgn h} √h`: `Ω⁺√h` for `h > 0`, and `Ω⁻√h = -|Ω⁻|√|h|` for `h < 0`
(`Ω⁻ = i|Ω⁻|`, `√h = i√|h|`). -/
def centralPeriod (Ωp Ωm : ℝ) (h : ℤ) : ℂ :=
  if 0 < h then ((Ωp * Real.sqrt h : ℝ) : ℂ) else ((-(Ωm * Real.sqrt |(h : ℝ)|) : ℝ) : ℂ)

theorem centralPeriod_ne_zero {Ωp Ωm : ℝ} (hp : 0 < Ωp) (hm : 0 < Ωm) {h : ℤ} (hh : h ≠ 0) :
    centralPeriod Ωp Ωm h ≠ 0 := by
  unfold centralPeriod
  split_ifs with h0
  · have : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast h0)
    exact_mod_cast (mul_pos hp this).ne'
  · have : 0 < Real.sqrt |(h : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hh))
    exact_mod_cast (neg_ne_zero.mpr (mul_pos hm this).ne')

/-- **`r = L_{prime(2N)}(E, χ_h, 1)/(Ω^{sgn h} √h)`**: some entire continuation `F` of the
partial twisted `L`-series `∑_{(n, 2N) = 1} a_n(E) χ_h(n) n^{-s}` (`χ_h = famDirChar`, modulus
`4|h|`) has `F(1) = r · Ω^{sgn h} √h`. -/
def CentralLValue (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (Ωp Ωm : ℝ) (r : ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      F s = LSeries (twistedCoeffS E (2 * N).primeFactors (famDirChar fam hN x)) s) ∧
    F 1 = (r : ℂ) * centralPeriod Ωp Ωm (fam.h x)

/-- Two entire continuations of the same `L`-series agree (identity theorem). -/
theorem entire_continuation_unique {f : ℕ → ℂ} {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hFe : ∀ s : ℂ, 3 / 2 < s.re → F s = LSeries f s)
    (hGe : ∀ s : ℂ, 3 / 2 < s.re → G s = LSeries f s) : F = G := by
  have hFa : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have hGa : AnalyticOnNhd ℂ G Set.univ := fun z _ => hG.analyticAt z
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have hev : F =ᶠ[nhds (2 : ℂ)] G := by
    filter_upwards [hopen.mem_nhds h2] with s hs
    rw [hFe s hs, hGe s hs]
  funext z
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ z)

theorem famH_ne_zero' {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : fam.h x ≠ 0 := by
  intro h0
  have := fam.odd x
  rw [h0] at this
  simp at this

/-- **The normalized value vanishes exactly when `L_{prime(2N)}(E, χ_h, 1) = 0`.** -/
theorem centralLValue_eq_zero_iff {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N}
    {hN : N ≠ 0} {x : Fin fam.b → ZMod 2} {Ωp Ωm : ℝ} (hp : 0 < Ωp) (hm : 0 < Ωm) {r : ℚ}
    (hL : CentralLValue E fam hN x Ωp Ωm r) :
    r = 0 ↔ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x) := by
  obtain ⟨F, hFd, hFe, hF1⟩ := hL
  constructor
  · rintro rfl
    exact ⟨F, hFd, hFe, by rw [hF1]; simp⟩
  · rintro ⟨G, hGd, hGe, hG1⟩
    rw [← entire_continuation_unique hFd hGd hFe hGe, hF1] at hG1
    have hP := centralPeriod_ne_zero hp hm (famH_ne_zero' fam x)
    exact_mod_cast (mul_eq_zero.mp hG1).resolve_right hP

/-! ### The print -/

/-- **Kato's reciprocity law, clause R2 (the central de Rham line)** for a retained print `P`
(PRINT; Kato, Astérisque 295 (2004), Thm. 9.7, p. 189 and Thm. 6.6, p. 163 at level `4|h|`, via
Prop. 8.12, p. 186, and §14.13, p. 242: **page reading READ**; Bloch–Kato §3 and Ex. 3.11:
**page reading UNREAD**). Fixed before every family: the periods `Ω⁺, |Ω⁻|`, one injective
functional `ex_τ : L2 τ → ℚ₂` per local type at two, and the bound `B`. For every family,
constituent `x`, retained exponent `e` and identification `ι` of the central coefficients at two,
`ex_τ(loc₂ y_x(0) mod H¹_f) = u · r` with `|v₂(u) - 2e| ≤ B` and
`r = L_{prime(2N)}(E, χ_h, 1)/(Ω^{sgn h}√h)`. Departures are listed in the module docstring. -/
def KatoRecipCentral {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (P : KatoRetainedPrint E N) :
    Prop :=
  ∃ (Ωp Ωm : ℝ) (ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2]) (B : ℕ),
    0 < Ωp ∧ 0 < Ωm ∧ (∀ τ, Function.Injective (ex τ)) ∧
    ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
      (hv : N.factorization 2 ≤ e) (ι : CentralComparison E fam hN x (famLocType fam x)),
      ∃ (u : ℚ_[2]) (r : ℚ), u ≠ 0 ∧ |u.valuation - 2 * (e : ℤ)| ≤ B ∧
        CentralLValue E fam hN x Ωp Ωm r ∧
        ex (famLocType fam x) (L2.mk E _ (centralLoc ι P he hv)) = u * (r : ℚ_[2])

/-! ### (K3) -/

section K3

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {τ : LocType2}

/-- **The central class lies in `H¹_f` exactly when the central value vanishes**, from one instance
of R2. -/
theorem centralLoc_mem_H1f_iff {Ωp Ωm : ℝ} (hp : 0 < Ωp) (hm : 0 < Ωm)
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hinj : Function.Injective ex) {c : LocLim E τ} {u : ℚ_[2]}
    {r : ℚ} (hu : u ≠ 0) (hL : CentralLValue E fam hN x Ωp Ωm r)
    (hc : ex (L2.mk E τ c) = u * (r : ℚ_[2])) :
    c ∈ H1f E τ ↔ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x) := by
  rw [← centralLValue_eq_zero_iff hp hm hL, ← L2.mk_eq_zero_iff]
  constructor
  · intro h0
    rw [h0, map_zero] at hc
    have := (mul_eq_zero.mp hc.symm).resolve_left hu
    exact_mod_cast this
  · intro hr
    apply hinj
    rw [hc, map_zero, hr, Rat.cast_zero, mul_zero]

/-- **The valuation of the central dual exponential** for a nonzero central value. -/
theorem valuation_centralLoc {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} {c : LocLim E τ} {u : ℚ_[2]}
    {r : ℚ} (hu : u ≠ 0) (hr : r ≠ 0) (hc : ex (L2.mk E τ c) = u * (r : ℚ_[2])) :
    (ex (L2.mk E τ c)).valuation = u.valuation + padicValRat 2 r := by
  rw [hc, Padic.valuation_mul hu (by exact_mod_cast hr), Padic.valuation_ratCast]

end K3

/-- **(K3) for the print**: from R2 for `P`, with the fixed functionals `ex_τ`, periods and bound
`B`: for every family, constituent `x`, retained exponent `e` and central identification,
`loc₂ y_x(0) ∈ H¹_f ⇔ L_{prime(2N)}(E, χ_x, 1) = 0` (a zero central value gives zero dual
exponential, and conversely), and for a nonzero value
`v₂ ex_τ(loc₂ y_x(0)) = v₂(r) + 2e + ε_h`, `r = L_{prime(2N)}(E, χ_x, 1)/(Ω^{sgn h}√h)`,
with `|ε_h| ≤ B` (manuscript (K3), tex 6876–6888, for the primitive class; the unused-prime factors
`#E^h(𝔽_q)` and `F_E(0)` of (K3) enter through (E.1), `k1_e1`, and `F_E`). -/
theorem k3_of_recipCentral {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {P : KatoRetainedPrint E N} (hR : KatoRecipCentral P) :
    ∃ (Ωp Ωm : ℝ) (ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2]) (B : ℕ),
      0 < Ωp ∧ 0 < Ωm ∧ (∀ τ, Function.Injective (ex τ)) ∧
      ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e) (ι : CentralComparison E fam hN x (famLocType fam x)),
        (centralLoc ι P he hv ∈ H1f E (famLocType fam x) ↔
          LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) ∧
        (¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x) →
          ∃ (r : ℚ) (ε : ℤ), r ≠ 0 ∧ CentralLValue E fam hN x Ωp Ωm r ∧ |ε| ≤ B ∧
            (ex (famLocType fam x) (L2.mk E _ (centralLoc ι P he hv))).valuation =
              padicValRat 2 r + 2 * (e : ℤ) + ε) := by
  obtain ⟨Ωp, Ωm, ex, B, hp, hm, hinj, h⟩ := hR
  refine ⟨Ωp, Ωm, ex, B, hp, hm, hinj, fun fam hN x e he hv ι => ?_⟩
  obtain ⟨u, r, hu, hB, hL, hc⟩ := h fam hN x he hv ι
  refine ⟨centralLoc_mem_H1f_iff hp hm (hinj _) hu hL hc, fun hnv => ?_⟩
  have hr : r ≠ 0 := fun h0 => hnv ((centralLValue_eq_zero_iff hp hm hL).mp h0)
  refine ⟨r, u.valuation - 2 * (e : ℤ), hr, hL, hB, ?_⟩
  rw [valuation_centralLoc hu hr hc]
  ring

/-! ### Non-vacuity -/

/-- The central class of the zero retained print is zero. -/
theorem centralLoc_zero {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
    {x : Fin fam.b → ZMod 2} {τ : LocType2} (ι : CentralComparison E fam hN x τ) (c : ℕ) {e : ℕ}
    (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) :
    centralLoc ι (KatoRetainedPrint.zero E N c) he hv = 0 := by
  have hy : yInf E fam hN x (KatoRetainedPrint.zero E N c) he hv = 0 := by
    apply Subtype.ext
    funext k i
    rw [yInf_apply]
    exact map_zero _
  apply Subtype.ext
  funext i
  change (centralLocH1 ι i).hom ((yInf E fam hN x _ he hv).1 0 i) = 0
  rw [hy]
  exact map_zero _

/-- **Non-vacuity of R2**: the zero retained print does not satisfy R2 as soon as some constituent
admitting a central identification at two has `L_{prime(2N)}(E, χ_x, 1) ≠ 0`. -/
theorem not_recipCentral_zero {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (c : ℕ)
    (hex : ∃ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2),
      Nonempty (CentralComparison E fam hN x (famLocType fam x)) ∧
        ¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) :
    ¬ KatoRecipCentral (KatoRetainedPrint.zero E N c) := by
  rintro ⟨Ωp, Ωm, ex, B, hp, hm, hinj, h⟩
  obtain ⟨fam, hN, x, ⟨ι⟩, hnv⟩ := hex
  obtain ⟨u, r, hu, -, hL, hc⟩ := h fam hN x (le_max_left 1 (N.factorization 2))
    (le_max_right 1 (N.factorization 2)) ι
  rw [centralLoc_zero, map_zero, map_zero] at hc
  have hr : r = 0 := by exact_mod_cast (mul_eq_zero.mp hc.symm).resolve_left hu
  exact hnv ((centralLValue_eq_zero_iff hp hm hL).mp hr)

/-- **GLUE (standard, not proved here): central identifications at two exist** for every family
and constituent: `E[2^∞] ⊆ E(ℚ_S)` for `S = prime(2NF)` (Néron–Ogg–Shafarevich, when `S` contains
the bad primes; the repository's `HasFullTwoTorsion`), the point embedding along the decomposition
embedding behind `locMap`, and the twist isomorphism `E[2^i](χ_h) ≅ B_τ[2^i]` over `G_{ℚ₂}` for the
square class `τ` of `h`. -/
def CentralComparisonGlue (E : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2),
    Nonempty (CentralComparison E fam hN x (famLocType fam x))

/-- **Non-vacuity of R2, glue form**: given the central identifications, the zero retained print
fails R2 as soon as one constituent of one binary family has `L_{prime(2N)}(E, χ_x, 1) ≠ 0`. -/
theorem not_recipCentral_zero_of_glue {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (c : ℕ)
    (hG : CentralComparisonGlue E N) (hL : ∃ (fam : BinaryFamily N) (hN : N ≠ 0)
      (x : Fin fam.b → ZMod 2), ¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) :
    ¬ KatoRecipCentral (KatoRetainedPrint.zero E N c) := by
  obtain ⟨fam, hN, x, hnv⟩ := hL
  exact not_recipCentral_zero c ⟨fam, hN, x, hG fam hN x, hnv⟩

/-! ### The existential App E bundle with both reciprocity clauses -/

/-- **The App E print bundle with R1 and R2**: one retained print `P` carrying the cyclotomic
clause R1, the central clause R2, and Kato's Thm. 13.4 on its Iwasawa classes. -/
def KatoAppEPrintRecipCentral (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) : Prop :=
  ∃ P : KatoRetainedPrint E N, KatoRecipCyc P ∧ KatoRecipCentral P ∧ KatoThm13_4IwAt P

theorem KatoAppEPrintRecipCentral.toRecip {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (h : KatoAppEPrintRecipCentral E N) : KatoAppEPrintRecip E N :=
  let ⟨P, h1, _, h3⟩ := h
  ⟨P, h1, h3⟩

/-- **The witness of the bundle is not the zero print** (for `N ≠ 0`, given Thm. 13.5(2)). -/
theorem appEPrintRecipCentral_ne_zero (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ}
    [E.IsElliptic] (hmod : IsModular E) {N : ℕ} (hN : N ≠ 0) {P : KatoRetainedPrint E N}
    (hR : KatoRecipCyc P) (c : ℕ) : P ≠ KatoRetainedPrint.zero E N c :=
  appEPrintRecip_ne_zero h135 hmod hN hR c

/-- **Kato (i), Kato's conclusion, (K2) and (K3) for the same retained print**: from the bundle,
Thm. 13.5(2), modularity, Serre's theorem and `det T₂E = κ`, for non-CM `E` there is one retained
print `P` with R1 and R2 whose Iwasawa classes satisfy hypothesis (i) and the conclusion of
Thm. 13.4(1)(2) for every family and constituent, (K2) under the per-family hypotheses of
`k2_divisibility`, and whose central classes satisfy (K3). -/
theorem appEPrintRecipCentral_kato (h135 : KatoThm13_5_2) {E : WeierstrassCurve ℚ}
    [E.IsElliptic] (hmod : IsModular E) (hS : SerreThm3) (hdet : DetTateTwoCyclotomic E)
    (hE : HasNoCM E) {N : ℕ} (hB : KatoAppEPrintRecipCentral E N) :
    ∃ P : KatoRetainedPrint E N, KatoRecipCyc P ∧ KatoRecipCentral P ∧
      (∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e), KatoHypI E fam hN x (iwClass fam hN x P he hv) ∧
          KatoIwConclusion E fam hN x (iwClass fam hN x P he hv)) ∧
      (∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
        (hv : N.factorization 2 ≤ e) (D : FEData E N), GoodLocalBound E fam hN x →
        ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 →
          ∀ {h : IwHPrim E fam hN x 1 →ₗ[Lambda] Lambda}, LocFreeDual (p := 𝔭) _ h →
            lenAt 𝔭 (HCSx E fam hN x 2) ≤
              lenAt 𝔭 (HCSx E fam hN x 1 ⧸
                Submodule.span Lambda {D.FE • ZFx fam hN x P he hv})) ∧
      ∃ (Ωp Ωm : ℝ) (ex : ∀ τ : LocType2, L2 E τ →ₗ[ℤ_[2]] ℚ_[2]) (B : ℕ),
        0 < Ωp ∧ 0 < Ωm ∧ (∀ τ, Function.Injective (ex τ)) ∧
        ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
          (hv : N.factorization 2 ≤ e) (ι : CentralComparison E fam hN x (famLocType fam x)),
          (centralLoc ι P he hv ∈ H1f E (famLocType fam x) ↔
            LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) ∧
          (¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x) →
            ∃ (r : ℚ) (ε : ℤ), r ≠ 0 ∧ CentralLValue E fam hN x Ωp Ωm r ∧ |ε| ≤ B ∧
              (ex (famLocType fam x) (L2.mk E _ (centralLoc ι P he hv))).valuation =
                padicValRat 2 r + 2 * (e : ℤ) + ε) := by
  obtain ⟨P, hR, hC, hK⟩ := hB
  refine ⟨P, hR, hC, fun fam hN x e he hv => ?_,
    fun fam hN x e he hv D hgood 𝔭 _ hht h2 h hfree => ?_, k3_of_recipCentral hC⟩
  · have hI := katoHypI_of_recipCyc h135 hmod hR fam hN x he hv
    exact ⟨hI, hK hE fam hN x he hv hI (katoHypV_of_serre E fam hN x hS hE hdet)⟩
  · exact k2_divisibility_at hK hE fam hN x he hv
      (katoHypI_of_recipCyc h135 hmod hR fam hN x he hv)
      (katoHypV_of_serre E fam hN x hS hE hdet) D hgood 𝔭 hht h2 hfree

end ZInQ.Manuscript.AppEK1
