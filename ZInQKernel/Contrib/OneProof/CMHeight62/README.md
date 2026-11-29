# CMHeight62: the exact height formula for an elliptic curve, and `CMHeight62` from `Step7`

`HDec.CMBranch.CMHeight62` (`Contrib/OneProof/CMBranch.lean`) is the CM height inequality of the
chain: for an elliptic curve `E/K`, a proper group model `𝒢` of `E_L` over `𝓞_L` and periods `τ_σ`
of `E` at `σ|_K` (`Im τ_σ > 0`), `h_stab(E) ≤ (1/[L:ℚ]) Σ_σ summand62 τ_σ`, where
`summand62 τ = −(1/12) log(|Δ(τ)| (Im τ)⁶)` and `Δ(τ) = (2π)¹² η(τ)²⁴` (`CMBranch.discAn`). This
directory proves, for every group model, proper or not, the exact formula

`[L:ℚ] h(M) = Σ_σ summand62 τ_σ + (1/12)(log |N_{L/ℚ}(Δ_W)| − 12 log N(Jη))`

for a metrized model `M`, a short Weierstrass model `W` of `E` over `K` and the differential `η_W`
of `−x/y`, and derives `CMHeight62` from one finite-place inequality, the named Prop `Step7`.
`Step7` is proved in the directory `CMHeight62Full`, whose `cmHeight62_unconditional` fills the
chain field `cmHeight62` (last section).

## Main results

Namespace `ZInQ.Contrib.CMHeight62`. Throughout, `K → L` are number fields, `E : PkgI3.AbVar K`
with `hdim : E.dim = 1`, and `IsPeriodAt E σ τ` (`HDec.CMBranch.IsPeriodAt`) says that `E(ℂ)_σ`
is uniformized by a lattice `c(ℤ + τℤ)`, `c ≠ 0`. The step numbers are those of the docstrings.

* `exists_metrizedModel` (`Model.lean`, step 0): every group model `𝒢 : GroupModel E L` is
  `M.model` for some `M : MetrizedModel E L 1`. No properness.
* `ShortData`, `shortData`, `ShortData.W`, `ShortData.etaW` (`ShortModel.lean`, step 2): a short
  datum is a pair of regular functions `x, y` on `E ∖ {0}` with poles of orders 2 and 3 at the
  identity place, no other poles, `y² = x³ + a x + b` and `Δ(0,0,0,a,b) ≠ 0`.
  `nonempty_shortData` gets one from `HDec.CMBranch.CMjBridges.abVar_shortSections_of_genusOne`;
  `shortData` fixes one by choice. `W = (0,0,0,a,b)` over `K` and `ShortData.W_Δ`:
  `Δ_W = −16(4a³ + 27b²)`. `ShortData.tE` is the germ of `−x/y` at the identity, in `𝔪_{E,0}`
  (`ShortData.ord_fXY`: order 1 at the identity place; `ShortData.tE_mem_maximalIdeal`).
  `ShortData.tG D 𝒢 ∈ 𝔪_ξ` is its image in `𝒢.genStalk`, the stalk of `𝒢` at the identity `ξ` of
  the generic fibre (`𝒢.genericUnit`), through `E_L → E` and `originStalkEquiv`; and
  `D.etaW 𝒢 = 𝒢.wedge ![D.tG 𝒢]`.
* `finrank_mul_modelHeight_eq` (`Archimedean.lean`, step 3): for every nonzero `η` in the Hodge
  line of `M`, `[L:ℚ] h(M) = −log N(Jη) − Σ_σ log ‖η‖_σ`, with
  `Jη = coefficientFractionalIdeal M.model hdim η hη`.
* `finrank_mul_modelHeight_eq_summand62` (`Archimedean.lean`, steps 5 and 6 in abstract form): if
  `η ≠ 0`, `D ∈ L` is nonzero and `|σ D| · ‖η‖_σ¹² = |Δ(τ_σ)| (Im τ_σ)⁶` at every `σ`, then
  `[L:ℚ] h(M) = Σ_σ summand62 τ_σ + (1/12)(log |N_{L/ℚ} D| − 12 log N(Jη))`.
* `period_comparison` (`Periods.lean`, step 1): for an analytic uniformization `Φ` of `M.model` at
  `σ` with lattice `Λ_σ = M.hodge.periods σ` and a uniformization `Φ_E` of `E` at `σ|_K` with
  lattice `Λ_E`, there is `k ≠ 0` with `ptL (χ (Φ z)) = Φ_E (k z)` and `z ∈ Λ_σ ↔ k z ∈ Λ_E`.
  `ptL` (`BcPt.lean`) is the isomorphism `E_L(ℂ)_σ ≃* E(ℂ)_{σ|K}`.
* `short_comparison`, `sigma_W_Δ` (`Short.lean`, step 4): for a uniformization `Φ_E` of `E` at
  `σ : K → ℂ` with lattice `s(ℤ + τℤ)`, `s ≠ 0`, there is `u ≠ 0` with `x(Φ_E(s z)) = u² ℘(z)` and
  `y(Φ_E(s z)) = u³ ℘'(z)/2` off the lattice `ℤτ + ℤ`; from these, `σ(Δ_W) = u¹² Δ(τ)`.
  `weierstrassCurve_ofTau_Δ` (`Discriminant.lean`): the Weierstrass curve of `ℤτ + ℤ` has
  discriminant `discAn τ`.
* `germAlong_mul_y` (`Germ.lean`): let `Φ` be an analytic uniformization of the model, and assume
  `hopen`: for every open `W` of the generic fibre, the set of `z` with `gpt 𝒢 (Φ z)` in `W` is
  open. Then for `z` near `0`, the value at `Φ z` of the chosen representative of `tG`, times `y`,
  is `−x`, both evaluated at the image point of `E(ℂ)_{σ|K}`, whenever that point is not `0`.
* `hasDerivAt_of_eventually_ψ` (`Analysis.lean`): for `u ≠ 0`, a function continuous at `0` that
  agrees with `w ↦ ψ P u (a w)` on a punctured neighbourhood of `0` has derivative `a/u` at `0`.
  Here `ψ P u` is a quotient with `ψ P u 0 = 0` (`ψ_zero`) and derivative `1/u` at `0`
  (`hasDerivAt_ψ`), equal to `−2℘/(u℘')` at `w ≠ 0` where its denominator is nonzero
  (`ratio_eq_ψ`).
* `covolume_eq_of_mem_iff` (`Covolume.lean`): for `Im τ > 0` and `a ≠ 0`, a lattice of `ℂ¹` equal
  to `a(ℤ + τℤ)` has covolume `|a|² Im τ`.
* `arch_at`, `archIdentity` (`Final.lean`): at `σ`, for `τ` with `Im τ > 0` and
  `IsPeriodAt E (σ|_K) τ`, `coeff_σ(η_W) ≠ 0` and `|σ(Δ_W)| · ‖η_W‖_σ¹² = |Δ(τ)| (Im τ)⁶`.
  `archIdentity` proves the named Prop `ArchIdentity` (`Assembly.lean`): `η_W ≠ 0` and this
  identity at every `σ`, for every `K, L`, every `E` with `E.dim = 1`, every `D`, `M` and periods
  `τ_σ`.
* `finrank_mul_modelHeight_eq_exact'` (`Final.lean`, step 6): for every short datum `D`, metrized
  model `M` and periods `τ_σ` (`Im τ_σ > 0`, `IsPeriodAt E (σ|_K) τ_σ`), `η_W ≠ 0` and the exact
  formula above holds. `finrank_mul_modelHeight_eq_exact` (`Assembly.lean`) is the same statement
  with `ArchIdentity` as a hypothesis.
* `cmHeight62_of_step7'` (`Final.lean`): `Step7 → HDec.CMBranch.CMHeight62`. The version
  `cmHeight62_of_step7` (`Assembly.lean`) takes `ArchIdentity` and `Step7`.

## Files

| File | Imports | Content |
|---|---|---|
| `Eval.lean` | Mathlib | `ev q V s`, the value of a section at `Spec ℂ → X`; composition, restriction, ring lemmas |
| `Analysis.lean` | Mathlib | Laurent expansion of `℘`, `℘'` at `0`; `ψ`, `hasDerivAt_ψ`, `ratio_eq_ψ`, `hasDerivAt_of_eventually_ψ` |
| `Covolume.lean` | `HDecomp.Analytic.Hom`, `HDecomp.Faltings.HodgeData` | `covolume_eq_of_mem_iff` |
| `Discriminant.lean` | `CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_PeriodPair_discriminant_ne_zero` (vendored), `CMBranch.Arith` | `weierstrassCurve_ofTau_Δ` |
| `Archimedean.lean` | `HDecomp.Faltings.Height`, `RC53Assist.HodgeLatticeIdeal.Fractional`, `CMBranch.Arith` | steps 3, 5, 6 (abstract): `finrank_mul_modelHeight_eq`, `sum_log_norm_eq`, `finrank_mul_modelHeight_eq_summand62` |
| `Model.lean` | `OneProof.H.TailZ`, `CMjBridgesPeriods` | step 0: `exists_metrizedModel` |
| `ShortModel.lean` | `JDescent5`, `JDescent4Genus`, `RC53Assist.HodgeLineBinding.ModelOrigin`, `RC53Assist.HodgeLineBinding.ProjectiveParameter`, `AbVarBC.Points` | step 2: `ShortData`, `shortData`, `ShortData.W`, `ShortData.tE`, `bcProj`, `ShortData.tL`, `ShortData.tG`, `ShortData.etaW` |
| `BcPt.lean` | `ShortModel` | `ptL`, `cEvalAt_ptL`, `isUniformization_ptL` |
| `Periods.lean` | `BcPt`, `Model` | step 1: `homLinearLift`, `period_comparison` |
| `Germ.lean` | `Periods`, `Eval`, `RC53Assist.HodgeLineBinding.Linearity` | `germ_pullbacks_eq`, the evaluation bridge `germAlong_mul_y` |
| `Short.lean` | `ShortModel`, `Discriminant`, `Eval` | step 4: `short_comparison`, `sigma_W_Δ` |
| `Assembly.lean` | `Archimedean`, `Model`, `ShortModel`, `CMBranch` | `ArchIdentity`, `Step7`, `finrank_mul_modelHeight_eq_exact`, `cmHeight62_of_step7` |
| `Final.lean` | `Assembly`, `Germ`, `Short`, `Analysis`, `Covolume` | `arch_at`, `archIdentity`, `finrank_mul_modelHeight_eq_exact'`, `cmHeight62_of_step7'` |

Imports outside the directory are written without the prefix `ZInQKernel.Contrib.OneProof.`,
`ZInQKernel.Contrib.` or `ZInQKernel.`. There is no umbrella module; `Final.lean` imports every
other module of the directory, directly or through the others.

## What the results assume and leave open

* **`Step7`** (`Assembly.lean`) is a named Prop, not proved in this directory: for `hdim`, a short
  datum `D`, a group model `𝒢` of `E_L` with `IsProper 𝒢.G.hom` and `hη : D.etaW 𝒢 ≠ 0`,
  `|N_{L/ℚ}(Δ_W)| ≤ N(Jη)¹²` with `Jη = coefficientFractionalIdeal 𝒢 hdim (D.etaW 𝒢) hη`. Its
  docstring adds the local reading `v_𝔭(Δ_W) ≤ 12 v_𝔭(μ)` where `ω_𝒢 = μ η_W`; that form is not
  part of the Lean statement. `Step7` is the only hypothesis of `cmHeight62_of_step7'`, and the
  properness hypothesis of `CMHeight62` is used only to apply it.
* **Inputs from the tree**, used as proved terms, not as hypotheses; the main ones are T35
  (`HDec.CMBranch.CMjBridges.uniformization_exists`),
  `ZInQ.HeightGlue.analyticUniformizationUnique_of_t35`,
  `ZInQ.HeightGlue.metrizationOfUniformization`, `ZInQ.HomUnify.homLinearLift_of_corr` with
  `AvSplit.Final.h69`, `uniformizationLeafAll_proof` and
  `ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof` (combined in this directory as
  `homLinearLift`, `Periods.lean`), `HDec.CMBranch.CMjBridges.abVar_shortSections_of_genusOne`
  with `HDec.CMBranch.CMjBridges.abVarFunctionFieldGenusOne`, and the vendored
  `kw_discriminant_ofTau_eq`. No file of the directory contains `sorry`.
* **Readings.** `Jη = coefficientFractionalIdeal 𝒢 hdim η hη`
  (`ZInQ.Contrib.RC53Assist.HodgeLatticeIdeal`) is `{a ∈ L : a • η ∈ ⋀¹ω_𝒢}`, read as
  `⋀¹ω_𝒢 = Jη · η`. `η_W` is defined as `𝒢.wedge ![D.tG 𝒢]`; the docstrings write it
  `1 ⊗ d(−x/y)`. `cmHeight62_of_step7` uses the chosen datum `shortData E hdim`; the other results
  hold for every short datum `D`.
* **Where `Step7` is proved.** `CMHeight62Full/FinalAssembly.lean` proves it as
  `ZInQ.Contrib.CMHeight62Full.step7_unconditional`, and `cmHeight62_unconditional` there is
  `cmHeight62_of_step7'` applied to it. No chain module imports this directory directly: it is
  reached through `CMHeight62Full/FinalAssembly.lean`, which imports
  `CMHeight62Full/TreeStep7.lean`, which imports `Final.lean`. The chain uses it in
  `ZInQKernel/OneProof/H/TailZ115.lean` (imported by `ZInQKernel/OneProof/H/TailZ116.lean`,
  which `ZInQKernel/OneProof/Main.lean` imports), which imports
  `CMHeight62Full/FinalAssembly.lean`; there `openResearchLeaves85_of_OpenResearchLeaves86` fills
  the field `cmHeight62` of `HDec.HSyn.OpenResearchLeaves85` (declared in
  `ZInQKernel/OneProof/H/TailZ114.lean`) with
  `ZInQ.Contrib.CMHeight62Full.cmHeight62_unconditional`. `CMHeight62Full/TreeH2.lean` and
  `CMHeight62Full/TreeH4.lean` import `ShortModel.lean` for `ShortData.tG` and `ShortData.etaW`.
* **Research note.** `docs/research/cmheight62-p1.md` records the route step by step (§2) and, in
  §4, a sketch of the finite-place argument for `Step7` with the inputs a proof needs.
