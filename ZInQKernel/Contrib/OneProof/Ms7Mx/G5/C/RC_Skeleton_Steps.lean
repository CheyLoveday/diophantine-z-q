import ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
attribute [local instance] Nat.fact_prime_two

/-- **The inputs of the deduction about the data `D`, one field per step.** -/
structure RCStepsNB {ℓ : ℕ} (D : RCData ℓ) : Prop where
  /-- **Normalized central values** (lines 1825–1830; ELLIOT/GLUE, the normalization by the fixed
  periods; lane RC11-even): at odd `h`, `L_*(h) = 0` exactly when `L(E^{(h)}, 1) = 0` (only odd
  twists are used). -/
  lstar_ne_zero_iff : ∀ h : ℤ, h ≠ 0 → Odd h → (D.Lstar h ≠ 0 ↔ AnalyticRank (Etw ℓ h) 0)
  /-- **The genus partner** (lines 2404–2408; ELLIOT, via the nonvanishing proposition; lane
  RC13-nonvanishing): `h_* < 0` with `L_*(h_*) ≠ 0`. -/
  genus_partner : D.hstar < 0 ∧ D.Lstar D.hstar ≠ 0
  /-- **Visibility (O.8)** (App F `ex:app-visibility`, lines 9407–9445; ELLIOT, resting on
  Cai–Shu–Tian Thm 1.1 and (3.8) via Cornut–Jetchev Thm 3.1; lane RC12-odd): one constant
  `C_det` such that at every stage and admissible `D`, `v₂ a_M(D) < M` implies
  `ord_{s=1} L(E^{(D)}, s) = 1` and `j_gen(D) ≤ v₂ a_M(D) + C_det`. -/
  visibility : ∃ Cdet : ℤ, ∀ θ : ℕ, ∀ Dd : ℤ, D.admissible θ Dd → vZ (D.aθ θ Dd) < D.Mθ θ →
    AnalyticRank (Etw ℓ Dd) 1 ∧ (D.jgen Dd : WithTop ℤ) ≤ vZ (D.aθ θ Dd) + Cdet
  /-- **Arbitrarily advanced stages** ((3.7) and the nonprincipal ultrafilter: App G 10190–10191,
  App F 8233, 8400–8401; ELLIOT; batch 3, GenusOdd): `M_θ → ∞` along the ultrafilter. -/
  stages_advance : Tendsto D.Mθ (D.stages : Filter ℕ) atTop
  /-- **`D = 1` lies in every moving support** (line 2586, App F 8209–8212; ELLIOT; lane RC12-odd):
  `(1/ℓ₀) = 1`. -/
  one_admissible : ∀ θ : ℕ, D.admissible θ 1
  /-- **The final companion** (lines 2595–2603, 2720–2721; ELLIOT: "a separate even symbol on
  negative discriminants square at `2N`, excluding the fixed odd support, the ramification support
  of `E[8]`, and the exceptional imaginary fields. Choose a unit `k` of this symbol. Then
  `L(E^{(k)},1) ≠ 0`"; lanes RC2-symbols, RC11-even, RC13-nonvanishing). Used only in the remaining
  branch. Recorded: `k` is a negative squarefree integer, `k ≡ 1 (mod 4)` and a unit square at
  every prime of `2N` (a negative odd fundamental discriminant square at `2N`, as for the companions
  of tex 2349–2352), `K = ℚ(√k) ≠ ℚ(i), ℚ(√−3)`, the primes of `k` lie in the fixed support, `k` is
  prime to `h_*` (the fixed odd support contains the primes of `h_*`, tex 2460–2462), and
  `L(E^{(k)},1) ≠ 0`. The congruence, the squares at `2N` and the coprimality are the conditions
  under which Cai–Shu–Tian applies at the final `k` (used by the shared layer's GenusOdd). -/
  companion : ¬ D.OddEmptyUnit → D.kfin < 0 ∧ Squarefree D.kfin ∧ D.kfin ≠ -1 ∧
    D.kfin ≠ -3 ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ D.kfin → p ∈ D.S) ∧ D.kfin % 4 = 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → UnitSquareAt p D.kfin) ∧
    IsCoprime D.kfin D.hstar ∧ AnalyticRank (Etw ℓ D.kfin) 0
  /-- **The Gross–Zagier comparison (3.4) with the fixed `k`** (lines 2436–2440, used at 2692–2693
  and App G 10871–10876; PRINT: Cai–Shu–Tian, Algebra & Number Theory 8 (2014), Theorem 1.1 (the
  blueprint's `CST.CSTThm11Split`), applied twice, plus ELLIOT's index-at-most-two comparison;
  batch 3, GenusOdd): for a known simple zero `h` of the prepared filter, prime to the support,
  with every prime of `h` split in `K` and `L_*(hk) ≠ 0`,
  `2j_rc(h,k) − 2j_gen(h) = v₂L_*(hk) − v₂L_*(h_*) + ε`, `|ε| ≤ 2`, "up to the one fixed initial
  period convention": that convention is the constant `C_per` (in App G it is part of
  `C_{H,final}`). -/
  gz_comparison : ∃ Cper : ℤ, ∀ h : ℤ, D.prepared h → AnalyticRank (Etw ℓ h) 1 →
    D.Lstar (h * D.kfin) ≠ 0 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ h → q ∉ D.S ∧ jacobiSym D.kfin q = 1) →
    ∃ ε : ℤ, |ε| ≤ 2 ∧ 2 * D.jrc h D.kfin - 2 * D.jgen h =
      padicValRat 2 (D.Lstar (h * D.kfin)) - padicValRat 2 (D.Lstar D.hstar) + Cper + ε
  /-- **The final family (3.9)** (Proposition `ex:sec7-final-family`, lines 2674–2712, App G
  10792–10858; ELLIOT; batch 3, AppGEndpoints, with lanes RC2-symbols (addresses), RC3-ksplit (the
  K-split seed), RC12-odd, RC11-even, RC13-nonvanishing). In the remaining branch, constants
  `C_o, C_e` fixed before `b`, and for every sufficiently large `b` one family over `𝔽₂^b`
  satisfying (3.9). -/
  final_family : ¬ D.OddEmptyUnit → ∃ Co Ce : ℤ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ F : Family, F.b = b ∧ D.FinalFamilyAt Co Ce F
  /-- **The central calibration (4.6)** (Proposition `ex:arith-central-calibration`, lines
  3987–4141; ELLIOT, resting on `lem:forward-rank` (Kolyvagin Thm 1, cited statement, GLUE),
  Milne ADT I.7.3 (7.3.1) and Edixhoven Thm 5.3 / Rem 5.4.1 (lane RC9); lane RC15-central):
  one error bound
  `C_cal` such that at a known simple zero `h_x` with `L(E^{(h_x k)}, 1) ≠ 0`,
  `v₂ u_{prim,x}(0) = 2j_rc(h_x,k) − 4ω(h_x) − s(h_x) − s(h_x k) − Σ_{p|k} t_p + O(1)`,
  `0 ≤ t_p ≤ 2`. -/
  calibration : ∃ Ccal : ℤ, ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
    ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 →
      ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ Ccal ∧
        v2 (central (D.uPrim F x)) =
          ((2 * D.jrc (F.h x) D.kfin - 4 * omega (F.h x) - shaLength (Etw ℓ (F.h x)) -
            shaLength (Etw ℓ (F.h x * D.kfin)) - ∑ p ∈ D.kfin.natAbs.primeFactors, (t p : ℤ) +
              err : ℤ) : WithTop ℤ)
  /-- **The unused-prime comparison (4.7)** (Lemma `ex:arith-common-coordinate`, lines
  4142–4328; ELLIOT; lane RC15-central, with RC4-moving for the moving character): the corrected
  coordinate is a `Λ`-unit multiple of the primitive one at every character,
  `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`. -/
  common_coordinate : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b,
    ∃ ε : PowerSeries ℚ_[2], LamUnit ε ∧ D.uTilde F x = ε * D.uPrim F x
  /-- **Height-one regularity** (lines 5703–5704 "by the height-one argument above", from
  Proposition `ex:limits-uniform-lower-bound`, 4909–5205; ELLIOT; lane RC16-uniform): every
  `ũ_x` of the final family lies in `Λ[1/2]`. -/
  height_one : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b,
    InLamHalf (D.uTilde F x)
  /-- **Determinant clearing (5.9)** (Proposition `ex:limits-fixed-field-clearing`, lines
  5487–5645; ELLIOT; lane RC7-determinant, with batch 3's RankCounts (5.7) and
  PairedFunctional (the exponent `a`)): constants `c_det = a + 4(h_K + 2c_E + 2t_K)` and `d_K`
  fixed with `K` (before `M` and `b`), and, for the determinant precision `M` and the final family
  (chosen after `M`), coefficient data of `f = 2^a Δ⁴, d = η Δ Q ∈ 𝒪[G]` with the coordinates
  `ũ_x` of the family, `f` in `𝒪[G]` (coefficients tending to `0` at `−∞`), `f_x ũ_x = d_x` at
  every character, negative Laurent support of every `f_x` modulo `2^M` bounded by
  `L_T(M) = 16(d_K + 5)M`, `f_0 ∈ Λ` and `c = v₂ f_0(0) ≤ c_det`. In the blueprint's vocabulary
  (`CoordData`, `signEval`, `PoleBound`, `BaseRegular`). -/
  clearing : ∃ cdet dK : ℕ, ∀ M : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
    ∃ (C : CoordData F.b) (c : ℕ),
      (∀ x j, C.u x j = PowerSeries.coeff j (D.uTilde F x)) ∧ c ≤ cdet ∧
      (∀ g, Tendsto (C.F g) atBot (𝓝 0)) ∧
      (∀ x (n : ℤ), HasSum (fun j : ℕ => (signEval C.F x (n - j) : ℚ_[2]) * C.u x j)
        (signEval C.D x n : ℚ_[2])) ∧
      PoleBound C (16 * (dK + 5) * M) M ∧ BaseRegular C c
  /-- **The base-zero lemma** (Lemma `ex:arith-base-zero`, lines 4330–4376; ELLIOT, with the
  conductor-one height formula of Cai–Shu–Tian Thm 1.1 as PRINT; lane RC15-central): with
  `L(E^{(k)}, 1) ≠ 0` and `s₂(E/K) = 1`, if `L'(E/K, 1) = 0` (here: the blueprint's
  `ProductOrderGeTwo`, which is `L'(E/K,1) = 0` together with `L(E/K,1) = 0`) then
  `ũ_0(0) = 0`. -/
  base_zero : SelmerCorankOneOverK ℓ D.kfin → AnalyticRank (Etw ℓ D.kfin) 0 →
    ProductOrderGeTwo (Ecurve ℓ) D.kfin → ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      central (D.uTilde F 0) = 0

end ZInQ.Manuscript.RC
