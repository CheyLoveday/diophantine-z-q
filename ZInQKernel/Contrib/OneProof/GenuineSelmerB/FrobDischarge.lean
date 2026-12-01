import ZInQKernel.Contrib.OneProof.GenuineSelmerB.FrobStage
import ZInQKernel.Contrib.OneProof.ClearingLeaf.Actual
import ZInQKernel.Contrib.OneProof.RC.Even.Calibration

/-!
# The Frobenius congruence of the clearing leaf as a theorem

Manuscript `diophantine_zq.tex` (commit `97cec7fd`), Lemma 9.7: tex 5208–5252, in particular
tex 5239–5246 (`Φ_v ≡ (1 + t)^{±1} I₂ (mod 2)` at the conjugate graph places), and tex 5456–5463
(opposite exponents at `w` and `w̄`).

The actual clearing leaf `ClearingInputsG3Q2Actual` (`ClearingLeaf/Actual.lean`) takes the
`Λ`-adic Frobenius data `L : FrobeniusBlocks` as an input, including the congruence
`hΦ : Φ_v = (1 + t)^{ε_v} I₂ + 2E_v`. Here the congruence is derived:

* the passage to the limit: `eq_of_stageMap_eventually`, `units_eq_of_stageMap_eventually`
  (PROVED): an element of `Λ` is determined by its reductions to `U`-many stages
  `A_i = Λ/(2^i, t^i)`, for a nonprincipal ultrafilter `U`;
* **`lamValue_orient`**, **`lamValue_orientBar`** (PROVED): if the `Λ`-adic character `α` of the
  model is, at a Frobenius element, the ultralimit of the genuine moving characters at the stages
  (the hypothesis `hlim`), then `α(σ_w) = 1 + t` and `α(σ_w̄) = (1 + t)⁻¹` (from `orient_one`,
  `orientBar_neg` through `stageChar_orient`, `stageChar_orientBar`); `lamValue_of_place`;
* `FrobDatum`: the genuine Frobenius data at the new places of one family, stated over a fixed
  `TateCoef C`, ultrafilter `U` and genuine moving character `Ψ` (parameters, not chosen here);
* **`FrobDatum.blocks`**, **`FrobDatum.hΦ`** (PROVED): the Frobenius blocks with `Φ_v` the matrix
  of the actual action on `𝕋 = Λ ⊗ T₂E(α)` (`frobeniusBlocksOfTate`), so the congruence is a
  theorem (`tlamMatrix_frob`);
* `ActualAtG`, **`ActualAtG.toActualAt`** (PROVED): `ActualAt` with the Frobenius fields
  (`L`, `hΦ`, `eι`, `hA`, `hdq`, `hv`, `hqq`, `hconj`) built from a `FrobDatum`;
* `ClearingInputsG3Q2ActualG D C Ψ U` and **`clearingInputsG3Q2Actual_of_G`** (PROVED): the leaf
  over the fixed `C`, `Ψ`, `U`, with the congruence no longer an input.

* `fix2_ecurve` (PROVED): every `σ ∈ G_{K,S}` fixes `E_ℓ(K_S)[2]`, since `E_ℓ(K)[2]` has four
  points (`card_two_torsion_ecurve`, from `Even.card_two_torsion_curveF`);
  `stage_frob_orient_ecurve`, `stage_frob_orientBar_ecurve` (PROVED): the stage congruences of
  `FrobStage.lean` for `E_ℓ` with no hypothesis on `E[2]`.

Remaining inputs of `FrobDatum` (hypotheses, not proved here): `pos`/`hpos` (each new
place is the orientation or its conjugate above its prime), `φ`/`hφ` (an arithmetic Frobenius lift
at each new place), `hlim` (the model's `Λ`-adic character at the Frobenius elements is the
ultralimit of the genuine stage characters), `hmodel` (the model's local block is the matrix of
the actual Frobenius on `𝕋` minus `q_v`: the identification with the family model), `hdq`, `hv`
(the model's local exponent and unit), `qq_odd`, `hconj` (the two new places above one prime are
`w` and `w̄`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Matrix NumberField IsDedekindDomain TensorProduct Filter
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap NewPlaces)
open ZInQ.Manuscript.RC.CoefModules (onePlusT)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev HasFullTwoTorsion TLam tlamBasis)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Manuscript.RC.Limits (stageMap stageIdeal Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Contrib.OneProof.ClearingLeaf

/-! ### The passage to the limit -/

/-- **An element of `Λ` is determined by its reductions to `U`-many stages** (tex 4401–4448):
for a nonprincipal ultrafilter `U`, if `a ≡ b` in `A_i = Λ/(2^i, t^i)` for `U`-many `i`, then
`a = b`. PROVED. -/
theorem eq_of_stageMap_eventually {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {a b : Lambda} (h : ∀ᶠ i in (U : Filter ℕ), stageMap i a = stageMap i b) : a = b := by
  have key : ∀ n, a - b ∈ stageIdeal n := by
    intro n
    have hn : ∀ᶠ i in (U : Filter ℕ), n ≤ i :=
      hU (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n)
    obtain ⟨i, hi, hni⟩ := (h.and hn).exists
    have hmem : a - b ∈ RingHom.ker (stageMap i) := by
      rw [RingHom.mem_ker, map_sub, hi, sub_self]
    rw [Limits.ker_stageMap] at hmem
    exact Limits.stageIdeal_antitone hni hmem
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  refine Limits.eq_zero_of_forall_two_pow_dvd fun n => ?_
  have hmem := Limits.mem_stageIdeal_iff.1 (key (max n (k + 1))) k (by omega)
  exact (pow_dvd_pow 2 (le_max_left n (k + 1))).trans hmem

/-- **A unit of `Λ` is determined by its reductions to `U`-many stages.** PROVED. -/
theorem units_eq_of_stageMap_eventually {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {a b : Lambdaˣ}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (a : Lambda) = stageMap i (b : Lambda)) : a = b :=
  Units.ext (eq_of_stageMap_eventually hU h)

/-- `1 + t ↦ 1 + t` under `Λ → A_i` (tex 2725, 2783). PROVED. -/
theorem stageMap_uLam (i : ℕ) :
    stageMap i (uLam : Lam) = ((onePlusT i : (Acoef i)ˣ) : Acoef i) := by
  rw [uLam_val, map_add, map_one, stageMap_X]
  rfl

/-- `(1 + t)⁻¹ ↦ (1 + t)⁻¹` under `Λ → A_i`. PROVED. -/
theorem stageMap_uLam_inv (i : ℕ) :
    stageMap i ((uLam⁻¹ : Lamˣ) : Lam) = ((((onePlusT i)⁻¹ : (Acoef i)ˣ)) : Acoef i) := by
  have h : Units.map (stageMap i).toMonoidHom uLam = onePlusT i :=
    Units.ext (stageMap_uLam i)
  have h2 := congrArg (fun u : (Acoef i)ˣ => ((u⁻¹ : (Acoef i)ˣ) : Acoef i)) h
  simp only [← map_inv, Units.coe_map] at h2
  exact h2

/-! ### The `Λ`-adic character values at the conjugate new places -/

section LamValues

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
  {Sm : Set (HeightOneSpectrum (𝓞 K))}

/-- **`α(σ_w) = 1 + t`** (tex 5239–5246): if the `Λ`-adic character `α` at the Frobenius element
of the orientation `w` reduces, at `U`-many stages, to the genuine moving character of the stage,
then it is `1 + t`. PROVED from `orient_one` (`stageChar_orient`). -/
theorem lamValue_orient (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (α : GKS K Sm →* Lambdaˣ) {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭 (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭 (Ψ.o q)).adicCompletion K) φ)
    (hlim : ∀ᶠ i in (U : Filter ℕ),
      stageMap i ((α (locMap K Sm (Ψ.C.𝔭 (Ψ.o q)) φ) : Lambdaˣ) : Lambda) =
        ((stageChar Ψ i (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭 (Ψ.o q)) φ) : (Acoef i)ˣ) : Acoef i)) :
    α (locMap K Sm (Ψ.C.𝔭 (Ψ.o q)) φ) = uLam := by
  refine units_eq_of_stageMap_eventually hU ?_
  have hpos : ∀ᶠ i in (U : Filter ℕ), 0 < i :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop 0)
  filter_upwards [hlim, hpos] with i h hi
  rw [h, stageChar_orient Ψ hi hq φ hφ, stageMap_uLam]

/-- **`α(σ_w̄) = (1 + t)⁻¹`** (tex 5239–5246, 5456–5458): as `lamValue_orient` at the conjugate
orientation. PROVED from `orientBar_neg` (`stageChar_orientBar`). -/
theorem lamValue_orientBar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (α : GKS K Sm →* Lambdaˣ) {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭bar (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭bar (Ψ.o q)).adicCompletion K) φ)
    (hlim : ∀ᶠ i in (U : Filter ℕ),
      stageMap i ((α (locMap K Sm (Ψ.C.𝔭bar (Ψ.o q)) φ) : Lambdaˣ) : Lambda) =
        ((stageChar Ψ i (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭bar (Ψ.o q)) φ) : (Acoef i)ˣ) :
          Acoef i)) :
    α (locMap K Sm (Ψ.C.𝔭bar (Ψ.o q)) φ) = uLam⁻¹ := by
  refine units_eq_of_stageMap_eventually hU ?_
  have hpos : ∀ᶠ i in (U : Filter ℕ), 0 < i :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop 0)
  filter_upwards [hlim, hpos] with i h hi
  rw [h, stageChar_orientBar Ψ hi hq φ hφ, stageMap_uLam_inv]

/-- **The `Λ`-adic value at a new place that is the orientation (`pos = true`) or its conjugate
(`pos = false`)**: `α(σ_v) = (1 + t)^{ε}`, `ε = ±1`. PROVED. -/
theorem lamValue_of_place (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (α : GKS K Sm →* Lambdaˣ) {q : ℕ} (hq : q ∈ Q)
    (pos : Bool) {p : HeightOneSpectrum (𝓞 K)}
    (hp : p = if pos then Ψ.C.𝔭 (Ψ.o q) else Ψ.C.𝔭bar (Ψ.o q)) (φ : Gloc K p)
    (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion K) φ)
    (hlim : ∀ᶠ i in (U : Filter ℕ),
      stageMap i ((α (locMap K Sm p φ) : Lambdaˣ) : Lambda) =
        ((stageChar Ψ i (locMap K (Ψ.C.Sr (Ψ.r i)) p φ) : (Acoef i)ˣ) : Acoef i)) :
    α (locMap K Sm p φ) = uLam ^ (if pos then (1 : ℤ) else -1) := by
  cases pos with
  | true =>
    simp only [↓reduceIte] at hp ⊢
    subst hp
    rw [zpow_one]
    exact lamValue_orient Ψ hU α hq φ hφ hlim
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
    subst hp
    rw [_root_.zpow_neg_one]
    exact lamValue_orientBar Ψ hU α hq φ hφ hlim

end LamValues

/-! ### The genuine Frobenius data of one family -/

section Datum

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **Rational `2`-torsion: `G_{K,S}` fixes `E(K_S)[2]`** (tex 5239–5246: `E[2] ⊆ E(K)`).
PROVED (`smul_lev_one_of_rational`). -/
theorem fix2_of_rational {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K}
    (h : RationalTwoTorsion K S W) : ∀ (σ : GKS K S) (P : Lev K S W 1), σ • P = P :=
  fun σ P => smul_lev_one_of_rational h σ P

/-- **Four points of `E(K)[2]`: `G_{K,S}` fixes `E(K_S)[2]`** (tex 5239–5246). PROVED
(`rationalTwoTorsion_of_card`). -/
theorem fix2_of_card {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K} [W.IsElliptic]
    [HasFullTwoTorsion K S W]
    (h4 : Nat.card (AddSubgroup.torsionBy (W.baseChange K).toAffine.Point ((2 ^ 1 : ℕ) : ℤ)) = 4) :
    ∀ (σ : GKS K S) (P : Lev K S W 1), σ • P = P :=
  fix2_of_rational (rationalTwoTorsion_of_card h4)

/-- **`E_ℓ` elliptic forces `ℓ ≠ 0`** (the curve `y² = x³ + 2ℓx² − 3ℓ²x` is singular at
`ℓ = 0`). PROVED. -/
theorem ell_ne_zero_of_elliptic {ℓ' : ℕ} [h : (Ecurve ℓ').IsElliptic] : ℓ' ≠ 0 := by
  rintro rfl
  have hΔ := h.isUnit
  simp [Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hΔ

/-- **`E_ℓ(K)[2]` has four points** over every number field `K` (tex 5239–5246: the
`2`-torsion of `E_ℓ` is rational), from `Even.card_two_torsion_curveF`. PROVED. -/
theorem card_two_torsion_ecurve {ℓ' : ℕ} (hℓ : ℓ' ≠ 0) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] :
    Nat.card (AddSubgroup.torsionBy
      (((Ecurve ℓ').baseChange K).baseChange K).toAffine.Point ((2 ^ 1 : ℕ) : ℤ)) = 4 := by
  have hW : ((Ecurve ℓ').baseChange K).baseChange K =
      ZInQ.Manuscript.PoleRC.curveF (algebraMap ℚ K (ℓ' : ℚ)) := by
    rw [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
    exact ZInQ.Manuscript.RC.Even.baseChange_curve (ℓ' : ℚ)
  rw [hW]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have hl : algebraMap ℚ K (ℓ' : ℚ) ≠ 0 := by
    rw [map_natCast]; exact_mod_cast hℓ
  rw [← ZInQ.Manuscript.RC.Even.card_two_torsion_curveF h2 h3 hl]
  congr 1

/-- **Every `σ ∈ G_{K,S}` fixes `E_ℓ(K_S)[2]`** (tex 5239–5246), for every number field `K` and
every `S` with `E[2^∞] ⊆ E(K_S)`. PROVED (`card_two_torsion_ecurve`, `fix2_of_card`). -/
theorem fix2_ecurve {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    [HasFullTwoTorsion K S ((Ecurve ℓ).baseChange K)] (σ : GKS K S)
    (P : Lev K S ((Ecurve ℓ).baseChange K) 1) : σ • P = P := by
  classical
  exact fix2_of_card (card_two_torsion_ecurve ell_ne_zero_of_elliptic K) σ P

/-- **The stage Frobenius congruence at `w` for `E_ℓ`, with no hypothesis on `E[2]`**
(tex 5239–5246): `stage_frob_orient` with the fixing condition from `fix2_ecurve`. PROVED. -/
theorem stage_frob_orient_ecurve {K : Type} [Field K] [NumberField K] {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    [HasFullTwoTorsion K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K)] {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭 (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭 (Ψ.o q)).adicCompletion K) φ)
    (x : CoefModules.CoefMod (Acoef i) (stageChar Ψ i)
      (Lev K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K) i)) :
    stageCoords i (stageChar Ψ i) (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭 (Ψ.o q)) φ • x) =
      Matrix.toLin' (stageMk i (uLam : Lam) •
        (1 + (2 : ℤ_[2]) • tateErr _
          (fix2_ecurve (ℓ := ℓ) (K := K) (S := Ψ.C.Sr (Ψ.r i)) (locMap K _ (Ψ.C.𝔭 (Ψ.o q)) φ))).map
          (stageC i))
        (stageCoords i (stageChar Ψ i) x) :=
  stage_frob_orient Ψ hi hq φ hφ _ x

/-- **The stage Frobenius congruence at `w̄` for `E_ℓ`, with no hypothesis on `E[2]`**
(tex 5239–5246, 5456–5458). PROVED. -/
theorem stage_frob_orientBar_ecurve {K : Type} [Field K] [NumberField K] {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {i : ℕ} (hi : 0 < i)
    [HasFullTwoTorsion K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K)] {q : ℕ} (hq : q ∈ Q)
    (φ : Gloc K (Ψ.C.𝔭bar (Ψ.o q)))
    (hφ : TauCeti.IsArithFrobeniusLift ((Ψ.C.𝔭bar (Ψ.o q)).adicCompletion K) φ)
    (x : CoefModules.CoefMod (Acoef i) (stageChar Ψ i)
      (Lev K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K) i)) :
    stageCoords i (stageChar Ψ i) (locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.𝔭bar (Ψ.o q)) φ • x) =
      Matrix.toLin' (stageMk i ((uLam⁻¹ : Lamˣ) : Lam) •
        (1 + (2 : ℤ_[2]) • tateErr _
          (fix2_ecurve (ℓ := ℓ) (K := K) (S := Ψ.C.Sr (Ψ.r i))
            (locMap K _ (Ψ.C.𝔭bar (Ψ.o q)) φ))).map
          (stageC i))
        (stageCoords i (stageChar Ψ i) x) :=
  stage_frob_orientBar Ψ hi hq φ hφ _ x

/-- **The genuine Frobenius data at the new places of one family** (tex 5239–5247, 5456–5463),
over the fixed coefficient datum `C`, ultrafilter `U` and genuine moving character `Ψ` of the
family, for a full-condition identification `M` over `K = C.K`. Fields (hypotheses):
* `Sm`, `full`, `α`: the support of the `Λ`-adic coefficients of the model and its character;
* `pos`, `hpos`: each new place is the orientation `𝔭_{o(q)}` (`true`) or its conjugate
  `𝔭̄_{o(q)}` (`false`) above its prime `q`;
* `φ`, `hφ`: an arithmetic Frobenius lift at each new place;
* `hU`: `U` is nonprincipal;
* `hlim`: the model's character at the Frobenius elements is the ultralimit of the genuine stage
  characters `stageChar Ψ i`;
* `eι`, `hmodel`: the model's local block at `v` is the matrix of the actual Frobenius `σ_v` on
  `𝕋 = Λ ⊗ T₂E(α)` minus `q_v` (the identification with the family model);
* `hdq`, `hv`: the model's local exponent is `2` and its unit is `(1 + t)^{ε_v − 1}`;
* `qq_odd`: the residue cardinalities are odd;
* `hconj`: the two new places above one prime are `w` and `w̄`.
Kind: definition (named inputs). -/
structure FrobDatum (C : TateCoef (Ecurve ℓ)) {F : Family}
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'} [Fintype (NewPlaces C.K S S')]
    [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
    (M : Identification3Q2 C.K S S' hS F dK hK cE tK) : Type 1 where
  /-- the support of the `Λ`-adic coefficients of the model -/
  Sm : Set (HeightOneSpectrum (𝓞 C.K))
  /-- `E[2^∞] ⊆ E(K_{S_m})` -/
  [full : HasFullTwoTorsion C.K Sm ((Ecurve ℓ).baseChange C.K)]
  /-- the `Λ`-adic character of the model -/
  α : GKS C.K Sm →* Lambdaˣ
  /-- orientation (`true`) or conjugate (`false`) -/
  pos : NewPlaces C.K S S' → Bool
  /-- each new place is the orientation or its conjugate above its prime -/
  hpos : ∀ v : NewPlaces C.K S S',
    v.1 = if pos v then Ψ.C.𝔭 (Ψ.o (M.below v)) else Ψ.C.𝔭bar (Ψ.o (M.below v))
  /-- an arithmetic Frobenius lift at each new place -/
  φ : ∀ v : NewPlaces C.K S S', Gloc C.K v.1
  /-- it is a Frobenius lift -/
  hφ : ∀ v : NewPlaces C.K S S', TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) (φ v)
  /-- `U` is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the model's character at the Frobenius elements is the limit of the stage characters -/
  hlim : ∀ v : NewPlaces C.K S S', ∀ᶠ i in (U : Filter ℕ),
    stageMap i ((α (locMap C.K Sm v.1 (φ v)) : Lambdaˣ) : Lambda) =
      ((stageChar Ψ i (locMap C.K (Ψ.C.Sr (Ψ.r i)) v.1 (φ v)) : (Acoef i)ˣ) : Acoef i)
  /-- the block index is the rank-two index -/
  eι : M.ιn ≃ Fin 2
  /-- the model's local block is the actual Frobenius on `𝕋` minus `q_v` -/
  hmodel : ∀ v : NewPlaces C.K S S', (M.A v).submatrix eι.symm eι.symm =
    LinearMap.toMatrix (tlamBasis (K := C.K) (S := Sm) (W := (Ecurve ℓ).baseChange C.K) (α := α))
        tlamBasis (TLam.act (locMap C.K Sm v.1 (φ v))) - ((M.qq v : ℕ) : Lam) • 1
  /-- the model's local exponent -/
  hdq : ∀ v : NewPlaces C.K S S', M.dq v = 2
  /-- the model's local unit -/
  hv : ∀ v : NewPlaces C.K S S', M.v v = uLam ^ ((if pos v then (1 : ℤ) else -1) - 1)
  /-- odd residue cardinalities -/
  qq_odd : ∀ v : NewPlaces C.K S S', Odd (M.qq v)
  /-- the two new places above one prime are `w` and `w̄` -/
  hconj : ∀ v w : NewPlaces C.K S S', M.below v = M.below w → v ≠ w → pos w = !pos v

attribute [instance] FrobDatum.full

namespace FrobDatum

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'}
  [Fintype (NewPlaces C.K S S')] [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
  {M : Identification3Q2 C.K S S' hS F dK hK cE tK} (X : FrobDatum C Ψ U M)

/-- The exponent `ε_v = ±1` (tex 5239–5247). Kind: definition. -/
def ε (v : NewPlaces C.K S S') : ℤ := if X.pos v then 1 else -1

theorem hε (v : NewPlaces C.K S S') : X.ε v = 1 ∨ X.ε v = -1 := by
  unfold ε
  cases X.pos v <;> simp

/-- The Frobenius element `σ_v ∈ G_{K,S_m}` (tex 5239–5246). Kind: definition. -/
abbrev σ (v : NewPlaces C.K S S') : GKS C.K X.Sm := locMap C.K X.Sm v.1 (X.φ v)

/-- **`α(σ_v) = (1 + t)^{ε_v}`** (tex 5239–5246, 5456–5458). PROVED from `orient_one`,
`orientBar_neg` and `hlim` (`lamValue_of_place`). -/
theorem hα (v : NewPlaces C.K S S') : X.α (X.σ v) = uLam ^ X.ε v :=
  lamValue_of_place Ψ X.hU X.α (M.below v).2 (X.pos v) (X.hpos v) (X.φ v) (X.hφ v) (X.hlim v)

/-- **The Frobenius blocks with `Φ_v` the matrix of the actual action on `𝕋`**
(`frobeniusBlocksOfTate`). Kind: definition. -/
def blocks : FrobeniusBlocks (NewPlaces C.K S S') :=
  frobeniusBlocksOfTate (W := (Ecurve ℓ).baseChange C.K) X.α X.σ (fun v => fix2_ecurve (X.σ v))
    X.ε X.hε X.hα (fun v => M.qq v) X.qq_odd

/-- `Φ_v` is the matrix of `σ_v` on `𝕋 = Λ ⊗ T₂E(α)` (tex 5239–5246). PROVED (`rfl`). -/
theorem blocks_Φ (v : NewPlaces C.K S S') :
    X.blocks.Φ v = LinearMap.toMatrix
      (tlamBasis (K := C.K) (S := X.Sm) (W := (Ecurve ℓ).baseChange C.K) (α := X.α))
      tlamBasis (TLam.act (X.σ v)) := rfl

/-- **The Frobenius congruence `Φ_v = (1 + t)^{ε_v} I₂ + 2E_v`** (tex 5239–5246), now a theorem:
for the matrix of the actual Frobenius on `𝕋`. PROVED (`tlamMatrix_frob`). -/
theorem hΦ (v : NewPlaces C.K S S') :
    LinearMap.toMatrix
        (tlamBasis (K := C.K) (S := X.Sm) (W := (Ecurve ℓ).baseChange C.K) (α := X.α))
        tlamBasis (TLam.act (X.σ v)) =
      ((uLam ^ X.ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • X.blocks.E v :=
  X.blocks.hΦ v

/-- **The model's local block is `Φ_v − q_v`** (tex 5239–5246). PROVED from `hmodel`. -/
theorem hA (v : NewPlaces C.K S S') :
    (M.A v).submatrix X.eι.symm X.eι.symm = X.blocks.A v := X.hmodel v

/-- **The two new places above one prime carry opposite exponents** (tex 5456–5458). PROVED. -/
theorem hconjε (v w : NewPlaces C.K S S') (hb : M.below v = M.below w) (hvw : v ≠ w) :
    X.blocks.ε w = -X.blocks.ε v := by
  change X.ε w = -X.ε v
  unfold ε
  rw [X.hconj v w hb hvw]
  cases X.pos v <;> simp

end FrobDatum

/-! ### The clearing leaf with the congruence derived -/

/-- **The actual clearing data at one final family over fixed `C`, `Ψ`, `U`**: `ActualAt` over
`K = C.K` with the Frobenius fields replaced by a `FrobDatum`. Kind: definition. -/
structure ActualAtG (D : RCData ℓ) (C : TateCoef (Ecurve ℓ)) (dK hK cE tK : ℕ) (F : Family)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 C.K))
  S' : Set (HeightOneSpectrum (𝓞 C.K))
  hS : S ⊆ S'
  [fN : Fintype (NewPlaces C.K S S')]
  [dN : DecidableEq (NewPlaces C.K S S')]
  /-- the full-condition identification with two conjugate new places over each prime -/
  M : Identification3Q2 C.K S S' hS F dK hK cE tK
  /-- the genuine Frobenius data -/
  fr : FrobDatum C Ψ U M
  /-- the cycle and the functional of the pre-cancellation complex -/
  z : (M.C.map (φO F.b)).D1 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  lam : (M.C.map (φO F.b)).D2 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  hz : (M.C.map (φO F.b)).toFour.d1 *ᵥ z = 0
  hlam : lam ᵥ* (M.C.map (φO F.b)).toFour.d1 = 0
  /-- the scalars `v_q` of the correction -/
  vq : ℕ → MonoidAlgebra OO (SignGroup F.b)
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F vq) * urel x
  /-- `u_rel` is the Knudsen–Mumford coordinate of `[z] ⊗ [λ]` where `Δ_x ≠ 0` -/
  hrel : ∀ x : Addr F.b, evK (sgnChar x) M.toIdentification3.toIdentification.B.Δ ≠ 0 →
    urel x = kmCoord (Cev3 (M.C.map (φO F.b)) x).toFour (evK (sgnChar x) ∘ z)
      (evK (sgnChar x) ∘ lam) (hzev3 hz x) (hlamev3 hlam x)
      (σFull M.C.m0 M.C.m1 M.C.m2 M.C.N)

attribute [instance] ActualAtG.fN ActualAtG.dN

/-- **`ActualAt` from the genuine Frobenius data** (PROVED): the Frobenius blocks are
`FrobDatum.blocks`, so `hΦ` is `tlamMatrix_frob`. -/
def ActualAtG.toActualAt {D : RCData ℓ} {C : TateCoef (Ecurve ℓ)} {dK hK cE tK : ℕ}
    {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    (X : ActualAtG D C dK hK cE tK F Ψ U) : ActualAt D C.K dK hK cE tK F where
  S := X.S
  S' := X.S'
  hS := X.hS
  M := X.M
  L := X.fr.blocks
  eι := X.fr.eι
  hA := X.fr.hA
  hdq := X.fr.hdq
  hv := X.fr.hv
  hqq _ := rfl
  hconj := X.fr.hconjε
  z := X.z
  lam := X.lam
  hz := X.hz
  hlam := X.hlam
  vq := X.vq
  urel := X.urel
  hη := X.hη
  hrel := X.hrel

/-- **The clearing leaf over fixed `C`, `Ψ`, `U`, with the Frobenius congruence derived**
(tex 5208–5252): as `ClearingInputsG3Q2Actual` with `K = C.K` and, at every final family, the
genuine moving character `Ψ` and the ultrafilter `U` given as parameters. Kind: definition. -/
def ClearingInputsG3Q2ActualG (D : RCData ℓ) (C : TateCoef (Ecurve ℓ))
    (Ψ : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (U : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Ultrafilter ℕ) : Prop :=
  ∃ (α : C.K) (dK hK cE tK : ℕ),
    Module.finrank ℚ C.K = 2 ∧ α ^ 2 = (D.kfin : C.K) ∧ ¬ IsSquare (D.kfin : ℚ) ∧
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : D.FinalFamilyAt Co Ce F,
      Nonempty (ActualAtG D C dK hK cE tK F (Ψ Co Ce F hF) (U Co Ce F hF))

/-- **`ClearingInputsG3Q2Actual` from the genuine form** (PROVED): the Frobenius congruence of
the leaf is no longer an input. -/
theorem clearingInputsG3Q2Actual_of_G {D : RCData ℓ} {C : TateCoef (Ecurve ℓ)}
    {Ψ : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {U : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Ultrafilter ℕ}
    (h : ClearingInputsG3Q2ActualG D C Ψ U) : ClearingInputsG3Q2Actual D := by
  obtain ⟨α, dK, hK, cE, tK, h2, hα, hk, hF⟩ := h
  refine ⟨C.K, inferInstance, inferInstance, α, dK, hK, cE, tK, h2, hα, hk,
    fun Co Ce F hFam => ?_⟩
  obtain ⟨X⟩ := hF Co Ce F hFam
  exact ⟨X.toActualAt⟩

/-- **`RCSteps.clearing` from the genuine form and height-one regularity** (PROVED). -/
theorem clearingTarget_of_G {D : RCData ℓ} {C : TateCoef (Ecurve ℓ)}
    {Ψ : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {U : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Ultrafilter ℕ}
    (h1 : HeightOneTarget D) (h : ClearingInputsG3Q2ActualG D C Ψ U) : ClearingTarget D :=
  clearingTarget_of_actual D h1 (clearingInputsG3Q2Actual_of_G h)

end Datum

end ZInQ.Contrib.OneProof.GenuineSelmerB
