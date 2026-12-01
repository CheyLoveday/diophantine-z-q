import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Gaps

/-!
# `MsCoordData` from the leaves and the named inputs

Lane N4-EVEN. Manuscript App F (tex 9618–9668, 9705–9729). From the printed leaves
(`ModularGaloisLeaves`), the coefficient field (`CoeffRealization`, INFRA), and the manuscript
inputs `BUForm`, `ThetaJForm` (`B_U` and `Θ_J` are forms of weight `3/2` with the stated levels and
characters), `msCoordData_of_leaves` builds the constituent data of the even model:

* `sys` is the global eigen-constituent system `eigenSystem` (cuspidal constituents with the
  `ρ_{f,λ}` of the joint Carayol leaf, Eisenstein character pairs, independence from the leaves);
* `vB U`, `cJ J` are the coordinates of `θ B_U`, `θ Θ_J` in it (`exists_globalDecomp`: theta product,
  Atkin–Lehner–Li and Eisenstein bases, algebraic descent), carried to `K` by `σ`;
* `sU U` is the union of their supports; `ψU U r = ± ι(η(r))` is the character of `B_U`;
* `formsB`, `cJ_coeff`, `vB_supp`, `cJ_supp`, `levelIn`, `nebB`, `nebJ`, `ratio` are PROVED.

The order provenance `PhaseOrigin G.P` and the parity `i` are inputs exactly as in
`MsCoordData` (free data there).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

/-! ## Decomposition data of one form -/

variable (h : ModularGaloisLeaves)

/-- The data of one actual form of weight `3/2`: level, character, the form, its global
constituent coordinates. -/
structure FormData {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
    (P : Finset ℕ) (b : ℕ → ℂ) (hb : ∀ n, ThetaCoeff.timesTheta b n ∈ QbarC)
    (Q : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop) where
  N : ℕ
  [ne : NeZero N]
  ψ : DirichletCharacter ℂ (4 * N)
  lc : LevelChar T P N ψ
  hQ : Q N ψ
  c : GDatum →₀ QbarC
  hc : ∀ n : {n : ℕ // n ≠ 0},
    (c.sum fun k a => a * seqQ (hnf h) k n) = ⟨ThetaCoeff.timesTheta b n, hb n⟩
  hsupp : ∀ k ∈ c.support, ∃ x : ALLIndex (4 * N) ψ ⊕ EisKey (4 * N) ψ, GDatum.forget x = k

attribute [instance] FormData.ne

theorem nonempty_formData {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
    (P : Finset ℕ) (b : ℕ → ℂ) (hb : ∀ n, ThetaCoeff.timesTheta b n ∈ QbarC)
    (Q : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop) {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N ψ) (hf : HasQExp f.toFun b)
    (hlc : LevelChar T P N ψ) (hQ : Q N ψ) : Nonempty (FormData h T P b hb Q) := by
  obtain ⟨c, hc, hs⟩ := exists_globalDecomp h ψ f b hf hb
  exact ⟨⟨N, ψ, hlc, hQ, c, hc, hs⟩⟩

/-! ## Algebraicity of the coefficients -/

section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}

/-- The integers at `V` as algebraic numbers. -/
def toQ (V : Place F) : V.complexIntegers →+* QbarC where
  toFun x := ⟨x, complexIntegers_mem_QbarC V x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem TLc_eq (U : Finset ℕ) (n : ℕ) :
    TLc D G V H hS hlow U n = ((TL (fun n => toQ V (etaLift G H n)) U.toList
      (fun n => toQ V (transportedLift D G H hS hlow n)) n : QbarC) : ℂ) := by
  have := TL_map (algebraMap QbarC ℂ) (fun n => toQ V (etaLift G H n)) (fun n => toQ V
    (transportedLift D G H hS hlow n)) U.toList n
  rw [show ((TL (fun n => toQ V (etaLift G H n)) U.toList
      (fun n => toQ V (transportedLift D G H hS hlow n)) n : QbarC) : ℂ) =
      algebraMap QbarC ℂ (TL (fun n => toQ V (etaLift G H n)) U.toList
      (fun n => toQ V (transportedLift D G H hS hlow n)) n) from rfl, this]
  rfl

theorem TLc_mem (U : Finset ℕ) (n : ℕ) : TLc D G V H hS hlow U n ∈ QbarC := by
  rw [TLc_eq]; exact Subtype.mem _

theorem BUc_mem (U : Finset ℕ) (n : ℕ) : BUc D G V H hS hlow U n ∈ QbarC := by
  unfold BUc
  refine mul_mem (zpow_mem (natCast_mem QbarC 2) _) (TLc_mem U n)

theorem unaryC_mem (i : Fin 2) (J n : ℕ) : unaryC D G V H i J n ∈ QbarC := by
  unfold unaryC EvenBudget.unaryCoeff
  split_ifs
  · exact mul_mem (complexIntegers_mem_QbarC V _) (intCast_mem _ _)
  · exact zero_mem _

theorem timesTheta_mem' {b : ℕ → ℂ} (hb : ∀ n, b n ∈ QbarC) (n : ℕ) :
    ThetaCoeff.timesTheta b n ∈ QbarC := by
  unfold ThetaCoeff.timesTheta
  exact add_mem (hb n) (mul_mem (natCast_mem QbarC 2) (sum_mem fun k _ => hb _))

variable (R : CoeffRealization V)

theorem sigma_timesTheta {b : ℕ → ℂ} (hb : ∀ n, b n ∈ QbarC) (n : ℕ) :
    ThetaCoeff.timesTheta (fun k => R.σ ⟨b k, hb k⟩) n =
      R.σ ⟨ThetaCoeff.timesTheta b n, timesTheta_mem' hb n⟩ := by
  rw [← timesTheta_map]
  congr 1
  apply Subtype.ext
  rw [show ((ThetaCoeff.timesTheta (fun k => (⟨b k, hb k⟩ : QbarC)) n : QbarC) : ℂ) =
    algebraMap QbarC ℂ (ThetaCoeff.timesTheta (fun k => (⟨b k, hb k⟩ : QbarC)) n) from rfl,
    timesTheta_map]
  rfl

theorem ι_eq (x : V.complexIntegers) : algebraMap R.O R.K (R.ι x) = R.σ (toQ V x) := R.ι_spec x

/-- **`B_U` in `K` is `σ` of `B_U` in `ℂ`** (PROVED). -/
theorem BU_eq (U : Finset ℕ) (n : ℕ) :
    BU D G V H hS hlow (K := R.K) R.ι U n = R.σ ⟨BUc D G V H hS hlow U n, BUc_mem U n⟩ := by
  unfold BU
  rw [TL_map]
  have e1 : (⟨BUc D G V H hS hlow U n, BUc_mem U n⟩ : QbarC) =
      (2 : QbarC) ^ (-(U.card : ℤ)) * TL (fun n => toQ V (etaLift G H n)) U.toList
        (fun n => toQ V (transportedLift D G H hS hlow n)) n := by
    apply Subtype.ext
    simp only [BUc, TLc_eq]
    push_cast
    rfl
  rw [e1, map_mul, map_zpow₀, map_ofNat, TL_map R.σ]
  simp only [ι_eq]

theorem unary_eq (i : Fin 2) (J n : ℕ) :
    algebraMap R.O R.K (unary D G V H R.ι i J n) =
      R.σ ⟨ThetaCoeff.timesTheta (unaryC D G V H i J) n,
        timesTheta_mem' (unaryC_mem i J) n⟩ := by
  unfold unary
  rw [timesTheta_map, ← sigma_timesTheta R (unaryC_mem i J)]
  congr 1
  funext k
  have e1 : (fun k => algebraMap R.O R.K (R.ι (etaLift G H k))) =
      fun k => R.σ (toQ V (etaLift G H k)) := funext fun k => ι_eq R _
  rw [unaryCoeff_map, e1, ← unaryCoeff_map R.σ]
  congr 1
  apply Subtype.ext
  change algebraMap QbarC ℂ _ = _
  rw [unaryCoeff_map]
  rfl

end Source

end ZInQ.Manuscript.RC.Ms2Constituents.Even
