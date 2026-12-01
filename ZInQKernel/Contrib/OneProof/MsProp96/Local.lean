import ZInQKernel.Contrib.OneProof.GenuineSelmer.PrimRegular

/-!
# Proposition 9.6: the local form of the regularity leaf and the terminal step

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194).

The proof works one height-one prime at a time: "Fix a height-one prime `𝔭 ≠ (2)`, put
`R = Λ_𝔭`" (tex 4977–4978), and ends with "the normal-domain intersection formula for `Λ[1/2]`
gives `u_prim ∈ Λ[1/2]`" (tex 5193–5194). Its last step is terminal integrality: "After
cancellation the terminal complex has one free generator in each of degrees one and two; its
differential is zero because its generic kernel has rank one. The actual class is integral …
The terminal coordinate is the product of the two integral coefficients, up to a
determinant-basis unit, so belongs to `R`" (tex 5159–5189).

PROVED here:

* `RegularAt P u` (definition): `u ∈ Frac Λ` lies in the image of `Λ_𝔭`;
* `mem_lambdaHalf_iff_regularAt`: the intersection formula, `u ∈ Λ[1/2]` iff `u` is regular at
  every height-one prime `𝔭 ≠ (2)` (from the tree's `mem_range_lambdaHalf_iff_forall_height_one`);
* **`primRegularG_iff_regularAt`**: the package leaf `PrimRegularG pkg` holds iff at every address
  and every height-one prime `𝔭 ≠ (2)` the package's actual primitive coordinate `uPrimG` is regular
  at `𝔭` — the shape in which the manuscript proves it;
* **`regular_of_fiberDim_one`** (terminal integrality): for a square integral two-term stage over a
  DVR whose actual class is nonzero and whose fibre kernel has dimension one, the class-functional
  coordinate lies in the DVR. This is the case in which no switch is needed;
* `regularAt_of_stage`: the same at a height-one prime of `Λ`, for any stage whose coordinate is a
  given `u`;
* `regularAt_of_switchedFrom`: the switching induction of the repo (`regular_of_switchDataPK`)
  started at a prescribed stage. Its later stages are not tied to actual derivative
  configurations, so it is recorded only as the algebraic frame of the remaining steps.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.UniformSwitch
  ZInQ.Contrib.OneProof.GenuineSelmer

/-- **Regularity at a prime**: `u ∈ Frac Λ` is the image of an element of `Λ_𝔭`.
Kind: definition. -/
def RegularAt (P : Ideal Lambda) [P.IsPrime] (u : FractionRing Lambda) : Prop :=
  ∃ a : Localization.AtPrime P, toFracAt P a = u

/-- **The intersection formula** (tex 5193–5194): `u ∈ Λ[1/2]` iff `u` is regular at every
height-one prime `𝔭 ≠ (2)`. Kind: PROVED. -/
theorem mem_lambdaHalf_iff_regularAt (u : FractionRing Lambda) :
    u ∈ lambdaHalfToFrac.range ↔
      ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} → RegularAt P u := by
  rw [mem_range_lambdaHalf_iff_forall_height_one]
  refine forall_congr' fun P => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha⟩⟩

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The package leaf in local form** (tex 4976–4978, 5193–5194): `PrimRegularG pkg` iff the
actual primitive coordinate of every address is regular at every height-one prime `𝔭 ≠ (2)`.
Kind: PROVED. -/
theorem primRegularG_iff_regularAt (pkg : GenuineSelmerPackage W) :
    PrimRegularG pkg ↔
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
        ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
          RegularAt P (pkg.at_ hF x).uPrimG := by
  unfold PrimRegularG
  exact forall_congr' fun Co => forall_congr' fun Ce => forall_congr' fun F =>
    forall_congr' fun hF => forall_congr' fun x => mem_lambdaHalf_iff_regularAt _

section Terminal

variable {A F k : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F] [Field k]
  {ι : A →+* F} {ρ : A →+* k}

/-- The one-stage switching data of a stage with fibre dimension one: no switch is made.
Kind: definition. -/
def oneStage (hι : Function.Injective ι) (S : TwoTermStage ι) (hz : ∃ i, S.z i ≠ 0)
    (h1 : S.fiberDim ρ = 1) : HeightOneSwitchDataPK ι ρ where
  Stage := Unit
  stage _ := S
  quadratic := False
  sp _ := S.fiberDim ρ
  sm _ := 0
  sign_sum q := q.elim
  primitiveKernel _ := exists_primitiveKernelVector hι ρ S hz
  switch_mixed _ _ h := absurd h (by rw [h1]; exact lt_irrefl 1)
  switch_single _ q := q.elim

/-- **Terminal integrality** (tex 5159–5189): over a DVR, a square integral two-term stage with
nonzero actual class and fibre kernel of dimension one has its class-functional coordinate in the
DVR. Kind: PROVED. -/
theorem regular_of_fiberDim_one (hι : Function.Injective ι)
    (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0) (S : TwoTermStage ι)
    (hz : ∃ i, S.z i ≠ 0) (h1 : S.fiberDim ρ = 1) : ∃ a : A, ι a = S.u :=
  regular_of_switchDataPK hι hρ (oneStage hι S hz h1) ()

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- **At fibre dimension one the generic adjugate is nonzero**: some `n × n` minor of the fibre
matrix is nonzero (the residual rank is `n`), so the corresponding cofactor of `D` is nonzero and
stays nonzero in the fraction field. Kind: PROVED. -/
theorem exists_adjugate_ne_zero (hι : Function.Injective ι) (S : TwoTermStage ι)
    (h1 : S.fiberDim ρ = 1) : ∃ i j, (S.D.map ι).adjugate i j ≠ 0 := by
  obtain ⟨k0, j0, hdet⟩ :=
    ZInQ.Manuscript.RC.Uniform.exists_minor_ne_zero_of_finrank_ker_eq_one (S.D.map ρ) h1
  refine ⟨j0, k0, ?_⟩
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hD : ((S.D.map ι).submatrix k0.succAbove j0.succAbove).det =
      ι ((S.D.submatrix k0.succAbove j0.succAbove).det) := by
    rw [RingHom.map_det]; rfl
  rw [hD]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  intro h
  have h0 : (S.D.submatrix k0.succAbove j0.succAbove).det = 0 := (map_eq_zero_iff ι hι).1 h
  apply hdet
  rw [show (S.D.map ρ).submatrix k0.succAbove j0.succAbove =
      ρ.mapMatrix (S.D.submatrix k0.succAbove j0.succAbove) from rfl, ← RingHom.map_det, h0,
    map_zero]

/-- **Terminal integrality without the class hypothesis**: at fibre dimension one, either the
actual class is nonzero (`regular_of_fiberDim_one`), or it is zero and then the coordinate is zero,
since the generic adjugate is nonzero (`exists_adjugate_ne_zero`; tex 5196–5197: "If its actual
generic class is zero, its coordinate is zero"). Kind: PROVED. -/
theorem regular_of_fiberDim_one' (hι : Function.Injective ι)
    (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0) (S : TwoTermStage ι)
    (h1 : S.fiberDim ρ = 1) : ∃ a : A, ι a = S.u := by
  by_cases hz : ∃ i, S.z i ≠ 0
  · exact regular_of_fiberDim_one hι hρ S hz h1
  · push Not at hz
    refine ⟨0, ?_⟩
    obtain ⟨i, j, hij⟩ := exists_adjugate_ne_zero hι S h1
    have h := congrFun (congrFun S.hu i) j
    simp only [Matrix.vecMulVec_apply, hz, map_zero, zero_mul, Matrix.smul_apply,
      smul_eq_mul] at h
    rw [map_zero]
    exact ((mul_eq_zero.1 h.symm).resolve_right hij).symm

end Terminal

section AtPrime

variable (P : Ideal Lambda) [P.IsPrime]

/-- **Terminal integrality at a height-one prime of `Λ`**: a stage over `Λ_𝔭` with fibre dimension
one and coordinate `u` makes `u` regular at `𝔭`. Kind: PROVED. -/
theorem regularAt_of_stage (hP : P.height = 1) (S : TwoTermStage (toFracAt P))
    (h1 : S.fiberDim (resAt P) = 1) {u : FractionRing Lambda}
    (hu : S.u = u) : RegularAt P u := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨a, ha⟩ := regular_of_fiberDim_one' (toFracAt_injective P)
    (fun _ hx => (IsLocalRing.residue_eq_zero_iff _).2 hx) S h1
  exact ⟨a, ha.trans hu⟩

/-- **Switching data started at a prescribed stage** (the algebraic frame of tex 4994–5170): the
repo's height-one switching data with a distinguished stage equal to `S₀`. Its other stages are not
tied to actual derivative configurations. Kind: definition (data). -/
structure SwitchedFrom (S₀ : TwoTermStage (toFracAt P)) : Type 1 where
  /-- the switching data -/
  D : HeightOneSwitchDataPK (toFracAt P) (resAt P)
  /-- the starting stage -/
  s₀ : D.Stage
  /-- it is `S₀` -/
  hs₀ : D.stage s₀ = S₀

/-- **The switching induction from a prescribed stage** (tex 4994–5187): over `Λ_𝔭`, switching data
started at `S₀` make `S₀.u` regular at `𝔭`. Kind: PROVED (`regular_of_switchDataPK`). -/
theorem regularAt_of_switchedFrom (hP : P.height = 1) {S₀ : TwoTermStage (toFracAt P)}
    (X : SwitchedFrom P S₀) : RegularAt P S₀.u := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨a, ha⟩ := regular_of_switchDataPK (toFracAt_injective P)
    (fun _ hx => (IsLocalRing.residue_eq_zero_iff _).2 hx) X.D X.s₀
  exact ⟨a, by rw [ha, X.hs₀]⟩

end AtPrime

end ZInQ.Contrib.OneProof.MsProp96
