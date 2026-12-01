import ZInQKernel.Contrib.OneProof.MsEvenModel.Theta

/-!
# The even constituent model: the constituent data of `θ H_U` at the transported source

Manuscript `diophantine_zq.tex`, App F (tex 9618–9668, 9672, 9705–9729), App G (tex 10288–10318).

The input `MsCoordData` is the manuscript's construction at the transported source, in the
constituent coordinates of an eigen-constituent system:

* the coefficient ring `O` inside its field `K` (residue field of characteristic two), the
  coefficient place `ι` on the phases, the parity `i` of (O.11), and for every tested set `U` a
  finite set `sU U` of constituents and a compact Noetherian subring `RU U` with finite residue
  ring containing the phases (the finite complete coefficient-field extension of `U`, tex
  9649–9651);
* the eigen-constituent system (`EigenSystem`): Galois representations, nebentypus values, Fourier
  expansions, with the printed Hecke trace and determinant at Frobenius elements;
* `vB U`: the coordinates of `θ B_U`, whose positive Fourier coefficients are those of `θ` times
  the tree's undivided form `B_U = 2^{-|U|} T_U a` (`formsB`); its nebentypus `ψ_U` (`nebB`);
* `cJ J`: the coordinates of `θ Θ_J`, whose coefficients are those of `θ` times the tree's unary
  series `Θ_J` (`cJ_coeff`), with nebentypus `φ_J = η χ₋₄^i (−J/·)` (`nebJ`, tex 9624), the ratio
  `ψ_U / φ_J` being quadratic (`ratio`, tex 9658–9660).

PROVED from these: the values `ψ_U(r)` are two-power roots of unity (`psi_root`, from `ratio` and
the order of `η`), the integrality of `B_U[J]` (`BU_int`, from the tree's depth bound), the form
`F_U = ½ (θ B_U − ∑_J B_U[J] θ Θ_J)` (`vF`) and the identification of its Fourier coefficients with
those of `θ H_U` for the actual divided transported source (`forms`, tex 9672, via the tree's
(O.11)), the diamond formula `⟨r⟩ F_U = ψ_U(r) F_U + ∑_J a_J(r) θ Θ_J` with integral
`a_J(r) = ½ B_U[J](ψ_U(r) − φ_J(r))` (`F_diam'`, tex 9655–9660), the diamond-closed integral
generators (`generators`), and `PreCore` (`pre`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open NumberField

/-- **The kernel of the type character is open** (PROVED): it contains the fixing group of
`ℚ(ζ_m)`, on which the mod-`m` cyclotomic character is trivial. -/
theorem openTypeKernel_typChar (m : ℕ) [NeZero m] :
    OpenTypeKernel (L := SqClass m) (typChar m) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar m
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos m)).tower_top
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hint,
    fun σ hσ => ?_⟩
  have hfix : σ ζ = ζ := hσ ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hspec := cycChar_spec m σ ζ hζ.pow_eq_one
  rw [hfix] at hspec
  have hmod : ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val ≡ 1 [MOD m] := by
    let u := (hζ.isUnit (NeZero.ne m)).unit
    have hu : u ^ ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val = u ^ 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_one]
      exact hspec.symm
    have h := (pow_eq_pow_iff_modEq (x := u)).mp hu
    rwa [← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf] at h
  have hc : cycChar m σ = 1 := by
    apply Units.ext
    rw [Units.val_one, ← ZMod.natCast_zmod_val ((cycChar m σ : (ZMod m)ˣ) : ZMod m),
      ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have h1 := typChar_apply m 1
  simp only [map_one] at h1
  rw [typChar_apply, hc, ← h1]

section Data

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F)
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

/-- **The coefficients of the undivided correction `θ Θ_J`** (tex 9618–9625, 9647–9648): `θ` times
the unary series `Θ_J` of the tree's divided form (`EvenBudget.unaryCoeff`, with coefficient
`η(m) χ₋₄(m)^i m` at `J m²` for `m` prime to the label support), with the character values carried
to the coefficient ring by the place `ι`. -/
def unary {O : Type} [CommRing O] (ι : V.complexIntegers →+* O) (i : Fin 2) (J n : ℕ) : O :=
  ThetaCoeff.timesTheta (EvenBudget.unaryCoeff D.T₂.Good (fun n => ι (etaLift G H n)) i J) n

variable {D G V H}

theorem unaryCoeff_off {O : Type} [CommRing O] (good : ℕ → Prop) (η : ℕ → O) (i : Fin 2)
    {J n : ℕ} (hn : ∀ k : ℕ, n ≠ J * k ^ 2) : EvenBudget.unaryCoeff good η i J n = 0 := by
  unfold EvenBudget.unaryCoeff
  rw [dif_neg]
  rintro ⟨k, -, -, hk⟩
  exact hn k hk

/-- **Off the shells `J k²` the correction `θ Θ_J` vanishes modulo two** (PROVED; tex 9725–9727:
`θ ≡ 1` modulo two). -/
theorem unary_off_mem {O : Type} [CommRing O] (ι : V.complexIntegers →+* O) (i : Fin 2)
    (m : Ideal O) (h2 : (2 : O) ∈ m) {J n : ℕ} (hn : ∀ k : ℕ, n ≠ J * k ^ 2) :
    unary D G V H ι i J n ∈ m := by
  unfold unary ThetaCoeff.timesTheta
  rw [unaryCoeff_off _ _ i hn, zero_add]
  exact m.mul_mem_right _ h2

theorem unary_zero {O : Type} [CommRing O] (ι : V.complexIntegers →+* O) (i : Fin 2) {J : ℕ}
    (hJ : J ≠ 0) : unary D G V H ι i J 0 = 0 := by
  have h : EvenBudget.unaryCoeff D.T₂.Good (fun n => ι (etaLift G H n)) i J 0 = 0 := by
    unfold EvenBudget.unaryCoeff
    rw [dif_neg]
    rintro ⟨k, hk0, -, hk⟩
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact hJ h
    · exact hk0 (pow_eq_zero_iff two_ne_zero |>.mp h)
  unfold unary ThetaCoeff.timesTheta
  simp [h]

/-- The subscripts of a good set are positive (PROVED). -/
theorem subscripts_pos {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) :
    ∀ J ∈ ThetaCoeff.subscripts U, J ≠ 0 := by
  intro J hJ
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hJ
  exact Finset.prod_ne_zero_iff.mpr fun p hp => (hU p (Finset.mem_powerset.mp hA hp)).1.ne_zero

variable {hS hlow} in
/-- The divided form computed in a subring through a place into it has the same values. -/
theorem evenHOf_sub {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    (R : Subring O) (ι : V.complexIntegers →+* O) (ιR : V.complexIntegers →+* R)
    (hιR : ∀ x, (ιR x : O) = ι x) (i : Fin 2) (U : Finset ℕ) (n : ℕ) :
    algebraMap R K (evenHOf (mappedHyp D G V H hS hlow ιR) i U n) =
      algebraMap O K (evenHOf (mappedHyp D G V H hS hlow ι) i U n) := by
  classical
  unfold evenHOf
  by_cases hU : ∀ p ∈ U, D.T₂.Good p
  · rw [dif_pos hU, dif_pos hU, EvenBudget.dividedCoeff_spec, EvenBudget.dividedCoeff_spec]
    congr 1
    change algebraMap O K ((R.subtype) (EvenBudget.rawNumerator _ _ _ i _ n)) = _
    congr 1
    unfold EvenBudget.rawNumerator
    rw [map_sub, map_sum, TL_map]
    simp only [map_mul, TL_map, unaryCoeff_map, Subring.coe_subtype, hιR]
  · rw [dif_neg hU, dif_neg hU, map_zero, map_zero]

variable {hS hlow} in
theorem BU_sub {O K : Type} [CommRing O] [Field K] [Algebra O K]
    (R : Subring O) (ι : V.complexIntegers →+* O) (ιR : V.complexIntegers →+* R)
    (hιR : ∀ x, (ιR x : O) = ι x) (U : Finset ℕ) (n : ℕ) :
    BU D G V H hS hlow (K := K) ι U n = (2 : K) ^ (-(U.card : ℤ)) * algebraMap R K
      (TL (fun n => ιR (etaLift G H n)) U.toList
        (fun n => ιR (transportedLift D G H hS hlow n)) n) := by
  unfold BU
  congr 1
  have h : TL (fun n => ι (etaLift G H n)) U.toList
      (fun n => ι (transportedLift D G H hS hlow n)) n =
      R.subtype (TL (fun n => ιR (etaLift G H n)) U.toList
        (fun n => ιR (transportedLift D G H hS hlow n)) n) := by
    rw [TL_map]
    simp only [Subring.coe_subtype, hιR]
  rw [h]
  rfl

variable (D G V H)

/-- **The manuscript's constituent data of `θ H_U` at the transported source** (tex 9618–9668,
9705–9729). Kinds: `K`, `O`, `m`, `ι`, `i`, the per-set coefficient rings `RU` and constituent
sets `sU`, the constituent coordinates `vB`, `cJ` and the values `ψU` are the data of the
construction (tex 9649–9654: "for a fixed stage and `U`, choose a finite complete coefficient-field
extension containing all constituents"); `sys` carries the printed Carayol trace and determinant
(see `EigenSystem`); `formsB`, `cJ_coeff`, `vB_supp`, `cJ_supp`, `levelIn` say that `θ B_U` and
`θ Θ_J` are actual weight-two forms in the span of the constituents of `U`, whose levels are
supported on the fixed support and `U` (tex 9622–9625, 9647–9654, MANUSCRIPT); `nebB`, `nebJ`,
`ratio` are their nebentypus and the quadratic character ratio (tex 9624, 9655–9660, MANUSCRIPT);
`phase` is the order provenance `PhaseOrigin` already required by `evenDensityModels_of_coords`. -/
structure MsCoordData where
  K : Type
  [instK : Field K]
  [topK : TopologicalSpace K]
  [trK : IsTopologicalRing K]
  [t2K : T2Space K]
  [czK : CharZero K]
  O : Type
  [instO : CommRing O]
  [algO : Algebra O K]
  [topO : TopologicalSpace O]
  [trO : IsTopologicalRing O]
  [smulO : ContinuousSMul O K]
  m : Ideal O
  maximal : m.IsMaximal
  two_mem : (2 : O) ∈ m
  integral_inclusion : Function.Injective (algebraMap O K)
  /-- the coefficient place on the phases and character values -/
  ι : V.complexIntegers →+* O
  /-- the parity of the unary series -/
  i : Fin 2
  /-- the eigen-constituents -/
  sys : EigenSystem D.T₂ K
  /-- the coefficient ring of `U`: compact, Noetherian, finite residue ring -/
  RU : Finset ℕ → Subring O
  localRings : EigenSystem.LocalRings RU
  finRes : ∀ U, Finite (RU U ⧸ m.comap (RU U).subtype)
  ι_mem : ∀ U x, ι x ∈ RU U
  /-- the constituents of `U` -/
  sU : Finset ℕ → Finset sys.I
  levelIn : ∀ U, EigenSystem.GoodSet D.T₂ U → sys.LevelIn (sU U) U
  /-- the coordinates of the undivided corrections `θ Θ_J` -/
  cJ : ℕ → sys.I → K
  cJ_supp : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ J ∈ ThetaCoeff.subscripts U,
    cJ J ∈ supp (sU U : Set sys.I)
  cJ_coeff : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ J ∈ ThetaCoeff.subscripts U, ∀ n, n ≠ 0 →
    sys.Φ (sU U) (cJ J) n = algebraMap O K (unary D G V H ι i J n)
  /-- the nebentypus value of `θ B_U` at `r` -/
  ψU : Finset ℕ → ℕ → O
  ψU_mem : ∀ U r, ψU U r ∈ RU U
  /-- the coordinates of the undivided form `θ B_U` -/
  vB : Finset ℕ → sys.I → K
  vB_supp : ∀ U, EigenSystem.GoodSet D.T₂ U → vB U ∈ supp (sU U : Set sys.I)
  formsB : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ n, n ≠ 0 →
    sys.Φ (sU U) (vB U) n = ThetaCoeff.timesTheta (BU D G V H hS hlow (K := K) ι U) n
  /-- `θ B_U` has nebentypus `ψ_U` at the good primes outside `U` -/
  nebB : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ r, D.T₂.Good r → r ∉ U → ∀ j, vB U j ≠ 0 →
    sys.χ j r = algebraMap O K (ψU U r)
  /-- `θ Θ_J` has nebentypus `η χ₋₄^i (−J/·)` at the good primes outside `U` -/
  nebJ : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ J ∈ ThetaCoeff.subscripts U, ∀ r, D.T₂.Good r →
    r ∉ U → ∀ j, cJ J j ≠ 0 → sys.χ j r = algebraMap O K (phiJ G V H ι i J r)
  /-- the order provenance of the App E witness (a free field of this structure, an input) -/
  phase : PhaseOrigin G.P
  /-- the character ratio `ψ_U / φ_J` is quadratic -/
  ratio : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ J ∈ ThetaCoeff.subscripts U, ∀ r, D.T₂.Good r →
    r ∉ U → phiJ G V H ι i J r = ψU U r ∨ phiJ G V H ι i J r = -ψU U r

attribute [instance] MsCoordData.instK MsCoordData.topK MsCoordData.trK MsCoordData.t2K
  MsCoordData.czK MsCoordData.instO MsCoordData.algO MsCoordData.topO MsCoordData.trO
  MsCoordData.smulO

namespace MsCoordData

variable {D G V H hS hlow} (M : MsCoordData D G V H hS hlow)

/-- The place into the coefficient ring of `U`. -/
def ιU (U : Finset ℕ) : V.complexIntegers →+* M.RU U := M.ι.codRestrict (M.RU U) (M.ι_mem U)

theorem ιU_coe (U : Finset ℕ) (x : V.complexIntegers) : (M.ιU U x : M.O) = M.ι x := rfl

/-- The positive Fourier coefficients detect vectors supported on `s` (PROVED from the linear
independence). -/
theorem fourier_inj {s : Finset M.sys.I} {v : M.sys.I → M.K} (hs : v ∈ supp (s : Set M.sys.I))
    (hv : ∀ n, n ≠ 0 → M.sys.Φ s v n = 0) : v = 0 := by
  obtain ⟨t, ht⟩ := exists_finset_detect M.sys.e M.sys.indep s
  exact ht v hs fun n _ => hv n.1 n.2

/-- **The undivided coefficients `B_U[n]` are integral in the coefficient ring of `U`** (PROVED from
the tree's depth bound `EvenBudget.raw_bound`: `2^{|U|}` divides `(T_U a)[n]` for the even source
at depth zero; tex 9606–9613). -/
theorem BU_int {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) (n : ℕ) :
    ∃ b : M.RU U, algebraMap (M.RU U) M.K b = BU D G V H hS hlow (K := M.K) M.ι U n := by
  have hd := EvenBudget.raw_bound (mappedHyp D G V H hS hlow (M.ιU U)) U.toList U.nodup_toList
    (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  have hd' : (2 : M.RU U) ^ ((U.card : ℤ)).toNat ∣
      TL (fun n => M.ιU U (etaLift G H n)) U.toList
        (fun n => M.ιU U (transportedLift D G H hS hlow n)) n := by
    refine dvd_trans (pow_dvd_pow 2 ?_) hd
    rw [Finset.length_toList]
    omega
  rw [BU_sub (M.RU U) M.ι (M.ιU U) (M.ιU_coe U)]
  exact EvenBudget.scaled_witness (K := M.K) hd'

open Classical in
/-- The integral unary coefficient `B_U[J]`. -/
def bJ (U : Finset ℕ) (J : ℕ) : M.RU U :=
  if h : EigenSystem.GoodSet D.T₂ U then (M.BU_int h J).choose else 0

theorem bJ_spec {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) (J : ℕ) :
    algebraMap M.O M.K (M.bJ U J) = BU D G V H hS hlow (K := M.K) M.ι U J := by
  classical
  unfold bJ
  rw [dif_pos hU]
  exact (M.BU_int hU J).choose_spec

/-- **The coordinates of `F_U = θ H_U`** (tex 9630, 9672): `F_U = ½ (θ B_U − ∑_J B_U[J] θ Θ_J)`. -/
def vF (U : Finset ℕ) : M.sys.I → M.K :=
  (2 : M.K)⁻¹ • (M.vB U - ∑ J ∈ ThetaCoeff.subscripts U,
    algebraMap M.O M.K (M.bJ U J) • M.cJ J)

theorem two_vF (U : Finset ℕ) :
    (2 : M.K) • M.vF U =
      M.vB U - ∑ J ∈ ThetaCoeff.subscripts U, algebraMap M.O M.K (M.bJ U J) • M.cJ J := by
  rw [vF, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : M.K) ≠ 0), one_smul]

theorem forms_supp (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) :
    M.vF U ∈ supp (M.sU U : Set M.sys.I) :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (M.vB_supp U hU)
    (Submodule.sum_mem _ fun J hJ => Submodule.smul_mem _ _ (M.cJ_supp U hU J hJ)))

/-- **`forms`: the Fourier coefficients of `F_U` are those of `θ H_U` for the actual divided
transported source** (PROVED, tex 9672: from the expansions of `θ B_U` and `θ Θ_J`, and (O.11)
read from the tree's divided form). -/
theorem forms (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (n : ℕ) (hn : n ≠ 0) :
    M.sys.Φ (M.sU U) (M.vF U) n = algebraMap M.O M.K
      (ThetaCoeff.timesTheta (evenHOf (mappedHyp D G V H hS hlow M.ι) M.i U) n) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : M.K) ≠ 0)
  have h := congrArg (fun v => M.sys.Φ (M.sU U) v n) (M.two_vF U)
  simp only [map_smul, map_sub, map_sum, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
    smul_eq_mul] at h
  rw [h, M.formsB U hU n hn,
    Finset.sum_congr rfl fun J hJ => by rw [M.cJ_coeff U hU J hJ n hn], timesTheta_map,
    ← timesTheta_smul]
  have h2 : (fun k => (2 : M.K) * algebraMap M.O M.K
      (evenHOf (mappedHyp D G V H hS hlow M.ι) M.i U k)) = fun k =>
      BU D G V H hS hlow (K := M.K) M.ι U k - ∑ J ∈ ThetaCoeff.subscripts U,
        BU D G V H hS hlow (K := M.K) M.ι U J * algebraMap M.O M.K
          (EvenBudget.unaryCoeff D.T₂.Good (fun n => M.ι (etaLift G H n)) M.i J k) :=
    funext fun k => two_evenHOf D G V H hS hlow M.ι M.i hU k
  rw [h2, timesTheta_sub, timesTheta_sum]
  simp only [timesTheta_smul]
  rw [show (∑ J ∈ ThetaCoeff.subscripts U, algebraMap M.O M.K (M.bJ U J) *
      algebraMap M.O M.K (unary D G V H M.ι M.i J n)) = ∑ J ∈ ThetaCoeff.subscripts U,
      BU D G V H hS hlow (K := M.K) M.ι U J * ThetaCoeff.timesTheta (fun k => algebraMap M.O M.K
        (EvenBudget.unaryCoeff D.T₂.Good (fun n => M.ι (etaLift G H n)) M.i J k)) n from
    Finset.sum_congr rfl fun J _ => by rw [M.bJ_spec hU J, unary, timesTheta_map]]

theorem vB_diam {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {r : ℕ} (hr : D.T₂.Good r)
    (hrU : r ∉ U) (j : M.sys.I) :
    M.sys.χ j r * M.vB U j = algebraMap M.O M.K (M.ψU U r) * M.vB U j := by
  by_cases h : M.vB U j = 0
  · simp [h]
  · rw [M.nebB U hU r hr hrU j h]

theorem cJ_diam {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {J : ℕ}
    (hJ : J ∈ ThetaCoeff.subscripts U) {r : ℕ} (hr : D.T₂.Good r) (hrU : r ∉ U) (j : M.sys.I) :
    M.sys.χ j r * M.cJ J j = algebraMap M.O M.K (phiJ G V H M.ι M.i J r) * M.cJ J j := by
  by_cases h : M.cJ J j = 0
  · simp [h]
  · rw [M.nebJ U hU J hJ r hr hrU j h]

theorem one_mem_subscripts (U : Finset ℕ) : 1 ∈ ThetaCoeff.subscripts U :=
  Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset U, Finset.prod_empty⟩

/-- **The values `ψ_U(r)` are two-power roots of unity** (PROVED, tex 9697–9698: from the quadratic
ratio to `φ_1 = η χ₋₄^i (−1/·)` and the two-power order of `η`, `transported_eta_phase`). -/
theorem psi_root {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {r : ℕ} (hr : D.T₂.Good r)
    (hrU : r ∉ U) : ∃ t : ℕ, M.ψU U r ^ (2 ^ t) = 1 := by
  obtain ⟨t, ht⟩ := transported_eta_phase D G H hS M.phase hr
  have hη : M.ι (etaLift G H r) ^ (2 ^ t) = 1 := by rw [← map_pow, ht, map_one]
  have hsq : ∀ a : ℤ, a.gcd (r : ℤ) = 1 → ((jacobiSym a r : ℤ) : M.O) ^ 2 = 1 := fun a ha => by
    rw [← Int.cast_pow, jacobiSym.sq_one ha, Int.cast_one]
  have hcop : ∀ a : ℤ, a.natAbs = 1 → a.gcd (r : ℤ) = 1 := fun a ha => by
    rw [Int.gcd, ha, Nat.gcd_one_left]
  have h1 := hsq (-1) (hcop (-1) rfl)
  have h2 := hsq (-((1 : ℕ) : ℤ)) (hcop _ rfl)
  have hpow : ∀ x : M.O, x ^ 2 = 1 → x ^ (2 ^ (t + 1)) = 1 := fun x hx => by
    rw [pow_succ, pow_mul', hx, one_pow]
  have hφ : phiJ G V H M.ι M.i 1 r ^ (2 ^ (t + 1)) = 1 := by
    unfold phiJ
    have ha : M.ι (etaLift G H r) ^ (2 ^ (t + 1)) = 1 := by rw [pow_succ, pow_mul, hη, one_pow]
    have hb : (((jacobiSym (-1) r : ℤ) : M.O) ^ (M.i : ℕ)) ^ (2 ^ (t + 1)) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hpow _ h1, one_pow]
    rw [mul_pow, mul_pow, ha, hb, hpow _ h2, one_mul, one_mul]
  refine ⟨t + 1, ?_⟩
  rcases M.ratio U hU 1 (one_mem_subscripts U) r hr hrU with h | h
  · rw [← h, hφ]
  · have : M.ψU U r = -phiJ G V H M.ι M.i 1 r := by rw [h, neg_neg]
    rw [this, Even.neg_pow (Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero t⟩), hφ]

/-- The integral correction coefficient `a_J(r) = ½ B_U[J] (ψ_U(r) − φ_J(r))`. -/
def aJ (U : Finset ℕ) (r J : ℕ) : M.RU U := by
  classical
  exact if phiJ G V H M.ι M.i J r = M.ψU U r then 0 else M.bJ U J * ⟨M.ψU U r, M.ψU_mem U r⟩

/-- **The diamond formula for `F_U`** (PROVED; tex 9655–9660): `⟨r⟩ F_U = ψ_U(r) F_U +
∑_J a_J(r) θ Θ_J` with integral `a_J(r) = ½ B_U[J] (ψ_U(r) − φ_J(r))`, the character ratio being
quadratic. -/
theorem F_diam' {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {r : ℕ} (hr : D.T₂.Good r)
    (hrU : r ∉ U) :
    diam M.sys.χ r (M.vF U) = algebraMap M.O M.K (M.ψU U r) • M.vF U +
      ∑ J ∈ ThetaCoeff.subscripts U, algebraMap M.O M.K (M.aJ U r J) • M.cJ J := by
  classical
  funext j
  have hv := congrFun (M.two_vF U) j
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at hv
  simp only [diam_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ J ∈ ThetaCoeff.subscripts U,
      algebraMap M.O M.K (M.bJ U J) * (M.sys.χ j r * M.cJ J j) =
        (algebraMap M.O M.K (M.ψU U r) * algebraMap M.O M.K (M.bJ U J) -
          2 * algebraMap M.O M.K (M.aJ U r J)) * M.cJ J j := by
    intro J hJ
    rw [M.cJ_diam hU hJ hr hrU j]
    unfold aJ
    rcases M.ratio U hU J hJ r hr hrU with h | h
    · rw [if_pos h, h]
      simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero]
      ring
    · by_cases h' : phiJ G V H M.ι M.i J r = M.ψU U r
      · rw [if_pos h', h']
        simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero]
        ring
      · rw [if_neg h', h, map_neg, Subring.coe_mul, map_mul]
        ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : M.K) ≠ 0)
  calc 2 * (M.sys.χ j r * M.vF U j) = M.sys.χ j r * (2 * M.vF U j) := by ring
    _ = M.sys.χ j r * M.vB U j - ∑ J ∈ ThetaCoeff.subscripts U,
          algebraMap M.O M.K (M.bJ U J) * (M.sys.χ j r * M.cJ J j) := by
        rw [hv, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun J _ => by ring
    _ = algebraMap M.O M.K (M.ψU U r) * M.vB U j - ∑ J ∈ ThetaCoeff.subscripts U,
          (algebraMap M.O M.K (M.ψU U r) * algebraMap M.O M.K (M.bJ U J) -
            2 * algebraMap M.O M.K (M.aJ U r J)) * M.cJ J j := by
        rw [M.vB_diam hU hr hrU j, Finset.sum_congr rfl hterm]
    _ = 2 * (algebraMap M.O M.K (M.ψU U r) * M.vF U j + ∑ J ∈ ThetaCoeff.subscripts U,
          algebraMap M.O M.K (M.aJ U r J) * M.cJ J j) := by
        have hB : M.vB U j = 2 * M.vF U j + ∑ J ∈ ThetaCoeff.subscripts U,
            algebraMap M.O M.K (M.bJ U J) * M.cJ J j := by rw [hv]; ring
        rw [hB]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
        have e1 : ∀ J ∈ ThetaCoeff.subscripts U,
            algebraMap M.O M.K (M.ψU U r) * algebraMap M.O M.K (M.bJ U J) * M.cJ J j =
              algebraMap M.O M.K (M.ψU U r) * (algebraMap M.O M.K (M.bJ U J) * M.cJ J j) :=
          fun J _ => by ring
        have e2 : ∀ J ∈ ThetaCoeff.subscripts U,
            2 * algebraMap M.O M.K (M.aJ U r J) * M.cJ J j =
              2 * (algebraMap M.O M.K (M.aJ U r J) * M.cJ J j) := fun J _ => by ring
        rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
        ring

/-- The generators at `U`: the form and the corrections. -/
def gens (U : Finset ℕ) : Set (M.sys.I → M.K) :=
  insert (M.vF U) (M.cJ '' ↑(ThetaCoeff.subscripts U))

theorem vF_mem (U : Finset ℕ) (_ : EigenSystem.GoodSet D.T₂ U) : M.vF U ∈ M.gens U :=
  Set.mem_insert _ _

theorem cJ_mem_gens {U : Finset ℕ} {J : ℕ} (hJ : J ∈ ThetaCoeff.subscripts U) :
    M.cJ J ∈ M.gens U :=
  Set.mem_insert_of_mem _ ⟨J, hJ, rfl⟩

theorem smul_mem_span {U : Finset ℕ} (c : M.O) (hc : c ∈ M.RU U) {x : M.sys.I → M.K}
    (hx : x ∈ M.gens U) : algebraMap M.O M.K c • x ∈ Submodule.span (M.RU U) (M.gens U) := by
  rw [show algebraMap M.O M.K c = algebraMap (M.RU U) M.K ⟨c, hc⟩ from rfl,
    algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- **The generators are supported, integral over the coefficient ring of `U`, and diamond-closed**
(PROVED from the expansions, the tree's divided form and the diamond formulas, tex 9655–9660). -/
theorem generators (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) :
    M.sys.Generators (M.RU U) (M.sU U) (M.gens U) U := by
  refine ⟨M.levelIn U hU, ?_, ?_, ?_⟩
  · rintro x (rfl | ⟨J, hJ, rfl⟩)
    · exact M.forms_supp U hU
    · exact M.cJ_supp U hU J hJ
  · rintro x (rfl | ⟨J, hJ, rfl⟩)
    · intro n hn
      refine ⟨ThetaCoeff.timesTheta (evenHOf (mappedHyp D G V H hS hlow (M.ιU U)) M.i U) n, ?_⟩
      rw [M.forms U hU n hn, timesTheta_map, timesTheta_map]
      exact congrArg (fun f => ThetaCoeff.timesTheta f n)
        (funext fun k => evenHOf_sub (M.RU U) M.ι (M.ιU U) (M.ιU_coe U) M.i U k)
    · intro n hn
      refine ⟨⟨unary D G V H M.ι M.i J n, timesTheta_mem _ (fun k => unaryCoeff_mem _ _
        (fun k => M.ι_mem U _) M.i J k) n⟩, ?_⟩
      rw [M.cJ_coeff U hU J hJ n hn]
      rfl
  · rintro r hr hrU x (rfl | ⟨J, hJ, rfl⟩)
    · rw [M.F_diam' hU hr hrU]
      refine Submodule.add_mem _ (M.smul_mem_span _ (M.ψU_mem U r) (M.vF_mem U hU))
        (Submodule.sum_mem _ fun J hJ => M.smul_mem_span _ (M.aJ U r J).2 (M.cJ_mem_gens hJ))
    · have h : diam M.sys.χ r (M.cJ J) =
          algebraMap M.O M.K (phiJ G V H M.ι M.i J r) • M.cJ J :=
        funext fun j => by simpa [diam_apply] using M.cJ_diam hU hJ hr hrU j
      rw [h]
      refine M.smul_mem_span _ ?_ (M.cJ_mem_gens hJ)
      unfold phiJ
      exact mul_mem (mul_mem (M.ι_mem U _) (pow_mem (intCast_mem _ _) _)) (intCast_mem _ _)

/-- The coefficient-one decoding. -/
def decode : (M.O ⧸ M.m) →+ ZMod 2 := (exists_decode M.m M.maximal M.two_mem).choose

theorem decode_one : M.decode 1 = 1 := (exists_decode M.m M.maximal M.two_mem).choose_spec

instance : NeZero D.m₂ := ⟨D.m₂_pos.ne'⟩

/-- **The constituent data with finite fields** at the budget `B` (PROVED, definition). -/
abbrev pre (B : ℕ) : PreCore D.T₂ B (typChar D.m₂) :=
  EigenSystem.preCore B (openTypeKernel_typChar D.m₂) (evenTypeChar D) M.m M.two_mem
    M.localRings M.finRes M.integral_inclusion M.generators M.vF_mem M.decode

/-- The Fourier coordinates on `Λ`. -/
def coeff (B : ℕ) (n : ℕ) : (M.pre B).Λ →ₗ[(M.pre B).O] (M.pre B).O :=
  if h : n = 0 then 0 else LinearMap.proj (⟨n, h⟩ : Pos) ∘ₗ (M.pre B).expand

theorem coeff_zero (B : ℕ) (v : (M.pre B).Λ) : M.coeff B 0 v = 0 := by
  simp [coeff]

theorem coeff_spec (B : ℕ) {n : ℕ} (hn : n ≠ 0) (v : (M.pre B).Λ) :
    algebraMap M.O M.K (M.coeff B n v) = M.sys.coefKL (v : M.sys.I → M.K) ⟨n, hn⟩ := by
  simp only [coeff, dif_neg hn, LinearMap.comp_apply, LinearMap.proj_apply]
  exact EigenSystem.expandL_spec M.integral_inclusion M.generators v ⟨n, hn⟩

theorem sAt_eq {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) :
    EigenSystem.sAt M.sU U = M.sU U := by
  classical
  simp [EigenSystem.sAt, hU]

theorem latU_supp {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {v : M.sys.I → M.K}
    (hv : v ∈ EigenSystem.latU M.RU M.gens U) : v ∈ supp (M.sU U : Set M.sys.I) := by
  have hs := EigenSystem.heckeMod_le_supp (EigenSystem.gensAt_generators M.generators U) v hv
  rwa [M.sAt_eq hU] at hs

/-- On the Hecke module of `U` the expansion is the finite constituent sum (PROVED). -/
theorem coefKL_latU {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {v : M.sys.I → M.K}
    (hv : v ∈ EigenSystem.latU M.RU M.gens U) (n : Pos) :
    M.sys.coefKL v n = M.sys.Φ (M.sU U) v n.1 := by
  classical
  have hs := EigenSystem.heckeMod_le_supp (EigenSystem.gensAt_generators M.generators U) v hv
  rw [EigenSystem.coefKL_supp hs n]
  simp [EigenSystem.sAt, hU]

theorem pre_F (B : ℕ) {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) :
    (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) = M.vF U := by
  classical
  change M.sys.formAt M.vF U = M.vF U
  simp [EigenSystem.formAt, hU]

theorem pre_F_mem (B : ℕ) (U : Finset ℕ) :
    (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) ∈ EigenSystem.latU M.RU M.gens U :=
  EigenSystem.formAt_mem M.vF_mem U

/-- The Fourier coordinates are continuous along continuous families in a Hecke module (PROVED:
the compact coefficient ring of `U` embeds closedly in `K`). -/
theorem isClosed_coeff {Y : Type*} [TopologicalSpace Y] (B : ℕ) (U : Finset ℕ)
    (x : Y → (M.pre B).Λ) (hxU : ∀ y, ((x y : (M.pre B).Λ) : M.sys.I → M.K) ∈
      EigenSystem.latU M.RU M.gens U)
    (hx : Continuous fun y => ((x y : (M.pre B).Λ) : M.sys.I → M.K)) (n : ℕ) :
    IsClosed {y | M.coeff B n (x y) ∈ (M.pre B).m} := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp only [coeff_zero]
    convert isClosed_univ
    exact Set.eq_univ_of_forall fun _ => (M.pre B).m.zero_mem
  have := M.localRings.compact U
  have := M.localRings.noetherian U
  have hgU := EigenSystem.gensAt_generators M.generators U
  -- the coefficient lies in the coefficient ring of `U`
  have hmem : ∀ y, M.coeff B n (x y) ∈ M.RU U := by
    intro y
    obtain ⟨r, hr⟩ := EigenSystem.heckeMod_le_integral hgU (hxU y) n hn
    have h1 := M.coeff_spec B hn (x y)
    rw [EigenSystem.coefKL_supp (EigenSystem.heckeMod_le_supp hgU _ (hxU y)) ⟨n, hn⟩, ← hr] at h1
    rw [M.integral_inclusion h1]
    exact r.2
  let c : Y → M.RU U := fun y => ⟨M.coeff B n (x y), hmem y⟩
  have hemb : Topology.IsClosedEmbedding (algebraMap (M.RU U) M.K) :=
    (continuous_algebraMap (M.RU U) M.K).isClosedEmbedding
      (EigenSystem.injU M.integral_inclusion U)
  have hΦ : Continuous fun w : M.sys.I → M.K => M.sys.Φ (EigenSystem.sAt M.sU U) w n :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have hc : Continuous c := by
    rw [hemb.isEmbedding.continuous_iff]
    refine (hΦ.comp hx).congr fun y => ?_
    change M.sys.Φ (EigenSystem.sAt M.sU U) (x y : M.sys.I → M.K) n =
      algebraMap M.O M.K (M.coeff B n (x y))
    rw [M.coeff_spec B hn, EigenSystem.coefKL_supp
      (EigenSystem.heckeMod_le_supp hgU _ (hxU y)) ⟨n, hn⟩]
  have : T2Space (M.RU U) := hemb.isEmbedding.t2Space
  let mU : Ideal (M.RU U) := M.m.comap (M.RU U).subtype
  have hm : IsClosed (mU : Set (M.RU U)) :=
    (mU.isCompact_of_fg (IsNoetherian.noetherian mU)).isClosed
  exact hm.preimage hc

theorem cont_trace (i : M.sys.I) :
    Continuous fun g => (↑(M.sys.ρ i g) : Matrix (Fin 2) (Fin 2) M.K).trace :=
  (M.sys.cont i).matrix_trace

theorem cont_det (i : M.sys.I) :
    Continuous fun g => (↑(M.sys.ρ i g) : Matrix (Fin 2) (Fin 2) M.K).det :=
  (M.sys.cont i).matrix_det

/-- `r ψ − 1 ∈ 𝔪` for an odd `r` and a two-power root of unity `ψ` (PROVED; tex 9724). -/
theorem odd_mul_root_sub_one_mem {r : ℕ} (hr : Odd r) {ψ : M.O} {t : ℕ} (hψ : ψ ^ (2 ^ t) = 1) :
    (r : M.O) * ψ - 1 ∈ M.m := by
  let _ : Field (M.O ⧸ M.m) := @Ideal.Quotient.field _ _ M.m M.maximal
  have _ : CharP (M.O ⧸ M.m) 2 := by
    refine (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr ?_
    have : ((2 : ℕ) : M.O ⧸ M.m) = Ideal.Quotient.mk M.m 2 := by
      rw [map_ofNat]
      rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact M.two_mem
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, map_natCast]
  have hr1 : (r : M.O ⧸ M.m) = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul,
      zero_add]
  have hψ1 : Ideal.Quotient.mk M.m ψ = 1 := by
    have h := congrArg (Ideal.Quotient.mk M.m) hψ
    rw [map_pow, map_one] at h
    have h0 : (Ideal.Quotient.mk M.m ψ - 1) ^ (2 ^ t) = 0 := by
      rw [sub_pow_char_pow, h, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero t two_ne_zero) |>.mp h0)
  rw [hr1, hψ1, one_mul, sub_self]

end MsCoordData

end Data

namespace MsCoordData

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}

/-- **The data are tied to the source** (PROVED): the coefficient of `θ B_∅` at one is the
normalized source coefficient `a(1) = 1`, so the constituent coordinates of `θ B_∅` are nonzero;
in particular the constituent system is not empty. -/
theorem fourier_vB_empty_one (M : MsCoordData D G V H hS hlow) :
    M.sys.Φ (M.sU ∅) (M.vB ∅) 1 = 1 := by
  have hgood : EigenSystem.GoodSet D.T₂ (∅ : Finset ℕ) := fun p hp => absurd hp (by simp)
  have h1 : M.ι (transportedLift D G H hS hlow 1) = 1 := by
    rw [show transportedLift D G H hS hlow 1 = 1 from Subtype.ext (evenCoeff_one G), map_one]
  have h0 : M.ι (transportedLift D G H hS hlow 0) = 0 := by
    rw [show transportedLift D G H hS hlow 0 = 0 from Subtype.ext (evenCoeff_zero G), map_zero]
  rw [M.formsB ∅ hgood 1 one_ne_zero]
  simp only [ThetaCoeff.timesTheta, BU, Finset.card_empty, Nat.cast_zero, neg_zero, zpow_zero,
    one_mul, Finset.toList_empty]
  have hf : (Finset.Icc 1 1).filter (fun k => k ^ 2 ≤ 1) = {1} := by decide
  rw [hf, Finset.sum_singleton]
  simp [TL, h1, h0]

theorem vB_empty_ne_zero (M : MsCoordData D G V H hS hlow) : M.vB ∅ ≠ 0 := by
  intro h
  have h1 := M.fourier_vB_empty_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end MsCoordData

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
