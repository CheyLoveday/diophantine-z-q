import ZInQKernel.Contrib.OneProof.MsEvenModel.Local
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Inputs

/-!
# Lane N4-ODD: the constituent data of `θ H_U` at an odd stage

Manuscript `diophantine_zq.tex`, App F (tex 9618–9668, 9672, 9705–9745) read at an actual odd
stage of App G. This is the odd counterpart of `MsEvenModel.MsCoordData`, with the forms of the
finite-precision lift `E` of the stage in place of the even transported source:

* `B_U = E.B` (the undivided form `2^{-n_U} ∏_{p ∈ U} (U_p − η(p) V_p) g`, tex 9500–9520), the
  unary series `Θ_J = E.unary J` (tex 9618–9625), and `H_U = E.HU` with
  `2 H_U = B_U − ∑_J B_U[J] Θ_J` (`ThetaCoeff.HU_spec`, (O.11));
* `OddCoordData`: an eigen-constituent system (`EigenSystem`, carrying the printed trace and
  determinant at Frobenius elements), per-set compact Noetherian coefficient rings, the
  coordinates `vB U` of `θ B_U` and `cJ J` of `θ Θ_J` with their Fourier coefficients, their
  nebentypus (`ψ_U` and `φ_J = η χ₋₄^i (−J/·)`, tex 9624, 9655–9660) and the quadratic ratio.

All forms are read at a VALID tested set: the stage divisions hold (`Divisions`, a
proposition) and `U` is admissible; elsewhere the forms are zero (`Valid`).

PROVED here: the form `F_U = ½ (θ B_U − ∑_J B_U[J] θ Θ_J)` (`vF`) has the Fourier coefficients of
`θ H_U` (`forms`, (O.11)), the diamond formula `⟨r⟩ F_U = ψ_U(r) F_U + ∑_J a_J(r) θ Θ_J` with
integral `a_J(r)` (`F_diam'`), the diamond-closed integral generators (`generators`), and the
constituent data with finite fields (`pre`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC AddressGenuine TraceLimits O12
open ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

section Data

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {M : ℕ}
  {S : AppF.ThetaStage (StageRing O M)}

/-- A tested set is valid at the lift `E`: the stage divisions hold and `U` is admissible. -/
def Valid (E : Lift S) (δ : ℤ) (Wc : ℕ) (adm : ℕ → Prop) (U : Finset ℕ) : Prop :=
  Divisions E δ Wc 2 adm ∧ Admissible S Wc U

/-- The scalar character of the unary series `Θ_J`: `φ_J(r) = η(r) χ₋₄(r)^i (−J/r)` (tex 9624). -/
def phiJ (E : Lift S) (J r : ℕ) : O :=
  E.η r * ((jacobiSym (-1) r : ℤ) : O) ^ (E.parity : ℕ) * ((jacobiSym (-(J : ℤ)) r : ℤ) : O)

variable (T : TypeData L ε) [TopologicalSpace O] (E : Lift S) (δ : ℤ) (Wc : ℕ) (adm : ℕ → Prop)

/-- **The manuscript's constituent data of `θ H_U` at an odd stage** (tex 9618–9668,
9705–9729). Kinds: `K`, `m`, the per-set coefficient rings `RU` and constituent sets `sU`, the
coordinates `vB`, `cJ` and the values `ψU` are the data of the construction (tex 9649–9654:
"for a fixed stage and `U`, choose a finite complete coefficient-field extension containing all
constituents"); `sys` carries the printed trace and determinant at Frobenius elements
(`EigenSystem`); `formsB`, `cJ_coeff`, `vB_supp`, `cJ_supp`, `levelIn` say that `θ B_U` and
`θ Θ_J` are actual weight-two forms in the span of the constituents of `U` whose levels are
supported on the fixed support and `U` (tex 9500–9548, 9618–9625, 9647–9654); `nebB`, `nebJ`,
`ratio` are their nebentypus and the quadratic character ratio (tex 9624, 9655–9660). -/
structure OddCoordData where
  K : Type
  [instK : Field K]
  [topK : TopologicalSpace K]
  [trK : IsTopologicalRing K]
  [t2K : T2Space K]
  [czK : CharZero K]
  [algO : Algebra O K]
  [smulO : ContinuousSMul O K]
  m : Ideal O
  maximal : m.IsMaximal
  two_mem : (2 : O) ∈ m
  integral_inclusion : Function.Injective (algebraMap O K)
  /-- the eigen-constituents -/
  sys : EigenSystem T K
  /-- the coefficient ring of `U`: compact, Noetherian, finite residue ring -/
  RU : Finset ℕ → Subring O
  localRings : EigenSystem.LocalRings RU
  finRes : ∀ U, Finite (RU U ⧸ m.comap (RU U).subtype)
  /-- the coefficients of the forms lie in the coefficient ring of `U` -/
  B_mem : ∀ U (h : Valid E δ Wc adm U) n, E.B h.1 h.2 n ∈ RU U
  HU_mem : ∀ U (h : Valid E δ Wc adm U) n, E.HU h.1 h.2 n ∈ RU U
  unary_mem : ∀ U J n, E.unary J n ∈ RU U
  eta_mem : ∀ U r, E.η r ∈ RU U
  /-- the phases are two-power roots of unity at the good primes (tex 9697–9698) -/
  eta_root : ∀ r, T.Good r → ∃ t : ℕ, E.η r ^ (2 ^ t) = 1
  /-- the constituents of `U` -/
  sU : Finset ℕ → Finset sys.I
  levelIn : ∀ U, EigenSystem.GoodSet T U → sys.LevelIn (sU U) U
  /-- the coordinates of the undivided corrections `θ Θ_J` -/
  cJ : ℕ → sys.I → K
  cJ_supp : ∀ U, EigenSystem.GoodSet T U → ∀ J ∈ subscripts U,
    cJ J ∈ supp (sU U : Set sys.I)
  cJ_coeff : ∀ U, EigenSystem.GoodSet T U → ∀ J ∈ subscripts U, ∀ n, n ≠ 0 →
    sys.Φ (sU U) (cJ J) n = algebraMap O K (E.FourierUnary J n)
  /-- the nebentypus value of `θ B_U` at `r` -/
  ψU : Finset ℕ → ℕ → O
  ψU_mem : ∀ U r, ψU U r ∈ RU U
  /-- the coordinates of the undivided form `θ B_U` -/
  vB : Finset ℕ → sys.I → K
  vB_supp : ∀ U, EigenSystem.GoodSet T U → vB U ∈ supp (sU U : Set sys.I)
  formsB : ∀ U, EigenSystem.GoodSet T U → ∀ (h : Valid E δ Wc adm U) (n : ℕ), n ≠ 0 →
    sys.Φ (sU U) (vB U) n = algebraMap O K (E.FourierB h.1 h.2 n)
  /-- `θ B_U` has nebentypus `ψ_U` at the good primes outside `U` -/
  nebB : ∀ U, EigenSystem.GoodSet T U → ∀ r, T.Good r → r ∉ U → ∀ j, vB U j ≠ 0 →
    sys.χ j r = algebraMap O K (ψU U r)
  /-- `θ Θ_J` has nebentypus `φ_J` at the good primes outside `U` -/
  nebJ : ∀ U, EigenSystem.GoodSet T U → ∀ J ∈ subscripts U, ∀ r, T.Good r →
    r ∉ U → ∀ j, cJ J j ≠ 0 → sys.χ j r = algebraMap O K (phiJ E J r)
  /-- the character ratio `ψ_U / φ_J` is quadratic -/
  ratio : ∀ U, EigenSystem.GoodSet T U → ∀ J ∈ subscripts U, ∀ r, T.Good r →
    r ∉ U → phiJ E J r = ψU U r ∨ phiJ E J r = -ψU U r

attribute [instance] OddCoordData.instK OddCoordData.topK OddCoordData.trK OddCoordData.t2K
  OddCoordData.czK OddCoordData.algO OddCoordData.smulO

namespace OddCoordData

variable {T E δ Wc adm} (C : OddCoordData T E δ Wc adm)

open Classical in
/-- The integral unary coefficient `B_U[J]` at a valid set (zero elsewhere). -/
def bJ (U : Finset ℕ) (J : ℕ) : C.RU U :=
  if h : Valid E δ Wc adm U then ⟨E.B h.1 h.2 J, C.B_mem U h J⟩ else 0

theorem bJ_valid {U : Finset ℕ} (h : Valid E δ Wc adm U) (J : ℕ) :
    (C.bJ U J : O) = E.B h.1 h.2 J := by
  classical
  simp [bJ, h]

open Classical in
/-- **The coordinates of `F_U = θ H_U`** (tex 9630, 9672) at a valid set:
`F_U = ½ (θ B_U − ∑_J B_U[J] θ Θ_J)`; zero elsewhere. -/
def vF (U : Finset ℕ) : C.sys.I → C.K :=
  if Valid E δ Wc adm U then (2 : C.K)⁻¹ • (C.vB U - ∑ J ∈ subscripts U,
    algebraMap O C.K (C.bJ U J) • C.cJ J) else 0

theorem two_vF {U : Finset ℕ} (h : Valid E δ Wc adm U) :
    (2 : C.K) • C.vF U =
      C.vB U - ∑ J ∈ subscripts U, algebraMap O C.K (C.bJ U J) • C.cJ J := by
  classical
  rw [vF, ite_eq_left h, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : C.K) ≠ 0), one_smul]

theorem vF_invalid {U : Finset ℕ} (h : ¬ Valid E δ Wc adm U) : C.vF U = 0 := by
  classical
  rw [vF, ite_eq_right h]

theorem forms_supp (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) :
    C.vF U ∈ supp (C.sU U : Set C.sys.I) := by
  classical
  by_cases h : Valid E δ Wc adm U
  · rw [vF, ite_eq_left h]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (C.vB_supp U hU)
      (Submodule.sum_mem _ fun J hJ => Submodule.smul_mem _ _ (C.cJ_supp U hU J hJ)))
  · rw [C.vF_invalid h]
    exact Submodule.zero_mem _

/-- **`forms`: the Fourier coefficients of `F_U` are those of `θ H_U`** (PROVED, tex 9672, from
the expansions of `θ B_U` and `θ Θ_J` and (O.11), `ThetaCoeff.HU_spec`). -/
theorem forms (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) (h : Valid E δ Wc adm U) (n : ℕ)
    (hn : n ≠ 0) :
    C.sys.Φ (C.sU U) (C.vF U) n = algebraMap O C.K (E.FourierF h.1 h.2 n) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : C.K) ≠ 0)
  have h2 := congrArg (fun v => C.sys.Φ (C.sU U) v n) (C.two_vF h)
  simp only [map_smul, map_sub, map_sum, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
    smul_eq_mul] at h2
  rw [h2, C.formsB U hU h n hn,
    Finset.sum_congr rfl fun J hJ => by rw [C.cJ_coeff U hU J hJ n hn]]
  have hF : (2 : C.K) * algebraMap O C.K (E.FourierF h.1 h.2 n) =
      algebraMap O C.K (timesTheta (fun k => 2 * E.HU h.1 h.2 k) n) := by
    rw [timesTheta_smul, map_mul, map_ofNat]
    rfl
  rw [hF]
  have hH : (fun k => 2 * E.HU h.1 h.2 k) = fun k =>
      E.B h.1 h.2 k - ∑ j ∈ subscripts U, E.B h.1 h.2 j * E.unary j k :=
    funext fun k => HU_spec E h.1 h.2 k
  rw [hH, timesTheta_sub, timesTheta_sum]
  simp only [timesTheta_smul, map_sub, map_sum, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [C.bJ_valid h J]
  rfl

theorem vB_diam {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {r : ℕ} (hr : T.Good r)
    (hrU : r ∉ U) (j : C.sys.I) :
    C.sys.χ j r * C.vB U j = algebraMap O C.K (C.ψU U r) * C.vB U j := by
  by_cases h : C.vB U j = 0
  · simp [h]
  · rw [C.nebB U hU r hr hrU j h]

theorem cJ_diam {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {J : ℕ}
    (hJ : J ∈ subscripts U) {r : ℕ} (hr : T.Good r) (hrU : r ∉ U) (j : C.sys.I) :
    C.sys.χ j r * C.cJ J j = algebraMap O C.K (phiJ E J r) * C.cJ J j := by
  by_cases h : C.cJ J j = 0
  · simp [h]
  · rw [C.nebJ U hU J hJ r hr hrU j h]

theorem one_mem_subscripts (U : Finset ℕ) : 1 ∈ subscripts U :=
  Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset U, Finset.prod_empty⟩

/-- **The values `ψ_U(r)` are two-power roots of unity** (PROVED, tex 9697–9698: the quadratic
ratio to `φ_1 = η χ₋₄^i (−1/·)` and the two-power order of `η`). -/
theorem psi_root {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {r : ℕ} (hr : T.Good r)
    (hrU : r ∉ U) : ∃ t : ℕ, C.ψU U r ^ (2 ^ t) = 1 := by
  obtain ⟨t, hη⟩ := C.eta_root r hr
  have hsq : ∀ a : ℤ, a.gcd (r : ℤ) = 1 → ((jacobiSym a r : ℤ) : O) ^ 2 = 1 := fun a ha => by
    rw [← Int.cast_pow, jacobiSym.sq_one ha, Int.cast_one]
  have hcop : ∀ a : ℤ, a.natAbs = 1 → a.gcd (r : ℤ) = 1 := fun a ha => by
    rw [Int.gcd, ha, Nat.gcd_one_left]
  have h1 := hsq (-1) (hcop (-1) rfl)
  have h2 := hsq (-((1 : ℕ) : ℤ)) (hcop _ rfl)
  have hpow : ∀ x : O, x ^ 2 = 1 → x ^ (2 ^ (t + 1)) = 1 := fun x hx => by
    rw [pow_succ, pow_mul', hx, one_pow]
  have hφ : phiJ E 1 r ^ (2 ^ (t + 1)) = 1 := by
    unfold phiJ
    have ha : E.η r ^ (2 ^ (t + 1)) = 1 := by rw [pow_succ, pow_mul, hη, one_pow]
    have hb : (((jacobiSym (-1) r : ℤ) : O) ^ (E.parity : ℕ)) ^ (2 ^ (t + 1)) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hpow _ h1, one_pow]
    rw [mul_pow, mul_pow, ha, hb, hpow _ h2, one_mul, one_mul]
  refine ⟨t + 1, ?_⟩
  rcases C.ratio U hU 1 (one_mem_subscripts U) r hr hrU with h | h
  · rw [← h, hφ]
  · have : C.ψU U r = -phiJ E 1 r := by rw [h, neg_neg]
    rw [this, Even.neg_pow (Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero t⟩), hφ]

open Classical in
/-- The integral correction coefficient `a_J(r) = ½ B_U[J] (ψ_U(r) − φ_J(r))`. -/
def aJ (U : Finset ℕ) (r J : ℕ) : C.RU U :=
  if phiJ E J r = C.ψU U r then 0 else C.bJ U J * ⟨C.ψU U r, C.ψU_mem U r⟩

/-- **The diamond formula for `F_U`** (PROVED; tex 9655–9660): `⟨r⟩ F_U = ψ_U(r) F_U +
∑_J a_J(r) θ Θ_J`, the character ratio being quadratic. -/
theorem F_diam' {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {r : ℕ} (hr : T.Good r)
    (hrU : r ∉ U) :
    diam C.sys.χ r (C.vF U) = algebraMap O C.K (C.ψU U r) • C.vF U +
      ∑ J ∈ subscripts U, algebraMap O C.K (C.aJ U r J) • C.cJ J := by
  classical
  by_cases hv : Valid E δ Wc adm U
  swap
  · have hb : ∀ J, C.bJ U J = 0 := fun J => by simp [bJ, hv]
    have ha : ∀ J, C.aJ U r J = 0 := fun J => by
      unfold aJ
      split_ifs <;> simp [hb J]
    rw [C.vF_invalid hv]
    simp [ha]
  funext j
  have hv' := congrFun (C.two_vF hv) j
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at hv'
  simp only [diam_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ J ∈ subscripts U,
      algebraMap O C.K (C.bJ U J) * (C.sys.χ j r * C.cJ J j) =
        (algebraMap O C.K (C.ψU U r) * algebraMap O C.K (C.bJ U J) -
          2 * algebraMap O C.K (C.aJ U r J)) * C.cJ J j := by
    intro J hJ
    rw [C.cJ_diam hU hJ hr hrU j]
    unfold aJ
    rcases C.ratio U hU J hJ r hr hrU with h | h
    · rw [ite_eq_left h, h]
      simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero]
      ring
    · by_cases h' : phiJ E J r = C.ψU U r
      · rw [ite_eq_left h', h']
        simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero]
        ring
      · rw [ite_eq_right h', h, map_neg, Subring.coe_mul, map_mul]
        ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : C.K) ≠ 0)
  calc 2 * (C.sys.χ j r * C.vF U j) = C.sys.χ j r * (2 * C.vF U j) := by ring
    _ = C.sys.χ j r * C.vB U j - ∑ J ∈ subscripts U,
          algebraMap O C.K (C.bJ U J) * (C.sys.χ j r * C.cJ J j) := by
        rw [hv', mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun J _ => by ring
    _ = algebraMap O C.K (C.ψU U r) * C.vB U j - ∑ J ∈ subscripts U,
          (algebraMap O C.K (C.ψU U r) * algebraMap O C.K (C.bJ U J) -
            2 * algebraMap O C.K (C.aJ U r J)) * C.cJ J j := by
        rw [C.vB_diam hU hr hrU j, Finset.sum_congr rfl hterm]
    _ = 2 * (algebraMap O C.K (C.ψU U r) * C.vF U j + ∑ J ∈ subscripts U,
          algebraMap O C.K (C.aJ U r J) * C.cJ J j) := by
        have hB : C.vB U j = 2 * C.vF U j + ∑ J ∈ subscripts U,
            algebraMap O C.K (C.bJ U J) * C.cJ J j := by rw [hv']; ring
        rw [hB]
        simp only [sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
        have e1 : ∀ J ∈ subscripts U,
            algebraMap O C.K (C.ψU U r) * algebraMap O C.K (C.bJ U J) * C.cJ J j =
              algebraMap O C.K (C.ψU U r) * (algebraMap O C.K (C.bJ U J) * C.cJ J j) :=
          fun J _ => by ring
        have e2 : ∀ J ∈ subscripts U,
            2 * algebraMap O C.K (C.aJ U r J) * C.cJ J j =
              2 * (algebraMap O C.K (C.aJ U r J) * C.cJ J j) := fun J _ => by ring
        rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
        ring

/-- The generators at `U`: the form and the corrections. -/
def gens (U : Finset ℕ) : Set (C.sys.I → C.K) :=
  insert (C.vF U) (C.cJ '' ↑(subscripts U))

theorem vF_mem (U : Finset ℕ) (_ : EigenSystem.GoodSet T U) : C.vF U ∈ C.gens U :=
  Set.mem_insert _ _

theorem cJ_mem_gens {U : Finset ℕ} {J : ℕ} (hJ : J ∈ subscripts U) : C.cJ J ∈ C.gens U :=
  Set.mem_insert_of_mem _ ⟨J, hJ, rfl⟩

theorem smul_mem_span {U : Finset ℕ} (c : O) (hc : c ∈ C.RU U) {x : C.sys.I → C.K}
    (hx : x ∈ C.gens U) : algebraMap O C.K c • x ∈ Submodule.span (C.RU U) (C.gens U) := by
  rw [show algebraMap O C.K c = algebraMap (C.RU U) C.K ⟨c, hc⟩ from rfl, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem phiJ_mem (U : Finset ℕ) (J r : ℕ) : phiJ E J r ∈ C.RU U := by
  unfold phiJ
  exact mul_mem (mul_mem (C.eta_mem U _) (pow_mem (intCast_mem _ _) _)) (intCast_mem _ _)

/-- **The generators are supported, integral over the coefficient ring of `U`, and
diamond-closed** (PROVED, tex 9655–9660). -/
theorem generators (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) :
    C.sys.Generators (C.RU U) (C.sU U) (C.gens U) U := by
  classical
  refine ⟨C.levelIn U hU, ?_, ?_, ?_⟩
  · rintro x (rfl | ⟨J, hJ, rfl⟩)
    · exact C.forms_supp U hU
    · exact C.cJ_supp U hU J hJ
  · rintro x (rfl | ⟨J, hJ, rfl⟩)
    · intro n hn
      by_cases hv : Valid E δ Wc adm U
      · refine ⟨⟨E.FourierF hv.1 hv.2 n, timesTheta_mem _ (C.HU_mem U hv) n⟩, ?_⟩
        rw [C.forms U hU hv n hn]
        rfl
      · refine ⟨0, ?_⟩
        rw [C.vF_invalid hv, map_zero, map_zero]
        rfl
    · intro n hn
      refine ⟨⟨E.FourierUnary J n, timesTheta_mem _ (C.unary_mem U J) n⟩, ?_⟩
      rw [C.cJ_coeff U hU J hJ n hn]
      rfl
  · rintro r hr hrU x (rfl | ⟨J, hJ, rfl⟩)
    · rw [C.F_diam' hU hr hrU]
      refine Submodule.add_mem _ (C.smul_mem_span _ (C.ψU_mem U r) (C.vF_mem U hU))
        (Submodule.sum_mem _ fun J hJ => C.smul_mem_span _ (C.aJ U r J).2 (C.cJ_mem_gens hJ))
    · have h : diam C.sys.χ r (C.cJ J) = algebraMap O C.K (phiJ E J r) • C.cJ J :=
        funext fun j => by simpa [diam_apply] using C.cJ_diam hU hJ hr hrU j
      rw [h]
      exact C.smul_mem_span _ (C.phiJ_mem U J r) (C.cJ_mem_gens hJ)

/-- The coefficient-one decoding. -/
def decode : (O ⧸ C.m) →+ ZMod 2 := (exists_decode C.m C.maximal C.two_mem).choose

theorem decode_one : C.decode 1 = 1 := (exists_decode C.m C.maximal C.two_mem).choose_spec

/-- **The constituent data with finite fields** at the budget `B` (PROVED, definition). -/
abbrev pre (B : ℕ) {chiType : GalQ →* Multiplicative L} (hchi : OpenTypeKernel chiType)
    (htyp : IsTypeChar T chiType) : PreCore T B chiType :=
  EigenSystem.preCore B hchi htyp C.m C.two_mem C.localRings C.finRes C.integral_inclusion
    C.generators C.vF_mem C.decode

end OddCoordData

end Data

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
