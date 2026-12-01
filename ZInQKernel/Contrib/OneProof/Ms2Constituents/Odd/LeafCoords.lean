import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Realize

/-!
# Lane N4-ODD: the constituent data of `θ H_U` at an odd stage from the leaves

Manuscript `diophantine_zq.tex`, App F (tex 9618–9668, 9754–9873) at an actual odd stage.
As `Even.msCoordData_of_leaves` and `Even.msLocalData_of_leaves` (the even lane), for the lift
`E = actualE (ιR R) st` of the stage over the coefficient ring `R.R`:

* the eigen-constituent system is `Even.eigenSystem R T h` (the global system of all degenerate
  newforms, with `ρ_f` of the joint printed leaf, and of the Eisenstein character pairs);
* `θ B_U` and `θ Θ_J` are decomposed in it by `Even.exists_globalDecomp` (theta product,
  Atkin–Lehner–Li and Eisenstein bases, algebraicity), from `OddBUForm` and `OddThetaJForm`;
* `oddCoordData_of_leaves` (definition, every field PROVED from these),
* `oddLocalData_of_leaves` (definition, PROVED: the ramified constituents at `p ∈ U` are those
  with `p` in their conductor part; `U_p^{(2)}` is diagonal with the eigenvalues `lamK`; the
  eigenline is `Even.ramified_of_ctx`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.MsOddModel ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.Ms2Constituents.Even
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) (δ : ℤ) (Wc : ℕ)

/-- The character condition of `B_U` (`ψ_U / η` quadratic outside `U`). -/
def QBo (U : Finset ℕ) : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop :=
  fun N ψ => ∀ r, T.Good r → r ∉ U →
    ψ (r : ZMod (4 * N)) = (ηQ st r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(ηQ st r : ℂ)

/-- The character condition of `Θ_J` (`η χ₋₄^i (−J/·)` at good primes prime to `J`). -/
def QJo (J : ℕ) : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop :=
  fun N φ => ∀ r, T.Good r → ¬ r ∣ J →
    φ (r : ZMod (4 * N)) = (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^
      ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
      ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

/-- The admissible subscripts. -/
def JOk' (J : ℕ) : Prop := Squarefree J ∧ ∀ p ∈ J.primeFactors, T.Good p

/-- The good sets within the budget. -/
def GoodB (U : Finset ℕ) : Prop := EigenSystem.GoodSet T U ∧ U.card ≤ Wc

theorem BC_tt_mem (U : Finset ℕ) (n : ℕ) : timesTheta (BC st δ U) n ∈ QbarC :=
  timesTheta_mem' (BC_mem st δ U) n

theorem unaryC_tt_mem (J n : ℕ) : timesTheta (unaryC st J) n ∈ QbarC :=
  timesTheta_mem' (unaryC_mem st J) n

/-- The chosen data of `θ B_U` at a good set within the budget. -/
def bDo (hB : OddBUForm T st δ Wc) (U : Finset ℕ) (hU : GoodB T Wc U) :
    FormData h T U (BC st δ U) (BC_tt_mem st δ U) (QBo T st U) :=
  Classical.choice (by
    obtain ⟨N', _, ψ, f, hq, hlc, hψ⟩ := hB U hU.1 hU.2
    exact nonempty_formData h T U _ _ _ ψ f hq hlc hψ)

/-- The chosen data of `θ Θ_J` at an admissible subscript. -/
def jDo (hJ : OddThetaJForm T st) (J : ℕ) (hJo : JOk' T J) :
    FormData h T J.primeFactors (unaryC st J) (unaryC_tt_mem st J) (QJo T st J) :=
  Classical.choice (by
    obtain ⟨N', _, φ, f, hq, hlc, hφ⟩ := hJ J hJo.1 hJo.2
    exact nonempty_formData h T J.primeFactors _ _ _ φ f hq hlc hφ)

open Classical in
/-- The coordinates of `θ B_U` over `ℚ̄`. -/
def cBQo (hB : OddBUForm T st δ Wc) (U : Finset ℕ) : GDatum →₀ QbarC :=
  if hU : GoodB T Wc U then (bDo T st h δ Wc hB U hU).c else 0

open Classical in
/-- The coordinates of `θ Θ_J` over `ℚ̄`. -/
def cJQo (hJ : OddThetaJForm T st) (J : ℕ) : GDatum →₀ QbarC :=
  if hJo : JOk' T J then (jDo T st h hJ J hJo).c else 0

open Classical in
/-- The constituents of `U`. -/
def sUQo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ) : Finset GDatum :=
  (cBQo T st h δ Wc hB U).support ∪ (subscripts U).biUnion fun J => (cJQo T st h hJ J).support

variable {T st h δ Wc}

theorem cBQo_eq (hB : OddBUForm T st δ Wc) {U : Finset ℕ} (hU : GoodB T Wc U) :
    cBQo T st h δ Wc hB U = (bDo T st h δ Wc hB U hU).c := by
  rw [cBQo, dite_eq_left_of_eq_true (eq_true hU)]

theorem cBQo_bad (hB : OddBUForm T st δ Wc) {U : Finset ℕ} (hU : ¬ GoodB T Wc U) :
    cBQo T st h δ Wc hB U = 0 := by
  rw [cBQo, dite_eq_right_of_eq_false (eq_false hU)]

theorem cJQo_eq (hJ : OddThetaJForm T st) {J : ℕ} (hJo : JOk' T J) :
    cJQo T st h hJ J = (jDo T st h hJ J hJo).c := by
  rw [cJQo, dite_eq_left_of_eq_true (eq_true hJo)]

theorem subscript_spec' {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {J : ℕ}
    (hJ : J ∈ subscripts U) : JOk' T J ∧ J.primeFactors ⊆ U := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hJ
  have hAU := Finset.mem_powerset.mp hA
  have hprime : ∀ p ∈ A, p.Prime := fun p hp => (hU p (hAU hp)).1
  have e := Nat.primeFactors_prod hprime
  refine ⟨⟨AddressGenuine.RealizeAux.squarefree_prod_primes A hprime, fun p hp => hU p (hAU ?_)⟩,
    ?_⟩
  · rwa [e] at hp
  · rw [e]; exact hAU

theorem mem_sUQo_B (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) {U : Finset ℕ}
    {k : GDatum} (hk : k ∈ (cBQo T st h δ Wc hB U).support) : k ∈ sUQo T st h δ Wc hB hJ U := by
  unfold sUQo
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl hk

theorem mem_sUQo_J (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) {U : Finset ℕ}
    {J : ℕ} (hJs : J ∈ subscripts U) {k : GDatum} (hk : k ∈ (cJQo T st h hJ J).support) :
    k ∈ sUQo T st h δ Wc hB hJ U := by
  unfold sUQo
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨J, hJs, hk⟩

theorem mem_sUQo_cases (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) {U : Finset ℕ}
    {k : GDatum} (hk : k ∈ sUQo T st h δ Wc hB hJ U) :
    k ∈ (cBQo T st h δ Wc hB U).support ∨
      ∃ J ∈ subscripts U, k ∈ (cJQo T st h hJ J).support := by
  unfold sUQo at hk
  simp only [Finset.mem_union, Finset.mem_biUnion] at hk
  exact hk

theorem goodB_of_mem (hB : OddBUForm T st δ Wc) {U : Finset ℕ} {k : GDatum}
    (hk : k ∈ (cBQo T st h δ Wc hB U).support) : GoodB T Wc U := by
  by_contra hU
  rw [cBQo_bad hB hU] at hk
  simp at hk

/-! ## The values `ψ_U(r)` and `φ_J(r)` -/

open Classical in
variable (h) in
/-- `ψ_U(r) = ± η(r)` in the coefficient ring. -/
def ψUOo (hB : OddBUForm T st δ Wc) (U : Finset ℕ) (r : ℕ) : R.R :=
  if hU : GoodB T Wc U then
    (if (bDo T st h δ Wc hB U hU).ψ (r : ZMod (4 * (bDo T st h δ Wc hB U hU).N)) = (ηQ st r : ℂ)
      then (actualE (ιR R) st).η r else -(actualE (ιR R) st).η r)
  else (actualE (ιR R) st).η r

theorem algebraMap_ψUOo (hB : OddBUForm T st δ Wc) {U : Finset ℕ} (hU : GoodB T Wc U) {r : ℕ}
    (hr : T.Good r) (hrU : r ∉ U) :
    algebraMap R.R R.K (ψUOo R h hB U r) =
      R.σ ⟨(bDo T st h δ Wc hB U hU).ψ (r : ZMod (4 * (bDo T st h δ Wc hB U hU).N)),
        char_mem_QbarC _ _⟩ := by
  unfold ψUOo
  rw [dite_eq_left_of_eq_true (eq_true hU)]
  by_cases he' : (bDo T st h δ Wc hB U hU).ψ (r : ZMod (4 * (bDo T st h δ Wc hB U hU).N)) =
      (ηQ st r : ℂ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he'), η_alg]
    congr 1; apply Subtype.ext; exact he'.symm
  · rcases (bDo T st h δ Wc hB U hU).hQ r hr hrU with he | he
    · exact absurd he he'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he'), map_neg, η_alg]
      have e : (⟨(bDo T st h δ Wc hB U hU).ψ (r : ZMod (4 * (bDo T st h δ Wc hB U hU).N)),
          char_mem_QbarC _ _⟩ : QbarC) = -ηQ st r := Subtype.ext (by simpa using he)
      rw [e, map_neg]

theorem algebraMap_phiJo {J r : ℕ} :
    algebraMap R.R R.K (phiJ (actualE (ιR R) st) J r) =
      R.σ ⟨(ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^
          ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ),
        mul_mem (mul_mem (Subtype.mem _) (pow_mem (intCast_mem _ _) _)) (intCast_mem _ _)⟩ := by
  unfold phiJ
  have e : (⟨(ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^
          ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ),
        mul_mem (mul_mem (Subtype.mem _) (pow_mem (intCast_mem _ _) _)) (intCast_mem _ _)⟩ :
          QbarC) =
      ηQ st r * ((jacobiSym (-1) r : ℤ) : QbarC) ^
          ((actualE (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
        ((jacobiSym (-(J : ℤ)) r : ℤ) : QbarC) := Subtype.ext (by simp)
  rw [e, map_mul, map_mul, map_pow, map_intCast, map_intCast, map_mul, map_mul, map_pow,
    map_intCast, map_intCast, η_alg]
  rfl

/-! ## The fields -/

theorem levelIn_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet T U) :
    ∀ k : GDatum, k ∈ sUQo T st h δ Wc hB hJ U → ∀ q ∈ (gConst R T h k).level,
      T.Good q → q ∈ U := by
  intro k hk q hq hqg
  rw [gConst_level, Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, -⟩ := hq
  have hq2 : q ≠ 2 := good_odd T hqg
  have hqk : q ∣ k.level :=
    (Nat.Prime.dvd_mul hqp).1 hqd |>.resolve_left fun h2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2)
  rcases mem_sUQo_cases hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · have hgB := goodB_of_mem hB hkB
    rw [cBQo_eq hB hgB] at hkB
    obtain ⟨x, rfl⟩ := (bDo T st h δ Wc hB U hgB).hsupp k hkB
    exact (bDo T st h δ Wc hB U hgB).lc.good q hqp (dvd_trans hqk (forget_level_dvd x)) hqg
  · obtain ⟨hJo, hJU⟩ := subscript_spec' hU hJs
    rw [cJQo_eq hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (jDo T st h hJ J hJo).hsupp k hkJ
    exact hJU ((jDo T st h hJ J hJo).lc.good q hqp (dvd_trans hqk (forget_level_dvd x)) hqg)

theorem cJ_supp_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ)
    (J : ℕ) (hJs : J ∈ subscripts U) :
    ∀ k : GDatum, k ∉ sUQo T st h δ Wc hB hJ U → R.σ (cJQo T st h hJ J k) = 0 := by
  intro k hk
  have hk' : k ∉ (cJQo T st h hJ J).support := fun hm => hk (mem_sUQo_J hB hJ hJs hm)
  rw [Finsupp.notMem_support_iff] at hk'
  rw [hk', map_zero]

theorem vB_supp_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ) :
    ∀ k : GDatum, k ∉ sUQo T st h δ Wc hB hJ U → R.σ (cBQo T st h δ Wc hB U k) = 0 := by
  intro k hk
  have hk' : k ∉ (cBQo T st h δ Wc hB U).support := fun hm => hk (mem_sUQo_B hB hJ hm)
  rw [Finsupp.notMem_support_iff] at hk'
  rw [hk', map_zero]

theorem cJ_coeff_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet T U) (J : ℕ) (hJs : J ∈ subscripts U) (n : ℕ) (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R T h).e (sUQo T st h δ Wc hB hJ U)
      (fun k => R.σ (cJQo T st h hJ J k)) n =
      algebraMap R.R R.K ((actualE (ιR R) st).FourierUnary J n) := by
  obtain ⟨hJo, -⟩ := subscript_spec' hU hJs
  have hs : (jDo T st h hJ J hJo).c.support ⊆ sUQo T st h δ Wc hB hJ U :=
    fun k hk => mem_sUQo_J hB hJ hJs (by rwa [cJQo_eq hJ hJo])
  have := fourier_of_formData R T h (jDo T st h hJ J hJo) _ hs hn
  rw [← cJQo_eq hJ hJo] at this
  refine this.trans ?_
  unfold Lift.FourierUnary
  rw [timesTheta_map, ← sigma_timesTheta R (unaryC_mem st J)]
  congr 1
  funext k
  exact (unary_eq' st R J k).symm

theorem formsB_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) {adm : ℕ → Prop}
    (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) (hv : Valid (actualE (ιR R) st) δ Wc adm U)
    (n : ℕ) (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R T h).e (sUQo T st h δ Wc hB hJ U)
      (fun k => R.σ (cBQo T st h δ Wc hB U k)) n =
      algebraMap R.R R.K ((actualE (ιR R) st).FourierB hv.1 hv.2 n) := by
  have hgB : GoodB T Wc U := ⟨hU, hv.2.1⟩
  have hs : (bDo T st h δ Wc hB U hgB).c.support ⊆ sUQo T st h δ Wc hB hJ U :=
    fun k hk => mem_sUQo_B hB hJ (by rwa [cBQo_eq hB hgB])
  have := fourier_of_formData R T h (bDo T st h δ Wc hB U hgB) _ hs hn
  rw [← cBQo_eq hB hgB] at this
  refine this.trans ?_
  unfold Lift.FourierB
  rw [timesTheta_map, ← sigma_timesTheta R (BC_mem st δ U)]
  congr 1
  funext k
  exact (B_eq st R hv k).symm

theorem nebB_auxo (hB : OddBUForm T st δ Wc) (U : Finset ℕ) (_hU : EigenSystem.GoodSet T U)
    (r : ℕ) (hr : T.Good r) (hrU : r ∉ U) (k : GDatum)
    (hk : R.σ (cBQo T st h δ Wc hB U k) ≠ 0) :
    (gConst R T h k).χ r = algebraMap R.R R.K (ψUOo R h hB U r) := by
  have hgB : GoodB T Wc U := by
    by_contra hb
    apply hk
    rw [cBQo_bad hB hb]
    simp
  have hk' : k ∈ (bDo T st h δ Wc hB U hgB).c.support := by
    rw [Finsupp.mem_support_iff, ← cBQo_eq hB hgB]
    intro h0; apply hk; rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (bDo T st h δ Wc hB U hgB).hsupp _ hk'
  rw [gConst_χ_forget R T h x hr.1 (coprime_of_lc (bDo T st h δ Wc hB U hgB).lc hr hrU),
    algebraMap_ψUOo R hB hgB hr hrU]

theorem nebJ_auxo (hJ : OddThetaJForm T st) (U : Finset ℕ) (hU : EigenSystem.GoodSet T U)
    (J : ℕ) (hJs : J ∈ subscripts U) (r : ℕ) (hr : T.Good r) (hrU : r ∉ U)
    (k : GDatum) (hk : R.σ (cJQo T st h hJ J k) ≠ 0) :
    (gConst R T h k).χ r = algebraMap R.R R.K (phiJ (actualE (ιR R) st) J r) := by
  obtain ⟨hJo, hJU⟩ := subscript_spec' hU hJs
  have hk' : k ∈ (jDo T st h hJ J hJo).c.support := by
    rw [Finsupp.mem_support_iff, ← cJQo_eq hJ hJo]
    intro h0; apply hk; rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (jDo T st h hJ J hJo).hsupp _ hk'
  have hJ0 : J ≠ 0 := hJo.1.ne_zero
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJ0 hr.1 hrU
  rw [gConst_χ_forget R T h x hr.1
    (coprime_of_lc (jDo T st h hJ J hJo).lc hr (fun hm => hrU (hJU hm))), algebraMap_phiJo]
  congr 1
  apply Subtype.ext
  exact (jDo T st h hJ J hJo).hQ r hr hrJ

theorem ratio_auxo (hB : OddBUForm T st δ Wc) (U : Finset ℕ) (hU : EigenSystem.GoodSet T U)
    (J : ℕ) (hJs : J ∈ subscripts U) (r : ℕ) (hr : T.Good r) (hrU : r ∉ U) :
    phiJ (actualE (ιR R) st) J r = ψUOo R h hB U r ∨
      phiJ (actualE (ιR R) st) J r = -ψUOo R h hB U r := by
  obtain ⟨hJo, hJU⟩ := subscript_spec' hU hJs
  have hJ0 : J ≠ 0 := hJo.1.ne_zero
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJ0 hr.1 hrU
  have hg1 : (-1 : ℤ).gcd (r : ℤ) = 1 := by simp
  have hg2 : (-(J : ℤ)).gcd (r : ℤ) = 1 := by
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
  set η := (actualE (ιR R) st).η r
  set k : ℕ := ((actualE (ιR R) st).parity : ℕ)
  have hz : (jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r = 1 ∨
      (jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r = -1 := by
    apply Int.isUnit_iff.mp
    exact (IsUnit.pow k (Int.isUnit_iff.mpr (jacobiSym.eq_one_or_neg_one hg1))).mul
      (Int.isUnit_iff.mpr (jacobiSym.eq_one_or_neg_one hg2))
  have hphi : phiJ (actualE (ιR R) st) J r =
      η * (((jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r : ℤ) : R.R) := by
    unfold phiJ
    push_cast
    ring
  have hψ : ψUOo R h hB U r = η ∨ ψUOo R h hB U r = -η := by
    unfold ψUOo
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [hphi]
  rcases hz with hz | hz <;> rw [hz] <;> rcases hψ with hψ | hψ <;> rw [hψ] <;> simp

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
