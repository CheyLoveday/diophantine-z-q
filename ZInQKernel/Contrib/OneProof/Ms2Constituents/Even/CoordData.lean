import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.SysLemmas

/-!
# `MsCoordData` from the leaves (the assembly)

Lane N4-EVEN; see `Coords.lean` for the summary. `msCoordData_of_leaves` (PROVED from the printed
leaves `ModularGaloisLeaves`, the coefficient field `CoeffRealization` (INFRA), and the
manuscript inputs `BUForm`, `ThetaJForm`; with the inputs `PhaseOrigin G.P` and the parity `i`
of `MsCoordData`).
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

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) (i : Fin 2)

/-! ## The chosen forms -/

/-- The character condition of `B_U` (`ψ_U / η` quadratic outside `U`). -/
def QB (D : LabelData W) (G : GenuineEvenSource L hk S) (H : PhaseScalarsAt G.P V)
    (U : Finset ℕ) : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop :=
  fun N ψ => ∀ r, D.T₂.Good r → r ∉ U →
    ψ (r : ZMod (4 * N)) = (etaLift G H r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(etaLift G H r : ℂ)

/-- The character condition of `Θ_J` (`η χ₋₄^i (−J/·)` at good primes prime to `J`). -/
def QJ (D : LabelData W) (G : GenuineEvenSource L hk S) (H : PhaseScalarsAt G.P V) (i : Fin 2)
    (J : ℕ) : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop :=
  fun N φ => ∀ r, D.T₂.Good r → ¬ r ∣ J →
    φ (r : ZMod (4 * N)) = (etaLift G H r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (i : ℕ) *
      ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

/-- The admissible subscripts: squarefree, composed of good primes. -/
def JOk (D : LabelData W) (J : ℕ) : Prop := Squarefree J ∧ ∀ p ∈ J.primeFactors, D.T₂.Good p

theorem BUc_tt_mem (U : Finset ℕ) (n : ℕ) :
    ThetaCoeff.timesTheta (BUc D G V H hS hlow U) n ∈ QbarC :=
  timesTheta_mem' (BUc_mem U) n

theorem unaryC_tt_mem (J n : ℕ) : ThetaCoeff.timesTheta (unaryC D G V H i J) n ∈ QbarC :=
  timesTheta_mem' (unaryC_mem i J) n

variable (D G V H hS hlow) in
/-- The chosen data of `θ B_U` at a good set. -/
def bD (hB : BUForm D G V H hS hlow) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) :
    FormData h D.T₂ U (BUc D G V H hS hlow U) (BUc_tt_mem U) (QB D G H U) :=
  Classical.choice (by
    obtain ⟨N, _, ψ, f, hq, hlc, hψ⟩ := hB U hU
    exact nonempty_formData h D.T₂ U _ _ _ ψ f hq hlc hψ)

variable (D G V H) in
/-- The chosen data of `θ Θ_J` at an admissible subscript. -/
def jD (hJ : ThetaJForm D G V H i) (J : ℕ) (hJo : JOk D J) :
    FormData h D.T₂ J.primeFactors (unaryC D G V H i J) (unaryC_tt_mem i J) (QJ D G H i J) :=
  Classical.choice (by
    obtain ⟨N, _, φ, f, hq, hlc, hφ⟩ := hJ J hJo.1 hJo.2
    exact nonempty_formData h D.T₂ J.primeFactors _ _ _ φ f hq hlc hφ)

open Classical in
variable (D G V H hS hlow) in
/-- The coordinates of `θ B_U` over `ℚ̄`. -/
def cBQ (hB : BUForm D G V H hS hlow) (U : Finset ℕ) : GDatum →₀ QbarC :=
  if hU : EigenSystem.GoodSet D.T₂ U then (bD D G V H hS hlow h hB U hU).c else 0

open Classical in
variable (D G V H) in
/-- The coordinates of `θ Θ_J` over `ℚ̄`. -/
def cJQ (hJ : ThetaJForm D G V H i) (J : ℕ) : GDatum →₀ QbarC :=
  if hJo : JOk D J then (jD D G V H h i hJ J hJo).c else 0

open Classical in
variable (D G V H hS hlow) in
/-- The constituents of `U`. -/
def sUQ (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ) :
    Finset GDatum :=
  (cBQ D G V H hS hlow h hB U).support ∪
    (ThetaCoeff.subscripts U).biUnion fun J => (cJQ D G V H h i hJ J).support

/-! ## Subscripts -/

theorem subscript_spec {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {J : ℕ}
    (hJ : J ∈ ThetaCoeff.subscripts U) : JOk D J ∧ J.primeFactors ⊆ U := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hJ
  have hAU := Finset.mem_powerset.mp hA
  have hprime : ∀ p ∈ A, p.Prime := fun p hp => (hU p (hAU hp)).1
  have e := Nat.primeFactors_prod hprime
  refine ⟨⟨AddressGenuine.RealizeAux.squarefree_prod_primes A hprime, fun p hp => hU p (hAU ?_)⟩,
    ?_⟩
  · rwa [e] at hp
  · rw [e]; exact hAU

theorem not_dvd_of_not_mem {U : Finset ℕ} {J r : ℕ} (hJU : J.primeFactors ⊆ U) (hJ0 : J ≠ 0)
    (hr : r.Prime) (hrU : r ∉ U) : ¬ r ∣ J := fun hd =>
  hrU (hJU (Nat.mem_primeFactors.2 ⟨hr, hd, hJ0⟩))

theorem coprime_of_lc {Lt : Type*} [AddCommGroup Lt] {εt : Lt →+ ZMod 2} {T : TypeData Lt εt} {P : Finset ℕ} {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}
    (lc : LevelChar T P N ψ) {r : ℕ} (hr : T.Good r) (hrP : r ∉ P) : r.Coprime (4 * N) :=
  (Nat.Prime.coprime_iff_not_dvd hr.1).2 fun hd => hrP (lc.good r hr.1 hd hr)

/-! ## The values `ψ_U(r)` -/

open Classical in
variable (D G V H hS hlow) in
/-- `ψ_U(r) = ± ι(η(r))` in the coefficient ring. -/
def ψUO (hB : BUForm D G V H hS hlow) (U : Finset ℕ) (r : ℕ) : R.O :=
  if hU : EigenSystem.GoodSet D.T₂ U then
    (if (bD D G V H hS hlow h hB U hU).ψ (r : ZMod (4 * (bD D G V H hS hlow h hB U hU).N)) =
      (etaLift G H r : ℂ) then R.ι (etaLift G H r) else -R.ι (etaLift G H r))
  else R.ι (etaLift G H r)

theorem ψUO_mem (hB : BUForm D G V H hS hlow) (U : Finset ℕ) (r : ℕ) :
    ψUO D G V H hS hlow R h hB U r ∈ R.R := by
  unfold ψUO
  split_ifs
  · exact R.ι_mem _
  · exact neg_mem (R.ι_mem _)
  · exact R.ι_mem _

theorem σ_neg (x : ℂ) (hx : x ∈ QbarC) :
    R.σ ⟨-x, neg_mem hx⟩ = -R.σ ⟨x, hx⟩ := by
  rw [← map_neg]; rfl

theorem algebraMap_ψUO (hB : BUForm D G V H hS hlow) {U : Finset ℕ}
    (hU : EigenSystem.GoodSet D.T₂ U) {r : ℕ} (hr : D.T₂.Good r) (hrU : r ∉ U) :
    algebraMap R.O R.K (ψUO D G V H hS hlow R h hB U r) =
      R.σ ⟨(bD D G V H hS hlow h hB U hU).ψ (r : ZMod (4 * (bD D G V H hS hlow h hB U hU).N)),
        char_mem_QbarC _ _⟩ := by
  unfold ψUO
  rw [dite_eq_left_of_eq_true (eq_true hU)]
  rcases (bD D G V H hS hlow h hB U hU).hQ r hr hrU with he | he
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he), ι_eq]
    congr 1; apply Subtype.ext; exact he.symm
  · by_cases he' : (bD D G V H hS hlow h hB U hU).ψ
        (r : ZMod (4 * (bD D G V H hS hlow h hB U hU).N)) = (etaLift G H r : ℂ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he'), ι_eq]
      congr 1; apply Subtype.ext; exact he'.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he'), map_neg, ι_eq]
      have e : (⟨(bD D G V H hS hlow h hB U hU).ψ
          (r : ZMod (4 * (bD D G V H hS hlow h hB U hU).N)), char_mem_QbarC _ _⟩ : QbarC) =
          -toQ V (etaLift G H r) := Subtype.ext (he.trans (by simp [toQ]))
      rw [e, map_neg]

theorem algebraMap_phiJ {J r : ℕ} :
    algebraMap R.O R.K (phiJ G V H R.ι i J r) =
      R.σ ⟨(etaLift G H r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (i : ℕ) *
        ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ),
        mul_mem (mul_mem (complexIntegers_mem_QbarC V _) (pow_mem (intCast_mem _ _) _))
          (intCast_mem _ _)⟩ := by
  unfold phiJ
  have e : (⟨(etaLift G H r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (i : ℕ) *
        ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ),
        mul_mem (mul_mem (complexIntegers_mem_QbarC V _) (pow_mem (intCast_mem _ _) _))
          (intCast_mem _ _)⟩ : QbarC) =
      toQ V (etaLift G H r) * ((jacobiSym (-1) r : ℤ) : QbarC) ^ (i : ℕ) *
        ((jacobiSym (-(J : ℤ)) r : ℤ) : QbarC) := Subtype.ext (by simp [toQ])
  rw [e, map_mul, map_mul, map_pow, map_intCast, map_intCast, map_mul, map_mul, map_pow,
    map_intCast, map_intCast, ι_eq]

/-! ## The fields -/

theorem cBQ_eq (hB : BUForm D G V H hS hlow) {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) :
    cBQ D G V H hS hlow h hB U = (bD D G V H hS hlow h hB U hU).c := by
  rw [cBQ, dite_eq_left_of_eq_true (eq_true hU)]

theorem cJQ_eq (hJ : ThetaJForm D G V H i) {J : ℕ} (hJo : JOk D J) :
    cJQ D G V H h i hJ J = (jD D G V H h i hJ J hJo).c := by
  rw [cJQ, dite_eq_left_of_eq_true (eq_true hJo)]

theorem mem_sUQ_B (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) {U : Finset ℕ}
    {k : GDatum} (hk : k ∈ (cBQ D G V H hS hlow h hB U).support) :
    k ∈ sUQ D G V H hS hlow h i hB hJ U := by
  unfold sUQ
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl hk

theorem mem_sUQ_J (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) {U : Finset ℕ}
    {J : ℕ} (hJs : J ∈ ThetaCoeff.subscripts U) {k : GDatum}
    (hk : k ∈ (cJQ D G V H h i hJ J).support) : k ∈ sUQ D G V H hS hlow h i hB hJ U := by
  unfold sUQ
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨J, hJs, hk⟩

theorem mem_sUQ_cases (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) {U : Finset ℕ}
    {k : GDatum} (hk : k ∈ sUQ D G V H hS hlow h i hB hJ U) :
    k ∈ (cBQ D G V H hS hlow h hB U).support ∨
      ∃ J ∈ ThetaCoeff.subscripts U, k ∈ (cJQ D G V H h i hJ J).support := by
  unfold sUQ at hk
  simp only [Finset.mem_union, Finset.mem_biUnion] at hk
  exact hk

theorem levelIn_aux (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet D.T₂ U) :
    ∀ k : GDatum, k ∈ sUQ D G V H hS hlow h i hB hJ U → ∀ q ∈ (gConst R D.T₂ h k).level,
      D.T₂.Good q → q ∈ U := by
  intro k hk q hq hqg
  rw [gConst_level, Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, -⟩ := hq
  have hq2 : q ≠ 2 := good_odd D.T₂ hqg
  have hqk : q ∣ k.level :=
    (Nat.Prime.dvd_mul hqp).1 hqd |>.resolve_left fun h2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2)
  rcases mem_sUQ_cases h i hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · rw [cBQ_eq h hB hU] at hkB
    obtain ⟨x, rfl⟩ := (bD D G V H hS hlow h hB U hU).hsupp k hkB
    exact (bD D G V H hS hlow h hB U hU).lc.good q hqp
      (dvd_trans hqk (forget_level_dvd x)) hqg
  · obtain ⟨hJo, hJU⟩ := subscript_spec hU hJs
    rw [cJQ_eq h i hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (jD D G V H h i hJ J hJo).hsupp k hkJ
    exact hJU ((jD D G V H h i hJ J hJo).lc.good q hqp
      (dvd_trans hqk (forget_level_dvd x)) hqg)

theorem cJ_supp_aux (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ)
    (J : ℕ) (hJs : J ∈ ThetaCoeff.subscripts U) :
    ∀ k : GDatum, k ∉ sUQ D G V H hS hlow h i hB hJ U → R.σ (cJQ D G V H h i hJ J k) = 0 := by
  intro k hk
  have hk' : k ∉ (cJQ D G V H h i hJ J).support := fun hm => hk (mem_sUQ_J h i hB hJ hJs hm)
  rw [Finsupp.notMem_support_iff] at hk'
  rw [hk', map_zero]

theorem vB_supp_aux (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ) :
    ∀ k : GDatum, k ∉ sUQ D G V H hS hlow h i hB hJ U →
      R.σ (cBQ D G V H hS hlow h hB U k) = 0 := by
  intro k hk
  have hk' : k ∉ (cBQ D G V H hS hlow h hB U).support := fun hm => hk (mem_sUQ_B h i hB hJ hm)
  rw [Finsupp.notMem_support_iff] at hk'
  rw [hk', map_zero]

theorem cJ_coeff_aux (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet D.T₂ U) (J : ℕ) (hJs : J ∈ ThetaCoeff.subscripts U) (n : ℕ)
    (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQ D G V H hS hlow h i hB hJ U)
      (fun k => R.σ (cJQ D G V H h i hJ J k)) n =
      algebraMap R.O R.K (unary D G V H R.ι i J n) := by
  obtain ⟨hJo, -⟩ := subscript_spec hU hJs
  have hs : (jD D G V H h i hJ J hJo).c.support ⊆ sUQ D G V H hS hlow h i hB hJ U :=
    fun k hk => mem_sUQ_J h i hB hJ hJs (by rwa [cJQ_eq h i hJ hJo])
  have := fourier_of_formData R D.T₂ h (jD D G V H h i hJ J hJo) _ hs hn
  rw [← cJQ_eq h i hJ hJo] at this
  exact this.trans (unary_eq R i J n).symm

theorem formsB_aux (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet D.T₂ U) (n : ℕ) (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQ D G V H hS hlow h i hB hJ U)
      (fun k => R.σ (cBQ D G V H hS hlow h hB U k)) n =
      ThetaCoeff.timesTheta (BU D G V H hS hlow (K := R.K) R.ι U) n := by
  have e : BU D G V H hS hlow (K := R.K) R.ι U =
      fun k => R.σ ⟨BUc D G V H hS hlow U k, BUc_mem U k⟩ := funext fun k => BU_eq R U k
  have hs : (bD D G V H hS hlow h hB U hU).c.support ⊆ sUQ D G V H hS hlow h i hB hJ U :=
    fun k hk => mem_sUQ_B h i hB hJ (by rwa [cBQ_eq h hB hU])
  have := fourier_of_formData R D.T₂ h (bD D G V H hS hlow h hB U hU) _ hs hn
  rw [← cBQ_eq h hB hU] at this
  refine this.trans ?_
  rw [e, sigma_timesTheta R (BUc_mem U)]

theorem nebB_aux (hB : BUForm D G V H hS hlow) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U)
    (r : ℕ) (hr : D.T₂.Good r) (hrU : r ∉ U) (k : GDatum)
    (hk : R.σ (cBQ D G V H hS hlow h hB U k) ≠ 0) :
    (gConst R D.T₂ h k).χ r = algebraMap R.O R.K (ψUO D G V H hS hlow R h hB U r) := by
  have hk' : k ∈ (bD D G V H hS hlow h hB U hU).c.support := by
    rw [Finsupp.mem_support_iff, ← cBQ_eq h hB hU]
    intro h0; apply hk; rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (bD D G V H hS hlow h hB U hU).hsupp _ hk'
  rw [gConst_χ_forget R D.T₂ h x hr.1 (coprime_of_lc (bD D G V H hS hlow h hB U hU).lc hr hrU),
    algebraMap_ψUO R h hB hU hr hrU]

theorem nebJ_aux (hJ : ThetaJForm D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U)
    (J : ℕ) (hJs : J ∈ ThetaCoeff.subscripts U) (r : ℕ) (hr : D.T₂.Good r) (hrU : r ∉ U)
    (k : GDatum) (hk : R.σ (cJQ D G V H h i hJ J k) ≠ 0) :
    (gConst R D.T₂ h k).χ r = algebraMap R.O R.K (phiJ G V H R.ι i J r) := by
  obtain ⟨hJo, hJU⟩ := subscript_spec hU hJs
  have hk' : k ∈ (jD D G V H h i hJ J hJo).c.support := by
    rw [Finsupp.mem_support_iff, ← cJQ_eq h i hJ hJo]
    intro h0; apply hk; rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (jD D G V H h i hJ J hJo).hsupp _ hk'
  have hJ0 : J ≠ 0 := hJo.1.ne_zero
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJ0 hr.1 hrU
  rw [gConst_χ_forget R D.T₂ h x hr.1
    (coprime_of_lc (jD D G V H h i hJ J hJo).lc hr (fun hm => hrU (hJU hm))), algebraMap_phiJ]
  congr 1
  apply Subtype.ext
  exact (jD D G V H h i hJ J hJo).hQ r hr hrJ

theorem ratio_aux (hB : BUForm D G V H hS hlow) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U)
    (J : ℕ) (hJs : J ∈ ThetaCoeff.subscripts U) (r : ℕ) (hr : D.T₂.Good r) (hrU : r ∉ U) :
    phiJ G V H R.ι i J r = ψUO D G V H hS hlow R h hB U r ∨
      phiJ G V H R.ι i J r = -ψUO D G V H hS hlow R h hB U r := by
  obtain ⟨hJo, hJU⟩ := subscript_spec hU hJs
  have hJ0 : J ≠ 0 := hJo.1.ne_zero
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJ0 hr.1 hrU
  have hg1 : (-1 : ℤ).gcd (r : ℤ) = 1 := by simp
  have hg2 : (-(J : ℤ)).gcd (r : ℤ) = 1 := by
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
  unfold phiJ ψUO
  rw [dite_eq_left_of_eq_true (eq_true hU)]
  rcases jacobiSym.eq_one_or_neg_one hg1 with e1 | e1 <;>
    rcases jacobiSym.eq_one_or_neg_one hg2 with e2 | e2 <;>
    rw [e1, e2] <;> split_ifs <;> fin_cases i <;> simp

/-! ## The constituent data -/

variable (D G V H hS hlow) in
/-- **The manuscript's constituent data of `θ H_U`** (PROVED from the leaves, the coefficient
field and the manuscript inputs `BUForm`, `ThetaJForm`). -/
def msCoordData_of_leaves (hB : BUForm D G V H hS hlow) (hJ : ThetaJForm D G V H i)
    (phase : PhaseOrigin G.P) : MsCoordData D G V H hS hlow where
  K := R.K
  O := R.O
  m := R.m
  maximal := R.maximal
  two_mem := R.two_mem
  integral_inclusion := R.inj
  ι := R.ι
  i := i
  sys := eigenSystem R D.T₂ h
  RU := fun _ => R.R
  localRings := ⟨fun _ => R.compact, fun _ => R.noetherian⟩
  finRes := fun _ => R.finRes
  ι_mem := fun _ x => R.ι_mem x
  sU := sUQ D G V H hS hlow h i hB hJ
  levelIn := fun U hU => levelIn_aux R h i hB hJ U hU
  cJ := fun J k => R.σ (cJQ D G V H h i hJ J k)
  cJ_supp := fun U _ J hJs => cJ_supp_aux R h i hB hJ U J hJs
  cJ_coeff := fun U hU J hJs n hn => cJ_coeff_aux R h i hB hJ U hU J hJs n hn
  ψU := ψUO D G V H hS hlow R h hB
  ψU_mem := fun U r => ψUO_mem R h hB U r
  vB := fun U k => R.σ (cBQ D G V H hS hlow h hB U k)
  vB_supp := fun U _ => vB_supp_aux R h i hB hJ U
  formsB := fun U hU n hn => formsB_aux R h i hB hJ U hU n hn
  nebB := fun U hU r hr hrU k hk => nebB_aux R h hB U hU r hr hrU k hk
  nebJ := fun U hU J hJs r hr hrU k hk => nebJ_aux R h i hJ U hU J hJs r hr hrU k hk
  phase := phase
  ratio := fun U hU J hJs r hr hrU => ratio_aux R h i hB U hU J hJs r hr hrU

end ZInQ.Manuscript.RC.Ms2Constituents.Even
