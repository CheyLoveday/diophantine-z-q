import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Constituents

/-!
# The global eigen-constituent system (continued)

Lane N4-EVEN. The constituents of the three kinds of global data and the `EigenSystem` (all
PROVED; see `Constituents.lean`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open NumberField IsDedekindDomain HeckeRing.GL2

variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F} (R : CoeffRealization V)
variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (h : ModularGaloisLeaves)

/-- The number-field instances of the coefficient fields of newforms, from the leaves. -/
abbrev hnf : ∀ (M : ℕ) [NeZero M] (f : Newform M 2),
    NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF M 2)) :=
  fun _ _ f => h.numberField_newform f

theorem coeff_mem_QbarC (h : ModularGaloisLeaves) {M : ℕ} [NeZero M] (f : Newform M 2) (n : ℕ) :
    coeff (f.toCuspForm : CF M 2) n ∈ QbarC := by
  have := h.numberField_newform f
  exact mem_QbarC_of_mem (DSCoeffExt.coeff_mem_coeffField _ n)

theorem degen_sigma {A : ℕ → ℂ} (hA : ∀ m, A m ∈ QbarC) (d n : ℕ) :
    degen (fun m => R.σ ⟨A m, hA m⟩) d n = R.σ ⟨degen A d n, degen_mem hA d n⟩ := by
  unfold degen
  split_ifs
  · rfl
  · rw [← map_zero R.σ]; congr 1

/-! ## Cuspidal constituents -/

/-- **The cuspidal constituent of `(f, d)`** (PROVED from the joint printed leaf): expansion `σ` of
`n ↦ a_{n/d}(f)`, nebentypus `σ ∘ χ_f` at primes, level the primes of `2 M d`, and the local
`line` clause of `exists_constituent_with_line` with eigenvalue `σ(a_p(f))`. -/
theorem exists_cuspConstituent (k : CuspDatum) :
    ∃ C : Constituent T R.K,
      (∀ n, C.e n = R.σ ⟨GDatum.seq (.inl k) n, seq_mem (hnf h) (.inl k) n⟩) ∧
      (∀ q, q.Prime →
        C.χ q = R.σ ⟨MulChar.ofUnitHom k.f.χ (q : ZMod k.M), char_mem_QbarC _ _⟩) ∧
      C.level = (2 * k.M * k.d).primeFactors ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k.M → ¬ p ^ 2 ∣ k.M →
        (∃ u : (ZMod k.M)ˣ, ((u : ZMod k.M).cast : ZMod (k.M / p)) = 1 ∧ k.f.χ u ≠ 1) →
        BridgeB.QuadOnInertia k.f p →
        BridgeB.LineLocal C.ρ p (R.σ ⟨coeff (k.f.toCuspForm : CF k.M 2) p,
          coeff_mem_QbarC h k.f p⟩) := by
  have := h.numberField_newform k.f
  obtain ⟨lam, φ, h2, hφ, hspec⟩ := R.place (Kf k.f)
  obtain ⟨C, he, hχ, hl, hline⟩ :=
    exists_constituent_with_line h.carayol T k.f 2 lam h2 φ hφ k.hd.ne'
  have htoK : ∀ m, toK k.f lam φ (aF k.f m) =
      R.σ ⟨coeff (k.f.toCuspForm : CF k.M 2) m, coeff_mem_QbarC h k.f m⟩ := fun m =>
    hspec (aF k.f m)
  refine ⟨C, fun n => ?_, fun q hq => ?_, hl, fun p hp hp2 hpM hp2M hram hq => ?_⟩
  · rw [he]
    change degen (fun m => toK k.f lam φ (aF k.f m)) k.d n = _
    simp only [htoK]
    exact degen_sigma R (coeff_mem_QbarC h k.f) k.d n
  · rw [hχ]
    change toK k.f lam φ (chiF k.f q) = _
    rw [toK, hspec]
    congr 2
    exact coe_chiF k.f hq
  · have := hline p hp hp2 hpM hp2M hram hq
    rwa [BridgeB.apAt, hspec] at this

/-! ## Eisenstein constituents -/

theorem coprime_of_not_mem {q a : ℕ} (hq : q.Prime) (ha : a ≠ 0) (b : ℕ) (hab : b ∣ a)
    (h : q ∉ a.primeFactors) : q.Coprime b :=
  (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    h (Nat.mem_primeFactors.2 ⟨hq, dvd_trans hd hab, ha⟩)

theorem eisLevel_ne_zero (e : EisDatum) : 2 * e.t * e.u * e.v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero e.ht.ne') e.hu) e.hv

theorem t_dvd (e : EisDatum) : e.t ∣ 2 * e.t * e.u * e.v :=
  ((dvd_mul_left e.t 2).mul_right e.u).mul_right e.v

theorem u_dvd (e : EisDatum) : e.u ∣ 2 * e.t * e.u * e.v :=
  (dvd_mul_left e.u (2 * e.t)).mul_right e.v

theorem v_dvd (e : EisDatum) : e.v ∣ 2 * e.t * e.u * e.v := dvd_mul_left e.v _

/-- **The Eisenstein constituent of `(ψ, φ, t)`** (PROVED). -/
def eisConst (e : EisDatum) : Constituent T R.K :=
  have : NeZero e.u := ⟨e.hu⟩
  have : NeZero e.v := ⟨e.hv⟩
  eisensteinConstituent T (charN R e.ψ) (charN R e.φ) (charN_mul R e.ψ) (charN_mul R e.φ)
    (galChar R e.ψ) (galChar R e.φ * epsK R) (continuous_galChar R e.ψ)
    (((continuous_galChar R e.φ).mul (continuous_epsK R)).congr fun g => by
      simp only [Pi.mul_apply, MonoidHom.mul_apply, Units.val_mul])
    (2 * e.t * e.u * e.v).primeFactors e.t e.ht.ne'
    (fun q hq hqt => Nat.mem_primeFactors.2 ⟨hq,
      dvd_trans hqt (t_dvd e), eisLevel_ne_zero e⟩)
    (fun q hq hql Q hQ hqQ σ hσ => by
      have h0 := eisLevel_ne_zero e
      refine ⟨galChar_of_mem_inertia R e.ψ hQ hq.1
        (coprime_of_not_mem hq.1 h0 _ (u_dvd e) hql) hqQ hσ, ?_⟩
      rw [MonoidHom.mul_apply, galChar_of_mem_inertia R e.φ hQ hq.1
        (coprime_of_not_mem hq.1 h0 _ (v_dvd e) hql) hqQ hσ,
        epsK_of_mem_inertia R hQ hq.1 (good_odd T hq) hqQ hσ, one_mul])
    (fun q hq hql σ hσ => by
      have h0 := eisLevel_ne_zero e
      refine ⟨galChar_of_isFrobAt R e.ψ hq.1
        (coprime_of_not_mem hq.1 h0 _ (u_dvd e) hql) hσ, ?_⟩
      rw [MonoidHom.mul_apply, Units.val_mul, galChar_of_isFrobAt R e.φ hq.1
        (coprime_of_not_mem hq.1 h0 _ (v_dvd e) hql) hσ,
        epsK_of_isFrobAt R hq.1 (good_odd T hq) hσ, mul_comm])

theorem eisConst_e (e : EisDatum) (n : ℕ) :
    (eisConst R T e).e n = R.σ ⟨GDatum.seq (.inr (.inl e)) n, seq_mem (hnf h) (.inr (.inl e)) n⟩ := by
  change degen (eisSum (charN R e.ψ) (fun b => charN R e.φ b * b)) e.t n = _
  rw [show eisSum (charN R e.ψ) (fun b => charN R e.φ b * b) = fun m =>
    R.σ ⟨sigmaPsiPhi e.ψ e.φ m, sigmaPsiPhi_mem e.ψ e.φ m⟩ from funext (eisSum_charN R e.ψ e.φ)]
  exact degen_sigma R (sigmaPsiPhi_mem e.ψ e.φ) e.t n

/-! ## The constituents `E(n) − t E(n/t)` -/

/-- The divisor sum `n ↦ σ(n/d)` with the characters `1` and `ε₂`. -/
def trivPart (t : TrivDatum) (d : ℕ) (hd : d ≠ 0) (hdt : d ∣ t.t) : Constituent T R.K :=
  eisensteinConstituent T (fun _ => 1) (fun _ => 1) (fun _ _ => (one_mul 1).symm)
    (fun _ _ => (one_mul 1).symm) 1 (epsK R) continuous_const (continuous_epsK R)
    (2 * t.t).primeFactors d hd
    (fun q hq hqd => Nat.mem_primeFactors.2 ⟨hq, dvd_trans hqd (dvd_trans hdt
      (Dvd.intro_left 2 rfl)), mul_ne_zero two_ne_zero (lt_trans zero_lt_one t.ht).ne'⟩)
    (fun q hq _ Q hQ hqQ σ hσ => ⟨rfl, epsK_of_mem_inertia R hQ hq.1 (good_odd T hq) hqQ hσ⟩)
    (fun q hq _ σ hσ => ⟨rfl, by rw [epsK_of_isFrobAt R hq.1 (good_odd T hq) hσ, mul_one]⟩)

/-- **The constituent `E(n) − t E(n/t)`** (PROVED: both summands have the same representation and
nebentypus, and the Hecke formula is linear in the expansion). -/
def trivConst (t : TrivDatum) : Constituent T R.K where
  ρ := (trivPart R T t 1 one_ne_zero (one_dvd _)).ρ
  cont := (trivPart R T t 1 one_ne_zero (one_dvd _)).cont
  e := fun n => (trivPart R T t 1 one_ne_zero (one_dvd _)).e n -
    (t.t : R.K) * (trivPart R T t t.t (lt_trans zero_lt_one t.ht).ne' dvd_rfl).e n
  χ := (trivPart R T t 1 one_ne_zero (one_dvd _)).χ
  level := (2 * t.t).primeFactors
  unram := (trivPart R T t 1 one_ne_zero (one_dvd _)).unram
  hecke := fun q hq hql σ hσ n hn => by
    have h1 := (trivPart R T t 1 one_ne_zero (one_dvd _)).hecke q hq hql σ hσ n hn
    have h2 := (trivPart R T t t.t (lt_trans zero_lt_one t.ht).ne' dvd_rfl).hecke q hq hql σ hσ
      n hn
    change _ * _ = _ + if q ∣ n then (q : R.K) * (1 * 1) * _ else 0 at h1
    change _ * _ = _ + if q ∣ n then (q : R.K) * (1 * 1) * _ else 0 at h2
    change (↑((trivPart R T t 1 one_ne_zero (one_dvd _)).ρ σ) :
      Matrix (Fin 2) (Fin 2) R.K).trace * _ = _ at h2
    change _ = _ + if q ∣ n then (q : R.K) * (1 * 1) * _ else 0
    rw [mul_sub, h1, mul_left_comm _ (t.t : R.K), h2]
    split_ifs <;> ring
  det := (trivPart R T t 1 one_ne_zero (one_dvd _)).det

theorem trivConst_e (t : TrivDatum) (n : ℕ) :
    (trivConst R T t).e n = R.σ ⟨GDatum.seq (.inr (.inr t)) n, seq_mem (hnf h) (.inr (.inr t)) n⟩ := by
  change degen (eisSum (fun _ => (1 : R.K)) (fun b => 1 * (b : R.K))) 1 n -
    (t.t : R.K) * degen (eisSum (fun _ => (1 : R.K)) (fun b => 1 * (b : R.K))) t.t n = _
  have e1 : eisSum (fun _ => (1 : R.K)) (fun b => 1 * (b : R.K)) = fun m =>
      R.σ ⟨((ArithmeticFunction.sigma 1 m : ℕ) : ℂ), natCast_mem_QbarC _⟩ := funext fun m => by
    rw [eisSum_one, ← map_natCast R.σ]; rfl
  rw [e1, degen_sigma R (fun m => natCast_mem_QbarC _) t.t n,
    degen_sigma R (fun m => natCast_mem_QbarC _) 1 n, ← map_natCast R.σ t.t, ← map_mul,
    ← map_sub]
  congr 1
  apply Subtype.ext
  simp [degen, GDatum.seq, trivialEisSeq]

/-! ## The system -/

/-- The constituent of a global datum. -/
def gConst : GDatum → Constituent T R.K
  | .inl k => (exists_cuspConstituent R T h k).choose
  | .inr (.inl e) => eisConst R T e
  | .inr (.inr t) => trivConst R T t

theorem gConst_e : ∀ (k : GDatum) (n : ℕ),
    (gConst R T h k).e n = R.σ ⟨k.seq n, seq_mem (hnf h) k n⟩
  | .inl k, n => (exists_cuspConstituent R T h k).choose_spec.1 n
  | .inr (.inl e), n => eisConst_e R T h e n
  | .inr (.inr t), n => trivConst_e R T h t n

/-- **The global eigen-constituent system** (PROVED from the leaves). -/
def eigenSystem : EigenSystem T R.K :=
  eigenSystemOfConstituents (gConst R T h) (by
    have := linearIndependent_map_of_linearIndependent R.σ _ (linearIndependent_seqQ h)
    convert this using 1
    funext k n
    rw [gConst_e]
    rfl)

theorem eigenSystem_I : (eigenSystem R T h).I = GDatum := rfl

end ZInQ.Manuscript.RC.Ms2Constituents.Even
