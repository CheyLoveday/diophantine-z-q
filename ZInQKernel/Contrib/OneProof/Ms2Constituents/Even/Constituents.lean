import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Realization

/-!
# The global eigen-constituent system of the even model

Lane N4-EVEN. Over the coefficient field `K` of a `CoeffRealization`, every global datum
(`Global.GDatum`) gives a constituent (`BridgeA.Constituent`), all PROVED:

* a cuspidal datum `(f, d)`: the constituent of `BridgeA.exists_constituent_with_line`, whose
  representation is the `ρ_{f,λ}` of the joint printed leaf `CarayolThmAJointDet` (not a free
  choice), pushed to `K` along the completion map `φ` of the realization at the place `λ ∣ 2`;
  its expansion is `σ` of `n ↦ a_{n/d}(f)` and its local `line` clause is retained;
* an Eisenstein datum `(ψ, φ, t)`: `BridgeA.eisensteinConstituent` with the Galois characters
  `ψ ∘ cyc_u` and `(φ ∘ cyc_v) · ε₂` (`ε₂` the `2`-adic cyclotomic character), expansion `σ` of
  `σ^{ψ,φ}(n/t)`;
* a datum `t > 1`: the combination `E(n) − t E(n/t)` of the two degenerate divisor sums with the
  characters `1` and `ε₂`.

`eigenSystem` is the `EigenSystem` of all of them; its independence is
`Global.linearIndependent_seqQ` (from the leaves) carried to `K` by `σ`.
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

/-! ## Characters with values in `K` -/

/-- A Dirichlet character carried to `K` by `σ`. -/
def charK {u : ℕ} (χ : DirichletCharacter ℂ u) : ZMod u →* R.K where
  toFun a := R.σ ⟨χ a, char_mem_QbarC χ a⟩
  map_one' := by
    rw [← map_one R.σ]; congr 1; apply Subtype.ext; simp
  map_mul' a b := by
    rw [← map_mul]; congr 1; apply Subtype.ext; simp

theorem charK_apply {u : ℕ} (χ : DirichletCharacter ℂ u) (a : ZMod u) :
    charK R χ a = R.σ ⟨χ a, char_mem_QbarC χ a⟩ := rfl

/-- The values at natural numbers. -/
def charN {u : ℕ} (χ : DirichletCharacter ℂ u) (n : ℕ) : R.K := charK R χ (n : ZMod u)

theorem charN_mul {u : ℕ} (χ : DirichletCharacter ℂ u) (a b : ℕ) :
    charN R χ (a * b) = charN R χ a * charN R χ b := by
  simp [charN, Nat.cast_mul, map_mul]

/-- The Galois character `χ ∘ cyc_u` with values in `Kˣ`. -/
def galChar {u : ℕ} [NeZero u] (χ : DirichletCharacter ℂ u) : GalQ →* R.Kˣ :=
  (Units.map (charK R χ)).comp (cycChar u)

theorem galChar_coe {u : ℕ} [NeZero u] (χ : DirichletCharacter ℂ u) (g : GalQ) :
    ((galChar R χ g : R.Kˣ) : R.K) = charK R χ (cycChar u g : ZMod u) := rfl

theorem continuous_galChar {u : ℕ} [NeZero u] (χ : DirichletCharacter ℂ u) :
    Continuous fun g => ((galChar R χ g : R.Kˣ) : R.K) :=
  continuous_comp_cycChar u (fun w => ((Units.map (charK R χ) w : R.Kˣ) : R.K))

/-- The `2`-adic cyclotomic character with values in `Kˣ`. -/
def epsK : GalQ →* R.Kˣ := (Units.map R.cyc.toMonoidHom).comp (cycAdic 2)

theorem continuous_epsK : Continuous fun g => ((epsK R g : R.Kˣ) : R.K) :=
  R.cyc_cont.comp (Units.continuous_val.comp (continuous_cycAdic 2))

theorem epsK_of_isFrobAt {σ : GalQ} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hσ : IsFrobAt σ q) :
    ((epsK R σ : R.Kˣ) : R.K) = q := by
  change R.cyc ((cycAdic 2 σ : ℤ_[2]ˣ) : ℤ_[2]) = q
  rw [cycAdic_of_isFrobAt hq hq2 hσ, map_natCast]

theorem epsK_of_mem_inertia {Q : Ideal Zbar} (hQ : Q.IsMaximal) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hqQ : ((q : ℤ) : Zbar) ∈ Q) {τ : GalQ} (hτ : τ ∈ Q.inertia GalQ) :
    epsK R τ = 1 := by
  change Units.map _ (cycAdic 2 τ) = 1
  rw [cycAdic_of_mem_inertia hQ hq hq2 hqQ hτ, map_one]

theorem galChar_of_isFrobAt {u : ℕ} [NeZero u] (χ : DirichletCharacter ℂ u) {σ : GalQ} {q : ℕ}
    (hq : q.Prime) (hqu : q.Coprime u) (hσ : IsFrobAt σ q) :
    ((galChar R χ σ : R.Kˣ) : R.K) = charN R χ q := by
  rw [galChar_coe, cycChar_of_isFrobAt u hq hqu hσ]; rfl

theorem galChar_of_mem_inertia {u : ℕ} [NeZero u] (χ : DirichletCharacter ℂ u) {Q : Ideal Zbar}
    (hQ : Q.IsMaximal) {q : ℕ} (hq : q.Prime) (hqu : q.Coprime u) (hqQ : ((q : ℤ) : Zbar) ∈ Q)
    {τ : GalQ} (hτ : τ ∈ Q.inertia GalQ) : galChar R χ τ = 1 := by
  change Units.map _ (cycChar u τ) = 1
  rw [cycChar_of_mem_inertia u hQ hq hqu hqQ hτ, map_one]

/-! ## Good primes outside a level -/

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)

theorem good_odd {q : ℕ} (hq : T.Good q) : q ≠ 2 := by
  rintro rfl
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) dvd_rfl T.two_dvd hq.2

theorem not_dvd_of_not_mem_primeFactors {q a : ℕ} (hq : q.Prime) (ha : a ≠ 0)
    (h : q ∉ a.primeFactors) : ¬ q ∣ a := fun hd => h (Nat.mem_primeFactors.2 ⟨hq, hd, ha⟩)

/-! ## The divisor sums -/

theorem sigmaPsiPhi_mem {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (n : ℕ) : sigmaPsiPhi ψ φ n ∈ QbarC := by
  unfold sigmaPsiPhi
  exact sum_mem fun d _ => mul_mem (mul_mem (char_mem_QbarC _ _) (char_mem_QbarC _ _))
    (natCast_mem_QbarC d)

theorem eisSum_charN {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) :
    eisSum (charN R ψ) (fun b => charN R φ b * b) n =
      R.σ ⟨sigmaPsiPhi ψ φ n, sigmaPsiPhi_mem ψ φ n⟩ := by
  unfold eisSum
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => charN R ψ a * (charN R φ b * b))]
  have : (⟨sigmaPsiPhi ψ φ n, sigmaPsiPhi_mem ψ φ n⟩ : QbarC) = ∑ m ∈ n.divisors,
      (⟨ψ ((n / m : ℕ) : ZMod u), char_mem_QbarC _ _⟩ * ⟨φ (m : ZMod v), char_mem_QbarC _ _⟩ *
        (m : QbarC)) := by
    apply Subtype.ext
    simp [sigmaPsiPhi]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_natCast, charN, charK_apply]
  ring

theorem eisSum_one (n : ℕ) :
    eisSum (fun _ => (1 : R.K)) (fun b => 1 * (b : R.K)) n =
      ((ArithmeticFunction.sigma 1 n : ℕ) : R.K) := by
  unfold eisSum
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (1 : R.K) * (1 * (b : R.K))),
    ArithmeticFunction.sigma_one_apply]
  push_cast
  simp

end ZInQ.Manuscript.RC.Ms2Constituents.Even
