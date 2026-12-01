import ZInQKernel.Contrib.OneProof.MsEvenModel.Lattice
import ZInQKernel.Contrib.OneProof.EvenDensity.Leaves
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAFrob

/-!
# Bridge A, part 2: one eigen-constituent from a weight-two newform and a degeneracy

For a weight-two newform `f` of level `N` with nebentypus (Tau Ceti's `HeckeRing.GL2.Newform N 2`),
a place `λ ∣ ℓ` of its coefficient field `K_f`, a continuous ring hom `φ : K_{f,λ} → K` into a
topological field and a divisor `d ≠ 0` (the degeneracy `f(dz)`), we build the data of one
constituent of `EigenSystem`: the representation pushed to `K`, its continuity, unramifiedness at
the good primes outside `ℓ N d` (inertia of maximal ideals of `ℤ̄`), the determinant `q χ(q)`, and
the weight-two Hecke formula for the expansion `e(n) = a_{n/d}(f)` (zero if `d ∤ n`).

Inputs: the printed leaf `EvenDensity.Leaves.CarayolThmADeterminant` (Carayol 1986, Théorème A,
UNREAD, as stated there) as a hypothesis. Everything else is PROVED:

* `newform_hecke_coeff`: `a_{pm} = a_p a_m − χ(p) p a_{m/p}` (the last term only if `p ∣ m`), at
  every prime `p`, from Tau Ceti's `Newform.heckeTCuspNat_eq_qExpansion_coeff_smul` and
  `heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom`;
* `coe_chiF`: the nebentypus value at a prime lies in `K_f`: `χ(p) = (a_p² − a_{p²}) / p`;
* `degeneracy_hecke`: the Hecke formula for the degenerate expansion at `q ∤ d`;
* `exists_newformConstituent`: the constituent, with the Frobenius and inertia translation of
  `BridgeAFrob`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Contrib.G9.PkgI4 (CF coeff)

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

/-! ## One constituent -/

/-- **The fields of one eigen-constituent** (the per-constituent fields of `EigenSystem`). -/
structure Constituent (T : TypeData L ε) (K : Type) [Field K] [TopologicalSpace K] where
  ρ : GalQ →* GL (Fin 2) K
  cont : Continuous fun g => ((ρ g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
  e : ℕ → K
  χ : ℕ → K
  level : Finset ℕ
  unram : ∀ q, T.Good q → q ∉ level → ∀ Q : Ideal Zbar, Q.IsMaximal →
    ((q : ℤ) : Zbar) ∈ Q → ∀ σ ∈ Q.inertia GalQ, ρ σ = 1
  hecke : ∀ q, T.Good q → q ∉ level → ∀ σ, IsFrobAt σ q → ∀ n, n ≠ 0 →
    (↑(ρ σ) : Matrix (Fin 2) (Fin 2) K).trace * e n =
      e (q * n) + if q ∣ n then (q : K) * χ q * e (n / q) else 0
  det : ∀ q, T.Good q → q ∉ level → ∀ σ, IsFrobAt σ q →
    (↑(ρ σ) : Matrix (Fin 2) (Fin 2) K).det = (q : K) * χ q

/-- **An eigen-constituent system from a family of constituents and the independence of their
expansions** (PROVED; the family may be infinite). -/
def eigenSystemOfConstituents {T : TypeData L ε} {K : Type} [Field K] [TopologicalSpace K]
    {I : Type} (C : I → Constituent T K)
    (hind : LinearIndependent K (fun i => fun n : {n : ℕ // n ≠ 0} => (C i).e n)) :
    EigenSystem T K where
  I := I
  ρ i := (C i).ρ
  cont i := (C i).cont
  e i := (C i).e
  χ i := (C i).χ
  level i := (C i).level
  unram i := (C i).unram
  hecke i := (C i).hecke
  det i := (C i).det
  indep := hind

/-! ## The Hecke formula for a degenerate expansion -/

/-- The degenerate expansion `n ↦ A (n / d)` if `d ∣ n`, else `0`. -/
def degen {K : Type} [Zero K] (A : ℕ → K) (d n : ℕ) : K := if d ∣ n then A (n / d) else 0

/-- **The weight-two Hecke formula for the degenerate expansion** (PROVED): if
`A (q m) = c A(m) − [q ∣ m] q X A(m/q)` for all `m`, then the same holds for `n ↦ A(n/d)` at a
prime `q ∤ d`, in the form of the field `hecke`. -/
theorem degeneracy_hecke {K : Type} [Field K] (A : ℕ → K) (c X : K) {q d : ℕ} (hq : q.Prime)
    (hqd : ¬ q ∣ d) (hd : d ≠ 0)
    (HK : ∀ m, A (q * m) = c * A m - if q ∣ m then (q : K) * X * A (m / q) else 0) (n : ℕ) :
    c * degen A d n = degen A d (q * n) + if q ∣ n then (q : K) * X * degen A d (n / q) else 0 := by
  have hcop : Nat.Coprime d q := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqd))
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    have e1 : degen A d (d * m) = A m := by
      simp [degen, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd)]
    have e2 : degen A d (q * (d * m)) = A (q * m) := by
      have : q * (d * m) = d * (q * m) := by ring
      rw [this]; simp [degen, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    rw [e1, e2, HK m]
    by_cases hqm : q ∣ m
    · obtain ⟨k, rfl⟩ := hqm
      have hq1 : q ∣ d * (q * k) := dvd_mul_of_dvd_right (dvd_mul_right q k) d
      have e3 : d * (q * k) / q = d * k := by
        rw [show d * (q * k) = q * (d * k) by ring, Nat.mul_div_cancel_left _ hq.pos]
      have e4 : q * k / q = k := Nat.mul_div_cancel_left _ hq.pos
      rw [if_pos hq1, if_pos (dvd_mul_right q k), e3, e4]
      rw [show degen A d (d * k) = A k by
        simp [degen, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd)]]
      ring
    · have hq1 : ¬ q ∣ d * m := fun h => (hq.dvd_mul.1 h).elim hqd hqm
      rw [if_neg hqm, if_neg hq1]
      ring
  · have h1 : degen A d n = 0 := by simp [degen, hdn]
    have h2 : degen A d (q * n) = 0 := by
      have : ¬ d ∣ q * n := fun h => hdn (hcop.dvd_of_dvd_mul_left h)
      simp [degen, this]
    rw [h1, h2]
    by_cases hqn : q ∣ n
    · obtain ⟨k, rfl⟩ := hqn
      have : ¬ d ∣ q * k / q := by
        rw [Nat.mul_div_cancel_left _ hq.pos]
        exact fun h => hdn (Dvd.dvd.mul_left h q)
      simp [degen, this]
    · simp [hqn]

/-! ## Newform coefficients -/

variable {N : ℕ} [NeZero N] (f : Newform N 2)

/-- The coefficient field `K_f ⊆ ℂ` of a newform. -/
abbrev Kf : IntermediateField ℚ ℂ := DSCoeffExt.coeffField (f.toCuspForm : CF N 2)

/-- The coefficient `a_n(f)` as an element of `K_f`. -/
def aF (n : ℕ) : Kf f := ⟨coeff (f.toCuspForm : CF N 2) n, DSCoeffExt.coeff_mem_coeffField _ n⟩

/-- **The Hecke eigen-relation of newform coefficients at a prime** (PROVED from Tau Ceti):
`a_{pm} = a_p a_m − χ(p) p a_{m/p}`, the last term only when `p ∣ m`. -/
theorem newform_hecke_coeff {p : ℕ} (hp : p.Prime) (m : ℕ) :
    coeff (f.toCuspForm : CF N 2) (p * m) =
      coeff (f.toCuspForm : CF N 2) p * coeff (f.toCuspForm : CF N 2) m -
        if p ∣ m then (MulChar.ofUnitHom f.χ) (p : ZMod N) * p *
          coeff (f.toCuspForm : CF N 2) (m / p) else 0 := by
  have h := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp
    f.mem_charSpace _).1 (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp) m
  have hz : ((p : ℂ) ^ ((2 : ℤ) - 1)) = p := by norm_num
  rw [hz] at h
  exact h

theorem coeff_one : coeff (f.toCuspForm : CF N 2) 1 = 1 := f.qExpansion_coeff_one

/-- The nebentypus value at `q`, as the element `(a_q² − a_{q²}) / q` of `K_f`. -/
def chiF (q : ℕ) : Kf f := (aF f q * aF f q - aF f (q * q)) / q

/-- **The nebentypus value at a prime lies in `K_f`** (PROVED): `χ(p) = (a_p² − a_{p²}) / p`. -/
theorem coe_chiF {p : ℕ} (hp : p.Prime) :
    ((chiF f p : Kf f) : ℂ) = (MulChar.ofUnitHom f.χ) (p : ZMod N) := by
  have h := newform_hecke_coeff f hp p
  rw [if_pos (dvd_refl p), Nat.div_self hp.pos, coeff_one, mul_one] at h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [chiF]
  push_cast
  change (coeff (f.toCuspForm : CF N 2) p * coeff (f.toCuspForm : CF N 2) p -
    coeff (f.toCuspForm : CF N 2) (p * p)) / p = _
  rw [h, div_eq_iff hp0]
  ring

/-- **The Hecke eigen-relation in `K_f`** (PROVED). -/
theorem aF_hecke {p : ℕ} (hp : p.Prime) (m : ℕ) :
    aF f (p * m) = aF f p * aF f m - if p ∣ m then (p : Kf f) * chiF f p * aF f (m / p) else 0 := by
  apply Subtype.ext
  have h := newform_hecke_coeff f hp m
  split_ifs with hpm
  · rw [if_pos hpm] at h
    push_cast
    rw [coe_chiF f hp]
    change coeff (f.toCuspForm : CF N 2) (p * m) = coeff (f.toCuspForm : CF N 2) p *
      coeff (f.toCuspForm : CF N 2) m - _
    rw [h]
    change _ = _ - _ * _ * coeff (f.toCuspForm : CF N 2) (m / p)
    ring
  · rw [if_neg hpm, sub_zero] at h
    push_cast
    rw [sub_zero]
    exact h

/-- The unit nebentypus value `χ(p mod N)` at `p` coprime to `N`, read in `K_f`. -/
theorem natCast_mul_chiF {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    (((p : Kf f) * chiF f p : Kf f) : ℂ) =
      (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) := by
  push_cast
  rw [coe_chiF f hp, ← ZMod.coe_unitOfCoprime p hpN, MulChar.ofUnitHom_coe]

/-! ## The constituent -/

variable {K : Type} [Field K] [TopologicalSpace K]
variable [NumberField (Kf f)] (lam : HeightOneSpectrum (𝓞 (Kf f)))
  (φ : lam.adicCompletion (Kf f) →+* K)

/-- The image in `K` of an element of `K_f`. -/
def toK (x : Kf f) : K := φ (algebraMap (Kf f) (lam.adicCompletion (Kf f)) x)

/-- The expansion of the degeneracy `f(dz)` in `K`: `e(n) = a_{n/d}(f)` if `d ∣ n`, else `0`. -/
def degExp (d : ℕ) : ℕ → K := degen (fun m => toK f lam φ (aF f m)) d

/-- The nebentypus values in `K`. -/
def chiK : ℕ → K := fun q => toK f lam φ (chiF f q)

/-- The level primes: those dividing `ℓ N d`. -/
def levelOf (ℓ d : ℕ) : Finset ℕ := (ℓ * N * d).primeFactors

/-- The representation pushed along `φ`. -/
def pushRep (ρ : GalQ →* GL (Fin 2) (lam.adicCompletion (Kf f))) : GalQ →* GL (Fin 2) K :=
  (Units.map (φ.mapMatrix : Matrix (Fin 2) (Fin 2) (lam.adicCompletion (Kf f)) →+*
    Matrix (Fin 2) (Fin 2) K).toMonoidHom).comp ρ

omit [TopologicalSpace K] in
theorem trace_map_ringHom {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (M : Matrix (Fin 2) (Fin 2) A) : (M.map ψ).trace = ψ M.trace := by
  simp [Matrix.trace]

omit [TopologicalSpace K] in
theorem pushRep_mat (ρ : GalQ →* GL (Fin 2) (lam.adicCompletion (Kf f))) (g : GalQ) :
    ((pushRep f lam φ ρ g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (ρ g : Matrix (Fin 2) (Fin 2) (lam.adicCompletion (Kf f))).map φ := rfl

/-- The conclusion of the printed leaf `CarayolThmADeterminant` for one representation `ρ`:
continuity, and at every prime `p ∤ N ℓ` triviality on inertia at every valuation subring above
`p`, Frobenius trace `a_p(f)` and Frobenius determinant `p χ(p)`. -/
def CarayolRepProps (ℓ : ℕ) (ρ : ZInQ.Contrib.G9.PkgI4.GQ →* GL (Fin 2) (lam.adicCompletion (Kf f))) :
    Prop :=
  Continuous ρ ∧
    ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime N), ¬ p ∣ ℓ →
      (∀ v : ValuationSubring ZInQ.Contrib.G9.PkgI4.Qbar, ZInQ.Contrib.G9.PkgI4.LiesOver v p →
        ∀ σ ∈ v.inertiaSubgroup ℚ,
          ρ ((σ : v.decompositionSubgroup ℚ) : ZInQ.Contrib.G9.PkgI4.GQ) = 1) ∧
      ∀ (v : ValuationSubring ZInQ.Contrib.G9.PkgI4.Qbar) (σ : ZInQ.Contrib.G9.PkgI4.GQ),
        ZInQ.Contrib.G9.PkgI4.LiesOver v p → ZInQ.Contrib.G9.PkgI4.IsArithFrob σ v p →
        (ρ σ : Matrix (Fin 2) (Fin 2) (lam.adicCompletion (Kf f))).trace =
          algebraMap (Kf f) (lam.adicCompletion (Kf f)) (aF f p) ∧
        ∃ c : Kf f, (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
          (ρ σ : Matrix (Fin 2) (Fin 2) (lam.adicCompletion (Kf f))).det =
            algebraMap (Kf f) (lam.adicCompletion (Kf f)) c

/-- The printed leaf supplies a representation with these properties. -/
theorem exists_carayolRepProps (hC : Leaves.CarayolThmADeterminant) (ℓ : ℕ) [Fact ℓ.Prime]
    (hlam : (ℓ : 𝓞 (Kf f)) ∈ lam.asIdeal) : ∃ ρ, CarayolRepProps f lam ℓ ρ :=
  hC N f ℓ lam hlam

/-- **Bridge A for a given representation** (PROVED): any `ρ` with the properties of the leaf's
conclusion (for instance the representation of a stronger joint form of the same printed theorem)
gives a constituent whose representation is `ρ` pushed along `φ`, with expansion
`n ↦ a_{n/d}(f)` (zero if `d ∤ n`), nebentypus values `χ(q)` and level primes those dividing
`ℓ N d`. -/
theorem exists_constituentOfRep (T : TypeData L ε) (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : ZInQ.Contrib.G9.PkgI4.GQ →* GL (Fin 2) (lam.adicCompletion (Kf f)))
    (hρC : CarayolRepProps f lam ℓ ρ) (hφ : Continuous φ) {d : ℕ} (hd : d ≠ 0) :
    ∃ C : Constituent T K, C.ρ = pushRep f lam φ ρ ∧ C.e = degExp f lam φ d ∧
      C.χ = chiK f lam φ ∧ C.level = levelOf (N := N) ℓ d := by
  obtain ⟨hρ, hloc⟩ := hρC
  have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hm0 : ℓ * N * d ≠ 0 := mul_ne_zero (mul_ne_zero hℓ (NeZero.ne N)) hd
  -- the good primes outside the level
  have hgood : ∀ q, T.Good q → q ∉ levelOf (N := N) ℓ d →
      q.Prime ∧ q.Coprime N ∧ ¬ q ∣ ℓ ∧ ¬ q ∣ d := by
    intro q hq hql
    have hqp : q.Prime := hq.1
    have hnd : ¬ q ∣ ℓ * N * d := fun h =>
      hql (Nat.mem_primeFactors.2 ⟨hqp, h, hm0⟩)
    refine ⟨hqp, (Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hnd ?_, fun h => hnd ?_,
      fun h => hnd ?_⟩
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h ℓ) d
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h N) d
    · exact Dvd.dvd.mul_left h _
  refine ⟨{ ρ := pushRep f lam φ ρ
            cont := ?_
            e := degExp f lam φ d
            χ := chiK f lam φ
            level := levelOf (N := N) ℓ d
            unram := ?_
            hecke := ?_
            det := ?_ }, rfl, rfl, rfl, rfl⟩
  · -- continuity
    exact (Units.continuous_val.comp hρ).matrix_map hφ
  · -- unramified at good primes outside the level
    intro q hq hql Q hQ hqQ σ hσ
    obtain ⟨hqp, hqN, hqℓ, -⟩ := hgood q hq hql
    have : Q.IsPrime := hQ.isPrime
    have h1 := (hloc q hqp hqN hqℓ).1 (valQ Q hqp hqQ) (liesOver_valQ Q hqp hqQ)
      ⟨σ, mem_decomposition_of_mem_inertia Q hqp hqQ hσ⟩ (mem_inertiaSubgroup_valQ Q hqp hqQ hσ)
    change Units.map _ (ρ σ) = 1
    rw [show ρ σ = 1 from h1, map_one]
  · -- the Hecke formula
    intro q hq hql σ hσ n _
    obtain ⟨hqp, hqN, hqℓ, hqd⟩ := hgood q hq hql
    obtain ⟨v, hv, hfr⟩ := exists_isArithFrob_of_isFrobAt hqp hσ
    have htr := ((hloc q hqp hqN hqℓ).2 v σ hv hfr).1
    rw [pushRep_mat, trace_map_ringHom, htr]
    change toK f lam φ (aF f q) * _ = _
    refine degeneracy_hecke _ _ _ hqp hqd hd (fun m => ?_) n
    simp only [toK, chiK]
    rw [aF_hecke f hqp m]
    split_ifs <;> simp [map_sub, map_mul, map_natCast]
  · -- the determinant
    intro q hq hql σ hσ
    obtain ⟨hqp, hqN, hqℓ, -⟩ := hgood q hq hql
    obtain ⟨v, hv, hfr⟩ := exists_isArithFrob_of_isFrobAt hqp hσ
    obtain ⟨c, hc, hdet⟩ := ((hloc q hqp hqN hqℓ).2 v σ hv hfr).2
    have hceq : c = (q : Kf f) * chiF f q :=
      Subtype.ext (by rw [hc, natCast_mul_chiF f hqp hqN])
    rw [pushRep_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, hceq]
    simp only [chiK, toK, map_mul, map_natCast]

/-- **Bridge A: one eigen-constituent from a newform and a degeneracy** (PROVED from the printed
leaf `CarayolThmADeterminant`, UNREAD). For a weight-two newform `f` with nebentypus, a place
`λ ∣ ℓ` of `K_f`, a continuous `φ : K_{f,λ} → K` and `d ≠ 0`, there is a constituent with
expansion `n ↦ a_{n/d}(f)` (zero if `d ∤ n`), nebentypus values `χ(q)` and level primes those
dividing `ℓ N d`. -/
theorem exists_newformConstituent (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε)
    (ℓ : ℕ) [Fact ℓ.Prime] (hlam : (ℓ : 𝓞 (Kf f)) ∈ lam.asIdeal) (hφ : Continuous φ)
    {d : ℕ} (hd : d ≠ 0) :
    ∃ C : Constituent T K, C.e = degExp f lam φ d ∧ C.χ = chiK f lam φ ∧
      C.level = levelOf (N := N) ℓ d := by
  obtain ⟨ρ, hρ⟩ := exists_carayolRepProps f lam hC ℓ hlam
  obtain ⟨C, -, h⟩ := exists_constituentOfRep f lam φ T ℓ ρ hρ hφ hd
  exact ⟨C, h⟩

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
