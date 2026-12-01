import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Inertia

/-!
# The local structure of the constituents at the added primes

Lane N4-EVEN. Manuscript App F (tex 9754–9873). For a global datum `k` and an added prime `p`
(PROVED):

* `cond k` (the conductor part: `M`, `u v`, `1`) and `deg k` (the degeneracy: `d`, `t`, `t`);
* `lamQ p k`: the `U_p`-eigenvalue of the constituent: `a_p(f)`, `ψ(p) + p φ(p)`, `1 + p`;
  `e_k(p) = λ_k e_k(1)` when `p ∤ deg k` (`e_p_eq`);
* `ramified_of_ctx`: a constituent of a form of level `L` with `p ∥ L` and the quadratic
  character `(·/p)` at `p` has `p ∣ cond k`, `p ∤ deg k`, and its representation satisfies the
  local `line` clause at `p` with eigenvalue `λ_k` (cuspidal: the joint Carayol leaf through
  `exists_cuspConstituent`, with the ramified `p`-part and the quadratic character on inertia
  derived here; Eisenstein: the character pair, diagonal in the standard or the swapped basis);
The quadratic character on inertia is `Inertia.bitChar_iff_jacobi` (PROVED), the ramified
`p`-part is `Inertia.exists_unit_jacobi_neg` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open HeckeRing.GL2 Matrix

/-- The conductor part of a datum. -/
def GDatum.cond : GDatum → ℕ
  | .inl k => k.M
  | .inr (.inl e) => e.u * e.v
  | .inr (.inr _) => 1

/-- The degeneracy of a datum. -/
def GDatum.deg : GDatum → ℕ
  | .inl k => k.d
  | .inr (.inl e) => e.t
  | .inr (.inr t) => t.t

variable (h : ModularGaloisLeaves)

/-- The `U_p`-eigenvalue of a constituent, as an algebraic number. -/
def lamQ (p : ℕ) : GDatum → QbarC
  | .inl k => ⟨coeff (k.f.toCuspForm : CF k.M 2) p, coeff_mem_QbarC h k.f p⟩
  | .inr (.inl e) => ⟨e.ψ (p : ZMod e.u) + p * e.φ (p : ZMod e.v),
      add_mem (char_mem_QbarC _ _) (mul_mem (natCast_mem_QbarC p) (char_mem_QbarC _ _))⟩
  | .inr (.inr _) => ⟨1 + p, add_mem (one_mem _) (natCast_mem_QbarC p)⟩

theorem sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 1 p : ℕ) : ℂ) = 1 + p := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors hp,
    Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  push_cast; ring

/-- **The coefficient at `p` is the `U_p`-eigenvalue times the coefficient at one** (PROVED, for
`p ∤ deg k`). -/
theorem seq_p_eq {p : ℕ} (hp : p.Prime) :
    ∀ k : GDatum, ¬ p ∣ GDatum.deg k → k.seq p = (lamQ h p k : ℂ) * k.seq 1
  | .inl k, hpd => by
      change degen _ k.d p = _ * degen _ k.d 1
      by_cases hd1 : k.d = 1
      · rw [hd1]
        simp [degen, BridgeA.coeff_one, lamQ]
      · have h1 : ¬ k.d ∣ 1 := fun hd => hd1 (Nat.dvd_one.mp hd)
        have h2 : ¬ k.d ∣ p := fun hd =>
          ((Nat.dvd_prime hp).mp hd).elim hd1 fun e => hpd (e ▸ dvd_refl _)
        simp [degen, h1, h2]
  | .inr (.inl e), hpd => by
      change degen _ e.t p = _ * degen _ e.t 1
      by_cases ht1 : e.t = 1
      · rw [ht1]
        simp only [degen, one_dvd, ite_true, Nat.div_one]
        unfold sigmaPsiPhi
        rw [Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne'), Nat.divisors_one,
          Finset.sum_singleton]
        simp [Nat.div_self hp.pos, lamQ]
        ring
      · have h1 : ¬ e.t ∣ 1 := fun hd => ht1 (Nat.dvd_one.mp hd)
        have h2 : ¬ e.t ∣ p := fun hd =>
          ((Nat.dvd_prime hp).mp hd).elim ht1 fun ee => hpd (ee ▸ dvd_refl _)
        simp [degen, h1, h2]
  | .inr (.inr t), hpd => by
      change trivialEisSeq t.t p = _ * trivialEisSeq t.t 1
      have h1 : ¬ t.t ∣ 1 := fun hd => (Nat.le_of_dvd one_pos hd).not_gt t.ht
      have h2 : ¬ t.t ∣ p := fun hd =>
        ((Nat.dvd_prime hp).mp hd).elim (fun e => (e ▸ t.ht).false) fun ee => hpd (ee ▸ dvd_refl _)
      simp only [trivialEisSeq, degen, h1, h2, ite_false, mul_zero, sub_zero, sigma_one_prime hp]
      simp [lamQ]

variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F} (R : CoeffRealization V)
variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)

/-- The `U_p`-eigenvalue in `K`. -/
def lamK (p : ℕ) (k : GDatum) : R.K := R.σ (lamQ h p k)

theorem e_p_eq {p : ℕ} (hp : p.Prime) (k : GDatum) (hpd : ¬ p ∣ GDatum.deg k) :
    (gConst R T h k).e p = lamK h R p k * (gConst R T h k).e 1 := by
  rw [gConst_e, gConst_e, lamK, ← map_mul]
  congr 1
  apply Subtype.ext
  exact seq_p_eq h hp k hpd

/-! ## The swapped basis -/

/-- The permutation matrix. -/
def swapGL (K : Type*) [Field K] : GL (Fin 2) K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem swap_conj {K : Type*} [Field K] (A : GL (Fin 2) K) (a c : K)
    (hA : (A : Matrix (Fin 2) (Fin 2) K) = diagonal ![a, c]) :
    (↑(swapGL K * A * (swapGL K)⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![c, a] := by
  rw [Units.val_mul, Units.val_mul, hA]
  change !![(0 : K), 1; 1, 0] * diagonal ![a, c] * !![(0 : K), 1; 1, 0] = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, diagonal, Matrix.vecHead, Matrix.vecTail]

theorem one_conj {K : Type*} [Field K] (A : GL (Fin 2) K) :
    (↑(1 * A * (1 : GL (Fin 2) K)⁻¹) : Matrix (Fin 2) (Fin 2) K) = A := by
  simp

/-! ## The context of an added prime -/

theorem charN_eq_zero {u : ℕ} (χ : DirichletCharacter ℂ u) {p : ℕ} (hp : p.Prime)
    (hpu : p ∣ u) : charN R χ p = 0 := by
  have hnu : ¬ IsUnit (p : ZMod u) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hc => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpu)
  rw [charN, charK_apply, ← map_zero R.σ]
  congr 1
  apply Subtype.ext
  exact MulChar.map_nonunit χ hnu

theorem σ_neg_one : R.σ ⟨-1, neg_mem (one_mem _)⟩ = -1 := by
  rw [← map_one R.σ, ← map_neg]; rfl

/-- **The ramified constituents at an added prime** (PROVED from the joint Carayol leaf). -/
theorem ramified_of_ctx {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (x : ALLIndex N ψ ⊕ EisKey N ψ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ∣ N)
    (hpN2 : ¬ p ^ 2 ∣ N)
    (hquad : ∀ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 →
      ψ u = (jacobiSym ((u : ZMod N).val : ℤ) p : ℂ)) :
    (p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x)) ∧
      BridgeB.LineLocal ((eigenSystem R T h).ρ (GDatum.forget x)) p
        (lamK h R p (GDatum.forget x)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨w0, hw0c, hw0j⟩ := exists_unit_jacobi_neg (N := N) hp hp2 hpN hpN2
  have hψw0 : ψ (w0 : ZMod N) = -1 := by rw [hquad w0 hw0c, hw0j]; simp
  have hcast1 : ∀ {a : ℕ}, a ∣ N / p → (((w0 : ZMod N)).cast : ZMod a) = 1 := by
    intro a ha
    rw [← cast_cast_of_dvd ha (Nat.div_dvd_of_dvd hpN), hw0c]
    exact map_one (ZMod.castHom ha (ZMod a))
  have hdvdNp : ∀ {a : ℕ}, a ∣ N → ¬ p ∣ a → a ∣ N / p := by
    intro a ha hpa
    refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)) ?_
    rw [Nat.mul_div_cancel' hpN]; exact ha
  -- the character of the form on inertia
  have hψ : ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
      bitChar p τ = Multiplicative.ofAdd 1 → ψ (cycChar N τ : ZMod N) = -1 := by
    intro Q hQ hpQ τ hτ hfl
    rw [char_cycChar_inertia ψ hp hpN hpN2 hquad hQ hpQ hτ,
      (bitChar_iff_jacobi hp hp2 hQ hpQ hτ).mp hfl]
    simp
  have hlvl := forget_level_dvd x
  rcases x with i | i | t
  · -- cuspidal
    have : NeZero (i.M) := i.neM
    have hQuad : BridgeB.QuadOnInertia i.f p := by
      intro Q hQ hpQ τ hτ hfl
      rw [← unitsMap_cycChar i.hM τ, i.induces (cycChar N τ)]
      exact hψ Q hQ hpQ τ hτ hfl
    have hpM : p ∣ i.M := by
      by_contra hpM
      have h1 := i.induces w0
      have hone : ZMod.unitsMap i.hM w0 = 1 := by
        apply Units.ext
        rw [ZMod.unitsMap_def]
        exact hcast1 (hdvdNp i.hM hpM)
      rw [hone, map_one, Units.val_one, hψw0] at h1
      norm_num at h1
    have hpM2 : ¬ p ^ 2 ∣ i.M := fun h2 => hpN2 (dvd_trans h2 i.hM)
    have hlvl' : i.M * i.d ∣ N := hlvl
    have hpd : ¬ p ∣ i.d := by
      intro hd
      have h2 : p ^ 2 ∣ i.M * i.d := by rw [pow_two]; exact Nat.mul_dvd_mul hpM hd
      exact hpN2 (dvd_trans h2 hlvl')
    refine ⟨⟨hpM, hpd⟩, ?_⟩
    have : NeZero (i.M / p) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hpM) hp.pos).ne'⟩
    have hram : ∃ u : (ZMod i.M)ˣ, ((u : ZMod i.M).cast : ZMod (i.M / p)) = 1 ∧ i.f.χ u ≠ 1 := by
      refine ⟨ZMod.unitsMap i.hM w0, ?_, fun h1 => ?_⟩
      · have hd : i.M / p ∣ N / p := Nat.div_dvd_div hpM i.hM
        rw [ZMod.unitsMap_def]
        change ((ZMod.castHom i.hM (ZMod i.M) (w0 : ZMod N)).cast : ZMod (i.M / p)) = 1
        rw [ZMod.castHom_apply, cast_cast_of_dvd (Nat.div_dvd_of_dvd hpM) i.hM]
        exact hcast1 hd
      · have h2 := i.induces w0
        rw [h1, Units.val_one, hψw0] at h2
        norm_num at h2
    exact (exists_cuspConstituent R T h _).choose_spec.2.2.2 p hp hp2 hpM hpM2 hram hQuad
  · -- Eisenstein
    have hu0 : i.u ≠ 0 := fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ i.hu))
    have hv0 : i.v ≠ 0 := fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ i.hv))
    have : NeZero i.u := ⟨hu0⟩
    have : NeZero i.v := ⟨hv0⟩
    have hval : ∀ τ : GalQ, ψ (cycChar N τ : ZMod N) =
        i.ψ (cycChar i.u τ : ZMod i.u) * i.φ (cycChar i.v τ : ZMod i.v) := by
      intro τ
      have hχ := congrArg (fun φ : DirichletCharacter ℂ N => φ (cycChar N τ : ZMod N)) i.char
      simp only [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hχ
      rw [← hχ, cycChar_cast i.hu, cycChar_cast i.hv]
    have huv : p ∣ i.u * i.v := by
      by_contra huv
      have hu' : ¬ p ∣ i.u := fun hd => huv (dvd_mul_of_dvd_left hd _)
      have hv' : ¬ p ∣ i.v := fun hd => huv (dvd_mul_of_dvd_right hd _)
      have hχ := congrArg (fun φ : DirichletCharacter ℂ N => φ (w0 : ZMod N)) i.char
      simp only [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hχ
      rw [hcast1 (hdvdNp i.hu hu'), hcast1 (hdvdNp i.hv hv'), hψw0] at hχ
      simp at hχ
      norm_num at hχ
    have hpt : ¬ p ∣ i.t := by
      intro hd
      have h2 : p ^ 2 ∣ i.t * i.u * i.v := by
        rw [pow_two, mul_assoc]; exact Nat.mul_dvd_mul hd huv
      exact hpN2 (dvd_trans h2 i.hdiv)
    refine ⟨⟨huv, hpt⟩, ?_⟩
    intro Q hQ hpQ τ hτ hfl φF hφF
    have hFrob : IsFrobAt φF p := ⟨Q, hQ, hpQ, hφF⟩
    have htau : i.ψ (cycChar i.u τ : ZMod i.u) * i.φ (cycChar i.v τ : ZMod i.v) = -1 := by
      rw [← hval]; exact hψ Q hQ hpQ τ hτ hfl
    have heps : epsK R τ = 1 := epsK_of_mem_inertia R hQ hp hp2 hpQ hτ
    change ∃ (b : GL (Fin 2) R.K) (mu : R.K),
      (↑(b * diagRep (galChar R i.ψ) (galChar R i.φ * epsK R) τ * b⁻¹) :
        Matrix (Fin 2) (Fin 2) R.K) = diagonal ![1, -1] ∧
      (↑(b * diagRep (galChar R i.ψ) (galChar R i.φ * epsK R) φF * b⁻¹) :
        Matrix (Fin 2) (Fin 2) R.K) = diagonal ![lamK h R p
          (GDatum.forget (Sum.inr (Sum.inl i) : ALLIndex N ψ ⊕ EisKey N ψ)), mu]
    have hlam : lamK h R p (GDatum.forget (Sum.inr (Sum.inl i) : ALLIndex N ψ ⊕ EisKey N ψ)) =
        charN R i.ψ p + p * charN R i.φ p := by
      change R.σ ⟨i.ψ (p : ZMod i.u) + p * i.φ (p : ZMod i.v), _⟩ = _
      rw [show (⟨i.ψ (p : ZMod i.u) + p * i.φ (p : ZMod i.v), _⟩ : QbarC) =
        ⟨i.ψ (p : ZMod i.u), char_mem_QbarC _ _⟩ + (p : QbarC) * ⟨i.φ (p : ZMod i.v),
          char_mem_QbarC _ _⟩ from Subtype.ext (by simp)]
      simp only [map_add, map_mul, map_natCast]
      rfl
    rw [hlam]
    have huvd : i.u * i.v ∣ N := dvd_trans ⟨i.t, by ring⟩ i.hdiv
    rcases (Nat.Prime.dvd_mul hp).mp huv with hpu | hpv
    · -- the first character is ramified: the swapped basis
      have hpv : ¬ p ∣ i.v := by
        intro hd
        have h2 : p ^ 2 ∣ i.u * i.v := by rw [pow_two]; exact Nat.mul_dvd_mul hpu hd
        exact hpN2 (dvd_trans h2 huvd)
      have hcv : p.Coprime i.v := (Nat.Prime.coprime_iff_not_dvd hp).2 hpv
      have hβτ : galChar R i.φ τ = 1 := galChar_of_mem_inertia R i.φ hQ hp hcv hpQ hτ
      have hφ1 : i.φ (cycChar i.v τ : ZMod i.v) = 1 := by
        rw [cycChar_of_mem_inertia i.v hQ hp hcv hpQ hτ]; simp
      have hψm : i.ψ (cycChar i.u τ : ZMod i.u) = -1 := by
        rw [hφ1, mul_one] at htau; exact htau
      have hατ : ((galChar R i.ψ τ : R.Kˣ) : R.K) = -1 := by
        rw [galChar_coe, charK_apply,
          show (⟨i.ψ (cycChar i.u τ : ZMod i.u), char_mem_QbarC _ _⟩ : QbarC) =
            ⟨-1, neg_mem (one_mem _)⟩ from Subtype.ext hψm, σ_neg_one]
      refine ⟨swapGL R.K, ((galChar R i.ψ φF : R.Kˣ) : R.K), ?_, ?_⟩
      · rw [swap_conj _ _ _ (diagRep_mat _ _ _), MonoidHom.mul_apply, hβτ, heps, hατ]
        simp
      · rw [swap_conj _ _ _ (diagRep_mat _ _ _), MonoidHom.mul_apply, Units.val_mul,
          galChar_of_isFrobAt R i.φ hp hcv hFrob, epsK_of_isFrobAt R hp hp2 hFrob,
          charN_eq_zero R i.ψ hp hpu, zero_add, mul_comm]
    · -- the second character is ramified: the standard basis
      have hpu : ¬ p ∣ i.u := by
        intro hd
        have h2 : p ^ 2 ∣ i.u * i.v := by rw [pow_two]; exact Nat.mul_dvd_mul hd hpv
        exact hpN2 (dvd_trans h2 huvd)
      have hcu : p.Coprime i.u := (Nat.Prime.coprime_iff_not_dvd hp).2 hpu
      have hατ : galChar R i.ψ τ = 1 := galChar_of_mem_inertia R i.ψ hQ hp hcu hpQ hτ
      have hψ1 : i.ψ (cycChar i.u τ : ZMod i.u) = 1 := by
        rw [cycChar_of_mem_inertia i.u hQ hp hcu hpQ hτ]; simp
      have hφm : i.φ (cycChar i.v τ : ZMod i.v) = -1 := by
        rw [hψ1, one_mul] at htau; exact htau
      have hβτ : ((galChar R i.φ τ : R.Kˣ) : R.K) = -1 := by
        rw [galChar_coe, charK_apply,
          show (⟨i.φ (cycChar i.v τ : ZMod i.v), char_mem_QbarC _ _⟩ : QbarC) =
            ⟨-1, neg_mem (one_mem _)⟩ from Subtype.ext hφm, σ_neg_one]
      refine ⟨1, (((galChar R i.φ * epsK R) φF : R.Kˣ) : R.K), ?_, ?_⟩
      · rw [one_conj, diagRep_mat, MonoidHom.mul_apply, hατ, heps, Units.val_mul, hβτ]
        simp
      · rw [one_conj, diagRep_mat, galChar_of_isFrobAt R i.ψ hp hcu hFrob,
          charN_eq_zero R i.φ hp hpv, mul_zero, add_zero]
  · -- `E_2 − t E_2(t ·)`: the character is trivial, which is excluded at an added prime
    exfalso
    rw [t.2.2.2, MulChar.one_apply_coe] at hψw0
    norm_num at hψw0

end ZInQ.Manuscript.RC.Ms2Constituents.Even
