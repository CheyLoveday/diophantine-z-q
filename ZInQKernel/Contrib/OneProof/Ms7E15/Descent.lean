import ZInQKernel.Contrib.OneProof.Ms7E14.CarayolGeom
import ZInQKernel.Contrib.OneProof.Ms7E15.RamLine
import ZInQKernel.Contrib.OneProof.Ms7E15.Frob
import ZInQKernel.Contrib.OneProof.Ms7E15.EmbedTop
import ZInQKernel.Contrib.OneProof.Ms7E15.NebenParity

/-!
# The descent `CarayolDescentWt2`, by the trace-field argument

`CarayolDescentWt2` (the isolated descent step of Carayol's Théorème (A) in weight two): a
continuous `σ : G_ℚ → GL₂(E_w)`, `E ⊇ K_f` a number field and `w ∣ λ`, satisfying the clauses of
`CarayolThmAJointDet` with values read along the completed inclusion `e : K_{f,λ} → E_w`, has a
realization over `K_{f,λ}` with the same clauses.

Proof (the classical trace-field argument; Ribet, LNM 601, Prop. 3.1 and its proof):

1. `e` is a closed embedding (`EmbedTop`), so `e(K_{f,λ})` is closed in `E_w`.
2. Traces: `tr σ(Frob_p) = e(a_p)` at `p ∤ Nℓ` and the arithmetic Frobenius elements are dense
   (the tree's Chebotarev density theorem), so every trace lies in `e(K_{f,λ})`.
3. Determinant at a complex conjugation `c`: `det σ(c)² = 1`; near `c` there are Frobenius
   elements at primes `p ≡ −1 (mod Nℓ²)` (`Frob.exists_frob_near`, `Frob.dvd_succ_of_frob_inv`),
   where `det σ = p χ(p) = p χ(−1) = p` (`NebenParity`: `χ(−1) = 1` in weight two), and
   `|p − 1|_w = |2|_w` there, so `det σ(c) ≠ 1`, i.e. `det σ(c) = −1` (`det_cc_eq_neg_one`).
4. `LinAlg.exists_descent` gives `ρ` over `K_{f,λ}` with the traces and determinants of `σ`,
   conjugate over `E_w` to `σ` (generic case) or the semisimplification `diag(a, d)` of `σ` in a
   triangular basis.
5. The determinant clauses transport by injectivity of `e`. The ramified-line clause descends by
   `RamLine.rl_descend_full` (generic case) or `RamLine.rl_descend_diag` (triangular case). The
   generic case needs one inertia element above `q` with `det ρ ≠ 1`; since `det = χ ∘ cycChar`
   on inertia and the `q`-part of `χ` is ramified, this follows from the surjectivity of the
   cyclotomic character from inertia above `q` onto the units `≡ 1 (mod N/q)`, the one input,
   stated exactly as `CycInertiaSurj` (classical: `ℚ(ζ_N)/ℚ(ζ_{N/q})` is totally ramified at
   `q` with inertia group `Gal(ℚ(ζ_N)/ℚ(ζ_{N/q}))` for `q ∥ N`; Washington, *Introduction to
   cyclotomic fields*, Prop. 2.3 and Thm. 2.6, with the surjection of inertia groups in the tower
   `ℚ̄ ⊇ ℚ(ζ_N)`; UNREAD).

`carayolDescentWt2_of_cycInertiaSurj : CycInertiaSurj → CarayolDescentWt2` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E15

open PkgI4 LadicCond HeckeRing.GL2 NumberField IsDedekindDomain Matrix IntermediateField
open ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenDensity.BridgeB
open ZInQ.Contrib.OneProof.Ms7E14

/-- **The inertia groups of the cyclotomic character** (input; classical, UNREAD): for `q ∥ N`
and a place `v` of `ℚ̄` above `q`, every unit `u` of `ℤ/N` with `u ≡ 1 (mod N/q)` is the value of
the mod-`N` cyclotomic character at an element of the inertia group of `v`. -/
def CycInertiaSurj : Prop :=
  ∀ (N : ℕ) [NeZero N] (q : ℕ), q.Prime → q ∣ N → ¬ q ^ 2 ∣ N →
    ∀ v : ValuationSubring Qbar, LiesOver v q →
      ∀ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / q)) = 1 →
        ∃ σ ∈ v.inertiaSubgroup ℚ, cycChar N ((σ : v.decompositionSubgroup ℚ) : GQ) = u

/-! ### The place-level ramified line in the abstract shape -/

/-- The inertia group of `v`, as a subset of `GQ`. -/
def inertiaSet (v : ValuationSubring Qbar) : Set GQ :=
  {g | ∃ h : g ∈ v.decompositionSubgroup ℚ,
    (⟨g, h⟩ : v.decompositionSubgroup ℚ) ∈ v.inertiaSubgroup ℚ}

/-- The arithmetic Frobenius elements at `v`. -/
def frobSet (v : ValuationSubring Qbar) (p : ℕ) : Set GQ := {g | IsArithFrob g v p}

theorem inertiaSet_subset (v : ValuationSubring Qbar) :
    inertiaSet v ⊆ (v.decompositionSubgroup ℚ : Set GQ) := by
  rintro g ⟨h, -⟩
  exact h

theorem frobSet_subset (v : ValuationSubring Qbar) (p : ℕ) :
    frobSet v p ⊆ (v.decompositionSubgroup ℚ : Set GQ) := fun _ h => h.1

theorem rl_of_ramLineAt {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) {p : ℕ} {a : K}
    (h : RamLineAt ρ p a) {v : ValuationSubring Qbar} (hv : LiesOver v p) :
    RL ρ (v.decompositionSubgroup ℚ) (inertiaSet v) (frobSet v p) a := by
  obtain ⟨b, μ₁, μ₂, hd, hi, hf⟩ := h v hv
  refine ⟨b, μ₁, μ₂, fun s hs => hd ⟨s, hs⟩, ?_, fun s hs => hf s hs⟩
  rintro s ⟨hs, hsI⟩
  exact hi ⟨s, hs⟩ hsI

theorem ramLineAt_of_rl {K : Type*} [Field K] (ρ : GQ →* GL (Fin 2) K) {p : ℕ} {a : K}
    (h : ∀ v : ValuationSubring Qbar, LiesOver v p →
      RL ρ (v.decompositionSubgroup ℚ) (inertiaSet v) (frobSet v p) a) :
    RamLineAt ρ p a := by
  intro v hv
  obtain ⟨b, μ₁, μ₂, hd, hi, hf⟩ := h v hv
  exact ⟨b, μ₁, μ₂, fun σ => hd σ σ.2, fun σ hσ => hi _ ⟨σ.2, hσ⟩, fun σ hσ => hf σ hσ⟩

/-! ### The determinant at a complex conjugation -/

/-- **`det σ(c) = −1`** (PROVED) for a continuous `σ` whose determinant at the Frobenius
elements at the primes `p ≡ −1 (mod M)` is `p`, when `M ∣ n` forces `|n| < |2|`. -/
theorem det_cc_eq_neg_one {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued F Γ₀] (σ : GQ →* GL (Fin 2) F) (hσ : Continuous σ) {c : GQ}
    (hc : IsComplexConj c) {M : ℕ} (hM : 0 < M) (h2 : (2 : F) ≠ 0)
    (hfrob : ∀ (p : ℕ) (v : ValuationSubring Qbar) (τ : GQ), p.Prime → ¬ p ∣ M → LiesOver v p →
      IsArithFrob τ v p → M ∣ p + 1 → (↑(σ τ) : Matrix (Fin 2) (Fin 2) F).det = (p : F))
    (hsmall : ∀ n : ℕ, M ∣ n → Valued.v (n : F) < Valued.v (2 : F)) :
    (↑(σ c) : Matrix (Fin 2) (Fin 2) F).det = -1 := by
  set d := (↑(σ c) : Matrix (Fin 2) (Fin 2) F).det with hd
  have hsq : d * d = 1 := by
    rw [hd, ← det_mul, ← Units.val_mul, ← map_mul, mul_self_of_isComplexConj hc, map_one,
      Units.val_one, det_one]
  suffices hne : d ≠ 1 by
    have : (d - 1) * (d + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination h
  intro hd1
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let O : Set GQ := (fun g => (↑(σ g) : Matrix (Fin 2) (Fin 2) F).det - 1) ⁻¹'
    {x | Valued.v.restrict x < Valued.v.restrict (2 : F)}
  have hO : IsOpen O := by
    apply (Valued.isOpen_ball F _).preimage
    exact ((Units.continuous_val.comp hσ).matrix_det).sub continuous_const
  have hcO : c ∈ O := by
    change Valued.v.restrict ((↑(σ c) : Matrix (Fin 2) (Fin 2) F).det - 1) <
      Valued.v.restrict (2 : F)
    rw [Valuation.restrict_lt_iff, ← hd, hd1, sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h2)
  obtain ⟨p, hp, hpS, v, τ, hv, hτ, hτO, hagree⟩ := exists_frob_near c O hO hcO M.primeFactors ℚ⟮ζ⟯
  have hpM : ¬ p ∣ M := fun h => hpS (Nat.mem_primeFactors.2 ⟨hp, h, hM.ne'⟩)
  have hτζ : τ ζ = ζ⁻¹ := by
    rw [hagree ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)]
    exact apply_root_of_isComplexConj hc hM.ne' hζ.pow_eq_one
  have hdvd := dvd_succ_of_frob_inv hp hv hτ hM hpM hζ hτζ
  have hdet := hfrob p v τ hp hpM hv hτ hdvd
  change Valued.v.restrict ((↑(σ τ) : Matrix (Fin 2) (Fin 2) F).det - 1) <
    Valued.v.restrict (2 : F) at hτO
  rw [Valuation.restrict_lt_iff, hdet] at hτO
  have e1 : (p : F) - 1 = -((2 : F) - ((p + 1 : ℕ) : F)) := by push_cast; ring
  rw [e1, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ (hsmall _ hdvd)] at hτO
  exact lt_irrefl _ hτO

/-! ### Valuations of integers in a completion -/

theorem valued_natCast {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (n : ℕ) :
    Valued.v ((n : v.adicCompletion K)) = v.intValuation (n : R) := by
  have h1 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := K) v (n : R)
  have h2 := HeightOneSpectrum.valuation_of_algebraMap (K := K) v (n : R)
  simp only [map_natCast] at h1 h2
  rw [h1, h2]

/-! ### The descent -/

/-- **`CarayolDescentWt2` from the inertia groups of the cyclotomic character** (PROVED). -/
theorem carayolDescentWt2_of_cycInertiaSurj (hCyc : CycInertiaSurj) : CarayolDescentWt2 := by
  intro N _ f _ ℓ hℓ lam hl E hNE hKE w hw σ hσc hdet hram hinert
  let _ : Algebra (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E :=
    (IntermediateField.inclusion hKE).toAlgebra
  have := hw
  set e := lam.adicCompletionExtension (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) E w
    with he_def
  have he : Topology.IsInducing e := isInducing_adicCompletionExtension _ E lam w
  have hcl : IsClosed (Set.range e) := isClosed_range_adicCompletionExtension _ E lam w
  -- integers in `E_w`
  have hℓw : ((ℓ : 𝓞 E) : 𝓞 E) ∈ w.asIdeal := by
    have h1 : (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) ∈
        w.asIdeal.under (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) := by
      rw [← Ideal.over_def w.asIdeal lam.asIdeal]; exact hl
    have h2 := Ideal.mem_comap.1 h1
    rwa [map_natCast] at h2
  have hv2ne : Valued.v (2 : w.adicCompletion E) ≠ 0 := by
    have := valued_natCast (K := E) w 2
    simp only [Nat.cast_ofNat] at this
    rw [this]
    exact HeightOneSpectrum.intValuation_ne_zero _ _ two_ne_zero
  have h2 : (2 : w.adicCompletion E) ≠ 0 := fun h => hv2ne (by rw [h, map_zero])
  have hvℓ : Valued.v (ℓ : w.adicCompletion E) < 1 := by
    rw [valued_natCast]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).2 hℓw
  have hvℓ2 : Valued.v (ℓ : w.adicCompletion E) ^ 2 < Valued.v (2 : w.adicCompletion E) := by
    by_cases h2ℓ : ℓ = 2
    · subst h2ℓ
      have h0 : 0 < Valued.v (2 : w.adicCompletion E) := zero_lt_iff.2 hv2ne
      have hv : Valued.v ((2 : ℕ) : w.adicCompletion E) = Valued.v (2 : w.adicCompletion E) := by
        norm_num
      rw [hv] at hvℓ ⊢
      rw [sq]
      exact mul_lt_of_lt_one_left h0 hvℓ
    · have hnot : ((2 : ℕ) : 𝓞 E) ∉ w.asIdeal := by
        intro h2w
        have hcop : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ.out).2 (Ne.symm h2ℓ)
        have hb := Nat.gcd_eq_gcd_ab 2 ℓ
        rw [hcop, Nat.cast_one] at hb
        have h1 : ((1 : ℤ) : 𝓞 E) ∈ w.asIdeal := by
          rw [hb]; push_cast
          exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ (by exact_mod_cast h2w))
            (w.asIdeal.mul_mem_right _ hℓw)
        rw [Int.cast_one] at h1
        exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      have hv2 : Valued.v (2 : w.adicCompletion E) = 1 := by
        have := valued_natCast (K := E) w 2
        simp only [Nat.cast_ofNat] at this
        rw [this]
        refine le_antisymm (HeightOneSpectrum.intValuation_le_one _ _) ?_
        by_contra hlt
        exact hnot (by
          have := (HeightOneSpectrum.intValuation_lt_one_iff_mem w (2 : 𝓞 E)).1 (not_le.1 hlt)
          exact_mod_cast this)
      rw [hv2]
      exact pow_lt_one₀ zero_le hvℓ two_ne_zero
  have hsmall : ∀ n : ℕ, N * ℓ ^ 2 ∣ n →
      Valued.v (n : w.adicCompletion E) < Valued.v (2 : w.adicCompletion E) := by
    rintro n ⟨k, rfl⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_pow]
    refine lt_of_le_of_lt ?_ hvℓ2
    have hN : Valued.v (N : w.adicCompletion E) ≤ 1 := by
      rw [valued_natCast]; exact HeightOneSpectrum.intValuation_le_one _ _
    have hk : Valued.v (k : w.adicCompletion E) ≤ 1 := by
      rw [valued_natCast]; exact HeightOneSpectrum.intValuation_le_one _ _
    calc Valued.v (N : w.adicCompletion E) * Valued.v (ℓ : w.adicCompletion E) ^ 2 *
          Valued.v (k : w.adicCompletion E)
        ≤ 1 * Valued.v (ℓ : w.adicCompletion E) ^ 2 * 1 := by gcongr
      _ = Valued.v (ℓ : w.adicCompletion E) ^ 2 := by rw [one_mul, mul_one]
  -- primes outside `Nℓ`
  have hgood : ∀ p : ℕ, p.Prime → p ∉ (N * ℓ).primeFactors → p.Coprime N ∧ ¬ p ∣ ℓ := by
    intro p hp hpS
    have hNℓ : N * ℓ ≠ 0 := mul_ne_zero (NeZero.ne N) hℓ.out.ne_zero
    have hnd : ¬ p ∣ N * ℓ := fun h => hpS (Nat.mem_primeFactors.2 ⟨hp, h, hNℓ⟩)
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hnd (h.mul_right ℓ)),
      fun h => hnd (h.mul_left N)⟩
  -- traces
  have htr : ∀ g, (↑(σ g) : Matrix (Fin 2) (Fin 2) (w.adicCompletion E)).trace ∈ Set.range e := by
    intro g
    refine eq_univ_of_closed_frob {g | (↑(σ g) : Matrix (Fin 2) (Fin 2)
      (w.adicCompletion E)).trace ∈ Set.range e}
      (hcl.preimage (Units.continuous_val.comp hσc).matrix_trace) (N * ℓ).primeFactors ?_ g
    intro p v τ hp hpS hv hτ
    obtain ⟨hpN, hpℓ⟩ := hgood p hp hpS
    obtain ⟨-, hF⟩ := hdet p hp hpN hpℓ
    obtain ⟨htr1, -⟩ := hF v τ hv hτ
    exact ⟨_, htr1.symm⟩
  -- the determinant at a complex conjugation
  obtain ⟨c, hc⟩ := ZInQ.LeafPush2.exists_isComplexConj
  have hM : 0 < N * ℓ ^ 2 := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne N)
    (pow_ne_zero 2 hℓ.out.ne_zero))
  have hcd : (↑(σ c) : Matrix (Fin 2) (Fin 2) (w.adicCompletion E)).det = -1 := by
    refine det_cc_eq_neg_one σ hσc hc hM h2 ?_ hsmall
    intro p v τ hp hpM hv hτ hdvd
    have hpN : p.Coprime N :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hpM (h.mul_right _))
    have hpℓ : ¬ p ∣ ℓ := fun h => hpM ((h.pow two_ne_zero).mul_left N)
    obtain ⟨-, hF⟩ := hdet p hp hpN hpℓ
    obtain ⟨-, c', hc1, hc2⟩ := hF v τ hv hτ
    have hu : ZMod.unitOfCoprime p hpN = -1 := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one, eq_neg_iff_add_eq_zero]
      have : ((p + 1 : ℕ) : ZMod N) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 ((Dvd.intro _ rfl).trans hdvd)
      exact_mod_cast this
    rw [hu, newform_two_chi_neg_one f, Units.val_one, mul_one] at hc1
    have hc' : c' = (p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) := by
      apply Subtype.ext
      rw [hc1]
      simp
    rw [hc2, hc', map_natCast, map_natCast]
  -- the descent
  obtain ⟨ρ, hρc, htrρ, hdetρ, hunr, hcase⟩ := exists_descent e he h2 σ hσc htr c
    (mul_self_of_isComplexConj hc) hcd
  refine ⟨ρ, hρc, ?_, ?_, ?_⟩
  · -- the determinant clause
    intro p hp hpN hpℓ
    obtain ⟨hI1, hF⟩ := hdet p hp hpN hpℓ
    refine ⟨fun v hv s hs => hunr _ (hI1 v hv s hs), fun v s hv hs => ?_⟩
    obtain ⟨htr1, c', hc1, hc2⟩ := hF v s hv hs
    exact ⟨e.injective (by rw [htrρ, htr1]), c', hc1, e.injective (by rw [hdetρ, hc2])⟩
  · -- the ramified-line clause
    intro p hp hpℓ hpN hp2 hu
    have hσRL := hram p hp hpℓ hpN hp2 hu
    apply ramLineAt_of_rl
    intro v hv
    have h1 := rl_of_ramLineAt σ hσRL hv
    rcases hcase with ⟨R, hR⟩ | ⟨α, δ, hαδ⟩
    · have h2' := rl_conj σ ((Matrix.GeneralLinearGroup.map e).comp ρ) R (fun g => hR g) h1
      obtain ⟨u, hu1, hu2⟩ := hu
      obtain ⟨s, hs, hsu⟩ := hCyc N p hp hpN hp2 v hv u hu1
      refine rl_descend_full e ρ (inertiaSet_subset v) h2' _ ⟨(s : v.decompositionSubgroup ℚ).2,
        hs⟩ ?_
      intro hd1
      obtain ⟨c', hc1, hc2⟩ := hinert p hp hpℓ v hv s hs
      have h3 : e (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) c') = e 1 := by
        rw [← hc2, ← hdetρ, hd1]
      have h4 : c' = 1 := (algebraMap _ _).injective (by rw [e.injective h3, map_one])
      apply hu2
      apply Units.ext
      rw [← hsu, ← hc1, h4]
      rfl
    · exact rl_descend_diag e σ ρ α δ hαδ htrρ hdetρ (inertiaSet_subset v) (frobSet_subset v p)
        h1
  · -- the determinant on inertia
    intro p hp hpℓ v hv s hs
    obtain ⟨c', hc1, hc2⟩ := hinert p hp hpℓ v hv s hs
    exact ⟨c', hc1, e.injective (by rw [hdetρ, hc2])⟩

end ZInQ.Contrib.OneProof.Ms7E15
