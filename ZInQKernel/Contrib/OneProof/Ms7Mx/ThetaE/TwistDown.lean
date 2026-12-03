import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Row
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Detector
import ZInQKernel.Contrib.OneProof.K16EllDet
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Curve
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.TwistedFE
import ZInQKernel.Contrib.OneProof.RC.TwistDictionary.Dictionary
import ZInQKernel.Contrib.CloudB3RC53.Hasse.Final
import ZInQKernel.Contrib.OneProof.GenusData.FinalK
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.GenusData_Leaves

/-!
# The witness discriminant at `E_ℓ` from BFH clause (i) at sign `+1`

The odd leaf needs, for an admissible `ℓ` (root number `−1`) and a finite set `S ⊇ S₀(ℓ)` of
primes, a fundamental discriminant `D > 0`, split at every prime of `S`, with
`ord_{s=1} L(E_ℓ^{(D)}, s) = 1` (tex 8246–8306, BFH clause (i) at `ε = −1`). This file obtains it
from the row `BFHSimpleZeroW2Plus` (clause (i) at `ε = +1`) by a quadratic twist:

1. `d₀ = −q`, `q` a prime above `max S` with `−q` a unit square at every prime of `S`
   (`GenusData.exists_finalK_gt`, Dirichlet's theorem);
2. `E' = E_ℓ^{(d₀)}` is modular (`OddModular.qtwist`) of root number `sgn(d₀) · (−1) = +1`
   (`BFHTwistSign`, every bad prime of `E_ℓ` split in `ℚ(√d₀)`);
3. the row at the newform of `E'` and `S ∪ {q}` gives `D' < 0` with
   `ord_{s=1} L(E'^{(D')}, s) = 1` (`simpleZero_of_signPlus`);
4. `D = D'd₀ > 0` is fundamental, split at `S`, and `E'^{(D')} = E_ℓ^{(D)}`
   (`Nonvanishing.qtwist_qtwist`).

It also records that `ℓ·D` is again admissible with `E_{ℓD} = E_ℓ^{(D)}`, so Appendix E's 2-adic
open image at `E_{ℓD}` is the one the detector reads at `E_ℓ^{(D)}`
(`serreOpenImage2_twist`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open scoped WeierstrassCurve
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Wiring

/- Appendix E states its 2-adic open-image row with this instance; the statements below that
mention `SerreOpenImage2 (Ecurve ℓ)` use it too, so they are App E's statement verbatim. -/
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-! ## Clause (i) at sign `+1` for a modular curve -/

/-- **BFH clause (i) at sign `+1`, for a curve** (PROVED from the row): a modular elliptic curve
`A` of root number `+1` and a finite set `S` of primes containing its bad primes have a
fundamental `D < 0`, split at every prime of `S`, with `ord_{s=1} L(A^{(D)}, s) = 1`. -/
theorem simpleZero_of_signPlus (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {A : WeierstrassCurve ℚ}
    (hA : A.IsElliptic) (hmod : ZInQ.Manuscript.PoleS12.IsModular A) (hw : RootNumber A 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hbad : ∀ p : ℕ, p.Prime → ¬ GoodAt A p → p ∈ S) :
    ∃ D : ℤ, IsFundamentalDiscriminant D ∧ D < 0 ∧ (∀ p ∈ S, SplitsIn D p) ∧
      AnalyticRank (qtwist A D) 1 := by
  obtain ⟨N, hN⟩ := hw
  obtain ⟨M, _, f, hf⟩ := hM.newformAt hA hmod
  obtain ⟨hNM, hsgn⟩ := PrintsAnalytic.eq_level_and_sign_of_rootNumberAt hf hN
  have hSM : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ S := fun p hp hpM =>
    hbad p hp (GlueSweep.Ana.levelSupport_of_modularNewformNB hM A hA hmod N 1 hN p hp
      (hNM ▸ hpM))
  obtain ⟨D, hfund, hneg, hk, F, hF, hord⟩ :=
    hrow M f hf.1 (by rw [← hsgn]; simp) S hS hSM
  have hcop : IsCoprime D (M : ℤ) :=
    PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one fun p hp hpM => hk p (hSM p hp hpM)
  have hcont := PrintsAnalytic.isLContinuation_qtwist TwistDictionary.twistDictionary
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hf hfund hcop hF
  refine ⟨D, hfund, hneg, fun p hp => FromRC8.splitsIn_of_kronecker hfund (hS p hp) (hk p hp), ?_⟩
  have hc : ((2 : ℤ) : ℂ) / 2 = 1 := by norm_num
  rw [hc] at hord
  exact ⟨F, hcont.1, hcont.2, by rw [Nat.cast_one]; exact hord⟩

/-! ## The twist identities -/

/-- `E_ℓ^{(D)}` is the curve of parameter `ℓD`. -/
theorem qtwist_ecurve_eq_curve (ℓ : ℕ) (D : ℤ) :
    qtwist (Ecurve ℓ) (D : ℚ) = ZInQ.Manuscript.curve (((ℓ : ℤ) * D : ℤ) : ℚ) := by
  ext <;> simp [qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

/-- `E_{ℓ·|D|} = E_ℓ^{(D)}` for `D > 0`. -/
theorem ecurve_mul_eq_qtwist (ℓ : ℕ) {D : ℤ} (hD : 0 < D) :
    Ecurve (ℓ * D.natAbs) = qtwist (Ecurve ℓ) (D : ℚ) := by
  rw [qtwist_ecurve_eq_curve]
  have h : (((ℓ * D.natAbs : ℕ) : ℤ) : ℚ) = (((ℓ : ℤ) * D : ℤ) : ℚ) := by
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hD.le]
  change ZInQ.Manuscript.curve ((ℓ * D.natAbs : ℕ) : ℚ) = _
  rw [← h]
  rfl

/-- **`ℓ·|D|` is admissible** when `D > 0` is fundamental and split at every prime of `S₀(ℓ)`:
`D ≡ 1 (mod 8)`, `D ≡ 1 (mod 3)` and `gcd(D, ℓ) = 1`. -/
theorem adm_mul_of_splits {ℓ : ℕ} (hadm : Adm ℓ) {D : ℤ} (hD : 0 < D)
    (hfund : IsFundamentalDiscriminant D) (hsplit : ∀ p ∈ S0 ℓ, SplitsIn D p) :
    Adm (ℓ * D.natAbs) := by
  obtain ⟨hℓ, hsfℓ, h12⟩ := hadm
  have h8 : D % 8 = 1 := (hsplit 2 (by simp [S0])).two
  have hs3 := (hsplit 3 (by simp [S0])).2 (by decide)
  have h3 : D % 3 = 1 := by
    obtain ⟨r, hr⟩ := hs3.2
    have hne : ((D : ZMod 3)) ≠ 0 := fun h0 =>
      hs3.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd D 3).mp h0)
    have h1 : ((D : ZMod 3)) = 1 :=
      (by decide : ∀ x r : ZMod 3, x = r * r → x ≠ 0 → x = 1) _ r hr hne
    have := (ZMod.intCast_eq_intCast_iff' D 1 3).mp (by simpa using h1)
    simpa using this
  have hsfD : Squarefree D := (hfund.squarefree_of_odd (Int.odd_iff.mpr (by omega))).1
  have hnat : ((D.natAbs : ℕ) : ℤ) = D := Int.natAbs_of_nonneg hD.le
  have h24 : D.natAbs % 24 = 1 := by omega
  refine ⟨Nat.mul_pos hℓ (Int.natAbs_pos.mpr hD.ne'), ?_, ?_⟩
  · refine Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_of_dvd fun p hp hpℓ hpD => ?_, hsfℓ,
      Int.squarefree_natAbs.mpr hsfD⟩
    have hpS : p ∈ S0 ℓ := by
      simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
      exact Or.inr (Or.inr ⟨hp, hpℓ, hℓ.ne'⟩)
    exact SplitsIn.not_dvd hp (hsplit p hpS) (Int.natCast_dvd.mpr hpD)
  · rw [Nat.mul_mod, h12, show D.natAbs % 12 = 1 by omega]

/-- **Appendix E's 2-adic open image at `E_ℓ^{(D)}`**, from its statement at the admissible
`ℓ·|D|` (`ecurve_mul_eq_qtwist`). -/
theorem serreOpenImage2_twist
    (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    {ℓ : ℕ} (hadm : Adm ℓ) {D : ℤ} (hD : 0 < D) (hfund : IsFundamentalDiscriminant D)
    (hsplit : ∀ p ∈ S0 ℓ, SplitsIn D p) [(qtwist (Ecurve ℓ) (D : ℚ)).IsElliptic] :
    ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (qtwist (Ecurve ℓ) (D : ℚ)) := by
  have hadm' := adm_mul_of_splits hadm hD hfund hsplit
  have : NeZero (ℓ * D.natAbs) := ⟨hadm'.1.ne'⟩
  have h := hSerre (ℓ * D.natAbs) hadm'
  have heq := ecurve_mul_eq_qtwist ℓ hD
  have key : ∀ {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic], E = E' →
      ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E →
        ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E' := by
    intro E E' _ _ h hS
    subst h
    exact hS
  exact key heq h

/-! ## The witness discriminant at `E_ℓ` -/

/-- **The witness discriminant at `E_ℓ`** (PROVED from the row and the narrowed leaves): for an
admissible `ℓ` of root number `−1` and a finite set `S ⊇ S₀(ℓ)` of primes, a fundamental
`D > 0`, split at every prime of `S`, with `ord_{s=1} L(E_ℓ^{(D)}, s) = 1`. -/
theorem simpleZero_Ecurve (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
    (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesNB) {ℓ : ℕ} (hadm : Adm ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hbase : S0 ℓ ⊆ S) :
    ∃ D : ℤ, IsFundamentalDiscriminant D ∧ 0 < D ∧ (∀ p ∈ S, SplitsIn D p) ∧
      AnalyticRank (qtwist (Ecurve ℓ) D) 1 := by
  have hM := Lv.modularNewform
  have hℓ : 0 < ℓ := hadm.1
  have hℓodd : Odd ℓ := Nat.odd_iff.mpr (by have := hadm.2.2; omega)
  have eE : (Ecurve ℓ).IsElliptic := curve_nat_isElliptic hℓ
  have hS2 : 2 ∈ S := hbase (by simp [S0])
  have hS3 : 3 ∈ S := hbase (by simp [S0])
  -- 1. `d₀ = −q`
  have hNpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
  obtain ⟨d₀, ⟨hneg0, hsf0, h40, hsq0, -⟩, -, hprime⟩ :=
    GenusData.exists_finalK_gt hNpos one_ne_zero 0
  have hsplit0 : ∀ p ∈ S, SplitsIn d₀ p := fun p hp => by
    have hu := hsq0 p (hS p hp) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) 2)
    exact ⟨hu.2.1, fun hp2 => ⟨hu.1, hu.2.2 hp2⟩⟩
  have hbad : ∀ r : ℕ, r.Prime → ¬ GoodAt (Ecurve ℓ) r → r ∈ S := by
    intro r hr hn
    exact bad_curve_mem (m := (ℓ : ℤ)) hS2 hS3
      (fun v hv hd => hbase (by
        simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
        exact Or.inr (Or.inr ⟨hv, by exact_mod_cast hd, hℓ.ne'⟩)))
      r hr (by simpa [Ecurve] using hn)
  have hfund0 : IsFundamentalDiscriminant d₀ := ⟨by omega, Or.inl ⟨h40, hsf0⟩⟩
  -- 2. `E' = E_ℓ^{(d₀)}`, modular of root number `+1`
  have hTS : BFHTwistSign := FromRC8.bfhTwistSign_of_curveNB
    (TwistDictionary.twistedRootNumberCurve_of_printNB
      PrintsAnalytic.twistedFunctionalEquation_proved hM
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewformNB hM)
  have hw' : RootNumber (qtwist (Ecurve ℓ) d₀) 1 := by
    have h := hTS (Ecurve ℓ) eE (Lv.P.oddModular.adm hadm) (-1) hw d₀ hfund0
      (fun p hp hn => hsplit0 p (hbad p hp hn))
    rwa [Int.sign_eq_neg_one_of_neg hneg0, show (-1 : ℤ) * -1 = 1 by norm_num] at h
  have hd0Q : (d₀ : ℚ) ≠ 0 := by exact_mod_cast hneg0.ne
  have eE' : (qtwist (Ecurve ℓ) d₀).IsElliptic := qtwist_isElliptic eE hd0Q
  have hmod' := Lv.P.oddModular.qtwist hℓodd hneg0.ne (Int.odd_iff.mpr (by omega))
  -- 3. the row at `E'` and `S ∪ {q}`
  set q := d₀.natAbs with hq_def
  have hqd : (q : ℤ) = -d₀ := Int.ofNat_natAbs_of_nonpos hneg0.le
  have hS' : ∀ p ∈ insert q S, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hprime
    · exact hS p hp
  have hbad' : ∀ r : ℕ, r.Prime → ¬ GoodAt (qtwist (Ecurve ℓ) d₀) r → r ∈ insert q S := by
    intro r hr hn
    rw [qtwist_ecurve_eq_curve] at hn
    refine bad_curve_mem (m := (ℓ : ℤ) * d₀) (Finset.mem_insert_of_mem hS2)
      (Finset.mem_insert_of_mem hS3) (fun v hv hd => ?_) r hr hn
    rcases (Nat.prime_iff_prime_int.mp hv).dvd_or_dvd hd with h | h
    · exact Finset.mem_insert_of_mem (hbase (by
        simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
        exact Or.inr (Or.inr ⟨hv, by exact_mod_cast h, hℓ.ne'⟩)))
    · have hvq : v ∣ q := by
        have : (v : ℤ) ∣ (q : ℤ) := by rw [hqd]; exact (Int.dvd_neg).mpr h
        exact_mod_cast this
      rw [(Nat.prime_dvd_prime_iff_eq hv hprime).mp hvq]
      exact Finset.mem_insert_self _ _
  obtain ⟨D', hfund', hneg', hsplit', hAR'⟩ :=
    simpleZero_of_signPlus hrow hM eE' hmod' hw' (insert q S) hS' hbad'
  -- 4. `D = D'd₀`
  have hD'8 : D' % 8 = 1 := (hsplit' 2 (Finset.mem_insert_of_mem hS2)).two
  have hd08 : d₀ % 8 = 1 := (hsplit0 2 hS2).two
  have hqD' : ¬ (q : ℤ) ∣ D' := SplitsIn.not_dvd hprime (hsplit' q (Finset.mem_insert_self _ _))
  have hD8 : (D' * d₀) % 8 = 1 := by rw [Int.mul_emod, hD'8, hd08]; rfl
  have hsfD' : Squarefree D' := (hfund'.squarefree_of_odd (Int.odd_iff.mpr (by omega))).1
  have hcop : IsCoprime D' d₀ := by
    have h := (Irreducible.coprime_iff_not_dvd
      (Nat.prime_iff_prime_int.mp hprime).irreducible).mpr hqD'
    rw [hqd] at h
    exact (IsCoprime.neg_left_iff _ _).mp h |>.symm
  refine ⟨D' * d₀, ⟨fun h1 => ?_, Or.inl ⟨by omega,
      squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hsfD', hsf0⟩⟩⟩,
    mul_pos_of_neg_of_neg hneg' hneg0, fun p hp => ?_, ?_⟩
  · have h1' : d₀.natAbs ∣ 1 := by
      rw [← Int.natAbs_one, ← h1]
      exact Int.natAbs_dvd_natAbs.mpr (dvd_mul_left _ _)
    exact hprime.one_lt.ne' (Nat.dvd_one.mp h1')
  · have hs1 := hsplit' p (Finset.mem_insert_of_mem hp)
    have hs2 := hsplit0 p hp
    refine ⟨fun _ => hD8, fun hp2 => ⟨fun hd => ?_, ?_⟩⟩
    · rcases (Nat.prime_iff_prime_int.mp (hS p hp)).dvd_or_dvd hd with h | h
      · exact (hs1.2 hp2).1 h
      · exact (hs2.2 hp2).1 h
    · push_cast
      exact (hs1.2 hp2).2.mul (hs2.2 hp2).2
  · have h := hAR'
    rwa [qtwist_qtwist, ← Int.cast_mul] at h

end ZInQ.Manuscript.RC.ThetaE
