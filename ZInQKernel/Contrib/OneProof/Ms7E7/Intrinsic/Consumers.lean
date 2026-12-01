import ZInQKernel.Contrib.OneProof.Ms3OddAppF.F5

/-!
# (3.4), (F.4) and (F.5) on the intrinsic odd filter, over any partition predicate

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum` (tex 10151–10188) and the
order of choices of Theorem 5.3 (tex 2584–2603: the final companion `k` is fixed after the odd
minimum, and "the intrinsic odd symbol continues to omit the primes of `k`").

The intrinsic datum `Ms3OddAppF.intrinsicData W Su` changes the support and the prepared filter
of `W` and keeps its partition predicate. At the final datum that predicate is the contraction
certificate of the even source table on the final support, which contains the primes of the
final companion `k`; the manuscript's partitionability in (F.3) is that of the even sources
prepared at the fixed support, before `k` is chosen (Proposition `ex:app-rough-companion`,
tex 10055–10147).

Here the datum carries an arbitrary partition predicate `Pt`:

* `intrinsicDataP W Su Pt` (definition): `W` with support `Su`, prepared filter
  `positivePrepared Su` and partition predicate `Pt`; `intrinsicDataP_self` (PROVED): at
  `Pt = W.Partitionable` it is `intrinsicData W Su`;
* `companion_of_intrinsicP`, `gz34_intrinsicP`, `f4_intrinsicP`, `f5_boundP` (PROVED): the
  proofs of `Ms3OddAppF.companion_of_intrinsic`, `gz34_intrinsic`, `f4_intrinsic`, `f5_bound`,
  which never read the partition conjunct of a rough companion except to pass it to (3.5).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData vis_lam f5_of_vis_F4
  prepared_of_positivePrepared cGen f5Const)

/-! ## The intrinsic datum with a partition predicate -/

/-- **The datum `W` with support `Su`, prepared filter `positivePrepared Su` and partition
predicate `Pt`** (definition). Every other field (`L_*`, `j_gen`, `j_rc`, `h_*`, the stages) is
that of `W`. -/
def intrinsicDataP {ℓ : ℕ} (W : WData ℓ) (Su : Finset ℕ) (Pt : ℤ → Prop) : WData ℓ :=
  { W with S := Su, prepared := positivePrepared Su, Partitionable := Pt }

section Intrinsic

variable {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ} {Pt : ℤ → Prop}

theorem intrinsicDataP_prepared : (intrinsicDataP W Su Pt).prepared = positivePrepared Su := rfl
theorem intrinsicDataP_S : (intrinsicDataP W Su Pt).S = Su := rfl
theorem intrinsicDataP_jgen : (intrinsicDataP W Su Pt).jgen = W.jgen := rfl
theorem intrinsicDataP_jrc : (intrinsicDataP W Su Pt).jrc = W.jrc := rfl
theorem intrinsicDataP_Lstar : (intrinsicDataP W Su Pt).Lstar = W.Lstar := rfl
theorem intrinsicDataP_hstar : (intrinsicDataP W Su Pt).hstar = W.hstar := rfl
theorem intrinsicDataP_partitionable : (intrinsicDataP W Su Pt).Partitionable = Pt := rfl

/-- At the partition predicate of `W` the datum is `intrinsicData W Su` (PROVED, by
definition). -/
theorem intrinsicDataP_self : intrinsicDataP W Su W.Partitionable = intrinsicData W Su := rfl

/-- **A rough companion of the intrinsic filter is a companion in the genus sense** (PROVED; the
proof of `Ms3OddAppF.companion_of_intrinsic`, which does not read the partition conjunct). -/
theorem companion_of_intrinsicP (I : GenusOddInstance W)
    (hRN : Nonvanishing.FromRC8.RootNumberExists)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hL : LstarTarget W.toRCData) {h k' : ℤ} (hpos : 0 < h)
    (hk : (intrinsicDataP W Su Pt).IsRoughCompanion h k') :
    Companion (Ecurve ℓ) I.Lat W.hstar h k' := by
  have := I.hE
  obtain ⟨hk0, hk8, hkF, hloc, hX, -, hcn⟩ := hk
  have hsf : Squarefree k' := by
    obtain ⟨-, h1 | ⟨m, hm, -, -⟩⟩ := hkF
    · exact h1.2
    · exfalso
      omega
  have hneg : h * k' < 0 := mul_neg_of_pos_of_neg hpos hk0
  have hLk : W.Lstar (h * k') ≠ 0 := (hL _ hneg.ne).mpr hcn
  have hsc := lstarScaled_of_instance hRN I
  obtain ⟨q, hq0, hq⟩ := I.hElkikMD
  have hΩ0 : omegaMinus I.Lat ≠ 0 :=
    omegaMinus_ne_zero_of (E := Ecurve ℓ) (a := W.hstar) (by rw [← hq]; exact_mod_cast hq0)
  obtain ⟨Ω', -, hrel⟩ := hsc
  have hLv : Lval (qtwist (Ecurve ℓ) (((h * k' : ℤ)) : ℚ)) ≠ 0 := by
    intro h0
    apply hLk
    have := hrel (h * k') hneg
    rw [h0, mul_zero, zero_div] at this
    exact_mod_cast this
  have hLC : Lstar (Ecurve ℓ) I.Lat (h * k') ≠ 0 := Lstar_ne_zero_of hΩ0 hneg.ne hLv
  have hh0 : W.hstar ≠ 0 := I.hgp.1.ne
  refine ⟨hk0, by omega, hsf, fun p hp' hpd => ?_,
    OddStagedLeaf.isCoprime_of_primeFactors_subset hh0 (subset_refl _) hX, hLC⟩
  have hpd' : (p : ℤ) ∣ ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) * h := by
    exact_mod_cast hpd
  have hmem : p ∈ Su ∪ h.natAbs.primeFactors := by
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp')).dvd_mul.mp hpd' with h1 | h1
    · exact Finset.mem_union_left _ (hlevel p hp' (Int.natCast_dvd_natCast.mp h1))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp', Int.natCast_dvd.mp h1, Int.natAbs_ne_zero.mpr hpos.ne'⟩)
  obtain ⟨hsq, hnd⟩ := hloc p hmem
  exact OddStagedLeaf.squareAt_of_isSquareAt hp' hnd hsq

/-- **(3.4) at every rough companion of the intrinsic filter, `C_per = 0`** (PROVED; the proof
of `Ms3OddAppF.gz34_intrinsic`; tex 2427–2440). -/
theorem gz34_intrinsicP (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTarget W.toRCData) :
    Gz34CompAt (intrinsicDataP W Su Pt) 0 := by
  have := I.hE
  have hsc := lstarScaled_of_instance hRN I
  obtain ⟨q, -, hq⟩ := I.hElkikMD
  have hall := gzEveryCompanion_of_scaled_artin P hArtin (E := Ecurve ℓ) rfl rfl I.hf
    I.hLat I.hNC I.hκ I.hgp ⟨q, hq⟩ I.selG I.selR I.hselG I.hselR hsc
  intro h k' hp hz hk
  have hP : Prepared (Ecurve ℓ) W.hstar h :=
    prepared_of_positivePrepared I.hgp.1.ne hlevel hh hp
  obtain ⟨ε, hε, heq⟩ := hall h k' hP hz (companion_of_intrinsicP I hRN hlevel hL hP.1 hk)
  refine ⟨ε, hε, ?_⟩
  show 2 * W.jrc h k' - 2 * W.jgen h = _
  rw [I.hjg, I.hjr]
  exact heq

/-- **(F.4) on the intrinsic filter** (PROVED; the proof of `Ms3OddAppF.f4_intrinsic`): from
(F.3) and (3.5) on the intrinsic datum with partition predicate `Pt` and the proved (3.4). -/
theorem f4_intrinsicP (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTarget W.toRCData)
    {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicDataP W Su Pt) A CE)
    (h35 : Eq35At (intrinsicDataP W Su Pt) A CR) :
    ∀ d, positivePrepared Su d → AnalyticRank (Etw ℓ d) 1 →
      2 * (AppGEndpoints.omega d : ℤ) + (shaLength (Etw ℓ d) : ℤ) - cGen W A CR CE ≤
        2 * W.jgen d := fun d hd hz =>
  AppGEndpoints.genusLowerF4_proof (intrinsicDataP W Su Pt).prepared
    (fun h => AnalyticRank (Etw ℓ h) 1) (intrinsicDataP W Su Pt).IsRoughCompanion W.Lstar W.jgen
    W.jrc (fun h => shaLength (Etw ℓ h)) W.hstar A CR CE 0
    (fun h hp hz => by
      obtain ⟨k', hk, hω, hL', hv⟩ := h33 h hp hz
      exact ⟨k', hk, hω, hL', by simpa [sFun, omega_eq_appG, intrinsicDataP_Lstar] using hv⟩)
    (gz34_intrinsicP P hArtin hRN I hlevel hh hL)
    (fun h k' hp hz hk hω => by
      simpa [sFun, omega_eq_appG, intrinsicDataP_jrc] using h35 h k' hp hz hk hω)
    d hd hz

end Intrinsic

/-! ## (F.5) at the bound data -/

section Bound

variable {ℓ : ℕ} {W₀ : WData ℓ} (I : GenusOddInstance W₀) {L : ℕ} (s : StageKummer.Setup I L)
  (N : ℕ)

/-- **(F.5) at the bound data on every odd filter inside `positivePrepared Su`** (PROVED; the
proof of `Ms3OddAppF.f5_bound`, tex 10180–10188), from (F.3) and (3.5) on the intrinsic datum
with partition predicate `Pt`. -/
theorem f5_boundP (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (hTS : Nonvanishing.BFHTwistSign)
    (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W₀.hstar L)
    {Su : Finset ℕ} (hbase : S0 ℓ ⊆ Su)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W₀.hstar.natAbs.primeFactors ⊆ Su) (hLt : LstarTarget W₀.toRCData)
    {Pt : ℤ → Prop} {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicDataP W₀ Su Pt) A CE)
    (h35 : Eq35At (intrinsicDataP W₀ Su Pt) A CR)
    (odd : ℕ → ℤ → Prop) (hodd : ∀ j n, odd j n → positivePrepared Su n) :
    ∀ j (n : ℤ), odd j n →
      AppGEndpoints.QLe
        (min ((boundData s N).Mθ j : ℚ) (AppGEndpoints.omega n - f5Const W₀ A CR CE))
        (vZ ((boundData s N).aθ j n)) := by
  have := I.hE
  intro j n hn
  have hF4 := f4_intrinsicP P hArtin hRN I hlevel hh hLt h33 h35
  exact f5_of_vis_F4 (odd j) (fun d => AnalyticRank (Etw ℓ d) 1) W₀.jgen
    (fun d => shaLength (Etw ℓ d)) (fun d => vZ ((boundData s N).aθ j d)) (W₀.Mθ j)
    (cGen W₀ A CR CE)
    (fun d hd hlt => by
      have hpp := hodd j d hd
      have hP : Prepared (Ecurve ℓ) W₀.hstar d :=
        prepared_of_positivePrepared I.hgp.1.ne hlevel hh hpp
      have hsign : RootNumber (qtwist (Ecurve ℓ) d) (-1) :=
        OddStagedLeaf.rootNumber_Etw_of_positivePrepared hTS P.bcdt hℓ hw hbase hpp
      have hv := vis_lam P hArtin I.hf I.hLat I.hNC I.hκ I.hgp W₀.Mθ I.selG s.ev hL hP hsign j
        ((Odd.c0 : ℤ) * 2 ^ N.primeFactors.card) (by simpa [boundData_aθ, mul_assoc] using hlt)
      refine ⟨hv.1, ?_⟩
      rw [I.hjg]
      simpa [boundData_aθ, mul_assoc] using hv.2)
    (fun d hd hz => hF4 d (hodd j d hd) hz) n hn

end Bound

end ZInQ.Contrib.OneProof.Ms7E7
