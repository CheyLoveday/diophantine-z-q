import ZInQKernel.Contrib.OneProof.RC.Wiring.OddMinimum
import ZInQKernel.Contrib.OneProof.RC.Wiring.GenusOdd34
import ZInQKernel.Contrib.OneProof.RC.Wiring.Genus
import ZInQKernel.Contrib.OneProof.RC.Visibility.Genus
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.PreparedBridge
import ZInQKernel.Contrib.OneProof.ThetaSide.Rebind

/-!
# (F.5) on the intrinsic odd filter (lane T8-B)

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum` (tex 10152–10170), proof
(tex 10171–10188):

"The arithmetic result (3.5) and the two native-lattice height comparisons (3.4) give, using
(F.3), `2 j_gen(h) ≥ 2ω(h) + s(h) − C_gen` (F.4). [...] Combining (F.4) with (O.8) gives on all
admissible `D`: `v₂ a_M(D) ≥ min{M, ω(D) − C_coarse}`, `C_coarse = C_gen/2 + C_det` (F.5). At
visible coefficients (O.8) first gives a simple zero, allowing (F.4); at the other odd-sign
parameters the coefficient is zero modulo `2^M`."

The odd filter of the final label data is the intrinsic one, `positivePrepared Sunit d ∧ stageTest`
(it keeps indices divisible by primes of the final `k`, which do not resieve the intrinsic odd
source, tex 9481–9483, 10591–10594). The repository's (F.3), (3.4), (3.5) (`F3At`, `Gz34CompAt`,
`Eq35At`) are stated over the separated filter `W.prepared` (prime to all of `W.S`), which omits
those indices. Here they are taken over the intrinsic filter, via `intrinsicData W Su` (the datum
`W` with support `Su` and prepared filter `positivePrepared Su`); `jgen`, `jrc`, `L_*`, `h_*` and
`Partitionable` are those of `W`.

Results (all PROVED, standard axioms):
* `vis_lam` — (O.8) in its visibility form for `c · λ_θ(D)` at a prepared odd-sign `D`, with
  constant `C_det = 0`, from the proved native-index bound `lamOf_native_bound` (constant `0`) and
  the proved torsion clause `lamOf_torsion`;
* `companion_of_intrinsic`, `gz34_intrinsic` — (3.4) at every rough companion of the intrinsic
  filter, with `C_per = 0`, from `gzEveryCompanion_of_scaled_artin` (Cai–Shu–Tian Thm 1.1 in
  `Prints`, and `ArtinFactorization`);
* `f3_intrinsic` — (F.3) on the intrinsic filter from `f3Target_of` (rough companion), given the
  partitionable auxiliary factor at the support `Su` and the even upper bound (3.3b);
* `f4_intrinsic` — (F.4) on the intrinsic filter, from (F.3), (3.4), (3.5), by batch 3's
  `genusLowerF4_proof` (`s(hk')` cancels; `C_H = C_per + 2`);
* `f5_bound` — (F.5) at the bound data `boundData s N` on any odd filter inside
  `positivePrepared Su`, with `C = C_gen/2` (`C_det = 0`), by batch 3's `coarseF5_proof`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Manuscript.RC.ThetaBound

/-! ## Valuations -/

/-- `2^k ∣ n` gives `k ≤ v₂(n)` (PROVED). -/
theorem le_vZ_of_dvd {n : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ n) :
    (((k : ℤ)) : WithTop ℤ) ≤ vZ n := by
  rw [← odd_vZ_eq]
  exact (Odd.two_pow_dvd_iff_le_vZ n k).mp h

/-- The cast of a natural number into `WithTop ℤ` through `ℤ` (PROVED). -/
theorem natCast_withTop (m : ℕ) : (((m : ℤ)) : WithTop ℤ) = (m : WithTop ℤ) := by
  simp

/-! ## (O.8) for the point side, constant `C_det = 0` -/

section Visibility

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
  {Lat : PeriodPair} {κ : ℂ} {hstar : ℤ}

omit [E.IsElliptic] in
/-- `j_gen` read off the selections is nonnegative (PROVED). -/
theorem jgenOf_nonneg (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (Dd : ℤ) : 0 ≤ jgenOf E f Lat κ hstar selG Dd := by
  unfold jgenOf
  split <;> simp

/-- **(O.8), visibility form, for `c · λ_θ(D)`** (PROVED; tex 9407–9444): at a prepared `D` of
odd sign, `v₂(c · λ_θ(D)) < M_θ` implies that `D` is a simple zero and
`j_gen(D) ≤ v₂(c · λ_θ(D))` (constant `C_det = 0`). If `D` were not a simple zero, the torsion
clause `lamOf_torsion` gives `2^{M_θ} ∣ λ_θ(D)`; at a simple zero the native-index bound
`lamOf_native_bound` gives `2^{min(M_θ, j_gen(D))} ∣ λ_θ(D)`. -/
theorem vis_lam (P : Prints) (hArtin : ArtinFactorization)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat)
    (hκ : IsParamScale (newformLevel E) f Lat κ) (hgp : GenusPartner E hstar)
    (Mθ : ℕ → ℕ) {L : ℕ}
    (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (ev : Visibility.StageKummer E f Lat κ hstar Mθ)
    (hL : Visibility.MultiplierKillsNativeTorsion E f Lat κ hstar L) {Dd : ℤ}
    (hprep : Prepared E hstar Dd) (hsign : RootNumber (qtwist E Dd) (-1)) (θ : ℕ) (c : ℤ)
    (hlt : vZ (c * Visibility.lamOf Mθ L selG ev θ Dd) < (Mθ θ : WithTop ℤ)) :
    AnalyticRank (qtwist E Dd) 1 ∧
      ((jgenOf E f Lat κ hstar selG Dd : ℤ) : WithTop ℤ) ≤
        vZ (c * Visibility.lamOf Mθ L selG ev θ Dd) := by
  by_cases hz : AnalyticRank (qtwist E Dd) 1
  · refine ⟨hz, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, jgenOf E f Lat κ hstar selG Dd = (j : ℤ) :=
      ⟨(jgenOf E f Lat κ hstar selG Dd).toNat,
        (Int.toNat_of_nonneg (jgenOf_nonneg selG Dd)).symm⟩
    by_cases hjM : j ≤ Mθ θ
    · have hd := Visibility.lamOf_native_bound Mθ selG ev hL θ Dd j hjM (by rw [hj])
      rw [hj]
      exact le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
    · exfalso
      have hd := Visibility.lamOf_native_bound Mθ selG ev hL θ Dd (Mθ θ) le_rfl
        (by rw [hj]; exact_mod_cast (Nat.le_of_not_le hjM))
      have h1 := le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
      rw [natCast_withTop] at h1
      exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)
  · exfalso
    have hd := Visibility.lamOf_torsion P hArtin hf hLat hNC hκ hgp Mθ selG ev hL hprep hsign hz θ
    have h1 := le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
    rw [natCast_withTop] at h1
    exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)

end Visibility

/-! ## (F.5) from (O.8) with `C_det = 0` and (F.4) -/

/-- **(F.5) from the visibility form with `C_det = 0` and (F.4)** (PROVED, batch 3's
`coarseF5_proof` at `C_det = 0`): `v ≥ min{M, ω(D) − C_gen/2}` on `adm`. -/
theorem f5_of_vis_F4 (adm simpleZero : ℤ → Prop) (jgen : ℤ → ℤ) (s : ℤ → ℕ)
    (v : ℤ → WithTop ℤ) (M : ℕ) (Cgen : ℤ)
    (hvis : ∀ D, adm D → v D < M → simpleZero D ∧ (jgen D : WithTop ℤ) ≤ v D)
    (hF4 : ∀ D, adm D → simpleZero D → 2 * (AppGEndpoints.omega D : ℤ) + s D - Cgen ≤ 2 * jgen D) :
    ∀ D, adm D →
      AppGEndpoints.QLe (min (M : ℚ) (AppGEndpoints.omega D - (Cgen : ℚ) / 2)) (v D) := by
  intro D hD
  have := AppGEndpoints.coarseF5_proof adm simpleZero jgen s v M 0 Cgen
    (fun D hD hlt => by
      obtain ⟨h1, h2⟩ := hvis D hD hlt
      refine ⟨h1, ?_⟩
      simpa using h2) hF4 D hD
  simpa using this

/-! ## The intrinsic filter -/

/-- **The datum `W` with support `Su` and prepared filter `positivePrepared Su`** (definition).
Every other field (`L_*`, `j_gen`, `j_rc`, `h_*`, `Partitionable`, ...) is that of `W`. Its rough
companions (`IsRoughCompanion`) are square and prime at `Su` and at the primes of `h`. -/
def intrinsicData {ℓ : ℕ} (W : WData ℓ) (Su : Finset ℕ) : WData ℓ :=
  { W with S := Su, prepared := positivePrepared Su }

section Intrinsic

variable {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}

theorem intrinsicData_prepared : (intrinsicData W Su).prepared = positivePrepared Su := rfl
theorem intrinsicData_S : (intrinsicData W Su).S = Su := rfl
theorem intrinsicData_jgen : (intrinsicData W Su).jgen = W.jgen := rfl
theorem intrinsicData_jrc : (intrinsicData W Su).jrc = W.jrc := rfl
theorem intrinsicData_Lstar : (intrinsicData W Su).Lstar = W.Lstar := rfl
theorem intrinsicData_hstar : (intrinsicData W Su).hstar = W.hstar := rfl

/-- A positive-prepared parameter at `Su` is prepared in the genus sense (PROVED,
`prepared_of_preparedSeparated`), when `Su` contains the primes of `2N` and of `h_* ≠ 0`. -/
theorem prepared_of_positivePrepared {E : WeierstrassCurve ℚ} {hstar : ℤ} (h0 : hstar ≠ 0)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel E → p ∈ Su)
    (hh : hstar.natAbs.primeFactors ⊆ Su) {D : ℤ} (hD : positivePrepared Su D) :
    Prepared E hstar D :=
  OddStagedLeaf.prepared_of_preparedSeparated h0 hlevel hh
    (OddStagedLeaf.preparedSeparated_of_positivePrepared (subset_refl Su) hD)

/-- **A rough companion of the intrinsic filter is a companion in the genus sense** (PROVED):
the local squares at the primes of `2N h` (the primes of `2N` lie in `Su`), the avoidance of the
primes of `h_*`, and `L_*(hk') ≠ 0` from `L(E^{(hk')}, 1) ≠ 0` through the normalization of `L_*`
and the scaling of the instance. -/
theorem companion_of_intrinsic (I : GenusOddInstance W)
    (hRN : Nonvanishing.FromRC8.RootNumberExists)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hL : LstarTarget W.toRCData) {h k' : ℤ} (hpos : 0 < h)
    (hk : (intrinsicData W Su).IsRoughCompanion h k') :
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

/-- **(3.4) at every rough companion of the intrinsic filter, `C_per = 0`** (PROVED from
`gzEveryCompanion_of_scaled_artin`: Cai–Shu–Tian Theorem 1.1 in `Prints`, and
`ArtinFactorization`; tex 2427–2440). -/
theorem gz34_intrinsic (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTarget W.toRCData) :
    Gz34CompAt (intrinsicData W Su) 0 := by
  have := I.hE
  have hsc := lstarScaled_of_instance hRN I
  obtain ⟨q, -, hq⟩ := I.hElkikMD
  have hall := gzEveryCompanion_of_scaled_artin P hArtin (E := Ecurve ℓ) rfl rfl I.hf
    I.hLat I.hNC I.hκ I.hgp ⟨q, hq⟩ I.selG I.selR I.hselG I.hselR hsc
  intro h k' hp hz hk
  have hP : Prepared (Ecurve ℓ) W.hstar h :=
    prepared_of_positivePrepared I.hgp.1.ne hlevel hh hp
  obtain ⟨ε, hε, heq⟩ := hall h k' hP hz (companion_of_intrinsic I hRN hlevel hL hP.1 hk)
  refine ⟨ε, hε, ?_⟩
  show 2 * W.jrc h k' - 2 * W.jgen h = _
  rw [I.hjg, I.hjr]
  exact heq

/-- **(F.3) on the intrinsic filter** (PROVED from lane RC13's rough companion, `f3Target_of`),
given the partitionable auxiliary factor at the support `Su` and the even upper bound (3.3b). -/
theorem f3_intrinsic (P : Prints)
    (hKum : ZInQ.Contrib.CloudB3RC53.KummerCorankZero.KummerCorankZero)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (hℓ : 0 < ℓ) (hL : LstarTarget W.toRCData)
    (hSu : ∀ p ∈ Su, p.Prime) (hbase : S0 ℓ ⊆ Su)
    {A₀ : ℕ} {C₁ : ℤ} (hAux : AuxFactor (intrinsicData W Su) A₀) (h33b : EvenUpper33b W C₁) :
    F3Target (intrinsicData W Su) := by
  refine f3Target_of (intrinsicData W Su) P hKum hHL hTS hRN hℓ hL
    ⟨hSu, hbase (by simp [S0]), hbase (by simp [S0]), fun p hp hpd => hbase ?_⟩
    (fun h hp => ⟨hp.1, hp.2.1, OddStagedLeaf.emod_eight_of_positivePrepared
      (hbase (by simp [S0])) hp, fun p hpS => (hp.2.2 p hpS).1⟩) hAux h33b
  simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
  exact Or.inr (Or.inr ⟨hp, hpd, hℓ.ne'⟩)

/-- The constant `C_gen = 2A + C_R + C_E − v₂L_*(h_*) + (C_per + 2)` of (F.4) at `C_per = 0`
(tex 10175–10176, with `C_H = C_per + 2`). -/
def cGen (W : WData ℓ) (A : ℕ) (CR CE : ℤ) : ℤ :=
  2 * (A : ℤ) + CR + CE - padicValRat 2 (W.Lstar W.hstar) + (0 + 2)

/-- **(F.4) on the intrinsic filter** (PROVED, batch 3's `genusLowerF4_proof`): from (F.3) and
(3.5) on the intrinsic filter and the proved (3.4), `2ω(d) + s(d) − C_gen ≤ 2 j_gen(d)` at every
simple zero `d` of `positivePrepared Su`. -/
theorem f4_intrinsic (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTarget W.toRCData)
    {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicData W Su) A CE)
    (h35 : Eq35At (intrinsicData W Su) A CR) :
    ∀ d, positivePrepared Su d → AnalyticRank (Etw ℓ d) 1 →
      2 * (AppGEndpoints.omega d : ℤ) + (shaLength (Etw ℓ d) : ℤ) - cGen W A CR CE ≤
        2 * W.jgen d := fun d hd hz =>
  AppGEndpoints.genusLowerF4_proof (intrinsicData W Su).prepared
    (fun h => AnalyticRank (Etw ℓ h) 1) (intrinsicData W Su).IsRoughCompanion W.Lstar W.jgen
    W.jrc (fun h => shaLength (Etw ℓ h)) W.hstar A CR CE 0
    (fun h hp hz => by
      obtain ⟨k', hk, hω, hL', hv⟩ := h33 h hp hz
      exact ⟨k', hk, hω, hL', by simpa [sFun, omega_eq_appG, intrinsicData_Lstar] using hv⟩)
    (gz34_intrinsic P hArtin hRN I hlevel hh hL)
    (fun h k' hp hz hk hω => by
      simpa [sFun, omega_eq_appG, intrinsicData_jrc] using h35 h k' hp hz hk hω)
    d hd hz

end Intrinsic

/-! ## (F.5) at the bound data -/

section Bound

variable {ℓ : ℕ} {W₀ : WData ℓ} (I : GenusOddInstance W₀) {L : ℕ} (s : StageKummer.Setup I L)
  (N : ℕ)

/-- The constant of (F.5): `C = C_gen/2 + C_det` with `C_det = 0`. -/
def f5Const (W : WData ℓ) (A : ℕ) (CR CE : ℤ) : ℚ := (cGen W A CR CE : ℚ) / 2

/-- **(F.5) at the bound data on every odd filter inside `positivePrepared Su`** (PROVED;
tex 10180–10188): at the data `boundData s N` (theta coefficient `c₀ · 2^{ω(N)} · λ_θ`),
`v₂ a_θ(n) ≥ min{M_θ, ω(n) − C}` with `C = C_gen/2` (`C_det = 0`), from (F.3) and (3.5) on the
intrinsic filter. The other inputs (the prints, `ArtinFactorization`, `RootNumberExists`, the
twist sign, `w(E_ℓ) = −1`, the multiplier clause and the normalization of `L_*`) are those of the
proved odd side. -/
theorem f5_bound (P : Prints) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (hTS : Nonvanishing.BFHTwistSign)
    (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W₀.hstar L)
    {Su : Finset ℕ} (hbase : S0 ℓ ⊆ Su)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W₀.hstar.natAbs.primeFactors ⊆ Su) (hLt : LstarTarget W₀.toRCData)
    {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicData W₀ Su) A CE)
    (h35 : Eq35At (intrinsicData W₀ Su) A CR)
    (odd : ℕ → ℤ → Prop) (hodd : ∀ j n, odd j n → positivePrepared Su n) :
    ∀ j (n : ℤ), odd j n →
      AppGEndpoints.QLe
        (min ((boundData s N).Mθ j : ℚ) (AppGEndpoints.omega n - f5Const W₀ A CR CE))
        (vZ ((boundData s N).aθ j n)) := by
  have := I.hE
  intro j n hn
  have hF4 := f4_intrinsic P hArtin hRN I hlevel hh hLt h33 h35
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

end ZInQ.Contrib.OneProof.Ms3OddAppF
