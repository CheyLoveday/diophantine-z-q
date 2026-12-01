import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.LocalRam

/-!
# Lane N4-KSPLIT: the operator `U_p` on the model, the local blocks and the old cubic

Manuscript `diophantine_zq.tex`, App F (tex 9754–9873, 9841–9856) for `U = {p}`. All results
PROVED:

* `classify`: every constituent datum of the model is ramified at `p` (a constituent of `θ B` or
  `θ Θ_{p}`, with its eigenline), old (a constituent of `θ Θ₁`), a degeneracy partner of an old
  datum, or `T_p`;
* `UpM`: the operator `U_p` on the constituent coordinates, column by column (`colU`), and its
  Fourier identity `(U_p v)[n] = v[p n]` (`fourierM_UpM`);
* `ksplitLB`: the local blocks at a local pair (all coordinates active; ramified: `p ∣ cond`);
  `ksplitLB_upAtOne`, `ksplitLB_shift`;
* `ksplitLB_old`: the old cubic `OldBlockCubic`, from the old pairs `(e_b, e_{b(p ·)})`,
  `(T_t, (T_{pt} − T_p)/p)` and `(T_p, T_p)` (`oldBlockCubic_of_pairs`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open Matrix

/-! ## Columns -/

theorem cond_unpmul (p : ℕ) (j : GDatum) : GDatum.cond (unpmul p j) = GDatum.cond j := by
  rcases j with k | e | t
  · simp only [unpmul]
    split_ifs <;> rfl
  · simp only [unpmul]
    split_ifs <;> rfl
  · simp only [unpmul]
    split_ifs <;> rfl

theorem sgl_apply_ne {x i : GDatum} (c : ℂ) (h : i ≠ x) : sgl x c i = 0 := by
  classical
  unfold sgl
  rw [ite_eq_right h]

theorem sgl_apply_self (x : GDatum) (c : ℂ) : sgl x c x = c := by
  classical
  unfold sgl
  rw [ite_eq_left rfl]

theorem sum_sgl (s : Finset GDatum) {x : GDatum} (hx : x ∈ s) (c : ℂ) (f : GDatum → ℂ) :
    ∑ i ∈ s, sgl x c i * f i = c * f x := by
  classical
  rw [Finset.sum_eq_single x (fun i _ hi => by rw [sgl_apply_ne c hi, zero_mul])
    (fun hx' => absurd hx hx'), sgl_apply_self]

variable {p : ℕ}

theorem colU_ram (hp : 1 < p) (j : GDatum) (hc : p ∣ GDatum.cond j) :
    colU p hp j = sgl j (lamQ p j) := by
  unfold colU
  rw [ite_eq_left hc]

theorem colU_base (hp : 1 < p) (j : GDatum) (hc : ¬ p ∣ GDatum.cond j)
    (hd : ¬ p ∣ GDatum.deg j) (hj : ¬ ∃ t : TrivDatum, j = .inr (.inr t)) :
    colU p hp j = sgl j (lamQ p j) - sgl (pmulD p (by omega) j) (p * datumChar j p) := by
  unfold colU
  rw [ite_eq_right hc, ite_eq_left hd]
  rcases j with k | e | t
  · rfl
  · rfl
  · exact absurd ⟨t, rfl⟩ hj

theorem colU_base_triv (hp : 1 < p) (t : TrivDatum) (hd : ¬ p ∣ t.t) :
    colU p hp (.inr (.inr t)) = sgl (.inr (.inr t)) (1 + p) + sgl (trivP p hp) 1 -
      sgl (pmulD p (by omega) (.inr (.inr t))) 1 := by
  have h1 : ¬ p ∣ GDatum.cond (.inr (.inr t)) := fun h1 => by
    have := Nat.dvd_one.1 h1; omega
  unfold colU
  rw [ite_eq_right h1, ite_eq_left (show ¬ p ∣ GDatum.deg (.inr (.inr t)) from hd)]

theorem colU_partner (hp : 1 < p) (b : GDatum) (hc : ¬ p ∣ GDatum.cond b)
    (hb : ¬ ∃ t : TrivDatum, b = .inr (.inr t)) :
    colU p hp (pmulD p (by omega) b) = sgl b 1 := by
  have hc' : ¬ p ∣ GDatum.cond (pmulD p (by omega) b) := by rwa [cond_pmulD]
  have hd' : ¬ ¬ p ∣ GDatum.deg (pmulD p (by omega) b) := by
    rw [deg_pmulD]; exact not_not.2 (dvd_mul_right p _)
  unfold colU
  rw [ite_eq_right hc', ite_eq_right hd']
  rcases b with k | e | t
  · change sgl (unpmul p (pmulD p (by omega) (.inl k))) 1 = _
    rw [unpmul_pmulD _ _ hb]
  · change sgl (unpmul p (pmulD p (by omega) (.inr (.inl e)))) 1 = _
    rw [unpmul_pmulD _ _ hb]
  · exact absurd ⟨t, rfl⟩ hb

theorem colU_partner_triv (hp : 1 < p) (t : TrivDatum) :
    colU p hp (pmulD p (by omega) (.inr (.inr t))) =
      sgl (.inr (.inr t)) p + sgl (trivP p hp) 1 := by
  have hc' : ¬ p ∣ GDatum.cond (pmulD p (by omega) (.inr (.inr t))) := fun h1 => by
    have := Nat.dvd_one.1 h1; omega
  have hd' : ¬ ¬ p ∣ GDatum.deg (pmulD p (by omega) (.inr (.inr t))) := by
    rw [deg_pmulD]; exact not_not.2 (dvd_mul_right p _)
  have hne : ¬ p * t.t = p := by
    intro e
    have : t.t = 1 := by
      have := Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (e.trans (mul_one p).symm)
      exact this
    have := t.ht; omega
  unfold colU
  rw [ite_eq_right hc', ite_eq_right hd']
  change (if p * t.t = p then _ else
    sgl (unpmul p (pmulD p (by omega) (.inr (.inr t)))) p + sgl (trivP p hp) 1) = _
  rw [ite_eq_right hne, unpmul_pmulD_triv]

theorem colU_trivP (hp : 1 < p) : colU p hp (trivP p hp) = sgl (trivP p hp) 1 := by
  have hc' : ¬ p ∣ GDatum.cond (trivP p hp) := fun h1 => by
    have := Nat.dvd_one.1 h1; omega
  have hd' : ¬ ¬ p ∣ GDatum.deg (trivP p hp) := not_not.2 (dvd_refl p)
  unfold colU
  rw [ite_eq_right hc', ite_eq_right hd']
  change (if p = p then sgl (trivP p hp) 1 else _) = _
  rw [ite_eq_left rfl]

/-! ## The Fourier identity of the columns -/

theorem sum_sub_mul {s : Finset GDatum} (f g k : GDatum → ℂ) :
    ∑ i ∈ s, (f - g) i * k i = ∑ i ∈ s, f i * k i - ∑ i ∈ s, g i * k i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, sub_mul]

theorem sum_add_mul {s : Finset GDatum} (f g k : GDatum → ℂ) :
    ∑ i ∈ s, (f + g) i * k i = ∑ i ∈ s, f i * k i + ∑ i ∈ s, g i * k i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, add_mul]

theorem col_fourier_ram (hp : p.Prime) (j : GDatum) (hc : p ∣ GDatum.cond j)
    (hd : ¬ p ∣ GDatum.deg j) (s : Finset GDatum) (hj : j ∈ s) (n : ℕ) :
    ∑ i ∈ s, colU p hp.one_lt j i * i.seq n = j.seq (p * n) := by
  rw [colU_ram hp.one_lt j hc, sum_sgl s hj, seq_ram hp j hc hd]

theorem col_fourier_base (hp : p.Prime) (j : GDatum) (hc : ¬ p ∣ GDatum.cond j)
    (hd : ¬ p ∣ GDatum.deg j) (s : Finset GDatum) (hj : j ∈ s)
    (hpj : pmulD p hp.pos j ∈ s) (hT : trivP p hp.one_lt ∈ s) (n : ℕ) :
    ∑ i ∈ s, colU p hp.one_lt j i * i.seq n = j.seq (p * n) := by
  by_cases hjt : ∃ t : TrivDatum, j = .inr (.inr t)
  · obtain ⟨t, rfl⟩ := hjt
    rw [colU_base_triv hp.one_lt t hd, sum_sub_mul, sum_add_mul, sum_sgl s hj, sum_sgl s hT,
      sum_sgl s hpj, seq_base_triv hp t hd]
    ring
  · rw [colU_base hp.one_lt j hc hd hjt, sum_sub_mul, sum_sgl s hj, sum_sgl s hpj,
      seq_cuspEis hp j hjt hd]

theorem col_fourier_partner (hp : p.Prime) (b : GDatum) (hc : ¬ p ∣ GDatum.cond b)
    (hd : ¬ p ∣ GDatum.deg b) (s : Finset GDatum) (hb : b ∈ s) (hT : trivP p hp.one_lt ∈ s)
    (n : ℕ) :
    ∑ i ∈ s, colU p hp.one_lt (pmulD p hp.pos b) i * i.seq n = (pmulD p hp.pos b).seq (p * n) := by
  by_cases hbt : ∃ t : TrivDatum, b = .inr (.inr t)
  · obtain ⟨t, rfl⟩ := hbt
    rw [colU_partner_triv hp.one_lt t, sum_add_mul, sum_sgl s hb, sum_sgl s hT,
      seq_partner_triv hp t, one_mul]
  · rw [colU_partner hp.one_lt b hc hbt, sum_sgl s hb, seq_partner hp b hbt, one_mul]

theorem col_fourier_trivP (hp : p.Prime) (s : Finset GDatum) (hT : trivP p hp.one_lt ∈ s)
    (n : ℕ) :
    ∑ i ∈ s, colU p hp.one_lt (trivP p hp.one_lt) i * i.seq n =
      (trivP p hp.one_lt).seq (p * n) := by
  rw [colU_trivP, sum_sgl s hT, seq_trivP hp, one_mul]

/-- The columns of the old data vanish at the ramified data (PROVED). -/
theorem colU_old_ram (hp : 1 < p) (j i : GDatum) (hj : ¬ p ∣ GDatum.cond j)
    (hi : p ∣ GDatum.cond i) : colU p hp j i = 0 := by
  have hne : ∀ x : GDatum, ¬ p ∣ GDatum.cond x → i ≠ x := fun x hx e => hx (e ▸ hi)
  have hT : ¬ p ∣ GDatum.cond (trivP p hp) := fun h1 => by
    have := Nat.dvd_one.1 h1; omega
  have hP : ¬ p ∣ GDatum.cond (pmulD p (by omega) j) := by rwa [cond_pmulD]
  have hU : ¬ p ∣ GDatum.cond (unpmul p j) := by rwa [cond_unpmul]
  unfold colU
  rw [ite_eq_right hj]
  by_cases hd : p ∣ GDatum.deg j
  · rw [ite_eq_right (not_not.2 hd)]
    rcases j with k | e | t
    · exact sgl_apply_ne _ (hne _ hU)
    · exact sgl_apply_ne _ (hne _ hU)
    · dsimp only
      split_ifs
      · exact sgl_apply_ne _ (hne _ hj)
      · simp only [Pi.add_apply, sgl_apply_ne _ (hne _ hU), sgl_apply_ne _ (hne _ hT), add_zero]
  · rw [ite_eq_left hd]
    rcases j with k | e | t
    · dsimp only
      simp only [Pi.sub_apply, sgl_apply_ne _ (hne _ hj), sgl_apply_ne _ (hne _ hP), sub_zero]
    · dsimp only
      simp only [Pi.sub_apply, sgl_apply_ne _ (hne _ hj), sgl_apply_ne _ (hne _ hP), sub_zero]
    · dsimp only
      simp only [Pi.sub_apply, Pi.add_apply, sgl_apply_ne _ (hne _ hj), sgl_apply_ne _ (hne _ hP),
        sgl_apply_ne _ (hne _ hT), sub_zero, add_zero]

/-- The column of a ramified datum vanishes away from it (PROVED). -/
theorem colU_ram_ne (hp : 1 < p) (j i : GDatum) (hj : p ∣ GDatum.cond j) (hij : i ≠ j) :
    colU p hp j i = 0 := by
  rw [colU_ram hp j hj, sgl_apply_ne _ hij]

theorem colU_ram_self (hp : 1 < p) (j : GDatum) (hj : p ∣ GDatum.cond j) :
    colU p hp j j = lamQ p j := by
  rw [colU_ram hp j hj, sgl_apply_self]

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
