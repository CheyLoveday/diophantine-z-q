import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Constituents

/-!
# Lane N4-KSPLIT: the operator `U_p` on the global constituent data

Manuscript `diophantine_zq.tex`, App F (tex 9754–9760, 9841–9856): `U_p` acts on `q`-expansions by
`(U_p g)[n] = g[p n]`. On the coefficient sequences of the global data (degenerate newforms,
Eisenstein series `E_2^{ψ,φ,t}`, `E_2 − t E_2(t ·)`) this is (all PROVED, from the Hecke relations
of newform coefficients and of the divisor sums):

* ramified data (`p ∣ cond`, `p ∤ deg`): `U_p e = λ_p e` (`seq_ram`);
* old data (`p ∤ cond`, `p ∤ deg`): `U_p e = λ_p e − p χ(p) e(p ·)` for newforms and
  `E_2^{ψ,φ,t}` (`seq_base`), `U_p T_t = (1 + p) T_t + T_p − T_{pt}` for `T_t = E_2 − t E_2(t ·)`
  (`seq_base_triv`);
* the degeneracy partners: `U_p e(p ·) = e` (`seq_partner`), `U_p T_{pt} = p T_t + T_p`
  (`seq_partner_triv`), `U_p T_p = T_p` (`seq_trivP`).

The column `colU p j` of `U_p` at the datum `j` and its Fourier identity `col_fourier` follow.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Contrib.G9.PkgI4 (CF coeff)

/-! ## Degeneracies -/

theorem degen_hecke (A : ℕ → ℂ) (c X : ℂ) {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (HA : ∀ m, A (p * m) = c * A m - if p ∣ m then X * A (m / p) else 0) (n : ℕ) :
    degen A d (p * n) = c * degen A d n - X * degen A (p * d) n := by
  have hcop : Nat.Coprime d p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => hpd (h0 ▸ dvd_zero p)
    have e1 : degen A d (p * (d * m)) = A (p * m) := by
      unfold degen
      rw [ite_eq_left ⟨p * m, by ring⟩, show p * (d * m) = d * (p * m) by ring,
        Nat.mul_div_cancel_left _ hd0]
    have e2 : degen A d (d * m) = A m := by
      unfold degen
      rw [ite_eq_left (dvd_mul_right d m), Nat.mul_div_cancel_left _ hd0]
    rw [e1, e2, HA m]
    by_cases hpm : p ∣ m
    · obtain ⟨k, rfl⟩ := hpm
      have e3 : degen A (p * d) (d * (p * k)) = A k := by
        unfold degen
        rw [ite_eq_left ⟨k, by ring⟩, show d * (p * k) = (p * d) * k by ring,
          Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hd0)]
      rw [ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left _ hp.pos, e3]
    · have e3 : degen A (p * d) (d * m) = 0 := by
        unfold degen
        refine ite_eq_right ?_
        rintro ⟨k, hk⟩
        apply hpm
        refine ⟨k, ?_⟩
        have : d * m = d * (p * k) := by rw [hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hd0 this
      rw [ite_eq_right hpm, e3]
      ring
  · have h1 : degen A d n = 0 := by unfold degen; rw [ite_eq_right hdn]
    have h2 : degen A d (p * n) = 0 := by
      unfold degen
      rw [ite_eq_right fun h => hdn (hcop.dvd_of_dvd_mul_left h)]
    have h3 : degen A (p * d) n = 0 := by
      unfold degen
      rw [ite_eq_right fun h => hdn (dvd_trans (dvd_mul_left d p) h)]
    rw [h1, h2, h3]
    ring

theorem degen_pmul (A : ℕ → ℂ) {p d : ℕ} (hp : 0 < p) (n : ℕ) :
    degen A (p * d) (p * n) = degen A d n := by
  unfold degen
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    rw [ite_eq_left (mul_dvd_mul_left p (dvd_mul_right d m)), ite_eq_left (dvd_mul_right d m),
      show p * (d * m) = (p * d) * m by ring]
    by_cases hd : d = 0
    · subst hd
      simp
    · rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hp (Nat.pos_of_ne_zero hd)),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  · rw [ite_eq_right hdn, ite_eq_right fun h => hdn (Nat.dvd_of_mul_dvd_mul_left hp h)]

/-! ## The Hecke relations at `p` of the basic sequences -/

theorem sigmaPsiPhi_eq_eisSum {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (m : ℕ) : sigmaPsiPhi ψ φ m =
      eisSum (fun a => ψ (a : ZMod u)) (fun b => φ (b : ZMod v) * b) m := by
  unfold eisSum sigmaPsiPhi
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ψ (a : ZMod u) * (φ (b : ZMod v) * b))]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem sigmaPsiPhi_hecke {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    sigmaPsiPhi ψ φ (p * m) = (ψ (p : ZMod u) + p * φ (p : ZMod v)) * sigmaPsiPhi ψ φ m -
      if p ∣ m then (p * (ψ (p : ZMod u) * φ (p : ZMod v))) * sigmaPsiPhi ψ φ (m / p) else 0 := by
  have hψ : ∀ a b : ℕ, (fun a : ℕ => ψ (a : ZMod u)) (a * b) =
      (fun a : ℕ => ψ (a : ZMod u)) a * (fun a : ℕ => ψ (a : ZMod u)) b := fun a b => by
    simp only [Nat.cast_mul, map_mul]
  have hg : ∀ a b : ℕ, (fun b : ℕ => φ (b : ZMod v) * b) (a * b) =
      (fun b : ℕ => φ (b : ZMod v) * b) a * (fun b : ℕ => φ (b : ZMod v) * b) b := fun a b => by
    simp only [Nat.cast_mul, map_mul]
    ring
  simp only [sigmaPsiPhi_eq_eisSum]
  rw [eisSum_hecke _ _ hψ hg hp m]
  split_ifs <;> ring

theorem sigma_one_hecke {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((ArithmeticFunction.sigma 1 (p * m) : ℕ) : ℂ) =
      (1 + p) * ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) -
        if p ∣ m then (p : ℂ) * ((ArithmeticFunction.sigma 1 (m / p) : ℕ) : ℂ) else 0 := by
  have h1 : ∀ a b : ℕ, (fun _ : ℕ => (1 : ℂ)) (a * b) =
      (fun _ : ℕ => (1 : ℂ)) a * (fun _ : ℕ => (1 : ℂ)) b := fun _ _ => (mul_one 1).symm
  have hg : ∀ a b : ℕ, (fun b : ℕ => (1 : ℂ) * b) (a * b) =
      (fun b : ℕ => (1 : ℂ) * b) a * (fun b : ℕ => (1 : ℂ) * b) b := fun a b => by
    simp only [Nat.cast_mul]
    ring
  simp only [← eisSum_one_one]
  rw [eisSum_hecke _ _ h1 hg hp m]
  split_ifs <;> ring

/-! ## The degeneracy partners -/

/-- The degeneracy partner of a datum: the degeneracy multiplied by `p`. -/
def pmulD (p : ℕ) (hp : 0 < p) : GDatum → GDatum
  | .inl k => .inl ⟨k.M, k.f, p * k.d, Nat.mul_pos hp k.hd⟩
  | .inr (.inl e) => .inr (.inl { e with t := p * e.t, ht := Nat.mul_pos hp e.ht })
  | .inr (.inr t) => .inr (.inr ⟨p * t.t, lt_of_lt_of_le t.ht (Nat.le_mul_of_pos_left _ hp)⟩)

/-- `T_p = E_2 − p E_2(p ·)`. -/
def trivP (p : ℕ) (hp : 1 < p) : GDatum := .inr (.inr ⟨p, hp⟩)

/-- The datum with the degeneracy divided by `p` (the datum itself if not possible). -/
def unpmul (p : ℕ) : GDatum → GDatum
  | .inl k => if h : p ∣ k.d ∧ 0 < p then
      .inl ⟨k.M, k.f, k.d / p, Nat.div_pos (Nat.le_of_dvd k.hd h.1) h.2⟩ else .inl k
  | .inr (.inl e) => if h : p ∣ e.t ∧ 0 < p then
      .inr (.inl { e with t := e.t / p, ht := Nat.div_pos (Nat.le_of_dvd e.ht h.1) h.2 })
    else .inr (.inl e)
  | .inr (.inr t) => if h : 1 < t.t / p then .inr (.inr ⟨t.t / p, h⟩) else .inr (.inr t)

theorem unpmul_pmulD {p : ℕ} (hp : 0 < p) (b : GDatum) (hb : ¬ ∃ t : TrivDatum, b = .inr (.inr t)) :
    unpmul p (pmulD p hp b) = b := by
  rcases b with k | e | t
  · simp only [pmulD, unpmul, dvd_mul_right, hp, and_self, ↓reduceDIte,
      Nat.mul_div_cancel_left _ hp]
  · simp only [pmulD, unpmul, dvd_mul_right, hp, and_self, ↓reduceDIte,
      Nat.mul_div_cancel_left _ hp]
  · exact absurd ⟨t, rfl⟩ hb

theorem unpmul_pmulD_triv {p : ℕ} (hp : 0 < p) (t : TrivDatum) :
    unpmul p (pmulD p hp (.inr (.inr t))) = .inr (.inr t) := by
  simp only [pmulD, unpmul, Nat.mul_div_cancel_left _ hp, t.ht, ↓reduceDIte]

theorem cond_pmulD {p : ℕ} (hp : 0 < p) (b : GDatum) : GDatum.cond (pmulD p hp b) = GDatum.cond b := by
  rcases b with k | e | t <;> rfl

theorem deg_pmulD {p : ℕ} (hp : 0 < p) (b : GDatum) :
    GDatum.deg (pmulD p hp b) = p * GDatum.deg b := by
  rcases b with k | e | t <;> rfl

theorem lamQ_pmulD {p : ℕ} (hp : 0 < p) (q : ℕ) (b : GDatum) :
    lamQ q (pmulD p hp b) = lamQ q b := by
  rcases b with k | e | t <;> rfl

theorem datumChar_pmulD {p : ℕ} (hp : 0 < p) (q : ℕ) (b : GDatum) :
    datumChar (pmulD p hp b) q = datumChar b q := by
  rcases b with k | e | t <;> rfl

theorem pmulD_injective {p : ℕ} (hp : 0 < p) : Function.Injective (pmulD p hp) := by
  intro a b hab
  rcases a with k | e | t <;> rcases b with k' | e' | t' <;> simp only [pmulD] at hab
  · have hd := Sum.inl.inj hab
    obtain ⟨M, f, d, hd0⟩ := k
    obtain ⟨M', f', d', hd0'⟩ := k'
    simp only [CuspDatum.mk.injEq] at hd
    obtain ⟨rfl, hf, hdd⟩ := hd
    have : d = d' := Nat.eq_of_mul_eq_mul_left hp hdd
    subst this
    simp only [heq_eq_eq] at hf
    subst hf
    rfl
  · cases hab
  · cases hab
  · cases hab
  · have he := Sum.inl.inj (Sum.inr.inj hab)
    obtain ⟨u, v, t, ψ, φ, pψ, pφ, hu, hv, ht, par, nt⟩ := e
    obtain ⟨u', v', t', ψ', φ', pψ', pφ', hu', hv', ht', par', nt'⟩ := e'
    simp only [EisDatum.mk.injEq] at he
    obtain ⟨rfl, rfl, htt, hψ, hφ⟩ := he
    have : t = t' := Nat.eq_of_mul_eq_mul_left hp htt
    subst this
    simp only [heq_eq_eq] at hψ hφ
    subst hψ hφ
    rfl
  · cases hab
  · cases hab
  · cases hab
  · have ht := Sum.inr.inj (Sum.inr.inj hab)
    obtain ⟨t, ht0⟩ := t
    obtain ⟨t', ht0'⟩ := t'
    simp only [TrivDatum.mk.injEq] at ht
    have : t = t' := Nat.eq_of_mul_eq_mul_left hp ht
    subst this
    rfl

/-! ## The relations -/

variable {p : ℕ}

theorem datumChar_p_eq_zero (hp : p.Prime) (j : GDatum) (hc : p ∣ GDatum.cond j) :
    datumChar j p = 0 := by
  rcases j with k | e | t
  · change MulChar.ofUnitHom k.f.χ (p : ZMod k.M) = 0
    refine MulChar.map_nonunit _ fun hu => ?_
    rw [ZMod.isUnit_iff_coprime] at hu
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hu hc)
  · change e.ψ (p : ZMod e.u) * e.φ (p : ZMod e.v) = 0
    rcases (Nat.Prime.dvd_mul hp).1 hc with hu | hv
    · rw [MulChar.map_nonunit e.ψ fun hu' => by
        rw [ZMod.isUnit_iff_coprime] at hu'
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hu' hu), zero_mul]
    · rw [MulChar.map_nonunit e.φ fun hv' => by
        rw [ZMod.isUnit_iff_coprime] at hv'
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hv' hv), mul_zero]
  · exact absurd hc (Nat.Prime.not_dvd_one hp)

/-- The Hecke relation at `p` of the base sequence of a newform or an `E_2^{ψ,φ,t}` (PROVED). -/
theorem seq_cuspEis (hp : p.Prime) (j : GDatum) (hj : ¬ ∃ t : TrivDatum, j = .inr (.inr t))
    (hd : ¬ p ∣ GDatum.deg j) (n : ℕ) :
    j.seq (p * n) = lamQ p j * j.seq n -
      (p * datumChar j p) * (pmulD p hp.pos j).seq n := by
  rcases j with k | e | t
  · change degen _ k.d (p * n) = _ * degen _ k.d n - _ * degen _ (p * k.d) n
    refine degen_hecke _ _ _ hp hd (fun m => ?_) n
    rw [newform_hecke_coeff k.f hp m]
    split_ifs <;> simp only [datumChar, lamQ]
    ring
  · change degen _ e.t (p * n) = _ * degen _ e.t n - _ * degen _ (p * e.t) n
    refine degen_hecke _ _ _ hp hd (fun m => ?_) n
    rw [sigmaPsiPhi_hecke e.ψ e.φ hp m]
    split_ifs <;> simp only [datumChar, lamQ]
  · exact absurd ⟨t, rfl⟩ hj

/-- **Ramified data**: `U_p e = λ_p e` (PROVED). -/
theorem seq_ram (hp : p.Prime) (j : GDatum) (hc : p ∣ GDatum.cond j) (hd : ¬ p ∣ GDatum.deg j)
    (n : ℕ) : j.seq (p * n) = lamQ p j * j.seq n := by
  have hj : ¬ ∃ t : TrivDatum, j = .inr (.inr t) := by
    rintro ⟨t, rfl⟩
    exact Nat.Prime.not_dvd_one hp hc
  rw [seq_cuspEis hp j hj hd n, datumChar_p_eq_zero hp j hc]
  ring

/-- **Degeneracy partners of newforms and `E_2^{ψ,φ,t}`**: `U_p e(p ·) = e` (PROVED). -/
theorem seq_partner (hp : p.Prime) (b : GDatum) (hb : ¬ ∃ t : TrivDatum, b = .inr (.inr t))
    (n : ℕ) : (pmulD p hp.pos b).seq (p * n) = b.seq n := by
  rcases b with k | e | t
  · exact degen_pmul _ hp.pos n
  · exact degen_pmul _ hp.pos n
  · exact absurd ⟨t, rfl⟩ hb

theorem sigmaSeq_hecke (hp : p.Prime) (n : ℕ) :
    ((ArithmeticFunction.sigma 1 (p * n) : ℕ) : ℂ) =
      (1 + p) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) -
        (p : ℂ) * degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) p n := by
  rw [sigma_one_hecke hp n]
  unfold degen
  split_ifs <;> ring

/-- **`U_p T_t = (1 + p) T_t + T_p − T_{pt}`** for `p ∤ t` (PROVED). -/
theorem seq_base_triv (hp : p.Prime) (t : TrivDatum) (hd : ¬ p ∣ t.t) (n : ℕ) :
    GDatum.seq (.inr (.inr t)) (p * n) = (1 + p) * GDatum.seq (.inr (.inr t)) n +
      (trivP p hp.one_lt).seq n - (pmulD p hp.pos (.inr (.inr t))).seq n := by
  change trivialEisSeq t.t (p * n) = (1 + p) * trivialEisSeq t.t n + trivialEisSeq p n -
    trivialEisSeq (p * t.t) n
  have hs := degen_hecke (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) (1 + p) p hp hd
    (fun m => by
      rw [sigma_one_hecke hp m]) n
  unfold trivialEisSeq
  rw [sigmaSeq_hecke hp n, hs]
  push_cast
  ring

/-- **`U_p T_p = T_p`** (PROVED). -/
theorem seq_trivP (hp : p.Prime) (n : ℕ) :
    (trivP p hp.one_lt).seq (p * n) = (trivP p hp.one_lt).seq n := by
  change trivialEisSeq p (p * n) = trivialEisSeq p n
  have e : degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) p (p * n) =
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
    have := degen_pmul (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) (d := 1) hp.pos n
    rw [mul_one] at this
    rw [this]
    simp [degen]
  unfold trivialEisSeq
  rw [sigmaSeq_hecke hp n, e]
  ring

/-- **`U_p T_{pt} = p T_t + T_p`** for `p ∤ t` (PROVED). -/
theorem seq_partner_triv (hp : p.Prime) (t : TrivDatum) (n : ℕ) :
    (pmulD p hp.pos (.inr (.inr t))).seq (p * n) =
      p * GDatum.seq (.inr (.inr t)) n + (trivP p hp.one_lt).seq n := by
  change trivialEisSeq (p * t.t) (p * n) = p * trivialEisSeq t.t n + trivialEisSeq p n
  unfold trivialEisSeq
  rw [sigmaSeq_hecke hp n, degen_pmul _ hp.pos n]
  push_cast
  ring

/-! ## The columns of `U_p` -/

open Classical in
/-- The vector with value `c` at the datum `x`. -/
def sgl (x : GDatum) (c : ℂ) : GDatum → ℂ := fun i => if i = x then c else 0

open Classical in
/-- **The column of `U_p` at the datum `j`**: the coefficients of `U_p e_j` in the data. -/
def colU (p : ℕ) (hp : 1 < p) (j : GDatum) : GDatum → ℂ :=
  if p ∣ GDatum.cond j then sgl j (lamQ p j)
  else if ¬ p ∣ GDatum.deg j then
    match j with
    | .inr (.inr _) => sgl j (1 + p) + sgl (trivP p hp) 1 - sgl (pmulD p (by omega) j) 1
    | _ => sgl j (lamQ p j) - sgl (pmulD p (by omega) j) (p * datumChar j p)
  else
    match j with
    | .inr (.inr t) => if t.t = p then sgl j 1 else sgl (unpmul p j) p + sgl (trivP p hp) 1
    | _ => sgl (unpmul p j) 1

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
