import ZInQKernel.Contrib.OneProof.RC.EvenPlace.KSplitBinding
import ZInQKernel.Contrib.OneProof.RC.KSplitSeed.Density

/-!
# The even density models: the transported source at a place

Manuscript `diophantine_zq.tex`, App G, "Transport to the fixed complementary twist" (tex
10288–10318), and App F, the source hypotheses of (O.9)–(O.11) (tex 9471–9483, 9567–9632).

The transported source `G` (sign `+1`, coefficient one at the index one, support `S`) has the
sieved normalized Fourier coefficients `evenCoeff G`. At a place `V` above two of a number field
containing the phases and the character values (`PhaseScalarsAt G.P V`), and with the ordinary
squarefree lower bound `v₂ r(D) ≥ ω(D)` ("the inherited depth is zero", tex 10316–10318; supplied
in the tree by `transported_lower_of_companion_old_unit` from the old unit at the companion),
the coefficients are integral and satisfy the source hypotheses at depth zero and at every
truncation: the even divisions are exact at every budget (tex 9450–9452, 9570–9573, 9916).

* `transportedLift`, `etaLift`: the coefficients and the character values in the valuation ring;
* `transported_sourceHyp`: `SourceHyp t 0` for every `t` on the good primes of the even labels
  and the transported filter `S0Filter S 1` (PROVED);
* `sourceHyp_map`: the source hypotheses are transported along any ring map (PROVED);
* `transported_eta_phase`: the character values are two-power roots of unity at the good
  primes, from the order provenance of the App E witness (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open NumberField

/-! ## Transport of the source hypotheses along a ring map -/

section Map

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')

/-- The recurrence (O.6) is preserved by a ring map (PROVED). -/
theorem recAt_map {p : ℕ} [Fact p.Prime] {η : R} {ε ap : ℤ} {a : ℕ → R}
    (h : RecAt p η ε ap a) : RecAt p (f η) ε ap (fun n => f (a n)) := by
  intro n
  have hd : divCoeff (fun n => f (a n)) (p ^ 2) n = f (divCoeff a (p ^ 2) n) := by
    unfold divCoeff
    split_ifs <;> simp
  show f (a (p ^ 2 * n)) = _
  rw [hd, h n]
  simp only [map_sub, map_mul, map_pow, map_intCast, map_natCast]

/-- **The source hypotheses are preserved by a ring map** (PROVED). -/
theorem sourceHyp_map {t : ℕ} {δ : ℤ} {χ : ℕ → R} {G adm : ℕ → Prop} {ap : ℕ → ℤ}
    {a : ℕ → R} (H : SourceHyp t δ χ G adm ap a) :
    SourceHyp t δ (fun n => f (χ n)) G adm ap (fun n => f (a n)) := by
  refine ⟨⟨H.prime, H.odd, H.ap_mod, fun q hq => ?_, by simp [H.zero],
    fun n hn => by simp [H.support n hn], fun D hD hn => by simp [H.support_adm D hD hn],
    fun x y => by simp [H.mul], by simp [H.one]⟩, fun D hD hadm => ?_⟩
  · obtain ⟨ε, hε, hr⟩ := H.recur q hq
    let : Fact q.Prime := ⟨H.prime q hq⟩
    exact ⟨ε, hε, recAt_map f hr⟩
  · obtain ⟨c, hc⟩ := H.depth D hD hadm
    exact ⟨f c, by rw [hc, map_mul, map_pow, map_ofNat]⟩

end Map

/-! ## The transported source in the valuation ring -/

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]

section Lift

variable (D : LabelData W) (G : GenuineEvenSource L hk S) {V : Place F}
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

include hS in
theorem mem_S_iff_dvd {q : ℕ} (hq : q.Prime) : q ∈ S ↔ q ∣ D.m₂ := by
  rw [← hS, Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨hq, h, D.m₂_pos.ne'⟩⟩

theorem evenCoeff_zero : evenCoeff G 0 = 0 := by
  classical
  have h : ¬ evenUnitSieve S 0 := fun hs => hs.1 2 G.P.two_mem (dvd_zero 2)
  simp [evenCoeff, h]

include hS in
theorem evenCoeff_of_not_coprime {n : ℕ} (hn : ¬ n.Coprime D.m₂) : evenCoeff G n = 0 := by
  classical
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := n.gcd D.m₂)
    (fun h => hn (Nat.coprime_iff_gcd_eq_one.mpr h))
  have hqS := (mem_S_iff_dvd D hS hq).mpr (hqd.trans (Nat.gcd_dvd_right _ _))
  have h : ¬ evenUnitSieve S n := fun hs => hs.1 q hqS (hqd.trans (Nat.gcd_dvd_left _ _))
  simp [evenCoeff, h]

include hS in
theorem evenCoeff_support (n : ℕ) (hn : ∃ q ∈ n.primeFactors, ¬ D.T₂.Good q) :
    evenCoeff G n = 0 := by
  obtain ⟨q, hq, hbad⟩ := hn
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  refine evenCoeff_of_not_coprime D G hS fun hc => hbad ⟨hqp, hc.coprime_dvd_left hqd⟩

theorem evenCoeff_off {n : ℕ} (hn : Squarefree n) (h : ¬ S0Filter S 1 n) : evenCoeff G n = 0 := by
  rw [evenCoeff_squarefree G hn, ite_eq_right h]

include H hlow in
/-- At a squarefree index of the filter the coefficient is `2^{ω(n)}` times an integral element
(PROVED from the lower bound). -/
theorem evenCoeff_base {n : ℕ} (hn : Squarefree n) (h : S0Filter S 1 n) :
    ∃ y ∈ V.complexIntegers, evenCoeff G n = (2 : ℂ) ^ n.primeFactors.card * y := by
  rw [evenCoeff_squarefree G hn, ite_eq_left h]
  simpa only [zpow_zero, one_mul] using V.scaled_phase_factor (H.phase_mem n) (G.r n)
    0 n.primeFactors.card (fun hr => by simpa only [sub_zero, omegaN] using hlow n h hr)

include hS in
/-- **The recurrence (O.6) of the transported source** at every good prime, with
`ψ(q)/η(q) = (−1/q)` (PROVED from `evenCoeff_shell`, the eigenspace condition of the App E
witness). -/
theorem evenCoeff_recAt (q : ℕ) (hq : q.Prime) (hg : D.T₂.Good q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      @RecAt ℂ _ q ⟨hq⟩ ((G.P.η q : ℂ)) ε (apk W q) (evenCoeff G) := by
  let : Fact q.Prime := ⟨hq⟩
  have hqS : q ∉ S := fun h => (hq.coprime_iff_not_dvd.mp hg.2) ((mem_S_iff_dvd D hS hq).mp h)
  have hrec := evenCoeff_shell G hqS
  have hm : ((-1 : ℤ) : ZMod q) ≠ 0 := by simp
  refine ⟨legendreSym q (-1), legendreSym.eq_one_or_neg_one q hm, fun j => ?_⟩
  rw [hrec j]
  unfold divCoeff
  push_cast
  ring

theorem good_odd (q : ℕ) (hg : D.T₂.Good q) : Odd (q : ℤ) := by
  have h2 : 2 ∣ D.m₂ := dvd_trans (by decide : 2 ∣ (8 : ℕ)) D.eight₂
  exact_mod_cast hg.1.odd_of_ne_two (fun he => (hg.1.coprime_iff_not_dvd.mp hg.2) (he ▸ h2))

include H hS hlow in
/-- Every transported coefficient lies in the valuation ring (PROVED). -/
theorem evenCoeff_mem (n : ℕ) : evenCoeff G n ∈ V.complexIntegers := by
  refine all_mem_of_recurrence V.complexIntegers (G := D.T₂.Good) (ap := apk W)
    (fun j => H.eta_mem j) (evenCoeff_zero G) (evenCoeff_support D G hS) (fun j hj => ?_)
    (fun q hq hg => evenCoeff_recAt D G hS q hq hg) n
  by_cases h : S0Filter S 1 j
  · obtain ⟨y, hy, he⟩ := evenCoeff_base G H hlow hj h
    rw [he]
    exact V.complexIntegers.mul_mem (V.complexIntegers.pow_mem (ofNat_mem _ _) _) hy
  · rw [evenCoeff_off G hj h]
    exact V.complexIntegers.zero_mem

/-- The transported coefficients in the valuation ring. -/
def transportedLift (n : ℕ) : V.complexIntegers :=
  ⟨evenCoeff G n, evenCoeff_mem D G H hS hlow n⟩

/-- The character values of the transported source in the valuation ring. -/
def etaLift (n : ℕ) : V.complexIntegers := ⟨G.P.η n, H.eta_mem n⟩

theorem transportedLift_coe (n : ℕ) :
    (transportedLift D G H hS hlow n : ℂ) = evenCoeff G n := rfl

theorem etaLift_coe (n : ℕ) : (etaLift G H n : ℂ) = G.P.η n := rfl

/-- **The source hypotheses of the transported source at depth zero, at every truncation**
(PROVED: `sourceHyp_of_complex`; the recurrence `evenCoeff_recAt`, the support of the sieve, the
off-filter vanishing and the lower bound `hlow`). The good primes are those of the even labels
and the filter is the transported filter `S0Filter S 1` (tex 10288–10297, 9471–9483). -/
theorem transported_sourceHyp (t : ℕ) :
    SourceHyp t 0 (etaLift G H) D.T₂.Good (S0Filter S 1) (apk W)
      (transportedLift D G H hS hlow) := by
  have hap : ∀ p, D.T₂.Good p → apk W p ≡ p + 1 [ZMOD 4] := fun p hp =>
    apModFour_curve (W.kfin * ℓ) D.m₂ D.bad₂ p hp.1 hp.2
  obtain ⟨b, χ, hb, hχ, Hs⟩ := sourceHyp_of_complex V.complexIntegers
    (a := evenCoeff G) (η := fun j => (G.P.η j : ℂ)) (G := D.T₂.Good) (adm := S0Filter S 1)
    (ap := apk W) (δ := 0) (fun j => H.eta_mem j)
    (fun x y => by simp only [Nat.cast_mul, map_mul]) (by simp)
    (fun _ hp => hp.1) (good_odd D) hap (evenCoeff_zero G) (evenCoeff_support D G hS)
    (fun j hj h => evenCoeff_off G hj h)
    (fun j hj h => by
      simpa [← card_oddPart_of_squarefree hj, oddPart_of_squarefree hj] using
        evenCoeff_base G H hlow hj h)
    (fun q hq hg => evenCoeff_recAt D G hS q hq hg)
  have e1 : b = transportedLift D G H hS hlow := funext fun n => Subtype.ext (hb n)
  have e2 : χ = etaLift G H := funext fun n => Subtype.ext (hχ n)
  rw [← e1, ← e2]
  exact Hs t

include hS in
/-- **The phase condition at the good primes** (PROVED from the order of the App E character,
`PhaseOrigin.eta_order`, tex 7943–7944). -/
theorem transported_eta_phase (hG : PhaseOrigin G.P) {p : ℕ} (hp : D.T₂.Good p) :
    ∃ t : ℕ, etaLift G H p ^ (2 ^ t) = 1 := by
  obtain ⟨e, he⟩ := hG.eta_order
  have hpS : p ∉ S := fun h => (hp.1.coprime_iff_not_dvd.mp hp.2) ((mem_S_iff_dvd D hS hp.1).mp h)
  have hpN : p.Coprime G.P.N := hp.1.coprime_iff_not_dvd.mpr fun hd => hpS (G.P.hNS p hp.1 hd)
  let : NeZero G.P.N := ⟨fun h0 => by
    have := G.P.hN
    rw [h0] at hpN
    exact hp.1.one_lt.ne' (Nat.coprime_zero_right _ |>.mp hpN)⟩
  have hu : IsUnit (p : ZMod G.P.N) := (ZMod.isUnit_iff_coprime p _).mpr hpN
  have hη : (G.P.η p) ^ (2 ^ e) = 1 := by
    rw [← MulChar.pow_apply' G.P.η (pow_ne_zero e two_ne_zero), he, MulChar.one_apply hu]
  exact ⟨e, Subtype.ext (by simpa [etaLift] using hη)⟩

end Lift

end ZInQ.Manuscript.RC.EvenDensity
