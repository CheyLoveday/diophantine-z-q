import ZInQKernel.Contrib.OneProof.SelmerTwoPower
import ZInQKernel.Contrib.OneProof.MsAppELengths.CharacterLength

/-!
# At corank zero, `Sel_{2^∞}(E/ℚ) ≃ Ш(E/ℚ)[2^∞]`

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (`diophantine_zq.tex`
lines 7693–7694): "At corank zero the discrete Selmer group is finite, the Mordell–Weil rank is
zero, and its order is that of `Ш[2^∞]`."

This file proves the identification on the genuine objects of `SelmerTwoPower.lean`
(`selmerTwoPower E`, the classes of `H¹(G_ℚ, E(ℚˢ)[2^∞])` whose image in `H¹(G_ℚ, E(ℚˢ))` lies in
`sha E`), for an elliptic curve `E` over `ℚ` whose `Sel_{2^∞}` is finite (in particular at
`ℤ₂`-corank zero). No Mordell–Weil input is used. The argument is the classical one (Silverman,
*The Arithmetic of Elliptic Curves*, 2nd ed., X.4, with `E[m]` replaced by `E[2^∞]`):

* **`Sel_{2^∞}` is `2`-primary.** An odd `q` acts bijectively on `E(ℚˢ)[2^∞]`, hence
  (functoriality of `H¹`) injectively on `H¹(G_ℚ, E(ℚˢ)[2^∞])` (`nsmul_odd_injective_H1`). If
  `|Sel_{2^∞}| = 2^a q` with `q` odd, then `2^a` kills `Sel_{2^∞}`.
* **The map `H¹(G_ℚ, E[2^∞]) → H¹(G_ℚ, E)` has `2`-divisible kernel**
  (`exists_two_smul_of_inclH1_eq_zero`): if a cocycle `z` with values in `E[2^∞]` is the
  coboundary `σ ↦ σP − P` in `E(ℚˢ)`, choose `Q` with `2Q = P` (divisibility of `E(ℚˢ)`, the
  surjectivity in Tau Ceti's Kummer sequence `WeierstrassCurve.kummerShortExact`); then
  `σ ↦ σQ − Q` is a cocycle with values in `E[2^∞]`, in the kernel, and twice it is `z`. The
  kernel lies in `Sel_{2^∞}` (its image `0` lies in `Ш`), so it is killed by `2^a` and is
  divisible by `2^a`: it is zero.
* **The image is `Ш[2^∞]`.** A class of `Ш` killed by `2^k` lifts to `H¹(G_ℚ, E[2^k])` (Tau
  Ceti's `m`-descent sequence, `WeierstrassCurve.torsionCoeffInclH1_surjective`, Silverman
  X.4.2), and then to `H¹(G_ℚ, E[2^∞])`; the lift is Selmer because its image lies in `Ш`.
  Conversely the image of `Sel_{2^∞}` is `2`-primary because `Sel_{2^∞}` is.

## Main results

* `selmerShaEquiv` : `selmerTwoPower E ≃+ primaryComponent (sha E) 2` (finite `Sel_{2^∞}`);
* `selmerShaEquivOfCorankZero` : the same under `Z2Corank (selmerTwoPower E) 0`;
* `natCard_selmerTwoPower_eq`, `finite_shaTwoPrimary` : equal orders, finite `Ш[2^∞]`;
* `natCard_shaTwoPrimary_eq_two_pow` : `|Ш[2^∞]| = 2^{log₂ |Ш[2^∞]|}`;
* `length_characterModule_selmerTwoPower` :
  `ℓ_ℤ (Sel_{2^∞})^∨ = log₂ |Ш[2^∞]|` at corank zero.

All statements are PROVED (standard axioms only).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open TauCeti TauCeti.ContCohomology ZInQ.Manuscript.SelmerTwoPower Module

variable (E : WeierstrassCurve ℚ)

/-- The map `H¹(G_ℚ, E(ℚˢ)[2^∞]) → H¹(G_ℚ, E(ℚˢ))` induced by the inclusion. -/
abbrev inclH1 :
    H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) →+ H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff :=
  explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (twoPowerCoeffIncl E)
    continuous_of_discreteTopology

/-- `Ш(E/ℚ)[2^∞]`, the `2`-primary component of the genuine `Ш(E/ℚ)` of `SelmerTwoPower.lean`. -/
abbrev ShaTwoPrimary : AddSubgroup (sha E) :=
  AddCommGroup.primaryComponent (sha E) 2

/-! ### Odd multiplication on `E(ℚˢ)[2^∞]` and on its `H¹` -/

variable {E} in
/-- A Bézout identity for an odd `q` against a power of `2` killing `P`: `P = q • (a • P)` and
`q • P = 0 → P = 0`, packaged as the existence of `a, b : ℤ` with `q a + 2^k b = 1`. -/
theorem odd_bezout {q : ℕ} (hq : Odd q) (k : ℕ) :
    ∃ a b : ℤ, (q : ℤ) * a + ((2 ^ k : ℕ) : ℤ) * b = 1 := by
  have hcop : Nat.Coprime q (2 ^ k) :=
    Nat.gcd_pow_right_of_gcd_eq_one (Nat.coprime_two_right.mpr hq)
  refine ⟨Nat.gcdA q (2 ^ k), Nat.gcdB q (2 ^ k), ?_⟩
  have h := Nat.gcd_eq_gcd_ab q (2 ^ k)
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  exact h.symm

variable {E} in
/-- On a `2`-primary element, multiplication by an odd `q` has a left and right inverse. -/
theorem exists_zsmul_odd {q : ℕ} (hq : Odd q) (P : TwoPowerCoeff E) :
    ∃ a : ℤ, (q : ℤ) • (a • P) = P := by
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp P.2
  have hk' : (2 ^ k : ℕ) • P = 0 := Subtype.ext (by simpa using hk)
  obtain ⟨a, b, hab⟩ := odd_bezout hq k
  refine ⟨a, ?_⟩
  calc (q : ℤ) • (a • P) = ((q : ℤ) * a) • P := by rw [mul_zsmul]
    _ = ((q : ℤ) * a) • P + b • (((2 ^ k : ℕ) : ℤ) • P) := by
        rw [natCast_zsmul, hk', zsmul_zero, add_zero]
    _ = ((q : ℤ) * a + ((2 ^ k : ℕ) : ℤ) * b) • P := by
        rw [add_zsmul, ← mul_zsmul, mul_comm b]
    _ = P := by rw [hab, one_zsmul]

variable {E} in
/-- An odd `q` acts bijectively on `E(ℚˢ)[2^∞]`. -/
theorem nsmul_odd_bijective {q : ℕ} (hq : Odd q) :
    Function.Bijective (fun P : TwoPowerCoeff E => q • P) := by
  refine ⟨fun P P' h => ?_, fun P => ?_⟩
  · have h0 : q • (P - P') = 0 := by rw [nsmul_sub]; exact sub_eq_zero.mpr h
    obtain ⟨a, ha⟩ := exists_zsmul_odd hq (P - P')
    have : P - P' = 0 :=
      calc P - P' = (q : ℤ) • (a • (P - P')) := ha.symm
        _ = a • ((q : ℤ) • (P - P')) := zsmul_comm _ _ _
        _ = 0 := by rw [natCast_zsmul, h0, zsmul_zero]
    exact sub_eq_zero.mp this
  · obtain ⟨a, ha⟩ := exists_zsmul_odd hq P
    exact ⟨a • P, by simpa [natCast_zsmul] using ha⟩

/-- Multiplication by an odd `q` on `E(ℚˢ)[2^∞]` as an additive automorphism. -/
def oddSmulEquiv {q : ℕ} (hq : Odd q) : TwoPowerCoeff E ≃+ TwoPowerCoeff E :=
  AddEquiv.ofBijective (nsmulAddMonoidHom q) (nsmul_odd_bijective hq)

/-- **An odd `q` acts injectively on `H¹(G_ℚ, E(ℚˢ)[2^∞])`**: the coefficient automorphism
`q • ·` induces `q • ·` on `H¹` (Tau Ceti `explicitCoeff1_eq_nsmul`), and an automorphism of the
coefficients induces an automorphism of `H¹`. -/
theorem nsmul_odd_injective_H1 {q : ℕ} (hq : Odd q) :
    Function.Injective (fun c : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) => q • c) := by
  have hequiv : ∀ (g : AbsoluteGaloisGroup ℚ) (m : TwoPowerCoeff E),
      oddSmulEquiv E hq (g • m) = g • oddSmulEquiv E hq m := fun g m => by
    show q • (g • m) = g • (q • m)
    exact (smul_comm g q m).symm
  let e := explicitCoeff1Equiv (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (oddSmulEquiv E hq)
    continuous_of_discreteTopology continuous_of_discreteTopology hequiv
  have he : ∀ c, e c = q • c := fun c => by
    rw [explicitCoeff1Equiv_apply]
    exact explicitCoeff1_eq_nsmul _ _ _ _ (fun _ => rfl) c
  intro c c' h
  apply e.injective
  rw [he, he]
  exact h

/-! ### The kernel of `H¹(E[2^∞]) → H¹(E)` is `2`-divisible -/

/-- `E(ℚˢ)` is `2`-divisible (the surjectivity of Tau Ceti's Kummer sequence for `m = 2`). -/
theorem exists_two_nsmul_eq [E.IsElliptic] (P : E.PointCoeff) : ∃ Q : E.PointCoeff, 2 • Q = P := by
  have h2 : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨Q, hQ⟩ := (E.kummerShortExact 2 h2).proj_surjective P
  exact ⟨Q, by simpa using hQ⟩

/-- **The kernel of `H¹(G_ℚ, E[2^∞]) → H¹(G_ℚ, E)` is `2`-divisible, within itself.** If the
image of `c` vanishes, then `c = 2 • c'` with the image of `c'` vanishing too. -/
theorem exists_two_smul_of_inclH1_eq_zero [E.IsElliptic]
    {c : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)} (hc : inclH1 E c = 0) :
    ∃ c', inclH1 E c' = 0 ∧ 2 • c' = c := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
  have hz := hc
  rw [inclH1, explicitCoeff1_mk, H1pi_eq_zero_iff] at hz
  obtain ⟨P, hP⟩ := hz
  have hPσ : ∀ σ : AbsoluteGaloisGroup ℚ, σ • P - P = ((z : AbsoluteGaloisGroup ℚ →
      TwoPowerCoeff E) σ : E.PointCoeff) := fun σ => by
    have := congrFun hP σ
    rw [d0_apply] at this
    exact this
  obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq E P
  have hmem : ∀ σ : AbsoluteGaloisGroup ℚ,
      σ • Q - Q ∈ AddCommGroup.primaryComponent E.PointCoeff 2 := fun σ => by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp
      ((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ).2
    have h2 : 2 • (σ • Q - Q) = ((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ :
        E.PointCoeff) := by
      rw [nsmul_sub, smul_comm (2 : ℕ) σ Q, hQ, hPσ σ]
    refine AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, ?_⟩
    rw [pow_succ, ← smul_smul, h2, hk]
  let w : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E := fun σ => ⟨σ • Q - Q, hmem σ⟩
  have hw : w ∈ Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) :=
    mem_Z1_of_injective_comp_eq_d0 (φ := (AddCommGroup.primaryComponent E.PointCoeff 2).subtype)
      Subtype.val_injective (fun g a => coe_smul_twoPowerCoeff E g a) (b := Q) (fun _ => rfl)
  refine ⟨((⟨w, hw⟩ : Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)) :
    H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)), ?_, ?_⟩
  · rw [inclH1, explicitCoeff1_mk, H1pi_eq_zero_iff]
    refine ⟨Q, funext fun σ => ?_⟩
    rfl
  · rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    refine Subtype.ext (funext fun σ => Subtype.ext ?_)
    show (2 • (σ • Q - Q) : E.PointCoeff) = _
    rw [nsmul_sub, smul_comm (2 : ℕ) σ Q, hQ, hPσ σ]

/-! ### Finite `Sel_{2^∞}` -/

section Finite

variable [hfin : Finite (selmerTwoPower E)]

/-- The `2`-part exponent of `|Sel_{2^∞}|`: `|Sel_{2^∞}| = 2^a q` with `q` odd. -/
theorem exists_card_selmer :
    ∃ a q : ℕ, Odd q ∧ Nat.card (selmerTwoPower E) = 2 ^ a * q :=
  Nat.exists_eq_two_pow_mul_odd Nat.card_pos.ne'

/-- **`Sel_{2^∞}` is killed by a power of `2`.** -/
theorem exists_two_pow_kills_selmer :
    ∃ a : ℕ, ∀ c ∈ selmerTwoPower E, 2 ^ a • c = 0 := by
  obtain ⟨a, q, hq, hcard⟩ := exists_card_selmer E
  refine ⟨a, fun c hc => ?_⟩
  have h0 : Nat.card (selmerTwoPower E) • (⟨c, hc⟩ : selmerTwoPower E) = 0 := card_nsmul_eq_zero'
  have h1 : q • (2 ^ a • c) = q • (0 : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)) := by
    rw [smul_zero, smul_smul, mul_comm, ← hcard]
    exact congrArg Subtype.val h0
  exact nsmul_odd_injective_H1 E hq h1

/-- **`H¹(G_ℚ, E[2^∞]) → H¹(G_ℚ, E)` is injective** when `Sel_{2^∞}` is finite. -/
theorem inclH1_eq_zero_iff [E.IsElliptic] {c : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)} :
    inclH1 E c = 0 ↔ c = 0 := by
  refine ⟨fun hc => ?_, fun h => h ▸ map_zero _⟩
  obtain ⟨a, ha⟩ := exists_two_pow_kills_selmer E
  have hdiv : ∀ n : ℕ, ∃ c', inclH1 E c' = 0 ∧ 2 ^ n • c' = c := by
    intro n
    induction n with
    | zero => exact ⟨c, hc, by simp⟩
    | succ n ih =>
      obtain ⟨c₁, hc₁, rfl⟩ := ih
      obtain ⟨c₂, hc₂, rfl⟩ := exists_two_smul_of_inclH1_eq_zero E hc₁
      exact ⟨c₂, hc₂, by rw [smul_smul, pow_succ]⟩
  obtain ⟨c', hc', rfl⟩ := hdiv a
  have hsel : c' ∈ selmerTwoPower E := by
    rw [selmerTwoPower, AddSubgroup.mem_comap]
    exact hc' ▸ (sha E).zero_mem
  exact ha c' hsel

/-- The map `Sel_{2^∞} → Ш[2^∞]`. -/
def selmerShaHom : selmerTwoPower E →+ ShaTwoPrimary E where
  toFun c := ⟨⟨inclH1 E c, c.2⟩, by
    obtain ⟨a, ha⟩ := exists_two_pow_kills_selmer E
    refine AddCommGroup.mem_primaryComponent.mpr ⟨a, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← map_nsmul, ha c c.2, map_zero]
    rfl⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coe_selmerShaHom (c : selmerTwoPower E) :
    ((selmerShaHom E c : sha E) : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) = inclH1 E c :=
  rfl

theorem selmerShaHom_injective [E.IsElliptic] : Function.Injective (selmerShaHom E) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have : inclH1 E c = 0 := by
    have := congrArg (fun y : ShaTwoPrimary E => ((y : sha E) : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)) hc
    simpa [coe_selmerShaHom] using this
  exact Subtype.ext ((inclH1_eq_zero_iff E).mp this)

omit hfin in
/-- A class of `Ш` killed by `2^k` is the image of a class of `H¹(G_ℚ, E[2^∞])` (Tau Ceti's
`m`-descent sequence at `m = 2^k`, then `E[2^k] ⊆ E[2^∞]`). -/
theorem exists_inclH1_eq [E.IsElliptic] {d : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff} {k : ℕ}
    (hd : 2 ^ k • d = 0) : ∃ c, inclH1 E c = d := by
  have hm : IsUnit ((2 ^ k : ℕ) : ℚ) := by
    rw [Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)).pow k
  obtain ⟨e, he⟩ := E.torsionCoeffInclH1_surjective (2 ^ k) hm
    ⟨d, AddSubgroup.torsionBy.nsmul_iff.mpr hd⟩
  have hed : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ k))
      (E.torsionCoeffIncl (2 ^ k)) continuous_of_discreteTopology e = d :=
    (E.coe_torsionCoeffInclH1 (2 ^ k) e).symm.trans (congrArg Subtype.val he)
  refine ⟨explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ k))
    (torsionToTwoPower E k) continuous_of_discreteTopology e, ?_⟩
  rw [← hed, inclH1, ← twoPowerCoeffIncl_comp_torsionToTwoPower, explicitCoeff1_comp]
  rfl

theorem selmerShaHom_surjective [E.IsElliptic] : Function.Surjective (selmerShaHom E) := by
  rintro ⟨y, hy⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hy
  have hd : 2 ^ k • (y : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) = 0 := by
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨c, hc⟩ := exists_inclH1_eq E hd
  have hsel : c ∈ selmerTwoPower E := by
    rw [selmerTwoPower, AddSubgroup.mem_comap]
    exact hc ▸ y.2
  exact ⟨⟨c, hsel⟩, Subtype.ext (Subtype.ext hc)⟩

/-- **`Sel_{2^∞}(E/ℚ) ≃ Ш(E/ℚ)[2^∞]`** for an elliptic curve with finite `Sel_{2^∞}`. -/
def selmerShaEquiv [E.IsElliptic] : selmerTwoPower E ≃+ ShaTwoPrimary E :=
  AddEquiv.ofBijective (selmerShaHom E) ⟨selmerShaHom_injective E, selmerShaHom_surjective E⟩

/-- `Ш(E/ℚ)[2^∞]` is finite. -/
theorem finite_shaTwoPrimary [E.IsElliptic] : Finite (ShaTwoPrimary E) :=
  Finite.of_equiv _ (selmerShaEquiv E).toEquiv

/-- `|Sel_{2^∞}(E/ℚ)| = |Ш(E/ℚ)[2^∞]|`. -/
theorem natCard_selmerTwoPower_eq [E.IsElliptic] :
    Nat.card (selmerTwoPower E) = Nat.card (ShaTwoPrimary E) :=
  Nat.card_congr (selmerShaEquiv E).toEquiv

end Finite

/-! ### Corank zero -/

/-- At `ℤ₂`-corank zero `Sel_{2^∞}` is finite. -/
theorem finite_selmerTwoPower_of_corankZero (h : Z2Corank (selmerTwoPower E) 0) :
    Finite (selmerTwoPower E) := by
  obtain ⟨F, _, _, ⟨e⟩⟩ := h
  have : Finite (Fin 0 → Q2Z2) := Finite.of_subsingleton
  exact Finite.of_equiv _ e.symm.toEquiv

/-- **`Sel_{2^∞}(E/ℚ) ≃ Ш(E/ℚ)[2^∞]` at `ℤ₂`-corank zero** (tex 7693–7694). -/
def selmerShaEquivOfCorankZero [E.IsElliptic] (h : Z2Corank (selmerTwoPower E) 0) :
    selmerTwoPower E ≃+ ShaTwoPrimary E :=
  haveI := finite_selmerTwoPower_of_corankZero E h
  selmerShaEquiv E

/-! ### The order of `Ш[2^∞]` and lengths -/

/-- A finite `2`-primary group has order `2^{log₂ order}`. -/
theorem natCard_shaTwoPrimary_eq_two_pow [Finite (ShaTwoPrimary E)] :
    Nat.card (ShaTwoPrimary E) =
      2 ^ (Nat.card (ShaTwoPrimary E)).primeFactorsList.length := by
  refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' d hdvd
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp g.2
  have h1 : addOrderOf g ∣ 2 ^ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext hk)
  rw [hg] at h1
  exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h1)

/-- `log₂ |Ш[2^∞]|` is the number of prime factors of `|Ш[2^∞]|`. -/
theorem log_natCard_shaTwoPrimary [Finite (ShaTwoPrimary E)] :
    Nat.log 2 (Nat.card (ShaTwoPrimary E)) =
      (Nat.card (ShaTwoPrimary E)).primeFactorsList.length := by
  conv_lhs => rw [natCard_shaTwoPrimary_eq_two_pow E]
  exact Nat.log_pow (by norm_num) _

/-- **`ℓ_ℤ Ш(E/ℚ)[2^∞] = log₂ |Ш(E/ℚ)[2^∞]|`** for finite `Ш[2^∞]`. -/
theorem length_shaTwoPrimary [Finite (ShaTwoPrimary E)] :
    length ℤ (ShaTwoPrimary E) = (Nat.log 2 (Nat.card (ShaTwoPrimary E)) : ℕ∞) := by
  rw [log_natCard_shaTwoPrimary, ZInQ.Manuscript.MsAppELengths.length_eq_primeFactors]

end ZInQ.Manuscript.Ms2AppE
