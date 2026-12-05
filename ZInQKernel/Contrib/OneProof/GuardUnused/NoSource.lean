import ZInQKernel.Contrib.OneProof.Ms7E3.Adapter
import ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate4
import ZInQKernel.Contrib.CloudB3RC53.Finiteness.TwoInSupportCompositum
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.Kummer.SqrtMem

/-!
# No genuine stage source at an address with an unused prime

`Ms7E3.E3Gap_genuineStageSource src` asks for an address `x`, a moving character `Ψ`, a staged
presentation `P` at `x` and square roots `sq i q ∈ K_{S₀ i}` of every `q*` (`q ∈ F.Q`). If some
`q ∈ F.Q` is unused at `x`, `P.hps` puts `q` in `P.ps`, so `P.places` gives a split pair of places
`v, v'` above `q` with residue field of size `q`, and `P.hw` says `v ∉ S₀ i`. Then:

* `q*` has `v`-adic valuation exactly one (`qstar_mem_not_mem_sq`): `C.K = ℚ(r)` with
  `r² = k`, `q ∤ 2k`, so `q` is unramified in `C.K` (radical criterion, `isUnramifiedIn_of_pow_eq`);
* a square root of an element of valuation one cannot lie in `K_S` for `v ∉ S`
  (`false_of_sq_mem_unramifiedOutside`): it lies in a finite `L` unramified at `v`
  (`finiteUnramifiedSupport_proof`), and at a prime `Q | v` of `𝒪_L` with `e(Q|v) = 1` the element
  would have even `Q`-adic valuation (`map_le_sq_of_sq_eq`).

So no source meets the guard at such an address (`not_genuineStageSource_of_unused`), for every
`Ψ`. With the pull-back construction (`exists_final_no_allActive`, restated below) this gives a
final family on which no source meets the guard at any address
(`exists_final_not_genuineStageSource`).
-/

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.GuardUnused

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.RankCounts (IsUnramifiedOutside unramifiedOutside)
open ZInQ.Manuscript.RC.CoefModules (KS)

/-! ## Valuation one is not a square at a prime with ramification index one -/

/-- **Ideal form.** If `a ∈ P \ P²` (`A` Dedekind) and `a = y²` in `B`, then
`P B ≤ Q²` at every maximal `Q` of `B` over `P`. PROVED. -/
theorem map_le_sq_of_sq_eq {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
    [Algebra A B] {P : Ideal A} {Q : Ideal B} [hQ : Q.IsMaximal] [Q.LiesOver P]
    {a : A} (ha : a ∈ P) (ha2 : a ∉ P ^ 2) {y : B} (hy : y ^ 2 = algebraMap A B a) :
    Ideal.map (algebraMap A B) P ≤ Q ^ 2 := by
  have hPQ : P = Q.comap (algebraMap A B) := (Ideal.under_def A Q) ▸ Ideal.LiesOver.over
  have haQ : algebraMap A B a ∈ Q := by rw [hPQ] at ha; exact ha
  have hyQ : y ∈ Q := hQ.isPrime.mem_of_pow_mem 2 (hy ▸ haQ)
  have haQ2 : algebraMap A B a ∈ Q ^ 2 := hy ▸ Ideal.pow_mem_pow hyQ 2
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr ha)
  have hJP : ¬ J ≤ P := by
    intro h
    apply ha2
    have : Ideal.span {a} ≤ P ^ 2 := by rw [hJ, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self a)
  obtain ⟨j, hjJ, hjP⟩ := Set.not_subset.mp hJP
  have hjQ : algebraMap A B j ∉ Q := fun h => hjP (by rw [hPQ]; exact h)
  obtain ⟨t, i, hi, hti⟩ := hQ.exists_inv hjQ
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  have hpj : p * j ∈ Ideal.span {a} := hJ ▸ Ideal.mul_mem_mul hp hjJ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hpj
  have h1 : algebraMap A B p * algebraMap A B j ∈ Q ^ 2 := by
    rw [← map_mul, ← hc, map_mul]; exact Ideal.mul_mem_left _ _ haQ2
  have hpQ : algebraMap A B p ∈ Q := by rw [hPQ] at hp; exact hp
  have h2 : algebraMap A B p * i ∈ Q ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hpQ hi
  show algebraMap A B p ∈ Q ^ 2
  have e : algebraMap A B p = t * (algebraMap A B p * algebraMap A B j) + algebraMap A B p * i := by
    linear_combination (-(algebraMap A B p)) * hti
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h2

/-- An unramified prime of a Dedekind extension has `e = 1` in the `ramificationIdx'` sense.
PROVED. -/
theorem ramificationIdx'_eq_one {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [IsDedekindDomain B] [Module.IsTorsionFree A B] [Algebra.EssFiniteType A B] {P : Ideal A}
    {Q : Ideal B} [Q.IsPrime] [Q.LiesOver P] (hP0 : P ≠ ⊥) [Algebra.IsUnramifiedAt A Q] :
    P.ramificationIdx' Q = 1 := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hP0]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-! ## No square root of a valuation-one element in `K_S` -/

/-- **A square root of an element of `v`-adic valuation one is not in `K_S` for `v ∉ S`.** PROVED. -/
theorem false_of_sq_mem_unramifiedOutside (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S)
    {a : 𝓞 K} (ha : a ∈ v.asIdeal) (ha2 : a ∉ v.asIdeal ^ 2) (x : KS K S)
    (hx : (x : AlgebraicClosure K) ^ 2 = algebraMap K (AlgebraicClosure K) (a : K)) : False := by
  obtain ⟨L, hfin, hU, hxL⟩ := ZInQ.Contrib.CloudB3RC53.Finiteness.finiteUnramifiedSupport_proof K S x
  have hUn := (ZInQ.Contrib.CloudB3RC53.RankCounts.KummerS.isUnramifiedOutside_iff K S L).mp hU v hv
  let x' : L := ⟨x, hxL⟩
  have hx' : x' ^ 2 = algebraMap K L (a : K) := Subtype.ext (by simpa using hx)
  have hint : IsIntegral ℤ x' := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hx']
    exact (a.2).map (IsScalarTower.toAlgHom ℤ K L)
  let y : 𝓞 L := ⟨x', hint⟩
  have hy : y ^ 2 = algebraMap (𝓞 K) (𝓞 L) a := by
    apply RingOfIntegers.ext
    change x' ^ 2 = _
    rw [hx']
    rfl
  obtain ⟨Q, hQm, hQo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 K) (S := 𝓞 L) v.asIdeal
  have hUA : Algebra.IsUnramifiedAt (𝓞 K) Q := hUn Q hQm.isPrime hQo
  have hle : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr ((Ideal.under_def (𝓞 K) Q) ▸ hQo.over).le
  have he : v.asIdeal.ramificationIdx' Q = 1 := ramificationIdx'_eq_one v.ne_bot
  exact ((Ideal.ramificationIdx'_ne_one_iff hle).mpr (map_le_sq_of_sq_eq ha ha2 hy)) he

/-! ## `q*` has valuation one at a place of residue size `q` -/

/-- Coprime integers cannot both lie in a proper ideal. PROVED. -/
theorem false_of_int_mem {R : Type*} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) {q : ℕ}
    (hq : q.Prime) {z : ℤ} (hz : ¬ (q : ℤ) ∣ z) (hqI : (q : R) ∈ I) (hzI : (z : R) ∈ I) : False := by
  have hcop : IsCoprime (q : ℤ) z := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).mpr hz
  obtain ⟨u, w, huw⟩ := hcop
  apply hI
  rw [Ideal.eq_top_iff_one]
  have : ((u * q + w * z : ℤ) : R) = 1 := by rw [huw, Int.cast_one]
  rw [← this]
  push_cast
  exact I.add_mem (I.mul_mem_left _ (by exact_mod_cast hqI)) (I.mul_mem_left _ hzI)

/-- In `K = ℚ(r)`, `r² = k`, at a place `v` with `|𝒪_K / v| = q` for an odd prime
`q ∤ k`: `q* ∈ v \ v²`. PROVED. -/
theorem qstar_mem_not_mem_sq (K : Type) [Field K] [NumberField K] {k : ℤ} (r : K)
    (hr : r ^ 2 = (k : K)) (hgen : Algebra.adjoin ℚ {r} = ⊤) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : ¬ (q : ℤ) ∣ k) (v : HeightOneSpectrum (𝓞 K))
    (hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = q) :
    ((qstar q : ℤ) : 𝓞 K) ∈ v.asIdeal ∧ ((qstar q : ℤ) : 𝓞 K) ∉ v.asIdeal ^ 2 := by
  have hvt : v.asIdeal ≠ ⊤ := v.isPrime.ne_top
  -- `q ∈ v`
  have hqv : (q : 𝓞 K) ∈ v.asIdeal := by
    let _ := Ideal.Quotient.field v.asIdeal
    have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have h0 := FiniteField.cast_card_eq_zero (𝓞 K ⧸ v.asIdeal)
    rw [← Nat.card_eq_fintype_card, hcard] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h0
  -- `q ∤ 2k`
  have hq2k : ¬ (q : ℤ) ∣ 2 * k := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast h))
    · exact hk h
  -- `q` is unramified in `K`
  have hrint : IsIntegral ℤ r := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hr]
    exact isIntegral_algebraMap
  let α : 𝓞 K := ⟨r, hrint⟩
  have hadj : IntermediateField.adjoin ℚ {(α : K)} = ⊤ :=
    Eq.symm (IntermediateField.eq_adjoin_of_eq_algebra_adjoin ℚ {r} ⊤ (Eq.symm hgen))
  have hα : α ^ 2 = algebraMap (𝓞 ℚ) (𝓞 K) (k : 𝓞 ℚ) := by
    apply RingOfIntegers.ext
    rw [map_intCast]
    push_cast
    exact hr
  set p : Ideal (𝓞 ℚ) := v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) with hp
  have hnp : ((2 : ℕ) : 𝓞 ℚ) * (k : 𝓞 ℚ) ∉ p := by
    intro h
    rw [hp, Ideal.mem_comap, map_mul, map_natCast, map_intCast] at h
    have h' : ((2 * k : ℤ) : 𝓞 K) ∈ v.asIdeal := by exact_mod_cast h
    exact false_of_int_mem hvt hq hq2k hqv h'
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) p := TauCeti.NumberField.isUnramifiedIn_of_pow_eq hadj hα hnp
  have hlo : v.asIdeal.LiesOver p := ⟨by rw [Ideal.under_def]⟩
  have hUA : Algebra.IsUnramifiedAt (𝓞 ℚ) v.asIdeal := hunr v.asIdeal v.isPrime hlo
  have hp0 : p ≠ ⊥ := by
    intro h
    have hqp : ((q : ℕ) : 𝓞 ℚ) ∈ p := by simpa [hp] using hqv
    rw [h, Ideal.mem_bot] at hqp
    exact hq.ne_zero (by exact_mod_cast hqp)
  have he : p.ramificationIdx' v.asIdeal = 1 := ramificationIdx'_eq_one hp0
  have hle : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p ≤ v.asIdeal := Ideal.map_comap_le
  have hnle := mt (Ideal.ramificationIdx'_ne_one_iff hle).mpr (not_not.mpr he)
  -- `q ∉ v²`
  have hq2v : (q : 𝓞 K) ∉ v.asIdeal ^ 2 := by
    intro hsq
    apply hnle
    rw [Ideal.map_le_iff_le_comap]
    intro m hm
    set z : ℤ := Rat.ringOfIntegersEquiv m
    have hmz : m = (z : 𝓞 ℚ) :=
      (Rat.ringOfIntegersEquiv.symm_apply_apply m).symm.trans (map_intCast _ z)
    have hzv : (z : 𝓞 K) ∈ v.asIdeal := by
      have := hm
      rw [hp, Ideal.mem_comap, hmz, map_intCast] at this
      exact this
    have hdvd : (q : ℤ) ∣ z := by
      by_contra hn
      exact false_of_int_mem hvt hq hn hqv hzv
    obtain ⟨t, ht⟩ := hdvd
    rw [Ideal.mem_comap, hmz, map_intCast, ht]
    push_cast
    exact Ideal.mul_mem_right _ _ hsq
  -- `q* = ± q`
  have hsign : ((-1 : 𝓞 K) ^ ((q - 1) / 2)) * ((-1 : 𝓞 K) ^ ((q - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqs : ((qstar q : ℤ) : 𝓞 K) = (-1 : 𝓞 K) ^ ((q - 1) / 2) * (q : 𝓞 K) := by
    simp [qstar]
  refine ⟨hqs ▸ v.asIdeal.mul_mem_left _ hqv, fun h => hq2v ?_⟩
  have := (v.asIdeal ^ 2).mul_mem_left ((-1 : 𝓞 K) ^ ((q - 1) / 2)) h
  rwa [hqs, ← mul_assoc, hsign, one_mul] at this

/-! ## The guard at an address with an unused prime -/

/-- **No source meets the old guard at an address with an unused prime**, for every `Ψ`:
if every address of `F` has an unused prime, `E3Gap_genuineStageSource src` fails for every
source `src`. PROVED. -/
theorem not_genuineStageSource_of_unused {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {N : Type}
    [Fintype N] [DecidableEq N] (src : Ms7E3.HomotopyFamilySource F.b N)
    (hun : ∀ y : Addr F.b, (unusedAt F y).Nonempty) :
    ¬ Ms7E3.E3Gap_genuineStageSource (C := C) (D := D) src := by
  rintro ⟨x, Ψ, P, sq, hsq, -, -, -⟩
  have : NumberField C.K := C.numberField
  obtain ⟨q, hq⟩ := hun x
  have hqF : q ∈ F.Q := (Finset.mem_filter.mp hq).1
  rw [← P.hps, List.mem_toFinset] at hq
  obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hq
  have hsp := P.places 0 i hi
  rw [List.getD_eq_getElem _ _ hi, hiq] at hsp
  obtain ⟨hmem, hnot⟩ := qstar_mem_not_mem_sq C.K P.r P.hr P.hgen (P.hprime q hqF).1
    (P.hprime q hqF).2 (P.split q hqF).1 _ hsp.card
  refine false_of_sq_mem_unramifiedOutside C.K (P.S₀ 0) _ (P.hw 0 _) hmem hnot (sq 0 ⟨q, hqF⟩) ?_
  have := congrArg (fun z : KS C.K (P.S₀ 0) => (z : AlgebraicClosure C.K)) (hsq 0 ⟨q, hqF⟩)
  simpa using this

/-! ## The pull-back construction, restated

The pull-back construction is restated from an earlier review of the guard:
`FinalFamilyAt` is closed under pulling a family
back along an injective linear map `𝔽₂² → 𝔽₂^b` (keeping the primes whose pulled-back form is
nonzero); along the plane `y ↦ y₀ u + y₁ w` through three primes with value pattern `(1,0,1)` at `u`
and `(0,1,1)` at `w`, every address of the pull-back has an unused prime. -/

/-- The pull-back of a family along a linear map `𝔽₂² → 𝔽₂^b`, keeping the primes with nonzero
pulled-back form. -/
def pull (F : Family) (φ : Addr 2 →ₗ[ZMod 2] Addr F.b) : Family where
  b := 2
  Q := F.Q.filter (fun q => (F.lam q).comp φ ≠ 0)
  lam := fun q => (F.lam q).comp φ

/-- The members are unchanged: `h''_y = h_{φ y}`. PROVED. -/
theorem pull_h (F : Family) (φ : Addr 2 →ₗ[ZMod 2] Addr F.b) (y : Addr 2) :
    (pull F φ).h y = F.h (φ y) := by
  show ∏ q ∈ F.Q.filter (fun q => (F.lam q).comp φ ≠ 0), qstar q ^ (((F.lam q).comp φ) y).val =
    ∏ q ∈ F.Q, qstar q ^ (F.lam q (φ y)).val
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs with hq
  · rfl
  · have h0 : F.lam q (φ y) = 0 := by
      have := congrArg (fun f : Addr 2 →ₗ[ZMod 2] ZMod 2 => f y) (not_not.mp hq)
      simpa using this
    rw [h0, ZMod.val_zero, pow_zero]

/-- **`FinalFamilyAt` is closed under injective pull-backs.** PROVED. -/
theorem finalFamilyAt_pull {ℓ : ℕ} (D : RCData ℓ) {Co Ce : ℤ} {F : Family}
    (hF : D.FinalFamilyAt Co Ce F) (φ : Addr 2 →ₗ[ZMod 2] Addr F.b) (hφ : Function.Injective φ) :
    D.FinalFamilyAt Co Ce (pull F φ) := by
  obtain ⟨hadm, hx⟩ := hF
  refine ⟨fun q hq => ?_, fun y hy => ?_⟩
  · have hq' : q ∈ F.Q ∧ (F.lam q).comp φ ≠ 0 := Finset.mem_filter.mp hq
    obtain ⟨h1, h2, h3, h4, _⟩ := hadm q hq'.1
    exact ⟨h1, h2, h3, h4, hq'.2⟩
  · have key : ∀ z : Addr 2, z ≠ 0 → φ z ≠ 0 := fun z hz h => hz (hφ (h.trans (map_zero φ).symm))
    have hφy : φ y ≠ 0 := key y hy
    have := hx (φ y) hφy
    rw [← pull_h F φ y] at this
    exact this

/-- The plane map `y ↦ y₀ u + y₁ w`. -/
def plane {b : ℕ} (u w : Addr b) : Addr 2 →ₗ[ZMod 2] Addr b :=
  (LinearMap.proj 0 : Addr 2 →ₗ[ZMod 2] ZMod 2).smulRight u +
    (LinearMap.proj 1 : Addr 2 →ₗ[ZMod 2] ZMod 2).smulRight w

theorem plane_apply {b : ℕ} (u w : Addr b) (y : Addr 2) : plane u w y = y 0 • u + y 1 • w := by
  simp [plane]

theorem lam_plane (F : Family) (u w : Addr F.b) (q : ℕ) (y : Addr 2) :
    F.lam q (plane u w y) = y 0 * F.lam q u + y 1 * F.lam q w := by
  rw [plane_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem plane_injective (F : Family) {q1 q2 : ℕ} {u w : Addr F.b}
    (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0) (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) :
    Function.Injective (plane u w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have e1 := lam_plane F u w q1 y
  have e2 := lam_plane F u w q2 y
  rw [hy, map_zero, hu1, hw1] at e1
  rw [hy, map_zero, hu2, hw2] at e2
  simp only [mul_one, mul_zero, add_zero, zero_add] at e1 e2
  funext i
  fin_cases i
  · exact e1.symm
  · exact e2.symm

/-- **No all-active address**: in the pull-back every address has an unused prime. PROVED. -/
theorem pull_unused_nonempty (F : Family) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q)
    (h3 : q3 ∈ F.Q) {u w : Addr F.b}
    (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0) (hu3 : F.lam q3 u = 1)
    (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1) (y : Addr 2) :
    (unusedAt (pull F (plane u w)) y).Nonempty := by
  have hne : ∀ q, (∃ z : Addr 2, F.lam q (plane u w z) ≠ 0) → (F.lam q).comp (plane u w) ≠ 0 := by
    rintro q ⟨z, hz⟩ h
    exact hz (by simpa using congrArg (fun f : Addr 2 →ₗ[ZMod 2] ZMod 2 => f z) h)
  have mem : ∀ q, q ∈ F.Q → (∃ z : Addr 2, F.lam q (plane u w z) ≠ 0) →
      F.lam q (plane u w y) = 0 → q ∈ unusedAt (pull F (plane u w)) y := by
    intro q hq hz hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq, hne q hz⟩, hy⟩
  have z10 : F.lam q1 (plane u w ![1, 0]) ≠ 0 := by
    rw [lam_plane, hu1, hw1]; decide
  have z01 : F.lam q2 (plane u w ![0, 1]) ≠ 0 := by
    rw [lam_plane, hu2, hw2]; decide
  have z10' : F.lam q3 (plane u w ![1, 0]) ≠ 0 := by
    rw [lam_plane, hu3, hw3]; decide
  rcases zmod2_cases (y 0) with a | a <;> rcases zmod2_cases (y 1) with c | c
  · exact ⟨q1, mem q1 h1 ⟨_, z10⟩ (by rw [lam_plane, hu1, hw1, a, c]; decide)⟩
  · exact ⟨q1, mem q1 h1 ⟨_, z10⟩ (by rw [lam_plane, hu1, hw1, a, c]; decide)⟩
  · exact ⟨q2, mem q2 h2 ⟨_, z01⟩ (by rw [lam_plane, hu2, hw2, a, c]; decide)⟩
  · exact ⟨q3, mem q3 h3 ⟨_, z10'⟩ (by rw [lam_plane, hu3, hw3, a, c]; decide)⟩

/-- **A final family with no all-active address**, from any final family carrying the value
pattern. PROVED. -/
theorem exists_final_no_allActive {ℓ : ℕ} (D : RCData ℓ) {Co Ce : ℤ} {F : Family}
    (hF : D.FinalFamilyAt Co Ce F) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q) (h3 : q3 ∈ F.Q)
    {u w : Addr F.b} (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0) (hu3 : F.lam q3 u = 1)
    (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1) :
    ∃ F' : Family, D.FinalFamilyAt Co Ce F' ∧ ∀ y : Addr F'.b, (unusedAt F' y).Nonempty :=
  ⟨pull F (plane u w), finalFamilyAt_pull D hF _ (plane_injective F hu1 hu2 hw1 hw2),
    pull_unused_nonempty F h1 h2 h3 hu1 hu2 hu3 hw1 hw2 hw3⟩

/-- **A final family on which no source meets the old guard at any address.**
From any final family carrying the value pattern, the pull-back `F'` is a final family (same `D`,
`C_o`, `C_e`) such that for every source `src` over `F'`, `E3Gap_genuineStageSource src` fails
(every `x`, `Ψ`, presentation and square roots). PROVED. -/
theorem exists_final_not_genuineStageSource {ℓ : ℕ}
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} (D : RCData ℓ) {Co Ce : ℤ} {F : Family}
    (hF : D.FinalFamilyAt Co Ce F) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q) (h3 : q3 ∈ F.Q)
    {u w : Addr F.b} (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0) (hu3 : F.lam q3 u = 1)
    (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1) :
    ∃ F' : Family, D.FinalFamilyAt Co Ce F' ∧
      ∀ (N : Type) [Fintype N] [DecidableEq N] (src : Ms7E3.HomotopyFamilySource F'.b N),
        ¬ Ms7E3.E3Gap_genuineStageSource (C := C) (D := D) src := by
  obtain ⟨F', hF', hun⟩ := exists_final_no_allActive D hF h1 h2 h3 hu1 hu2 hu3 hw1 hw2 hw3
  exact ⟨F', hF', fun N _ _ src => not_genuineStageSource_of_unused src hun⟩

/-! ## Non-vacuity -/

/-- A concrete family with three primes whose forms are `y₀`, `y₁`, `y₀ + y₁` on `𝔽₂²`. -/
def nvFamily : Family where
  b := 2
  Q := {3, 5, 7}
  lam := fun q => if q = 3 then (LinearMap.proj 0 : Addr 2 →ₗ[ZMod 2] ZMod 2)
    else if q = 5 then (LinearMap.proj 1 : Addr 2 →ₗ[ZMod 2] ZMod 2)
    else (LinearMap.proj 0 : Addr 2 →ₗ[ZMod 2] ZMod 2) + LinearMap.proj 1

/-- The two coordinate addresses. -/
def nvE0 : Addr nvFamily.b := (![1, 0] : Addr 2)
/-- The two coordinate addresses. -/
def nvE1 : Addr nvFamily.b := (![0, 1] : Addr 2)

/-- **The value pattern of `exists_final_no_allActive` is met** by `nvFamily` at `u = e₀`,
`w = e₁`. PROVED. -/
theorem nv_pattern :
    (3 ∈ nvFamily.Q ∧ 5 ∈ nvFamily.Q ∧ 7 ∈ nvFamily.Q) ∧
    (nvFamily.lam 3 nvE0 = 1 ∧ nvFamily.lam 5 nvE0 = 0 ∧ nvFamily.lam 7 nvE0 = 1) ∧
    (nvFamily.lam 3 nvE1 = 0 ∧ nvFamily.lam 5 nvE1 = 1 ∧ nvFamily.lam 7 nvE1 = 1) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide

/-- **The hypothesis of `not_genuineStageSource_of_unused` is met**: every address of the
pull-back of `nvFamily` along the plane `(e₀, e₁)` has an unused prime. PROVED. -/
theorem nv_unused (y : Addr 2) : (unusedAt (pull nvFamily (plane nvE0 nvE1)) y).Nonempty :=
  pull_unused_nonempty nvFamily nv_pattern.1.1 nv_pattern.1.2.1 nv_pattern.1.2.2
    nv_pattern.2.1.1 nv_pattern.2.1.2.1 nv_pattern.2.1.2.2
    nv_pattern.2.2.1 nv_pattern.2.2.2.1 nv_pattern.2.2.2.2 y

/-- **The valuation lemma's hypotheses are met**: `3 ∈ (3) \ (3)²` in `ℤ`. PROVED. -/
theorem nv_val_one : (3 : ℤ) ∈ Ideal.span {(3 : ℤ)} ∧ (3 : ℤ) ∉ Ideal.span {(3 : ℤ)} ^ 2 := by
  refine ⟨Ideal.mem_span_singleton_self 3, ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  decide

end ZInQ.Contrib.OneProof.GuardUnused
