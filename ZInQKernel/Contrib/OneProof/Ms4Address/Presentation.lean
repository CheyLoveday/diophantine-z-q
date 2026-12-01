import ZInQKernel.Contrib.OneProof.Ms4Address.Support
import ZInQKernel.Contrib.OneProof.Ms4Address.SplitPair

/-!
# The staged presentation at an address, from the genuine data

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741), the dual coefficient
system (tex 2778–2788), the support comparisons (tex 3455–3498), Lemma
`ex:arith-common-coordinate` (tex 4142–4146) and Lemma `ex:limits-inner-limit` (tex 4385–4451).

From the family's genuine moving character `G` (in the final theorem `w6hFamΨ`), the pinned
support of `Ms4Address.Support`, an actual conjugation and `√h_x` at every stage, and the unused
primes of the address in their chain order, this file builds a `StagedPresentation`:

* `MovingConjInversion G` (Lean statement of the text's step, tex 2781–2788: "Conjugation acts on
  this ring-class group by inversion. Consequently `Ψ_i(τ g τ^{-1}) = Ψ_i(g)^{-1}`"): the moving
  exponent of each stage is inverted by every actual conjugation of `K` over the moving support.
  The text gives it as the standard structure of ring class fields (the Galois group of a ring
  class field over `ℚ` is generalized dihedral: Cox, *Primes of the form x² + ny²*, 2nd ed.,
  Wiley 2013, Lemma 9.3, UNREAD). The tree has no proof of it; it is an input here;
* `PresentationInputs` (data): the field data of `K = ℚ(√k)`, the admissibility of the family, the
  primes of `k` and of `2N` in `D.S`, `0 < ℓ`, the primes of `3ℓ` dividing `2N`, exact moving
  supports, `U_x ≠ ∅`, and `MovingConjInversion G`;
* **`stagedPresentationOf`** (definition): the presentation. `S₀ s` is the pinned support; `Cc s`
  is an actual conjugation with `κ ≠ 1` (`ActualConj.exists`); `sh s` a square root of `h_x`
  (`exists_sqrt_pinned`); the indices are `Fin |U_x|`, the steps relax the unused primes in the
  order of `(unusedAt F x).toList`, and the two places of an index are the family's orientation
  `𝔭` and its conjugate `𝔭̄` above that prime. `xiFrob` is PROVED from the family's
  `orient_one` (through an arithmetic Frobenius lift); `xiConj` from `MovingConjInversion`;
  `places` from `splitPair_of_mul`;
* `stagedPresentationOf_S₀`, `stagedPresentationOf_ps`, `stagedPresentationOf_pl` (PROVED, `rfl`).

Kinds: definitions, PROVED, and one isolated statement (`MovingConjInversion`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-! ### The conjugation statement -/

/-- **The moving exponents are anticyclotomic** (tex 2781–2788): for every stage `i` and every
actual conjugation of `K` over the moving support with `κ ≠ 1`, the moving exponent is inverted.
Lean statement of the text's step; the text derives it from the ring-class structure (Cox,
Lemma 9.3, UNREAD). -/
def MovingConjInversion (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) : Prop :=
  ∀ (i : ℕ) (Cc : ActualConj C.K (G.toFamily.Sr i)), Cc.κ ≠ RingEquiv.refl C.K →
    ∀ σ, G.toFamily.ψ i (Cc.conj σ) = (G.toFamily.ψ i σ)⁻¹

/-! ### The inputs -/

/-- **The inputs of the staged presentation at an address** (tex 2720–2741, 4142–4146).
Definition (data). -/
structure PresentationInputs (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) where
  /-- `√k ∈ K` (tex 2720) -/
  r : C.K
  /-- `r² = k` -/
  hr : r ^ 2 = ((D.kfin : ℤ) : C.K)
  /-- `K = ℚ(r)` -/
  hgen : Algebra.adjoin ℚ {r} = ⊤
  /-- `K` is quadratic -/
  h2 : Module.finrank ℚ C.K = 2
  /-- `K` is imaginary (tex 2720) -/
  htc : NumberField.IsTotallyComplex C.K
  /-- the family is admissible (tex 2678–2680) -/
  hF : F.Admissible D.S D.kfin
  /-- the primes of `k` lie in `D.S` (tex 2595–2603) -/
  hkS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D.kfin → p ∈ D.S
  /-- the primes of `2N` lie in `D.S` -/
  hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S
  /-- `0 < ℓ` -/
  hℓ : 0 < ℓ
  /-- the primes of `3ℓ` divide `2N` -/
  hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)
  /-- the moving supports are the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ)
  /-- the address has an unused prime -/
  hU : (unusedAt F x).Nonempty
  /-- the moving exponents are anticyclotomic (tex 2781–2788) -/
  hconj : MovingConjInversion G

namespace PresentationInputs

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- The pinned support at the stage `s`. Definition. -/
abbrev S₀ (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) (x : Addr F.b) (s : ℕ) :
    Set (HeightOneSpectrum (𝓞 C.K)) :=
  pinnedSupport ℓ (F.h x) (G.toFamily.Sr s)

/-- The moving support is stable under every automorphism. PROVED. -/
theorem Sr_conj (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ G.toFamily.Sr s ↔ w ∈ G.toFamily.Sr s := by
  change v ∈ G.C.Sr (G.r s) ↔ w ∈ G.C.Sr (G.r s)
  rw [I.hex s]
  exact placesOf_conj _ κ v w hw

/-- The pinned support is stable under every automorphism. PROVED. -/
theorem S₀_conj (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ S₀ G x s ↔ w ∈ S₀ G x s :=
  pinnedSupport_conj (I.Sr_conj s) κ v w hw

/-- An actual conjugation over the pinned support with `κ ≠ 1` exists (`ActualConj.exists`).
PROVED. -/
theorem exists_conj (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) :
    ∃ Cc : ActualConj C.K (S₀ G x s), Cc.κ ≠ RingEquiv.refl C.K := by
  have := I.htc
  exact ActualConj.exists I.h2 (I.S₀_conj s)

/-- **The actual conjugation at the stage `s`** (tex 2778). Definition. -/
def Cc (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) : ActualConj C.K (S₀ G x s) :=
  Classical.choose (I.exists_conj s)

/-- It is not the identity on `K`. PROVED. -/
theorem Cc_ne (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) :
    (I.Cc s).κ ≠ RingEquiv.refl C.K :=
  Classical.choose_spec (I.exists_conj s)

/-- **`√h_x` at the stage `s`** (tex 2726). Definition. -/
def sh (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) : KS C.K (S₀ G x s) :=
  Classical.choose (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))

theorem sh_sq (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) :
    I.sh s ^ 2 = algebraMap C.K (KS C.K (S₀ G x s)) ((F.h x : ℤ) : C.K) :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).1

theorem sh_ne (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) : I.sh s ≠ 0 :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).2

end PresentationInputs

/-- **The moving part at the precision `s'`** (tex 2781–2783): `(1 + t)^{(·)}` at `s' = s`, trivial
otherwise. Definition. -/
def movingPart (s s' : ℕ) : Multiplicative (ZMod (2 ^ (2 * s))) →* (Acoef s')ˣ :=
  if h : s' = s then by subst h; exact expU s' else 1

theorem movingPart_self (s : ℕ) : movingPart s s = expU s := by
  simp [movingPart]

theorem movingPart_off (s s' : ℕ) (h : s' ≠ s) : movingPart s s' = 1 := by
  simp [movingPart, h]

/-- The unused primes in chain order. Definition. -/
abbrev unusedList (F : Family) (x : Addr F.b) : List ℕ := (unusedAt F x).toList

/-- There is at least one step when `U_x ≠ ∅`. PROVED. -/
theorem unusedList_len_pos (hU : (unusedAt F x).Nonempty) : 0 < (unusedList F x).length := by
  rw [Finset.length_toList]
  exact Finset.card_pos.mpr hU

/-- The index relaxed at each step. Definition. -/
def stepIdx (hU : (unusedAt F x).Nonempty) (j : ℕ) : Fin (unusedList F x).length :=
  if h : j < (unusedList F x).length then ⟨j, h⟩ else ⟨0, unusedList_len_pos hU⟩

theorem stepIdx_lt (hU : (unusedAt F x).Nonempty) {j : ℕ} (h : j < (unusedList F x).length) :
    stepIdx hU j = ⟨j, h⟩ := by
  unfold stepIdx
  simp only [h, ↓reduceDIte]

/-- The prime of an index. Definition. -/
abbrev idxPrime (p : Fin (unusedList F x).length) : ℕ := (unusedList F x).get p

theorem idxPrime_mem (p : Fin (unusedList F x).length) : idxPrime p ∈ unusedAt F x :=
  Finset.mem_toList.mp (List.get_mem _ _)

/-- **The two places of an index**: the family's orientation `𝔭` above its prime and the
conjugate `𝔭̄` (tex 4142–4146, 4275–4277). Definition. -/
def chainPlace (G : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (j : Fin (unusedList F x).length × Bool) : HeightOneSpectrum (𝓞 C.K) :=
  cond j.2 (G.C.𝔭bar (G.o (idxPrime j.1))) (G.C.𝔭 (G.o (idxPrime j.1)))


/-! ### The chain places -/

section ChainPlaces

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- The orientation and its conjugate lie above the graph prime (`𝔭 𝔭̄ = (q)`). PROVED. -/
theorem orient_mul (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) {q : ℕ} (hq : q ∈ F.Q) :
    (G.C.𝔭 (G.o q)).asIdeal * (G.C.𝔭bar (G.o q)).asIdeal =
      Ideal.span {(((q : ℤ) : 𝓞 C.K))} := by
  have h := G.C.𝔭_mul (G.o q)
  rw [G.p_o q hq] at h
  exact h

/-- **The orientation differs from its conjugate** (tex 4262–4264, 4275–4277): at the stage `1`
the moving exponent is `1` at an arithmetic Frobenius of `𝔭` and `−1` at one of `𝔭̄`, and
`1 ≠ −1` in `ℤ/4`. PROVED. -/
theorem orient_ne (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) {q : ℕ} (hq : q ∈ F.Q) :
    G.C.𝔭 (G.o q) ≠ G.C.𝔭bar (G.o q) := by
  intro heq
  have aux : ∀ (a b : HeightOneSpectrum (𝓞 C.K)), a = b →
      (∀ φ : Gloc C.K a, TauCeti.IsArithFrobeniusLift (a.adicCompletion C.K) φ →
        genuinePsi G.C (G.r 1) (2 * 1) (G.ξ₀ 1) (locMap C.K (G.C.Sr (G.r 1)) a φ) =
          Multiplicative.ofAdd 1) →
      (∀ φ : Gloc C.K b, TauCeti.IsArithFrobeniusLift (b.adicCompletion C.K) φ →
        genuinePsi G.C (G.r 1) (2 * 1) (G.ξ₀ 1) (locMap C.K (G.C.Sr (G.r 1)) b φ) =
          Multiplicative.ofAdd (-1)) → False := by
    intro a b hab f g
    subst hab
    obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift (a.adicCompletion C.K)
    have h12 := (f φ hφ).symm.trans (g φ hφ)
    have h12' : (1 : ZMod (2 ^ (2 * 1))) = -1 := Multiplicative.ofAdd.injective h12
    exact absurd h12' (by decide)
  exact aux _ _ heq (G.orient_one 1 q hq) (G.orientBar_neg 1 q hq)

/-- The chain places lie above the prime of their index. PROVED. -/
theorem chainPlace_mem (G : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (j : Fin (unusedList F x).length × Bool) :
    (((idxPrime j.1 : ℕ) : ℤ) : 𝓞 C.K) ∈ (chainPlace G j).asIdeal := by
  have hq : idxPrime j.1 ∈ F.Q := (mem_unusedAt.mp (idxPrime_mem j.1)).1
  obtain ⟨h1, h2⟩ := mem_of_mul_eq (orient_mul G hq)
  rcases j with ⟨p, b⟩
  cases b
  · exact h1
  · exact h2

/-- An unused prime does not divide `h_x` (tex 3488: "an unused scalar prime `q ∤ h`").
PROVED. -/
theorem not_dvd_h_of_unused {S : Finset ℕ} {k : ℤ} (hF : F.Admissible S k) {q : ℕ}
    (hq : q ∈ unusedAt F x) : ¬ (q : ℤ) ∣ F.h x := by
  obtain ⟨hqQ, hlam⟩ := mem_unusedAt.mp hq
  have hqp : (q : ℕ).Prime := (hF q hqQ).1
  have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
  intro hd
  unfold Family.h at hd
  obtain ⟨q', hq', hdq'⟩ := (Prime.dvd_finsetProd_iff hpz _).mp hd
  by_cases hqq : q' = q
  · subst hqq
    rw [hlam, ZMod.val_zero, pow_zero] at hdq'
    exact hpz.not_dvd_one hdq'
  · have hdiv : (q : ℤ) ∣ qstar q' := hpz.dvd_of_dvd_pow hdq'
    have hq'p : (q' : ℕ).Prime := (hF q' hq').1
    have hd' : (q : ℤ) ∣ (q' : ℤ) := by
      unfold qstar at hdiv
      exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp hdiv
    exact hqq ((Nat.prime_dvd_prime_iff_eq hqp hq'p).mp (Int.natCast_dvd_natCast.mp hd')).symm

/-- **The chain places lie outside the pinned support at every stage** (tex 3470–3498): an
unused prime is outside `D.S ⊇ {p | 2N}`, does not divide `h_x`, and is not a moving prime.
PROVED. -/
theorem chainPlace_not_mem (I : PresentationInputs (D := D) (x := x) G) (s : ℕ)
    (j : Fin (unusedList F x).length × Bool) :
    chainPlace G j ∉ PresentationInputs.S₀ G x s := by
  set q := idxPrime j.1 with hqdef
  have hqU : q ∈ unusedAt F x := idxPrime_mem j.1
  have hqQ : q ∈ F.Q := (mem_unusedAt.mp hqU).1
  have hqp : q.Prime := (I.hF q hqQ).1
  have hv := chainPlace_mem G j
  rw [← hqdef] at hv
  rintro ((h2N | hh) | hr)
  · have h2N' : ((((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ)) : 𝓞 C.K) ∈ (chainPlace G j).asIdeal := by
      rw [Int.cast_natCast]; exact h2N
    refine not_mem_of_not_dvd hqp hv ?_ h2N'
    intro hd
    exact (I.hF q hqQ).2.2.1 (I.hS2N q hqp (Int.natCast_dvd_natCast.mp hd))
  · exact not_mem_of_not_dvd hqp hv (not_dvd_h_of_unused I.hF hqU) hh
  · change chainPlace G j ∈ G.C.Sr (G.r s) at hr
    rw [I.hex s] at hr
    refine not_mem_of_not_dvd hqp hv ?_ hr
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hqp (G.r_prime s)).mp (Int.natCast_dvd_natCast.mp hd)
    exact G.r_notQ s (this ▸ hqQ)

/-- **The chain places are distinct** (tex 4142–4146): distinct indices carry distinct unused
primes, and `𝔭 ≠ 𝔭̄`. PROVED. -/
theorem chainPlace_injective (I : PresentationInputs (D := D) (x := x) G) :
    Function.Injective (chainPlace (x := x) G) := by
  rintro ⟨p, b⟩ ⟨p', b'⟩ hpp
  have hq : idxPrime p ∈ F.Q := (mem_unusedAt.mp (idxPrime_mem p)).1
  have hq' : idxPrime p' ∈ F.Q := (mem_unusedAt.mp (idxPrime_mem p')).1
  have hv := chainPlace_mem G (p, b)
  have hv' := chainPlace_mem G (p', b')
  rw [← hpp] at hv'
  have heq : idxPrime p = idxPrime p' :=
    prime_eq_of_mem (I.hF _ hq).1 (I.hF _ hq').1 hv hv'
  have hpe : p = p' := (Finset.nodup_toList _).get_inj_iff.mp heq
  subst hpe
  refine Prod.ext rfl ?_
  cases b <;> cases b'
  · rfl
  · exact absurd hpp (orient_ne G hq)
  · exact absurd hpp.symm (orient_ne G hq)
  · rfl

end ChainPlaces

/-! ### The Frobenius and conjugation fields -/

section Fields

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The split pair at each step** (tex 4142–4146): the orientation and its conjugate are the
two places above the unused prime, swapped by `κ`, each of norm `q` (`splitPair_of_mul`).
PROVED. -/
theorem chainPlace_splitPair (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) (i : ℕ)
    (hi : i < (unusedList F x).length) :
    SplitPair (I.Cc s).κ ((unusedList F x).getD i 1)
      (chainPlace G (stepIdx I.hU i, false)) (chainPlace G (stepIdx I.hU i, true)) := by
  rw [stepIdx_lt I.hU hi]
  have hqdef : (unusedList F x).getD i 1 = idxPrime (⟨i, hi⟩ : Fin (unusedList F x).length) := by
    rw [List.getD_eq_getElem _ _ hi]; rfl
  rw [hqdef]
  have hq : idxPrime (⟨i, hi⟩ : Fin (unusedList F x).length) ∈ F.Q :=
    (mem_unusedAt.mp (idxPrime_mem _)).1
  obtain ⟨hconj, habove, hcard, hcard'⟩ :=
    ZInQ.Manuscript.Ms4Address.SplitPairAux.splitPair_of_mul I.h2 (I.Cc s).κ (I.Cc_ne s)
      (I.hF _ hq).1 (G.C.𝔭 (G.o _)) (G.C.𝔭bar (G.o _)) (orient_mul G hq) (orient_ne G hq)
  exact ⟨by ext1; exact hconj, habove, hcard, hcard'⟩

/-- **`xiFrob`** (tex 2731–2736, 4275–4277): the moving exponent of the stage, inflated to the
pinned support, is `1` at the Frobenius of the first place of every index. The first place is the
family's orientation; at an arithmetic Frobenius lift there the family's `orient_one` gives `1`,
and the unramified Frobenius of the new place is the inflation of that lift
(`inflMap_locMap_frobLift`). PROVED. -/
theorem xiFrob_of (s : ℕ)
    (hSr : G.toFamily.Sr s ⊆ PresentationInputs.S₀ G x s)
    (p : Fin (unusedList F x).length)
    (hw : chainPlace G (p, false) ∉ PresentationInputs.S₀ G x s) :
    (G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom
      (urFrobElt C.K (⟨chainPlace G (p, false),
        Set.mem_union_right (PresentationInputs.S₀ G x s)
          (Set.mem_range_self (p, false)), hw⟩ :
        NewPlaces C.K (PresentationInputs.S₀ G x s)
          (PresentationInputs.S₀ G x s ∪ Set.range (chainPlace G)))) =
      Multiplicative.ofAdd 1 := by
  have hq : idxPrime p ∈ F.Q := (mem_unusedAt.mp (idxPrime_mem p)).1
  set w : NewPlaces C.K (PresentationInputs.S₀ G x s)
      (PresentationInputs.S₀ G x s ∪ Set.range (chainPlace G)) :=
    ⟨chainPlace G (p, false), Set.mem_union_right (PresentationInputs.S₀ G x s)
      (Set.mem_range_self (p, false)), hw⟩ with hwdef
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift ((w : HeightOneSpectrum (𝓞 C.K)).adicCompletion C.K)
  have hsub : PresentationInputs.S₀ G x s ⊆
      PresentationInputs.S₀ G x s ∪ Set.range (chainPlace (x := x) G) := Set.subset_union_left
  rw [← ZInQ.Contrib.CloudB3E2.NormCochain.inflMap_locMap_frobLift hsub w φ hφ]
  have h1 := congrFun (congrArg DFunLike.coe
    (ZInQ.Manuscript.AppEK1.inflMap_comp_locMap hsub (w : HeightOneSpectrum (𝓞 C.K)))) φ
  have h2 := congrFun (congrArg DFunLike.coe
    (ZInQ.Manuscript.AppEK1.inflMap_comp_locMap hSr (w : HeightOneSpectrum (𝓞 C.K)))) φ
  rw [MonoidHom.comp_apply] at h1 h2
  rw [MonoidHom.comp_apply]
  change G.toFamily.ψ s (inflMap C.K hSr (inflMap C.K hsub
    (locMap C.K _ (w : HeightOneSpectrum (𝓞 C.K)) φ))) = _
  erw [h1, h2]
  exact G.orient_one s (idxPrime p) hq φ hφ

/-- **The actual conjugation restricted to the moving support** (tex 2778): the same `ι`, `τ`,
`κ`, over the moving support (stable under `κ`). Definition. -/
def conjOnSr (I : PresentationInputs (D := D) (x := x) G) (s : ℕ) :
    ActualConj C.K (G.toFamily.Sr s) where
  ι := (I.Cc s).ι
  τ := (I.Cc s).τ
  κ := (I.Cc s).κ
  hτ := (I.Cc s).hτ
  hι := (I.Cc s).hι
  hinv := (I.Cc s).hinv
  hS := fun v w hw => I.Sr_conj s (I.Cc s).κ v w hw

/-- **`xiConj`** (tex 2781–2788): the inflated moving exponent is inverted by the actual
conjugation, from `MovingConjInversion` and the compatibility of the conjugation with inflation
(`inflMap_conjGKS`). PROVED from `MovingConjInversion`. -/
theorem xiConj_of (I : PresentationInputs (D := D) (x := x) G) (s : ℕ)
    (hSr : G.toFamily.Sr s ⊆ PresentationInputs.S₀ G x s) (σ : GKS C.K (PresentationInputs.S₀ G x s)) :
    (G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom ((I.Cc s).conj σ) =
      ((G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom σ)⁻¹ := by
  have hinfl : inflMap C.K hSr ((I.Cc s).conj σ) = (conjOnSr I s).conj (inflMap C.K hSr σ) :=
    inflMap_conjGKS C.K (I.Cc s).κ (I.Cc s).τ (I.Cc s).hτ hSr (conjOnSr I s).hS (I.Cc s).hS σ
  simp only [MonoidHom.comp_apply]
  change G.toFamily.ψ s (inflMap C.K hSr ((I.Cc s).conj σ)) =
    (G.toFamily.ψ s (inflMap C.K hSr σ))⁻¹
  rw [hinfl]
  exact I.hconj s (conjOnSr I s) (I.Cc_ne s) _

end Fields

/-! ### The presentation -/

/-- **The staged presentation at an address with an unused prime, from the genuine data**
(tex 2720–2741, 2778–2788, 3455–3498, 4142–4146, 4385–4451). Definition. -/
def stagedPresentationOf [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : PresentationInputs (D := D) (x := x) G) : StagedPresentation C D F x G.toFamily where
  r := I.r
  hr := I.hr
  hgen := I.hgen
  hprime := fun q hq => ⟨(I.hF q hq).1, (I.hF q hq).2.1⟩
  split := fun q hq => by
    refine ⟨fun hd => (I.hF q hq).2.2.1 (I.hkS q (I.hF q hq).1 hd), ?_⟩
    have : Fact q.Prime := ⟨(I.hF q hq).1⟩
    exact ZMod.isSquare_of_jacobiSym_eq_one (I.hF q hq).2.2.2.1
  S₀ := PresentationInputs.S₀ G x
  hSr := fun _ => Set.subset_union_right
  full := fun _ => hasFullTwoTorsion_pinned I.hℓ I.hN _ _
  Cc := I.Cc
  sh := I.sh
  hs := I.sh_sq
  hs0 := I.sh_ne
  ψf := movingPart
  hψf := movingPart_self
  hψoff := movingPart_off
  Pk := placesTwoN C.K ℓ
  hPk := rfl
  ι := Fin (unusedList F x).length
  pl := chainPlace G
  hw := chainPlace_not_mem I
  pidx := stepIdx I.hU
  ps := unusedList F x
  hnd := Finset.nodup_toList _
  hps := Finset.toList_toFinset _
  hnew := fun i hi => by
    rw [mem_chainT]
    rintro ⟨j, hj, hji⟩
    rw [stepIdx_lt I.hU (hj.trans hi), stepIdx_lt I.hU hi] at hji
    exact absurd (Fin.mk.inj hji) (Nat.ne_of_lt hj)
  places := fun s i hi => chainPlace_splitPair I s i hi
  xiFrob := fun s p => xiFrob_of s Set.subset_union_right p (chainPlace_not_mem I s (p, false))
  xiConj := fun s σ => xiConj_of I s Set.subset_union_right σ

section Pins

variable [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : PresentationInputs (D := D) (x := x) G)

theorem stagedPresentationOf_S₀ (s : ℕ) :
    (stagedPresentationOf I).S₀ s = pinnedSupport ℓ (F.h x) (G.toFamily.Sr s) := rfl

theorem stagedPresentationOf_ps : (stagedPresentationOf I).ps = (unusedAt F x).toList := rfl

/-- **The index pin** (tex 4142–4146): every index is relaxed at some step. PROVED. -/
theorem stagedPresentationOf_hpidx (p : (stagedPresentationOf I).ι) :
    ∃ j < (stagedPresentationOf I).ps.length, (stagedPresentationOf I).pidx j = p :=
  ⟨p.1, p.2, stepIdx_lt I.hU p.2⟩

/-- **The place pin** (tex 4142–4146): the chain places are distinct. PROVED. -/
theorem stagedPresentationOf_hpl : Function.Injective (stagedPresentationOf I).pl :=
  chainPlace_injective I

end Pins

end ZInQ.Contrib.OneProof.Ms4Address
