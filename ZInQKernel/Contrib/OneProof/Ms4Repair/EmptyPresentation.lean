import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation

/-!
# The staged presentation at an address with no unused prime

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741, 2778–2788, 3455–3498) and
Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when `U_x = ∅` there is no chain).

The staged presentation of the tree has a total index map `pidx : ℕ → ι`, so its index type is
inhabited, and every index carries two places outside the support of every stage, with the moving
exponent equal to `1` at the Frobenius of the first (`xiFrob`). With no unused prime the text has no
index. Here the index type is `PUnit` and the list of steps is empty, so no index is ever relaxed.
The two places of the one index are an input (`EmptyInputs.pad`): the text supplies none, and they
enter the support `S₀ s ∪ {pad}` of the stage complexes.

* `EmptyInputs` (data): the inputs of the presentation at an address with an unused prime, with
  `U_x = ∅` in place of `U_x ≠ ∅`, and the two places of the one index;
* **`emptyPresentationOf`** (definition): the presentation, with `ι = PUnit` and `ps = []`;
  `S₀ s`, the conjugation and `√h_x` are those of the presentation at an address with an unused
  prime; `xiConj` from `MovingConjInversion`; `xiFrob` from `EmptyInputs.pad_one`;
* pins (PROVED): finitely many indices, distinct chain places, `ps = []`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms4Address

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- **The inputs of the staged presentation at an address with no unused prime** (tex 2720–2741,
4142–4146, 4150). The fields up to `hconj` are those of `PresentationInputs` with `U_x = ∅`; the
last four are the two places of the one index of the total index map. Definition (data). -/
structure EmptyInputs (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) where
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
  /-- the address has no unused prime (tex 4150) -/
  hU0 : unusedAt F x = ∅
  /-- the moving exponents are anticyclotomic (tex 2781–2788) -/
  hconj : MovingConjInversion G
  /-- the two places of the one index (not in the text) -/
  pad : Bool → HeightOneSpectrum (𝓞 C.K)
  /-- they are distinct -/
  pad_ne : pad false ≠ pad true
  /-- they lie outside the support of every stage -/
  pad_out : ∀ s b, pad b ∉ PresentationInputs.S₀ G x s
  /-- the moving exponent of every stage is `1` at the arithmetic Frobenius lifts of the first -/
  pad_one : ∀ s (φ : Gloc C.K (pad false)),
    TauCeti.IsArithFrobeniusLift ((pad false).adicCompletion C.K) φ →
      G.toFamily.ψ s (locMap C.K (G.toFamily.Sr s) (pad false) φ) = Multiplicative.ofAdd 1

namespace EmptyInputs

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- The moving support is stable under every automorphism. PROVED. -/
theorem Sr_conj (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ G.toFamily.Sr s ↔ w ∈ G.toFamily.Sr s := by
  change v ∈ G.C.Sr (G.r s) ↔ w ∈ G.C.Sr (G.r s)
  rw [I.hex s]
  exact placesOf_conj _ κ v w hw

/-- The pinned support is stable under every automorphism. PROVED. -/
theorem S₀_conj (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ PresentationInputs.S₀ G x s ↔ w ∈ PresentationInputs.S₀ G x s :=
  pinnedSupport_conj (I.Sr_conj s) κ v w hw

/-- An actual conjugation over the pinned support with `κ ≠ 1` exists. PROVED. -/
theorem exists_conj (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) :
    ∃ Cc : ActualConj C.K (PresentationInputs.S₀ G x s), Cc.κ ≠ RingEquiv.refl C.K := by
  have := I.htc
  exact ActualConj.exists I.h2 (I.S₀_conj s)

/-- **The actual conjugation at the stage `s`** (tex 2778). Definition. -/
def Cc (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) :
    ActualConj C.K (PresentationInputs.S₀ G x s) :=
  Classical.choose (I.exists_conj s)

/-- It is not the identity on `K`. PROVED. -/
theorem Cc_ne (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) :
    (I.Cc s).κ ≠ RingEquiv.refl C.K :=
  Classical.choose_spec (I.exists_conj s)

/-- **`√h_x` at the stage `s`** (tex 2726). Definition. -/
def sh (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) : KS C.K (PresentationInputs.S₀ G x s) :=
  Classical.choose (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))

theorem sh_sq (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) :
    I.sh s ^ 2 = algebraMap C.K (KS C.K (PresentationInputs.S₀ G x s)) ((F.h x : ℤ) : C.K) :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).1

theorem sh_ne (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) : I.sh s ≠ 0 :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).2

/-- **The two places of the one index**. Definition. -/
abbrev padPl (I : EmptyInputs (D := D) (x := x) G) (j : PUnit × Bool) :
    HeightOneSpectrum (𝓞 C.K) :=
  I.pad j.2

/-- The two places are distinct. PROVED. -/
theorem padPl_injective (I : EmptyInputs (D := D) (x := x) G) : Function.Injective I.padPl := by
  rintro ⟨p, b⟩ ⟨p', b'⟩ h
  refine Prod.ext (Subsingleton.elim _ _) ?_
  cases b <;> cases b'
  · rfl
  · exact absurd h I.pad_ne
  · exact absurd h.symm I.pad_ne
  · rfl

/-- **`xiFrob` at the first place of the one index** (tex 2731–2736): the unramified Frobenius of
the new place is the inflation of an arithmetic Frobenius lift there (`inflMap_locMap_frobLift`),
where the moving exponent is `1` by `pad_one`. PROVED from `pad_one`. -/
theorem xiFrob_pad (I : EmptyInputs (D := D) (x := x) G) (s : ℕ)
    (hSr : G.toFamily.Sr s ⊆ PresentationInputs.S₀ G x s) (p : PUnit)
    (hw : I.padPl (p, false) ∉ PresentationInputs.S₀ G x s) :
    (G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom
      (urFrobElt C.K (⟨I.padPl (p, false),
        Set.mem_union_right (PresentationInputs.S₀ G x s)
          (Set.mem_range_self (p, false)), hw⟩ :
        NewPlaces C.K (PresentationInputs.S₀ G x s)
          (PresentationInputs.S₀ G x s ∪ Set.range I.padPl))) =
      Multiplicative.ofAdd 1 := by
  set w : NewPlaces C.K (PresentationInputs.S₀ G x s)
      (PresentationInputs.S₀ G x s ∪ Set.range I.padPl) :=
    ⟨I.padPl (p, false), Set.mem_union_right (PresentationInputs.S₀ G x s)
      (Set.mem_range_self (p, false)), hw⟩ with hwdef
  obtain ⟨φ, hφ⟩ :=
    TauCeti.exists_isArithFrobeniusLift ((w : HeightOneSpectrum (𝓞 C.K)).adicCompletion C.K)
  have hsub : PresentationInputs.S₀ G x s ⊆
      PresentationInputs.S₀ G x s ∪ Set.range I.padPl := Set.subset_union_left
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
  exact I.pad_one s φ hφ

/-- **The actual conjugation restricted to the moving support** (tex 2778). Definition. -/
def conjOnSr (I : EmptyInputs (D := D) (x := x) G) (s : ℕ) :
    ActualConj C.K (G.toFamily.Sr s) where
  ι := (I.Cc s).ι
  τ := (I.Cc s).τ
  κ := (I.Cc s).κ
  hτ := (I.Cc s).hτ
  hι := (I.Cc s).hι
  hinv := (I.Cc s).hinv
  hS := fun v w hw => I.Sr_conj s (I.Cc s).κ v w hw

/-- **`xiConj`** (tex 2781–2788), from `MovingConjInversion` and `inflMap_conjGKS`. PROVED from
`MovingConjInversion`. -/
theorem xiConj (I : EmptyInputs (D := D) (x := x) G) (s : ℕ)
    (hSr : G.toFamily.Sr s ⊆ PresentationInputs.S₀ G x s)
    (σ : GKS C.K (PresentationInputs.S₀ G x s)) :
    (G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom ((I.Cc s).conj σ) =
      ((G.toFamily.ψ s).comp (inflMap C.K hSr).toMonoidHom σ)⁻¹ := by
  have hinfl : inflMap C.K hSr ((I.Cc s).conj σ) = (I.conjOnSr s).conj (inflMap C.K hSr σ) :=
    inflMap_conjGKS C.K (I.Cc s).κ (I.Cc s).τ (I.Cc s).hτ hSr (I.conjOnSr s).hS (I.Cc s).hS σ
  simp only [MonoidHom.comp_apply]
  change G.toFamily.ψ s (inflMap C.K hSr ((I.Cc s).conj σ)) =
    (G.toFamily.ψ s (inflMap C.K hSr σ))⁻¹
  rw [hinfl]
  exact I.hconj s (I.conjOnSr s) (I.Cc_ne s) _

end EmptyInputs

/-- **The staged presentation at an address with no unused prime** (tex 2720–2741, 2778–2788,
3455–3498, 4142–4146, 4150): the index type is `PUnit`, the list of steps is empty. Definition. -/
def emptyPresentationOf [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : EmptyInputs (D := D) (x := x) G) : StagedPresentation C D F x G.toFamily where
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
  ι := PUnit
  pl := I.padPl
  hw := fun s j => I.pad_out s j.2
  pidx := fun _ => PUnit.unit
  ps := []
  hnd := List.nodup_nil
  hps := by rw [List.toFinset_nil, I.hU0]
  hnew := fun i hi => absurd hi (Nat.not_lt_zero i)
  places := fun _ i hi => absurd hi (Nat.not_lt_zero i)
  xiFrob := fun s p => I.xiFrob_pad s Set.subset_union_right p (I.pad_out s false)
  xiConj := fun s σ => I.xiConj s Set.subset_union_right σ

section Pins

variable [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : EmptyInputs (D := D) (x := x) G)

/-- The presentation has finitely many indices. Definition (instance). -/
instance finite_ι_empty : Finite (emptyPresentationOf I).ι := inferInstanceAs (Finite PUnit)

theorem emptyPresentationOf_S₀ (s : ℕ) :
    (emptyPresentationOf I).S₀ s = pinnedSupport ℓ (F.h x) (G.toFamily.Sr s) := rfl

/-- There is no step (tex 4150). PROVED (`rfl`). -/
theorem emptyPresentationOf_ps : (emptyPresentationOf I).ps = [] := rfl

/-- **The place pin**: the chain places are distinct. PROVED. -/
theorem emptyPresentationOf_hpl : Function.Injective (emptyPresentationOf I).pl :=
  I.padPl_injective

end Pins

end ZInQ.Contrib.OneProof.Ms4Repair
