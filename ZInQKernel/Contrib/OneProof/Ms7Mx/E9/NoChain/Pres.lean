import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Pres
import ZInQKernel.Contrib.OneProof.Ms4Repair.CoreGaps

/-!
# The no-chain presentation of an address from the inputs of the producer

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741: `K = ℚ(√k)`, the support
`S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`; tex 2778–2788: the conjugation and the anticyclotomy of the
moving exponents) and tex 4142–4155 (the unused-prime step, which has
nothing to apply to when `U_x = ∅`).

The no-chain presentation `Ms7E9.NoChainPres` asks only the fields of the staged presentation that
do not concern the chain. They are supplied here from the inputs that the tree's empty
presentation takes, without its two extra places:

* `NoChainInputs G` (data): the inputs of the presentation at an address with no unused prime,
  without any place outside the text's support;
* `NoChainInputs.Cc`, `.sh` (definitions) with `Cc_ne`, `sh_sq`, `sh_ne`, `xiConj` (PROVED):
  the conjugation, `√h_x` and the anticyclotomy over the text's support;
* **`noChainPresOf`** (definition): the no-chain presentation, with `S₀ s` the text's support by
  `rfl`;
* `charNoChainInputs` (definition): the inputs for a character over the companion, from the data
  of the core producer.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres supp0)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- **The inputs of the no-chain presentation** (tex 2720–2741, 2778–2788, 4150): the fields of the
tree's empty-presentation inputs other than its two extra places. Kind: definition (data). -/
structure NoChainInputs (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) where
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

namespace NoChainInputs

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- The moving support is stable under every automorphism. Kind: PROVED. -/
theorem Sr_conj (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ G.toFamily.Sr s ↔ w ∈ G.toFamily.Sr s := by
  change v ∈ G.C.Sr (G.r s) ↔ w ∈ G.C.Sr (G.r s)
  rw [I.hex s]
  exact placesOf_conj _ κ v w hw

/-- The text's support is stable under every automorphism. Kind: PROVED. -/
theorem S₀_conj (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ PresentationInputs.S₀ G x s ↔ w ∈ PresentationInputs.S₀ G x s :=
  pinnedSupport_conj (I.Sr_conj s) κ v w hw

/-- An actual conjugation over the text's support with `κ ≠ 1` exists. Kind: PROVED. -/
theorem exists_conj (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    ∃ Cc : ActualConj C.K (PresentationInputs.S₀ G x s), Cc.κ ≠ RingEquiv.refl C.K := by
  have := I.htc
  exact ActualConj.exists I.h2 (I.S₀_conj s)

/-- **The actual conjugation at the stage `s`** (tex 2778). Kind: definition. -/
def Cc (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    ActualConj C.K (PresentationInputs.S₀ G x s) :=
  Classical.choose (I.exists_conj s)

/-- It is not the identity on `K`. Kind: PROVED. -/
theorem Cc_ne (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    (I.Cc s).κ ≠ RingEquiv.refl C.K :=
  Classical.choose_spec (I.exists_conj s)

/-- **`√h_x` at the stage `s`** (tex 2726). Kind: definition. -/
def sh (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) : KS C.K (PresentationInputs.S₀ G x s) :=
  Classical.choose (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))

/-- Its square is `h_x`. Kind: PROVED. -/
theorem sh_sq (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    I.sh s ^ 2 = algebraMap C.K (KS C.K (PresentationInputs.S₀ G x s)) ((F.h x : ℤ) : C.K) :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).1

/-- It is nonzero. Kind: PROVED. -/
theorem sh_ne (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) : I.sh s ≠ 0 :=
  (Classical.choose_spec
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) (G.toFamily.Sr s))).2

/-- **The actual conjugation restricted to the moving support** (tex 2778). Kind: definition. -/
def conjOnSr (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    ActualConj C.K (G.toFamily.Sr s) where
  ι := (I.Cc s).ι
  τ := (I.Cc s).τ
  κ := (I.Cc s).κ
  hτ := (I.Cc s).hτ
  hι := (I.Cc s).hι
  hinv := (I.Cc s).hinv
  hS := fun v w hw => I.Sr_conj s (I.Cc s).κ v w hw

/-- **The moving exponent is inverted by the conjugation** (tex 2781–2788), from
`MovingConjInversion`. Kind: PROVED. -/
theorem xiConj (I : NoChainInputs (D := D) (x := x) G) (s : ℕ)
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

end NoChainInputs

/-- **The text's support is the pinned support** (tex 2729–2741, 3455–3463). Kind: PROVED
(`rfl`). -/
theorem supp0_eq_pinned (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) (s : ℕ) :
    PresentationInputs.S₀ G x s = supp0 C F x G.toFamily s :=
  rfl

/-- **The no-chain presentation of an address** (tex 2720–2741, 2778–2788, 3455–3463, 4150): the
support `S₀(s)` is the text's support (no extra place). Kind: definition. -/
def noChainPresOf [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : NoChainInputs (D := D) (x := x) G) : NoChainPres C D F x G.toFamily where
  r := I.r
  hr := I.hr
  hgen := I.hgen
  S₀ := PresentationInputs.S₀ G x
  hS₀ := fun s => supp0_eq_pinned G s
  full := fun _ => hasFullTwoTorsion_pinned I.hℓ I.hN _ _
  Cc := I.Cc
  sh := I.sh
  hs := I.sh_sq
  hs0 := I.sh_ne
  ψf := movingPart
  hψf := movingPart_self
  hψoff := fun s s' h => movingPart_off s s' h
  xiConj := fun s σ => I.xiConj s _ σ

/-- The support of the no-chain presentation is the text's support. Kind: PROVED (`rfl`). -/
theorem noChainPresOf_S₀ [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) :
    (noChainPresOf I).S₀ s = pinnedSupport ℓ (F.h x) (G.toFamily.Sr s) :=
  rfl

section Companion

open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.Ms2Final

variable [(Ecurve ℓ).IsElliptic] {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar D.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar D.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar D.kfin)))]

/-- **The no-chain inputs for a character over the companion** (tex 2595–2603, 2720, 3500–3702,
4150), from the data of the core producer: the fields of `charEmptyInputs` other than its two
extra places. Kind: definition. -/
def charNoChainInputs (G : GenuineFamilyMovingCharacter (companionCoef ℓ D.kfin S).K ℓ F.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf (companionCoef ℓ D.kfin S).K (G.r i : ℤ))
    (hcf : CompanionFact D) (hF : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S) (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (h0 : unusedAt F x = ∅) (hconj : MovingConjInversion G) :
    NoChainInputs (C := companionCoef ℓ D.kfin S) (D := D) (x := x) G where
  r := sqrtGen D.kfin
  hr := sqrtGen_sq D.kfin
  hgen := adjoin_sqrtGen D.kfin
  h2 := finrank_companion hcf.1
  htc := isTotallyComplex_companion hcf.1
  hF := hF
  hkS := hcf.2.2.2.2.1
  hS2N := hS2N
  hℓ := hℓ
  hN := hN
  hex := hex
  hU0 := h0
  hconj := hconj

end Companion

end ZInQ.Contrib.OneProof.Ms7Mx.E9
