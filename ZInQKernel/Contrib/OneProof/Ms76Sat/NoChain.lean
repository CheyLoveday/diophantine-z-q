import ZInQKernel.Contrib.OneProof.Ms75Final.Core

/-!
# Satisfiability, editions MS7.5/7.6: the no-chain cores are proved

The producer input `noChain` of `Ms75Final.CoreInputsMS75` asks, at every admissible index with a
companion and every address `x` with no unused prime (`U_x = ∅`, tex 4150), a no-chain model
`Ms6Final.EmptyChain.NoChainCore`. Its fields are the empty-chain Frobenius data, ranks, stage
matrices and their identities with no step (tex 4142–4194, 4391–4406, 4444–4448), plus the
oddness and goodness of the graph primes (tex 4143).

* `zeroFrob` (definition): the zero Frobenius data; `leafFrob_nil` (PROVED): every Frobenius
  datum is the leaf datum of the empty chain (there is no step);
* `zeroChainMat` (definition) and `zeroChainMat_holds` (PROVED): the zero stage matrices satisfy
  the identities with no step modulo every ideal;
* **`noChainCoreOfAdmissible`** (definition): a no-chain model at every admissible family, from
  the fixed support of the datum (`hS2N`, `hN`);
* **`noChainProved`** (definition): a term of the exact type of the field `noChain`, uniform in
  `(ℓ, h, hadm, hcf, F, hFa, hc, x)`, from BCDT and `ModularNewform` (the producer's `hS2N`, `hN`).

So the field `noChain` asks nothing beyond the producer's own inputs; the no-chain model it asks
is a weak pin (the zero model satisfies it).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

/-- The zero Frobenius data. Kind: definition. -/
def zeroFrob : FrobSeq LamI where
  Fr := fun _ => 0
  q := fun _ => 0
  qi := fun _ => 0
  a := fun _ => 0
  z := fun _ => 0
  zi := fun _ => 0

/-- **Every Frobenius datum is the leaf datum of the empty chain** (no step). Kind: PROVED. -/
theorem leafFrob_nil {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) (F : Family) (x : Addr F.b)
    (f : FrobSeq LamI) : LeafFrob C F x [] f :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The zero stage matrices. Kind: definition. -/
def zeroChainMat (R : Type) [CommRing R] (m0 m1 m2 : ℕ) : ChainMat R m0 m1 m2 where
  d0 := 0
  d1 := 0
  d2 := 0
  Q := fun _ => 0
  V := fun _ => 0
  B := fun _ => 0
  zP0 := 0
  lP0 := 0
  z := fun _ => 0
  l := fun _ => 0
  w := fun _ => 0
  ν := fun _ => 0

/-- **The zero stage matrices satisfy the identities with no step**, modulo every ideal and for
every Frobenius datum. Kind: PROVED. -/
theorem zeroChainMat_holds {R : Type} [CommRing R] (m0 m1 m2 : ℕ) (J : Ideal R)
    (f : FrobSeq R) : (zeroChainMat R m0 m1 m2).Holds J f 0 where
  h10 := fun a b => by simp [zeroChainMat]
  h21 := fun a b => by simp [zeroChainMat]
  hQVB := fun i hi => absurd hi (Nat.not_lt_zero i)
  hB := fun i hi => absurd hi (Nat.not_lt_zero i)
  hzP0 := fun a => by simp [zeroChainMat]
  hlP0 := fun a => by simp [zeroChainMat]
  hz := fun i hi => absurd hi (Nat.not_lt_zero i)
  hl := fun i hi => absurd hi (Nat.not_lt_zero i)
  hnorm := fun i hi => absurd hi (Nat.not_lt_zero i)
  hnormN := fun i hi => absurd hi (Nat.not_lt_zero i)
  hfun := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- **A no-chain model at an admissible family** (tex 4143, 4150): the graph primes are odd
primes (admissibility) of good reduction (the fixed support contains the primes of `2N`), and the
zero model with no step. Kind: definition. -/
def noChainCoreOfAdmissible {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite}
    (hFa : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ D.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (h0 : unusedAt F x = ∅) : NoChainCore C F x U hU where
  hU0 := h0
  hprime := fun _ hq => ⟨(hFa _ hq).1, (hFa _ hq).2.1⟩
  hgood := fun _ hq => goodAt_of_admissible hFa hS2N hN hq
  f := zeroFrob
  hf := leafFrob_nil C F x zeroFrob
  m0 := 0
  m1 := 0
  m2 := 0
  c := fun _ => zeroChainMat LamI 0 0 0
  hs := Filter.Eventually.of_forall fun _ => zeroChainMat_holds 0 0 0 _ zeroFrob

section Field

open ZInQ ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)

/-- **The field `noChain` of the core inputs is proved** (tex 4150): a term of its exact type,
uniform in `(ℓ, h, hadm, hcf, F, hFa, hc, x)`, from BCDT and `ModularNewform` (through the
producer's `hS2N`, `hN`). Kind: definition. -/
def noChainProved (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le :=
  fun ℓ h hadm _ _ hFa _ _ h0 =>
    letI := pkg2_elliptic hadm.1
    noChainCoreOfAdmissible hFa (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) h0

end Field

end ZInQ.Contrib.OneProof.Ms76Sat
