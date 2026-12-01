import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.TExp

/-!
# The address data without the coordinate pins, and its limit coordinates

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-common-coordinate` (tex 4142–4194, in particular 4147–4153 and 4185–4193) and Lemma
`ex:limits-inner-limit` (tex 4385–4451).

An `AddressPackage C D F x …` carries, besides the staged objects, three pins on the base data:
`hprim` (`D.uPrim F x` is the `t`-expansion of the primitive coordinate of the limit chain),
`hret` and `hnil` (`D.uTilde F x` is the `t`-expansion of `η_x` times the relaxed end coordinate).
The manuscript does not pin these: it *defines* `u_{prim,x}` and `ũ_x` as those expansions. Here:

* `AddrCore` (data): the fields of `AddressPackage` and of its staged structure
  `GenuineStageSTURS`, without `hprim`, `hret`, `hnil`; the type reads the base data only through
  the staged presentation (that is, through `D.kfin`);
* `AddrCore.uPrimLim`, `AddrCore.uTildeLim` (definitions): the limit coordinates in `Frac Λ`,
  `u_prim = lim V 0` (tex 4153, 4185–4193) and `ũ = η_x · u_rel` (`η_x` times the relaxed end
  coordinate in the retained basis when `U_x ≠ ∅`, `η_x` times the end value when `U_x = ∅`;
  tex 4147–4152, 4187–4194);
* **`AddrCore.toPackage`** (definition): an `AddressPackage` from a core and the two expansion
  statements; **`AddrCore.toPackage_uPrimG`** (PROVED, `rfl`): its primitive coordinate is
  `uPrimLim`;
* `coreOfPackage` (definition) and **`coreOfPackage_toPackage`** (PROVED, `rfl`): every address
  package is a core with its pins.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 residualCohomologyAt)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective
  genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open scoped PowerSeries.WithPiTopology

/-- **The address data without the coordinate pins** (tex 3877–3892, 4142–4194, 4385–4451,
4470–4472): the staged presentation, lane E2's chain inputs at the retained stages, the staged
chains, the retained minimal models of the full support with their orientation, and the pins of
the support, the indices, the chain places and the starting functional; that is, the fields of
`AddressPackage` and of `GenuineStageSTURS` other than `hprim`, `hret`, `hnil`.
Kind: definition (data). -/
structure AddrCore {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (C : TateCoef (Ecurve ℓ))
    (D : RCData ℓ) (F : Family) (x : Addr F.b) (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8)
    (hI : IwasawaGenerators) : Type 1 where
  /-- the staged presentation over the family's moving character (tex 2720–2760, 3455–3498) -/
  P : StagedPresentation C D F x Ψ.toFamily
  /-- decidable equality of the places of the supports (definition) -/
  [dec : ∀ s, DecidableEq (Places C.K (P.S₀ s))]
  /-- the retained stages (tex 4401–4406) -/
  Gs : Set ℕ
  /-- lane E2's chain inputs at the retained stages (tex 2914–2936) -/
  I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t
  /-- the graph primes are primes of good reduction (tex 4143) -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the retained stages are `U`-many (tex 4401–4406) -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- the chains at the retained stages -/
  pre : StageChainsS P h28 hI genuineCochainsInjective_proved Gs (e2ProviderOnS P I)
  /-- the ranks of the retained models of the full support (tex 4391–4406) -/
  r : Fin 4 → ℕ
  /-- retained finite free models of the actual full-support complexes (tex 4391–4399) -/
  RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))
  /-- the ranks are the residual ranks of the full-support complex (tex 4391–4399) -/
  hmin : ∀ s (h : s ∈ Gs) (i : Fin 4),
    haveI : NeZero s := ⟨(pre.hpos s h).ne'⟩
    r i = Module.finrank (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s (chainT P.pidx P.ps.length)) (i : ℤ))
  /-- the orientation of the retained bases (tex 3877–3892) -/
  σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ (Fin (r 3) ⊕ Unit)
  /-- a fixed finite set of places (tex 4470–4472) -/
  S₁ : Set (HeightOneSpectrum (𝓞 C.K))
  /-- it is finite -/
  hS₁ : S₁.Finite
  /-- every stage's support lies in it together with the moving support (tex 2729–2731) -/
  hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ Ψ.toFamily.Sr s
  /-- the index type is finite (tex 4142–4146; when `U_x = ∅` there is no chain, tex 4150) -/
  hpidx : Finite P.ι
  /-- the chain places are distinct (tex 4142–4146) -/
  hpl : Function.Injective P.pl
  /-- when `U_x = ∅`, the starting functional is a paired functional (tex 3705–3876, 4150) -/
  hlam0 : StartLamPinned pre

attribute [instance] AddrCore.dec

namespace AddrCore

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddrCore C D F x Ψ U hU h28 hI)

/-- **The primitive coordinate of the address**, `lim V 0 ∈ Frac Λ` (tex 4153, 4185–4193).
Kind: definition. -/
def uPrimLim : FractionRing Lambda := A.pre.limV U hU A.hG 0

/-- `η_x` times the relaxed end coordinate in the retained basis (tex 4147, 4187–4194).
Kind: definition. -/
def uRetLim : FractionRing Lambda :=
  etaF ℓ F x * retainedEndCoord (Cx := stagedCx A.P) (Ex := stagedSw A.P) A.Gs
    (fun s h => (A.pre.gs s h).toChainM h28 hI genuineCochainsInjective_proved) A.RM A.pre.bw
    A.pre.μ hU A.hG (leafFrobΛ C F x A.P.ps) (A.pre.mats_hs U A.hG) A.σB

/-- `η_x` times the end value (tex 4150). Kind: definition. -/
def uNilLim : FractionRing Lambda := etaF ℓ F x * A.pre.limV U hU A.hG A.P.ps.length

open scoped Classical in
/-- **The corrected coordinate of the address**, `ũ = η_x u_rel` (tex 4147–4152, 4187–4194): the
retained end coordinate when `U_x ≠ ∅`, the end value when `U_x = ∅`. Kind: definition. -/
def uTildeLim : FractionRing Lambda := if A.P.ps = [] then A.uNilLim else A.uRetLim

/-- **The address package of a core**, given that `D.uPrim F x` and `D.uTilde F x` are the
`t`-expansions of the limit coordinates. Kind: definition. -/
def toPackage (hp : IsTExpansion A.uPrimLim (D.uPrim F x))
    (ht : IsTExpansion A.uTildeLim (D.uTilde F x)) : AddressPackage C D F x Ψ U hU h28 hI where
  P := A.P
  dec := A.dec
  Gs := A.Gs
  I := A.I
  Q :=
    { hgood := A.hgood
      hG := A.hG
      pre := A.pre
      hprim := hp
      r := A.r
      RM := A.RM
      hmin := A.hmin
      σB := A.σB
      hret := fun hne => by
        have e : A.uTildeLim = A.uRetLim := by
          unfold uTildeLim
          split
          · exact absurd ‹_› hne
          · rfl
        rw [e] at ht
        exact ht
      hnil := fun he => by
        have e : A.uTildeLim = A.uNilLim := by
          unfold uTildeLim
          split
          · rfl
          · exact absurd he ‹_›
        rw [e] at ht
        exact ht }
  S₁ := A.S₁
  hS₁ := A.hS₁
  hsub := A.hsub
  hpidx := A.hpidx
  hpl := A.hpl
  hlam0 := A.hlam0

/-- The primitive coordinate of the package of a core is `uPrimLim`. PROVED (`rfl`). -/
theorem toPackage_uPrimG (hp : IsTExpansion A.uPrimLim (D.uPrim F x))
    (ht : IsTExpansion A.uTildeLim (D.uTilde F x)) :
    (A.toPackage hp ht).uPrimG = A.uPrimLim :=
  rfl

end AddrCore

section OfPackage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The core of an address package**: forget the pins. Kind: definition. -/
def coreOfPackage (A : AddressPackage C D F x Ψ U hU h28 hI) : AddrCore C D F x Ψ U hU h28 hI where
  P := A.P
  dec := A.dec
  Gs := A.Gs
  I := A.I
  hgood := A.Q.hgood
  hG := A.Q.hG
  pre := A.Q.pre
  r := A.Q.r
  RM := A.Q.RM
  hmin := A.Q.hmin
  σB := A.Q.σB
  S₁ := A.S₁
  hS₁ := A.hS₁
  hsub := A.hsub
  hpidx := A.hpidx
  hpl := A.hpl
  hlam0 := A.hlam0

/-- The pins of an address package are the expansion statements of its core: `D.uPrim F x` is
the `t`-expansion of `uPrimLim` (PROVED, `hprim`). -/
theorem coreOfPackage_hprim (A : AddressPackage C D F x Ψ U hU h28 hI) :
    IsTExpansion (coreOfPackage A).uPrimLim (D.uPrim F x) :=
  A.Q.hprim

/-- … and `D.uTilde F x` is the `t`-expansion of `uTildeLim` (PROVED, `hret`, `hnil`). -/
theorem coreOfPackage_htilde (A : AddressPackage C D F x Ψ U hU h28 hI) :
    IsTExpansion (coreOfPackage A).uTildeLim (D.uTilde F x) := by
  unfold AddrCore.uTildeLim
  split
  · exact A.Q.hnil ‹_›
  · exact A.Q.hret ‹_›

/-- **Every address package is a core with its pins.** PROVED (`rfl`). -/
theorem coreOfPackage_toPackage (A : AddressPackage C D F x Ψ U hU h28 hI) :
    (coreOfPackage A).toPackage (coreOfPackage_hprim A) (coreOfPackage_htilde A) = A :=
  rfl

end OfPackage

end ZInQ.Contrib.OneProof.Ms4Final
