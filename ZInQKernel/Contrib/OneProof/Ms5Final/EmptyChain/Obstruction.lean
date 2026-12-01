import ZInQKernel.Contrib.OneProof.Ms4Repair.Final
import ZInQKernel.Contrib.OneProof.Ms4Repair.EmptyPackage

/-!
# Why the staged presentation cannot model an address with no unused prime

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when
`U_x = ∅` there is no chain), the supports of the stages (tex 2729–2741, 3455–3463) and the moving
character (tex 2731–2736, 2781–2788).

The tree's `StagedPresentation` has a total index map `pidx : ℕ → ι`, two places `pl (p, b)` for
every index, outside the support `S₀ s` of every stage (`hw`), and the value `1` of every moving
exponent at the Frobenius of the first place of every index (`xiFrob`). Its Selmer support is
`S s = S₀ s ∪ range pl`, and every stage complex `stagedCx P s T` lives over `G_{K, S s}`. These
fields do not depend on the list of steps `ps`, so they are present also at an address with no
unused prime, where `ps = []` and the text has no chain and no further place.

* `PadDatum Ψ S₀` (data): two distinct places outside every `S₀ s` at the first of which every
  moving exponent is `1` at every arithmetic Frobenius lift;
* **`padDatumOfStaged`** (definition): every staged presentation with distinct places carries one,
  at the index `pidx 0`, whatever its list of steps;
* **`staged_S₀_ssubset_S`** (PROVED): the Selmer support of every stage strictly contains `S₀ s`;
* **`padPlacesOfStaged`** (definition): when `S₀` is the support of the text
  (`{v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`), the datum is the input `PadPlaces` of the earlier construction
  at the addresses with no unused prime. So that input is forced by the type itself: it cannot be
  dropped while such an address is modelled by a `StagedPresentation`;
* the consequences for the data of the final theorem: `addrCorePadDatum`,
  `addressPackagePadDatum`, and **`w6hAddrDataPadDatum`**: the address data of the final theorem at
  the final family with no primes, whose address has no unused prime (`ps = []`), carry pads.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex

/-! ### The pads of a staged presentation -/

section Pads

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **Two pad places** for the supports `S₀` and the moving character `Ψ`: distinct, outside every
`S₀ s`, and every moving exponent is `1` at every arithmetic Frobenius lift at the first. The text
supplies no such places at an address with no unused prime (tex 4150). Definition (data). -/
structure PadDatum (Ψ : FamilyMovingCharacter C.K ℓ F.Q)
    (S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))) : Type where
  /-- the two places -/
  pad : Bool → HeightOneSpectrum (𝓞 C.K)
  /-- they are distinct -/
  pad_ne : pad false ≠ pad true
  /-- they lie outside the support of every stage -/
  pad_out : ∀ s b, pad b ∉ S₀ s
  /-- every moving exponent is `1` at the arithmetic Frobenius lifts of the first -/
  pad_one : ∀ s (φ : Gloc C.K (pad false)),
    TauCeti.IsArithFrobeniusLift ((pad false).adicCompletion C.K) φ →
      Ψ.ψ s (locMap C.K (Ψ.Sr s) (pad false) φ) = Multiplicative.ofAdd 1

/-- **The index type of a staged presentation is inhabited** (by `pidx 0`). PROVED. -/
theorem staged_nonempty_ι (P : StagedPresentation C D F x Ψ) : Nonempty P.ι :=
  ⟨P.pidx 0⟩

/-- **The Selmer support of every stage strictly contains `S₀ s`**: the first place of the index
`pidx 0` lies in `S s` and not in `S₀ s`. PROVED. -/
theorem staged_S₀_ssubset_S (P : StagedPresentation C D F x Ψ) (s : ℕ) : P.S₀ s ⊂ P.S s := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨P.hS s, fun h => P.hw s (P.pidx 0, false) ?_⟩
  rw [h]
  exact Set.mem_union_right (P.S₀ s) (Set.mem_range_self (P.pidx 0, false))

/-- **The moving exponents are `1` at the Frobenius lifts of the first place of `pidx 0`**: the
field `xiFrob` read through the inflations (`inflMap_locMap_frobLift`, `inflMap_comp_locMap`).
PROVED. -/
theorem staged_pad_one (P : StagedPresentation C D F x Ψ) (s : ℕ)
    (φ : Gloc C.K (P.pl (P.pidx 0, false)))
    (hφ : TauCeti.IsArithFrobeniusLift ((P.pl (P.pidx 0, false)).adicCompletion C.K) φ) :
    Ψ.ψ s (locMap C.K (Ψ.Sr s) (P.pl (P.pidx 0, false)) φ) = Multiplicative.ofAdd 1 := by
  have key := P.xiFrob s (P.pidx 0)
  set w : NewPlaces C.K (P.S₀ s) (P.S₀ s ∪ Set.range P.pl) :=
    ⟨P.pl (P.pidx 0, false), Set.mem_union_right (P.S₀ s) (Set.mem_range_self (P.pidx 0, false)),
      P.hw s (P.pidx 0, false)⟩ with hwdef
  have hsub : P.S₀ s ⊆ P.S₀ s ∪ Set.range P.pl := Set.subset_union_left
  rw [← ZInQ.Contrib.CloudB3E2.NormCochain.inflMap_locMap_frobLift hsub w φ hφ] at key
  have h1 := congrFun (congrArg DFunLike.coe
    (ZInQ.Manuscript.AppEK1.inflMap_comp_locMap hsub (w : HeightOneSpectrum (𝓞 C.K)))) φ
  have h2 := congrFun (congrArg DFunLike.coe
    (ZInQ.Manuscript.AppEK1.inflMap_comp_locMap (P.hSr s) (w : HeightOneSpectrum (𝓞 C.K)))) φ
  rw [MonoidHom.comp_apply] at h1 h2 key
  change Ψ.ψ s (inflMap C.K (P.hSr s) (inflMap C.K hsub
    (locMap C.K _ (w : HeightOneSpectrum (𝓞 C.K)) φ))) = _ at key
  erw [h1, h2] at key
  exact key

/-- **Every staged presentation with distinct places carries two pad places**: the two places of
the index `pidx 0` (`hw`, `xiFrob`), whatever its list of steps. Definition. -/
def padDatumOfStaged (P : StagedPresentation C D F x Ψ) (hpl : Function.Injective P.pl) :
    PadDatum Ψ P.S₀ where
  pad b := P.pl (P.pidx 0, b)
  pad_ne h := Bool.false_ne_true (congrArg Prod.snd (hpl h))
  pad_out s b := P.hw s (P.pidx 0, b)
  pad_one s φ hφ := staged_pad_one P s φ hφ

/-- At an address with no unused prime the list of steps is empty (tex 4150). PROVED. -/
theorem staged_ps_nil (P : StagedPresentation C D F x Ψ) (h : unusedAt F x = ∅) : P.ps = [] :=
  Ms4Address.ps_eq_nil_of_unusedAt P h

/-- **With the text's support, the pads are the input `PadPlaces`** of the earlier construction
(tex 2729–2741, 3455–3463): every staged presentation over the family's character with distinct
places and with `S₀ s = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` yields it. Definition. -/
def padPlacesOfStaged {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (P : StagedPresentation C D F x G.toFamily) (hpl : Function.Injective P.pl)
    (hS₀ : ∀ s, P.S₀ s = Ms4Address.PresentationInputs.S₀ G x s) : Ms4Repair.PadPlaces G x where
  pad := (padDatumOfStaged P hpl).pad
  pad_ne := (padDatumOfStaged P hpl).pad_ne
  pad_out s b := by
    rw [← hS₀ s]
    exact (padDatumOfStaged P hpl).pad_out s b
  pad_one := (padDatumOfStaged P hpl).pad_one

/-- The pads of the presentation built from the earlier inputs are the input pads. PROVED
(`rfl`). -/
theorem padPlacesOfStaged_emptyPresentationOf [(Ecurve ℓ).IsElliptic]
    {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (I : Ms4Repair.EmptyInputs (D := D) (x := x) G) :
    (padPlacesOfStaged (Ms4Repair.emptyPresentationOf I) (Ms4Repair.emptyPresentationOf_hpl I)
      (fun _ => rfl)).pad = I.pad :=
  rfl

end Pads

/-! ### The data of the final theorem carry pads -/

section Data

open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **Every address core carries two pad places** (its presentation and `hpl`). Definition. -/
def addrCorePadDatum (A : AddrCore C D F x G U hU h28 hI) : PadDatum G.toFamily A.P.S₀ :=
  padDatumOfStaged A.P A.hpl

/-- **Every address package carries two pad places** (its presentation and `hpl`). Definition. -/
def addressPackagePadDatum (A : AddressPackage C D F x G U hU h28 hI) :
    PadDatum G.toFamily A.P.S₀ :=
  padDatumOfStaged A.P A.hpl

end Data

section Final

open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
  ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]

/-- **The address data of the final theorem carry pads at an address with no unused prime**: at
the final family with no primes (final for every datum, `finalFamilyAt_emptyFamily`), whose
address has `U_x = ∅`, the address package of any `W6hAddrData` has an empty list of steps and two
pad places outside every stage support. Definition. -/
def w6hAddrDataPadDatum {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (A : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) (x : Addr Ms4Address.emptyFamily.b) :
    PadDatum (F := Ms4Address.emptyFamily)
      (w6hFamΨ hcomp hS2N (Ms4Address.finalFamilyAt_emptyFamily W.toRCData 0 0).1 hS hcm hℓ
        hT).toGenuineFamilyMovingCharacter.toFamily
      (A 0 0 Ms4Address.emptyFamily (Ms4Address.finalFamilyAt_emptyFamily W.toRCData 0 0) x).P.S₀ :=
  addressPackagePadDatum _

/-- … and its list of steps is empty there. PROVED. -/
theorem w6hAddrData_ps_nil {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (A : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) (x : Addr Ms4Address.emptyFamily.b) :
    (A 0 0 Ms4Address.emptyFamily (Ms4Address.finalFamilyAt_emptyFamily W.toRCData 0 0) x).P.ps =
      [] :=
  staged_ps_nil _ (Ms4Address.unusedAt_emptyFamily x)

end Final

end ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
