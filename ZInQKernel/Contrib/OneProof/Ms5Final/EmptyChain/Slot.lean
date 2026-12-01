import ZInQKernel.Contrib.OneProof.Ms5Final.EmptyChain.Obstruction

/-!
# An address slot with a no-chain case, and the common-coordinate consumers over it

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when
`U_x = ∅` there is no chain), Lemma `ex:limits-inner-limit` (tex 4385–4451) and the supports of
the stages (tex 2729–2741, 3455–3463).

The address package of the tree carries a `StagedPresentation`, which carries two pad places even
when `U_x = ∅` (`padDatumOfStaged`). The common-coordinate leaf is consumed by the assembly only
through `CommonCoordinateInputsNF`, and that leaf is reached from the per-address inner-limit data
`CommonCoordinateLimitSTE` (`commonCoordinateInputsNF_of_limitE`), which mentions no presentation.
Here:

* `NoChainAddress C D F x U hU` (data): the no-chain case: `U_x = ∅`, and the inner-limit data of
  the address at `U` (no step: `ps = []`, `NoChainAddress.ps_nil`). Its support is the text's
  `S₀ s = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` (`NoChainAddress.S₀`), with no pad;
* **`AddrSlot`** (data): either an address package of the tree at an address with an unused prime
  (`chain`), or the no-chain case (`noChain`);
* `AddrSlot.toLimitSTE` (definition), `AddrSlot.uPrim` (definition) with
  `AddrSlot.uPrim_isTExpansion` (PROVED) and `AddrSlot.uPrim_chain` (PROVED, `rfl`: on the chain
  case it is the package's `uPrimG`);
* `FamilyPackageE`, **`GenuineSelmerPackageE`** (data): the family package and the package with
  the slot in place of the address package;
* **`GenuineSelmerPackageE.toLimitE`**, **`.toNF`**, **`.commonCoordinateTarget`** (PROVED): the
  common-coordinate consumers re-proved over the slot.

What this does not provide: a producer of `NoChainAddress` from the complex `C_∅` over the text's
support. The tree's producers of the inner-limit data (`StageChainsS`, `E2ChainInputsS`,
`GenuineStageSteps`) take a staged presentation or a total index map, so they reintroduce pads; see
the notes of this lane.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

open NumberField IsDedekindDomain
open Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b}

/-! ### The no-chain case -/

/-- **The no-chain case of an address** (tex 4150): no unused prime, and the inner-limit data of
the address at the family's ultrafilter. Definition (data). -/
structure NoChainAddress (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : Type where
  /-- the address has no unused prime (tex 4150) -/
  hU0 : unusedAt F x = ∅
  /-- the inner-limit data of the address at `U` (tex 4150, 4385–4451) -/
  L : CommonCoordinateLimitSTE C D F x U hU

/-- **The support of the no-chain case**: the text's `S₀ s = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`
(tex 2729–2741, 3455–3463), with no pad. Definition. -/
abbrev NoChainAddress.S₀ (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) (x : Addr F.b) (s : ℕ) :
    Set (HeightOneSpectrum (𝓞 C.K)) :=
  ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs.S₀ G x s

omit [(Ecurve ℓ).IsElliptic] in
/-- The text's support is `{v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`. PROVED (`rfl`). -/
theorem NoChainAddress.S₀_eq (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) (s : ℕ) :
    NoChainAddress.S₀ G x s =
      placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ G.toFamily.Sr s :=
  rfl

/-- **There is no step** (tex 4150): `ps.toFinset = U_x = ∅`. PROVED. -/
theorem NoChainAddress.ps_nil {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
    (N : NoChainAddress C D F x U hU) : N.L.ps = [] := by
  have h := N.L.hps
  rw [N.hU0] at h
  exact (List.toFinset_eq_empty_iff _).mp h

/-! ### The slot -/

/-- **The address slot**: an address package of the tree at an address with an unused prime, or
the no-chain case. Definition (data). -/
inductive AddrSlot (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1
  /-- the chain case: an address package, at an address with an unused prime -/
  | chain (A : AddressPackage C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
  /-- the no-chain case -/
  | noChain (N : NoChainAddress C D F x U hU)

namespace AddrSlot

variable {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The inner-limit data of a slot** (tex 4142–4194, 4385–4451): of the package's staged chains
in the chain case (`GenuineStageSTUS.toLimitSTE`), the given data in the no-chain case.
Definition. -/
def toLimitSTE (A : AddrSlot C D F x Ψ U hU h28 hI) : CommonCoordinateLimitSTE C D F x U hU :=
  AddrSlot.casesOn (motive := fun _ => CommonCoordinateLimitSTE C D F x U hU) A
    (fun A _ => A.Q.toSTUS.toLimitSTE) (fun N => N.L)

/-- **The primitive coordinate of a slot**, the value at `0` of the limit chain in `Frac Λ`
(tex 4153, 4185–4193). Definition. -/
def uPrim (A : AddrSlot C D F x Ψ U hU h28 hI) : FractionRing Lambda :=
  (fracChain A.toLimitSTE.c U).chainV
    (fracChain_holds A.toLimitSTE.c hU A.toLimitSTE.f A.toLimitSTE.ps.length A.toLimitSTE.hs) 0

/-- **Its `t`-expansion is `u_{prim,x}`** (tex 4153). PROVED. -/
theorem uPrim_isTExpansion (A : AddrSlot C D F x Ψ U hU h28 hI) :
    IsTExpansion A.uPrim (D.uPrim F x) :=
  A.toLimitSTE.hprim

/-- **On the chain case it is the package's primitive coordinate.** PROVED (`rfl`). -/
theorem uPrim_chain (A : AddressPackage C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty) :
    (chain A hne).uPrim = A.uPrimG :=
  rfl

end AddrSlot

/-! ### The packages with the slot -/

/-- **The family package with the slot** (tex 2720–2760, 3500–3702): as `FamilyPackage`, with an
address slot at every address. Definition (data). -/
structure FamilyPackageE (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family)
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1 where
  /-- the family's ultrafilter (tex 4401–4406) -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the family's genuine moving character (tex 3500–3702) -/
  Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q
  /-- its moving supports are exactly the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)
  /-- the address slots -/
  addr : ∀ x : Addr F.b, AddrSlot C D F x Ψ U hU h28 hI

/-- **The genuine Selmer package with the slot** (tex 2589–2593, 4142–4194, 4385–4451): as
`GenuineSelmerPackage`, with `FamilyPackageE`. Definition (data). -/
structure GenuineSelmerPackageE (W : WData ℓ) : Type 1 where
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 (tex 3470–3487) -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 (tex 3470–3480) -/
  iwasawa : IwasawaGenerators
  /-- the coefficient datum (tex 2747–2781) -/
  C : TateCoef (Ecurve ℓ)
  /-- the family packages -/
  fam : ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F →
    FamilyPackageE C W.toRCData F milne iwasawa

namespace GenuineSelmerPackageE

variable {W : WData ℓ}

/-- **The inner-limit form of the common-coordinate leaf from the package with the slot**
(tex 4142–4194, 4385–4451, 4401–4404): one ultrafilter per family, the inner-limit data of every
slot. PROVED. -/
theorem toLimitE (pkg : GenuineSelmerPackageE W) : CommonCoordinateInputsLimitE W.toRCData :=
  ⟨‹_›, pkg.C, fun Co Ce F hF =>
    ⟨(pkg.fam Co Ce F hF).U, (pkg.fam Co Ce F hF).hU,
      fun x => ⟨((pkg.fam Co Ce F hF).addr x).toLimitSTE⟩⟩⟩

/-- **The current common-coordinate leaf from the package with the slot** (tex 4142–4194).
PROVED. -/
theorem toNF (pkg : GenuineSelmerPackageE W) : CommonCoordinateInputsNF W.toRCData :=
  commonCoordinateInputsNF_of_limitE pkg.toLimitE

/-- **(4.7) from the package with the slot** (tex 4142–4194). PROVED. -/
theorem commonCoordinateTarget (pkg : GenuineSelmerPackageE W) :
    CommonCoordinateTarget W.toRCData :=
  commonCoordinateTarget_of_limitE pkg.toLimitE

end GenuineSelmerPackageE

end ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
