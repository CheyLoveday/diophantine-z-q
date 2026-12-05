import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainView
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV

/-!
# The slot with views at both kinds of address, its packages, and (4.7)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451), Proposition `ex:limits-uniform-lower-bound`,
"Height-one regularity" (tex 4976–5194).

Phase 2 of the slot view: the chain case reads the chain view (class-level start, derived chain
functionals) instead of the tree's address package and its Λ-valued chain functionals.

* **`AddrSlotV2`** (data): the chain view at an address with an unused prime, or the no-chain view;
  `.uPrim` (definition), `uPrim_isTExpansion` (PROVED), `.toChainValuesE` (definition);
* `AddrSlotV2.SwitchLeaves` (definition) and **`AddrSlotV2.regularAt`** (PROVED): height-one
  regularity at both kinds of address;
* `FamilyPackageV2`, `GenuineSelmerPackageV2` (data);
* **`CommonCoordinateInputsLimitV2`** (definition, `Prop`) and
  **`GenuineSelmerPackageV2.toLimitV2`** (PROVED): the reader `toLimitV` with the chain branch
  over the chain view;
* `commonCoordinateInputsNF_of_limitV2`, **`GenuineSelmerPackageV2.toNFV2`** and
  **`GenuineSelmerPackageV2.commonCoordinateTarget`** (PROVED): the current common-coordinate
  leaf and (4.7) at the base datum (`CommonCoordinateTarget`), proved, from the package.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The address slot with views, phase 2**: the chain view at an address with an unused prime,
or the no-chain view. Definition (data). -/
inductive AddrSlotV2 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : Type
  /-- the chain view -/
  | chain (V : ChainView C D F x U hU)
  /-- the no-chain view -/
  | noChain (V : View C D F x U hU)

namespace AddrSlotV2

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- **The primitive coordinate of a slot** (tex 4153). Definition. -/
def uPrim : AddrSlotV2 C D F x U hU → FractionRing Lambda
  | .chain V => V.uPrim
  | .noChain V => V.uPrim

/-- Its `t`-expansion is `u_{prim,x}` (tex 4153). PROVED. -/
theorem uPrim_isTExpansion : ∀ A : AddrSlotV2 C D F x U hU, IsTExpansion A.uPrim (D.uPrim F x)
  | .chain V => V.uPrim_isTExpansion
  | .noChain V => V.uPrim_isTExpansion

/-- **The leaf's chain values of a slot**. Definition. -/
def toChainValuesE : AddrSlotV2 C D F x U hU → ChainValuesE C D F x
  | .chain V => V.toChainValuesE
  | .noChain V => V.toChainValuesE

/-- **The switching leaf of one slot**: the switching chains at the start stage of a
representative, at either kind of address. Definition. -/
def SwitchLeaves : AddrSlotV2 C D F x U hU → Prop
  | .chain V => ChainSwitchLeavesV V
  | .noChain V => NoChainSwitchLeavesV V

/-- **Regularity of the primitive coordinate of a slot at a height-one prime `𝔭 ≠ (2)`**
(tex 4976–5194). PROVED. -/
theorem regularAt (A : AddrSlotV2 C D F x U hU) (h : A.SwitchLeaves)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P A.uPrim := by
  cases A with
  | chain V => exact V.regularAt h P hP h2
  | noChain V => exact V.regularAt h P hP h2

end AddrSlotV2

/-- **The family package with views, phase 2** (as `FamilyPackageV`). Definition (data). -/
structure FamilyPackageV2 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) : Type 1 where
  /-- the family's ultrafilter (tex 4401–4406) -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the family's genuine moving character (tex 3500–3702) -/
  Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q
  /-- its moving supports are exactly the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)
  /-- the address slots -/
  addr : ∀ x : Addr F.b, AddrSlotV2 C D F x U hU

/-- **The genuine Selmer package with views, phase 2** (as `GenuineSelmerPackageV`). Definition
(data). -/
structure GenuineSelmerPackageV2 (W : WData ℓ) : Type 1 where
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 (tex 3470–3487) -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 (tex 3470–3480) -/
  iwasawa : IwasawaGenerators
  /-- the coefficient datum (tex 2747–2781) -/
  C : TateCoef (Ecurve ℓ)
  /-- the family packages -/
  fam : ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F →
    FamilyPackageV2 C W.toRCData F

end Slot

/-- **The inner-limit form of the common-coordinate leaf with views, phase 2** (tex 4142–4194,
4385–4451, 4401–4404): one ultrafilter per family, and at every address the chain view or the
no-chain view. Definition. -/
def CommonCoordinateInputsLimitV2 {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∃ (hE : (Ecurve ℓ).IsElliptic) (C : TateCoef (Ecurve ℓ)),
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∃ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite), ∀ x : Addr F.b,
        Nonempty (@ChainView ℓ hE C D F x U hU) ∨ Nonempty (@View ℓ hE C D F x U hU)

/-- **The inner-limit reader on the package with views, phase 2** (the reader `toLimitV`): the
chain view at a chain address, the view at a no-chain address. PROVED. -/
theorem GenuineSelmerPackageV2.toLimitV2 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageV2 W) : CommonCoordinateInputsLimitV2 W.toRCData :=
  ⟨‹_›, pkg.C, fun Co Ce F hF =>
    ⟨(pkg.fam Co Ce F hF).U, (pkg.fam Co Ce F hF).hU, fun x =>
      match (pkg.fam Co Ce F hF).addr x with
      | .chain V => Or.inl ⟨V⟩
      | .noChain V => Or.inr ⟨V⟩⟩⟩

/-- **The current leaf from the inner limit with views, phase 2** (as
`commonCoordinateInputsNF_of_limitV`): the chain values of the chain view (with (4.7) at every
step, derived) or of the no-chain view. PROVED. -/
theorem commonCoordinateInputsNF_of_limitV2 {ℓ : ℕ} {D : RCData ℓ}
    (h : CommonCoordinateInputsLimitV2 D) : CommonCoordinateInputsNF D := by
  obtain ⟨hE, C, hT⟩ := h
  refine commonCoordinateInputsNF_of_chainValuesE ⟨hE, C, fun Co Ce F hF x => ?_⟩
  obtain ⟨U, hU, hx⟩ := hT Co Ce F hF
  rcases hx x with h | h
  · exact h.map fun t => t.toChainValuesE
  · exact h.map fun t => t.toChainValuesE

/-- **The current common-coordinate leaf from the package with views, phase 2.** PROVED. -/
theorem GenuineSelmerPackageV2.toNFV2 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageV2 W) : CommonCoordinateInputsNF W.toRCData :=
  commonCoordinateInputsNF_of_limitV2 pkg.toLimitV2

/-- **(4.7) at the base datum from the package with views, phase 2** (tex 4142–4194): proved,
not a field. PROVED. -/
theorem GenuineSelmerPackageV2.commonCoordinateTarget {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    {W : WData ℓ} (pkg : GenuineSelmerPackageV2 W) : CommonCoordinateTarget W.toRCData :=
  commonCoordinateTarget_of_NF pkg.toNFV2

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
