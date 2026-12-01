import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Start
import ZInQKernel.Contrib.OneProof.Ms2Final.W6HPackage
import ZInQKernel.Contrib.OneProof.Ms5Final.Core

/-!
# The address data over the slot, the no-chain core, and the package over the slot

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when
`U_x = ∅` there is no chain and `ũ_x = η_x u_prim`), Lemma `ex:limits-inner-limit`
(tex 4385–4451), the supports of the stages (tex 2729–2741, 3455–3463) and the moving character
(tex 3500–3702).

The final theorem's address data `Ms2Final.W6hAddrData` asks for an `AddressPackage` (hence a
`StagedPresentation`, hence two pad places) at every address. Here:

* `NoChainCore C F x U hU` (data): the no-chain case of an address *without* any coordinate pin:
  `U_x = ∅` and the limit model of `C_∅` over the text's support `S₀` (matrices `c` with their
  identities at `U`-many stages, the Frobenius data of the empty chain); no step, no pad. Its
  coordinates `NoChainCore.uP` (the value at `0`) and `NoChainCore.uT = η_x · uP` (tex 4150);
  **`NoChainCore.uT_eq_uP`** (PROVED: `η_x = 1` at `U_x = ∅`);
* `NoChainCore.toLimitSTE`, `NoChainCore.toAddress` (definitions): with the two pins, the
  inner-limit datum and the no-chain slot `Ms5Final.EmptyChain.NoChainAddress`;
* **`W6hAddrDataE`** (data): the edition of `W6hAddrData` whose value at each address is a slot
  (`AddrSlot`): an address package only where `U_x ≠ ∅`, the no-chain datum where `U_x = ∅`;
* **`w6hPkgE`** (definition): the package over the slot (`GenuineSelmerPackageE`) with the
  family data of `w6hPkg` (`companionCoef`, `famU`, `w6hFamΨ`); `w6hPkgE_toNF` (PROVED): the
  common-coordinate leaf in its current form.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 stageIdeal)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

/-! ### The no-chain core -/

section Core

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The no-chain case of an address, without coordinate pins** (tex 4150, 4385–4451): the
address has no unused prime, so there is no chain and no further place; the inner limit of the
retained models of `C_∅` over the text's support `S₀ s = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` is a tuple
of matrices over the coefficient stages with their identities at `U`-many stages, for the
Frobenius data of the empty chain. The type reads no base datum. Definition (data). -/
structure NoChainCore (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) : Type where
  /-- the address has no unused prime (tex 4150) -/
  hU0 : unusedAt F x = ∅
  /-- the graph primes are odd primes (tex 4143) -/
  hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2
  /-- the graph primes are primes of good reduction (tex 4143) -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the Frobenius data of the empty chain -/
  f : FrobSeq LamI
  /-- they are the leaf Frobenius data of the empty chain -/
  hf : LeafFrob C F x [] f
  /-- the ranks of the model of `C_∅` (tex 4185–4193) -/
  m0 : ℕ
  /-- the middle rank -/
  m1 : ℕ
  /-- the top rank -/
  m2 : ℕ
  /-- the stage matrices of the retained models of `C_∅` over `S₀` (tex 4391–4406) -/
  c : ℕ → ChainMat LamI m0 m1 m2
  /-- their identities hold at `U`-many stages, with no step (tex 4444–4448) -/
  hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f 0

namespace NoChainCore

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} (N : NoChainCore C F x U hU)

/-- **The primitive coordinate of the no-chain case**, the value at `0` of the limit chain
(tex 4153, 4185–4193). Definition. -/
def uP : FractionRing Lambda :=
  (fracChain N.c U).chainV (fracChain_holds N.c hU N.f 0 N.hs) 0

/-- **The corrected coordinate of the no-chain case**, `ũ_x = η_x u_prim` (tex 4150).
Definition. -/
def uT : FractionRing Lambda := etaF ℓ F x * N.uP

/-- **`ũ_x = u_{prim,x}` in the no-chain case**: every prime of the family is used, so
`η_x = 1` (`Ms5Final.etaF_eq_one_of_unusedAt_eq_empty`). PROVED. -/
theorem uT_eq_uP : N.uT = N.uP := by
  unfold uT
  rw [ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty N.hU0, one_mul]

/-- **The inner-limit datum of the no-chain case at a base datum** whose coordinates at `x` are
the expansions of the two coordinates (the pins `hprim`, `htildeE` of
`CommonCoordinateLimitSTE`, with `ε = 1`). Definition. -/
def toLimitSTE {D : RCData ℓ} (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) : CommonCoordinateLimitSTE C D F x U hU where
  hprime := N.hprime
  hgood := N.hgood
  ps := []
  hnd := List.nodup_nil
  hps := by rw [N.hU0]; rfl
  f := N.f
  hf := N.hf
  m0 := N.m0
  m1 := N.m1
  m2 := N.m2
  c := N.c
  hs := N.hs
  hprim := hp
  htildeE := ⟨1, fun _ => rfl, by
    change IsTExpansion (lamToF ((1 : Lambdaˣ) : Lambda) * N.uT) (D.uTilde F x)
    rw [Units.val_one, map_one, one_mul]
    exact ht⟩

/-- **The no-chain slot of the no-chain case** (`Ms5Final.EmptyChain.NoChainAddress`), with the
two pins. Definition. -/
def toAddress {D : RCData ℓ} (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) : NoChainAddress C D F x U hU where
  hU0 := N.hU0
  L := N.toLimitSTE hp ht

/-- The primitive coordinate of the slot of the no-chain case is `uP`. PROVED (`rfl`). -/
theorem uPrimL_toLimitSTE {D : RCData ℓ} (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion N.uT (D.uTilde F x)) : uPrimL (N.toLimitSTE hp ht) = N.uP :=
  rfl

end NoChainCore

end Core

/-! ### The address data over the slot -/

section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The address data over the slot** (tex 4142–4194, 4385–4451): at every address of every final
family, a slot over `companionCoef`, `famU` and the family character `w6hFamΨ` of `W6hAddrData`:
an address package where the address has an unused prime, the no-chain datum (support `S₀`, no
pad) where it has none. Definition. -/
abbrev W6hAddrDataE (W : WData ℓ) (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddrSlot (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI

/-- **The package over the slot** (tex 2720, 2747–2781, 3500–3702, 4142–4194, 4385–4451): the
family data of `w6hPkg` (`companionCoef`, `famU`, `w6hFamΨ` with exact moving supports) and the
slots. Definition. -/
def w6hPkgE {W : WData ℓ} (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S) : GenuineSelmerPackageE W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    { U := famU
      hU := famU_le
      Ψ := (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      hex := w6hFamΨ_hex hcomp hS2N hF.1 hS hcm hℓ hT
      addr := addr Co Ce F hF }

/-- **The common-coordinate leaf in its current form from the address data over the slot**
(tex 4142–4194, 4385–4451). PROVED. -/
theorem w6hPkgE_toNF {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    CommonCoordinateInputsNF W.toRCData :=
  (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr).toNF

/-- **Every address of the final family with no primes is a no-chain slot**: its address has no
unused prime (`unusedAt_emptyFamily`), so a slot there cannot be a chain. PROVED. -/
theorem w6hAddrDataE_empty_noChain {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S)
    (x : Addr ZInQ.Contrib.OneProof.Ms4Address.emptyFamily.b) :
    ∃ N, addr 0 0 ZInQ.Contrib.OneProof.Ms4Address.emptyFamily
      (ZInQ.Contrib.OneProof.Ms4Address.finalFamilyAt_emptyFamily W.toRCData 0 0) x =
        AddrSlot.noChain N := by
  generalize addr 0 0 ZInQ.Contrib.OneProof.Ms4Address.emptyFamily
    (ZInQ.Contrib.OneProof.Ms4Address.finalFamilyAt_emptyFamily W.toRCData 0 0) x = A
  cases A with
  | chain A hne =>
    rw [ZInQ.Contrib.OneProof.Ms4Address.unusedAt_emptyFamily x] at hne
    exact absurd hne Finset.not_nonempty_empty
  | noChain N => exact ⟨N, rfl⟩

end Data

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
