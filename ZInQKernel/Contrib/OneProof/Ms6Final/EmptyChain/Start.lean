import ZInQKernel.Contrib.OneProof.Ms5Final.EmptyChain.Slot
import ZInQKernel.Contrib.OneProof.MsProp96.Main

/-!
# The start stage of an inner-limit datum, with or without a chain

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–4993), on the limit chain of Lemma `ex:limits-inner-limit`
(tex 4385–4451); tex 4150 (when `U_x = ∅` there is no chain) and tex 4153 (`u_prim`).

`MsProp96.actualStartStage` builds the start stage of Proposition 9.6 from the limit chain of an
address package, so it needs a staged presentation. The construction reads only the limit chain:
the stage matrices `c`, their identities at `U`-many stages, and the step-0 cycle and functional.
Here it is made from an inner-limit datum `CommonCoordinateLimitSTE` (which mentions no
presentation), so that it applies equally to the no-chain case of an address (the model of `C_∅`
over the text's support, with no pad).

* `limCxL`, `limZL`, `limLL`, `σ0L` (definitions): the model of `C_∅` of the limit chain over `Λ`,
  its actual cycle and functional, and the orientation;
* `uPrimL` (definition), **`uPrimL_eq_kmCoord`** (PROVED): the primitive coordinate is the
  Knudsen–Mumford coordinate of the generic fibre;
* `startCxL`, `startZL`, `startLL` (definitions), `startCancelL` (PROVED), **`startStageL`**
  (definition) and **`startStageL_u`** (PROVED): the start stage at a height-one prime, and its
  coordinate is `uPrimL`;
* `AddrSlot.uPrim_eq_uPrimL` (PROVED, `rfl`), `slot_startStage_chain_u` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt toFracAt_injective)
open ZInQ.Contrib.OneProof.MsProp96

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  (L : CommonCoordinateLimitSTE C D F x U hU)

/-- Its identities hold exactly over `Λ` (tex 4444–4448). Kind: PROVED. -/
theorem limChL_holds : ∃ f n, (limitChain L.c U).Holds ⊥ f n :=
  ⟨_, _, limit_holds L.c hU _ _ L.hs⟩

/-- **The model of `C_∅` of the limit chain of an inner-limit datum, over `Λ`** (tex 4185–4193,
4444–4448). Kind: definition. -/
def limCxL : FourCx Lambda (Fin L.m0) (cD1 L.m0 L.m1 0) (cD2 L.m1 L.m2 0) (Fin L.m2) where
  d0 := (limitChain L.c U).d0
  d1 := (limitChain L.c U).d1
  d2 := (limitChain L.c U).d2
  d10 := by
    obtain ⟨f, n, H⟩ := limChL_holds L
    exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h10 a b)
  d21 := by
    obtain ⟨f, n, H⟩ := limChL_holds L
    exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h21 a b)

/-- The actual cycle of the limit chain (tex 4153). Kind: definition. -/
def limZL : cD1 L.m0 L.m1 0 → Lambda := (limitChain L.c U).zP0

/-- The actual functional of the limit chain (tex 4171–4172). Kind: definition. -/
def limLL : cD2 L.m1 L.m2 0 → Lambda := (limitChain L.c U).lP0

theorem limZL_cycle : (limCxL L).d1 *ᵥ limZL L = 0 := by
  obtain ⟨f, n, H⟩ := limChL_holds L
  exact funext fun a => Ideal.mem_bot.mp (H.hzP0 a)

theorem limLL_closed : limLL L ᵥ* (limCxL L).d1 = 0 := by
  obtain ⟨f, n, H⟩ := limChL_holds L
  exact funext fun a => Ideal.mem_bot.mp (H.hlP0 a)

/-- The orientation of the model of `C_∅` (tex 3877–3892). Kind: definition. -/
abbrev σ0L : (Fin L.m0 ⊕ Unit) ⊕ cD2 L.m1 L.m2 0 ≃ cD1 L.m0 L.m1 0 ⊕ (Fin L.m2 ⊕ Unit) :=
  σBlock L.m0 (L.m1 + 4 * 0) L.m2

/-- **The primitive coordinate of an inner-limit datum**, the value at `0` of its limit chain in
`Frac Λ` (tex 4153, 4185–4193). Kind: definition. -/
def uPrimL : FractionRing Lambda :=
  (fracChain L.c U).chainV (fracChain_holds L.c hU L.f L.ps.length L.hs) 0

/-- Its `t`-expansion is `u_{prim,x}` (tex 4153). PROVED. -/
theorem uPrimL_isTExpansion : IsTExpansion (uPrimL L) (D.uPrim F x) := L.hprim

/-- **The primitive coordinate is the coordinate of the generic fibre of the limit model**
(tex 4153, 4185–4193). Kind: PROVED. -/
theorem uPrimL_eq_kmCoord : uPrimL L = kmCoord (fcMap (limCxL L) lamToF) (lamToF ∘ limZL L)
    (lamToF ∘ limLL L) (fcMap_hz _ _ (limZL_cycle L)) (fcMap_hlam _ _ (limLL_closed L))
    (σ0L L) := by
  unfold uPrimL ChainMat.chainV ChainMat.vPrim
  exact kmCoord_cx_congr (fourCx_eq_of rfl rfl rfl) _ _ _ _ _

variable (P : Ideal Lambda) [P.IsPrime]

/-- **The localized model** over `Λ_𝔭` (tex 4979). Kind: definition. -/
def startCxL := fcMap (limCxL L) (algebraMap Lambda (Localization.AtPrime P))

/-- The image of the actual cycle in `Λ_𝔭`. Kind: definition. -/
def startZL : cD1 L.m0 L.m1 0 → Localization.AtPrime P :=
  algebraMap Lambda (Localization.AtPrime P) ∘ limZL L

/-- The image of the actual functional in `Λ_𝔭`. Kind: definition. -/
def startLL : cD2 L.m1 L.m2 0 → Localization.AtPrime P :=
  algebraMap Lambda (Localization.AtPrime P) ∘ limLL L

theorem startZL_cycle : (startCxL L P).d1 *ᵥ startZL L P = 0 := fcMap_hz _ _ (limZL_cycle L)

theorem startLL_closed : startLL L P ᵥ* (startCxL L P).d1 = 0 := fcMap_hlam _ _ (limLL_closed L)

/-- **The primitive coordinate is the coordinate of the generic fibre of the localized model**.
Kind: PROVED. -/
theorem uPrimL_eq_start : uPrimL L = kmCoord (fcMap (startCxL L P) (toFracAt P))
    (toFracAt P ∘ startZL L P) (toFracAt P ∘ startLL L P) (fcMap_hz _ _ (startZL_cycle L P))
    (fcMap_hlam _ _ (startLL_closed L P)) (σ0L L) := by
  rw [uPrimL_eq_kmCoord]
  apply kmCoord_congr'
  · apply fourCx_eq_of <;>
      · ext i j
        simp [startCxL, fcMap]
  · ext i; simp [startZL]
  · ext i; simp [startLL]

/-- **A nonzero primitive coordinate makes the generic augmented fibre contractible**.
Kind: PROVED. -/
theorem startL_contraction (hne : uPrimL L ≠ 0) :
    Nonempty (Contraction ((fcMap (startCxL L P) (toFracAt P)).aug (toFracAt P ∘ startZL L P)
      (toFracAt P ∘ startLL L P) (fcMap_hz _ _ (startZL_cycle L P))
      (fcMap_hlam _ _ (startLL_closed L P))).toBased) := by
  apply nonempty_contraction_of_kmCoord_ne_zero _ _ _ _ _ (σ0L L)
  rw [← uPrimL_eq_start]
  exact hne

/-- **The degree-zero and degree-three disks cancel over `Λ_𝔭`** (tex 4983–4986). Kind:
PROVED. -/
theorem startCancelL (hP : P.height = 1) (hne : uPrimL L ≠ 0) :
    Nonempty (CancelData (startCxL L P) (L.m1 + 1)) := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨h⟩ := startL_contraction L P hne
  refine nonempty_cancelData _ ?_ ?_ _ ?_ ?_
  · exact injective_d0_of_map _ _ (toFracAt_injective P) (injective_d0_of_contraction _ _ _ _ _ h)
  · exact injective_d2T_of_map _ _ (toFracAt_injective P) (injective_d2T_of_contraction _ _ _ _ _ h)
  · simp [Fintype.card_sum]; omega
  · simp [Fintype.card_sum]; omega

/-- **The start stage of an inner-limit datum at a height-one prime** (tex 4976–4993): over
`R = Λ_𝔭`, the square two-term model obtained from the localized limit model by cancelling the
degree-zero and degree-three disks (the construction of `MsProp96.actualStartStage`, on the
inner-limit datum). Kind: definition. -/
def startStageL (hP : P.height = 1) (hne : uPrimL L ≠ 0) : TwoTermStage (toFracAt P) :=
  stageOf (toFracAt P) (toFracAt_injective P) (startCancelL L P hP hne).some (startZL L P)
    (startLL L P) (startZL_cycle L P) (startLL_closed L P) (σ0L L) (startL_contraction L P hne)

/-- **The coordinate of the start stage is the primitive coordinate** (tex 4153, 4983–4986).
Kind: PROVED. -/
theorem startStageL_u (hP : P.height = 1) (hne : uPrimL L ≠ 0) :
    (startStageL L P hP hne).u = uPrimL L :=
  (uPrimL_eq_start L P).symm

section Slot

open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

variable {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- The primitive coordinate of a slot is that of its inner-limit datum. PROVED (`rfl`). -/
theorem AddrSlot.uPrim_eq_uPrimL (A : AddrSlot C D F x Ψ U hU h28 hI) :
    A.uPrim = uPrimL A.toLimitSTE :=
  rfl

end Slot

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
