import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35MF

/-!
# The reduced (3.5) inputs with the moving constant fixed by the leaf

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446); the moving constant `c_E` (tex 3507–3512:
"They can be chosen with $v_2(2\pm a_r)\leq c_E$, $v_2\det(1\pm\operatorname{Fr}_r)\leq c_E$, where
$c_E$ depends only on the fixed Tate image, not on $K,n,B$ or the active list").

`Ms78Final.Eq35InputsMS77MF` carries the moving constant as a field `cE : ℕ`, read only by its
moving inputs `hmov : RIMovingInputsTM (base.Q …) cE` (and, through them, by the stage choice
`cE + 1 ≤ s` of the calibration). Here `cE` is a parameter, so the leaf fixes it (at the theorem's
data, to `Ms2Calibration.cEE serre Lv.cmJ hadm.1`, the constant of the fixed Tate image):

* `Eq35InputsMS77MFQ … cE` (definition, data): the fields of `Eq35InputsMS77MF` other than `cE`,
  verbatim, with `cE` a parameter;
* **`Eq35InputsMS77MFQ.toMF`** (definition) and `toMF_cE` (PROVED, `rfl`): the inputs
  `Eq35InputsMS77MF`, with `cE` the parameter;
* `movingTraceBound_mono`, `riMovingInputsTM_mono` (PROVED): the moving inputs are monotone in
  the constant (`¬ 2^{c+1} ∣ a_r ∓ 2` persists for larger `c`; `tame`, `deg` do not involve it);
* **`Eq35InputsMS77MF.toQ`** (definition) and `toQ_toMF` (PROVED, `rfl` up to the constant): old
  inputs with `cE ≤ c` give the new ones at `c`. So the narrowing loses no inhabitant whose
  constant is at most the fixed one; the bounded moving character meets the trace bound at
  `cEE` (`GenuineFamilyMovingCharacterT.movingTraceBound`).

Change record (interface narrowing of the leaf field `eq35`): old type — field `cE : ℕ`, with
`hmov : RIMovingInputsTM (base.Q hcd hPT hNOS) cE`; new type — parameter `cE`, fixed by the leaf to
`cEE serre Lv.cmJ hadm.1`; tex 3507–3512; satisfiability — satisfiable (monotone in `cE`, the
bounded moving character at `cEE`). The fields `vL`, `hvL` are kept: the manuscript's fixed
multiplier is `L = m₀ C_π C_bad 2^{2e}` (tex 3071–3075, with `e = n + 2 ≥ 4`, tex 2882–2887), so
`v₂(L) ≥ 2e ≥ 8` and its exact value is not fixed by the text; a narrowing `vL := 0` would not
match the manuscript's classes (tex 4061–4064: the central class `L m_i P^{rc}` has free-coordinate
valuation `j_rc + v₂(L m_i)`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35LeafS3V)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77M PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM RIMovingInputsTM CoordModelURM GaloisURM
  RetainedPackageTM)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)
open ZInQ.Contrib.OneProof.MsCalibration (MovingTraceBound)

/-- **The trace bound is monotone in the constant**. Kind: PROVED. -/
theorem movingTraceBound_mono {ℓ r c c' : ℕ} (h : c ≤ c') (hb : MovingTraceBound ℓ r c) :
    MovingTraceBound ℓ r c' := by
  have hp : (2 : ℤ) ^ (c + 1) ∣ 2 ^ (c' + 1) := pow_dvd_pow 2 (by omega)
  exact ⟨fun hd => hb.1 (hp.trans hd), fun hd => hb.2 (hp.trans hd)⟩

/-- **The moving inputs are monotone in the constant**: `tame` and `deg` do not involve it, the
trace bound is monotone. Kind: PROVED. -/
theorem riMovingInputsTM_mono {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
    {hN : newformLevel (Ecurve ℓ) ≠ 0} {Q : RetainedPackageTM W pr hN} {c c' : ℕ} (h : c ≤ c')
    (I : RIMovingInputsTM Q c) : RIMovingInputsTM Q c' :=
  ⟨I.tame, I.deg, fun r s => movingTraceBound_mono h (I.trace r s)⟩

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs with the moving constant a parameter** (definition, data): the
fields of `Ms78Final.Eq35InputsMS77MF` other than `cE`, verbatim. -/
structure Eq35InputsMS77MFQ (hℓ : 0 < ℓ) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) (cE : ℕ) : Type 1 where
  /-- the base on Route B (Lemma 8.8 on the claim-free core and the central fibre facts, the
  stage prints) -/
  base : E6BaseN77M W pr hN
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs, at the fixed moving constant -/
  hmov : RIMovingInputsTM (base.Q hcd hPT hNOS) cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141), with
  Milne's identity at the structure's pair under the finiteness of Ш and the Kummer side read
  through its fields -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7Mx.CalN.CalRIInputsGMF W hℓ vL r.h r.k hne
      ((base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, (base.Q hcd hPT hNOS).toRetainedM.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} →
        ∃ M : CoordModelURM (base.Q hcd hPT hNOS).toRetainedM r P, Nonempty (GaloisURM M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge (base.Q hcd hPT hNOS).toRetainedM.toPackage A

/-- **The inputs `Eq35InputsMS77MF` from the new ones** (definition): `cE` the parameter, every
other field copied. -/
def Eq35InputsMS77MFQ.toMF {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ}
    (I : Eq35InputsMS77MFQ W pr hN hℓ hcd hPT hNOS cE) :
    Ms78Final.Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS where
  base := I.base
  cE := cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

/-- The moving constant of the built inputs is the parameter (PROVED, `rfl`). -/
theorem Eq35InputsMS77MFQ.toMF_cE {hℓ : 0 < ℓ} {hcd : MilneGlobalDimensionTwo}
    {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ} {cE : ℕ}
    (I : Eq35InputsMS77MFQ W pr hN hℓ hcd hPT hNOS cE) : I.toMF.cE = cE :=
  rfl

/-- **Old inputs with `cE ≤ c` give the new ones at `c`** (definition): the moving inputs through
`riMovingInputsTM_mono`, every other field copied. -/
def _root_.ZInQ.Contrib.OneProof.Ms78Final.Eq35InputsMS77MF.toQ {hℓ : 0 < ℓ}
    {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (I : Ms78Final.Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS) (c : ℕ) (hc : I.cE ≤ c) :
    Eq35InputsMS77MFQ W pr hN hℓ hcd hPT hNOS c where
  base := I.base
  vL := I.vL
  hvL := I.hvL
  hmov := riMovingInputsTM_mono hc I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV := I.houtV

/-- **Fit**: at `c := I.cE`, the old inputs through the new ones are themselves (PROVED, `rfl`). -/
theorem _root_.ZInQ.Contrib.OneProof.Ms78Final.Eq35InputsMS77MF.toQ_toMF {hℓ : 0 < ℓ}
    {hcd : MilneGlobalDimensionTwo} {hPT : PoitouTateH2Tail} {hNOS : NOSInertiaTwoPower ℓ}
    (I : Ms78Final.Eq35InputsMS77MF W pr hN hℓ hcd hPT hNOS) : (I.toQ I.cE le_rfl).toMF = I :=
  rfl

end Inputs

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
