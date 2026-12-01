import ZInQKernel.Contrib.OneProof.ThetaSide.StageCore
import ZInQKernel.Contrib.OneProof.ThetaSide.Assembly

/-!
# The Hecke eigenvalue of the good rows and the `a_q` of `E_ℓ`

Manuscript, Proposition F.2 (proof, p. 112): "Writing `π` as the Abel–Jacobi map based at
infinity followed by the elliptic quotient gives, for `p ∤ N ℓ₀`,
`∑_{z' a p-neighbor of z} π_{ℓ₀}(z') = a_p(E) π_{ℓ₀}(z)`. Indeed the quotient intertwines `T_p`
with `[a_p(E)]` and `T_p(∞) = (p+1)∞`."

The eigenvalue in that display is `a_p(E)`, the coefficient of `L(E, s)`. In `ThetaLeaves` the
eigenvalue `ap` is a free field, constrained only through `relations`. This file

* defines `aqE ℓ q`, the `q`-th coefficient of Mathlib's `L(E_ℓ, s)` (at a good prime it is
  `q + 1 - #Ẽ_ℓ(𝔽_q)` by the definition of `WeierstrassCurve.localPolynomial`), and proves that it is
  the `q`-th coefficient of the consumer's newform (`consumer_coeff`);
* proves that the Hecke identity of a packet determines its eigenvalue as soon as the generic source
  composite of the packet has infinite order (`heckeIdentity_unique`, `relations_ap_eq`), so that
  in any `ThetaLeaves` the free `ap` equals `a_q(E_ℓ)` at every good prime carrying such a packet on
  which `a_q(E_ℓ)` also satisfies the identity (`ThetaLeaves.ap_eq_aqE`);
* proves the manuscript's displayed relation, on the coarse Hecke divisor, from the packets
  (`relations_manuscriptHecke`);
* states the refined leaves `ThetaLeavesE`, which have no eigenvalue field: their Hecke packets are
  stated at `aqE ℓ`, so the theta side built from them uses the `a_q` of `E_ℓ` by definition
  (`ThetaLeavesE.toFaithful_ap`, `nonempty_oddStagedInstance_of_thetaLeavesE`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.MsThetaCM

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin ThetaBound
open ZInQ.Manuscript.RC.GoodReduction (generic)
open FreeAbelianGroup (of lift)

/-! ## `a_q(E_ℓ)` -/

/-- **`a_q(E_ℓ)`** (definition): the `q`-th Dirichlet coefficient of Mathlib's `L(E_ℓ, s)`. -/
def aqE (ℓ q : ℕ) : ℤ := (Ecurve ℓ).LFunction q

/-- **The consumer's newform has the coefficients `a_n(E_ℓ)`** (PROVED, from the genus
instance's form and the identification `F.eq_form`). -/
theorem consumer_coeff {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W}
    [NeZero (newformLevel (Ecurve ℓ))] (F : ConsumerNewform I) (n : ℕ) (hn : 0 < n) :
    PrintsAnalytic.nfCoeff F.form n = (aqE ℓ n : ℂ) := by
  unfold PrintsAnalytic.nfCoeff aqE
  rw [← F.form.coe_toCuspFormGamma0 F.trivial, F.eq_form]
  exact I.hf n hn

/-! ## The eigenvalue of a packet is determined by its Hecke identity -/

section Unique

variable {R : Type} [CommRing R] [Algebra R ℚ]
  {ell N : ℕ} [Fact ell.Prime] [NeZero N] {K : Type} [Field K] [Algebra (ZMod ell) K]
  [DecidableEq K] {Ebar : WeierstrassCurve (ZMod ell)} {X : PMAdelic.CoarseFibre}
  {E₀ : WeierstrassCurve ℚ} [E₀.IsElliptic] {π : rationalSource N ⟶ ellipticTarget E₀}
  (G : GoodRow R ell N K Ebar X π)

/-- The generic source composite `T.source ≫ πInt` of a packet, on the generic fibre
(definition). -/
abbrev packetSource {q : ℕ} {x : X.Point} (T : G.HeckePacket q x) :=
  (generic R ℚ).map (T.source ≫ G.πInt)

/-- The generic source composite of a packet has infinite order (definition). -/
def PacketInfinite {q : ℕ} {x : X.Point} (T : G.HeckePacket q x) : Prop :=
  ¬ IsOfFinOrder (packetSource G T)

/-- **Uniqueness of the eigenvalue** (PROVED): if the generic source composite of a packet has
infinite order, at most one integer satisfies its Hecke identity. -/
theorem heckeIdentity_unique {q : ℕ} {x : X.Point} (T : G.HeckePacket q x) {a b : ℤ}
    (hinf : ¬ IsOfFinOrder (packetSource G T)) (ha : G.HeckeIdentity T a)
    (hb : G.HeckeIdentity T b) : a = b := by
  unfold GoodRow.HeckeIdentity at ha hb
  exact injective_zpow_iff_not_isOfFinOrder.mpr hinf (ha.symm.trans hb)

/-- **The packets pin the eigenvalue** (PROVED): for Hecke packets with eigenvalues `ap`, any
integer satisfying the Hecke identity of a packet of infinite generic order at `q` is `ap q`. -/
theorem relations_ap_eq {ap : ℕ → ℤ} (H : G.Relations ap) {q : ℕ} (hq : q.Prime)
    (hg : ¬ q ∣ N * ell) {x : X.Point} (hx : x ∈ X.ss)
    (hinf : ¬ IsOfFinOrder (packetSource G (H.hecke q hq hg x hx))) {a : ℤ}
    (ha : G.HeckeIdentity (H.hecke q hq hg x hx) a) : ap q = a :=
  heckeIdentity_unique G _ hinf (H.eigen q hq hg x hx) ha

/-- Two systems of Hecke packets with the same packets have the same eigenvalue at every prime
carrying a packet of infinite generic order (PROVED). -/
theorem relations_ap_eq_of_hecke {ap ap' : ℕ → ℤ} (H : G.Relations ap) (H' : G.Relations ap')
    (hsame : ∀ q hq hg x hx, H.hecke q hq hg x hx = H'.hecke q hq hg x hx)
    {q : ℕ} (hq : q.Prime) (hg : ¬ q ∣ N * ell) {x : X.Point} (hx : x ∈ X.ss)
    (hinf : ¬ IsOfFinOrder (packetSource G (H.hecke q hq hg x hx))) : ap q = ap' q :=
  relations_ap_eq G H hq hg hx hinf (by rw [hsame]; exact H'.eigen q hq hg x hx)

/-- **The manuscript's displayed Hecke relation** on the coarse special fibre, for an eigenvalue
function `a`: for `p ∤ N ℓ₀` and a supersingular `z`, the residue values of the parametrization
summed over the Hecke divisor `T_p z` are `a_p` times the value at `z` (definition). -/
def ManuscriptHecke (a : ℕ → ℤ) : Prop :=
  ∀ q, q.Prime → ¬ q ∣ N * ell → ∀ x ∈ X.ss, lift G.value (X.T q x) = a q • G.value x

/-- **The packets give the manuscript's displayed relation** (PROVED): the neighbours of a
packet enumerate the Hecke divisor, and Néron uniqueness on the chart gives the value relation. -/
theorem relations_manuscriptHecke {ap : ℕ → ℤ} (H : G.Relations ap) :
    ManuscriptHecke G ap := by
  intro q hq hg x hx
  let T := H.hecke q hq hg x hx
  rw [T.divisor_eq, map_sum]
  simp only [FreeAbelianGroup.lift_apply_of]
  exact G.hecke_values T (H.eigen q hq hg x hx)

/-- Two eigenvalue functions satisfying the displayed relation agree modulo the additive order
of the value at every supersingular point (PROVED). -/
theorem manuscriptHecke_sub_smul_eq_zero {a b : ℕ → ℤ} (ha : ManuscriptHecke G a)
    (hb : ManuscriptHecke G b) {q : ℕ} (hq : q.Prime) (hg : ¬ q ∣ N * ell) {x : X.Point}
    (hx : x ∈ X.ss) : (a q - b q) • G.value x = 0 := by
  rw [sub_smul, ← ha q hq hg x hx, ← hb q hq hg x hx, sub_self]

end Unique

/-! ## The free eigenvalue of `ThetaLeaves` is the `a_q` of `E_ℓ` -/

section Leaves

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ} {hℓ : 0 < ℓ}
  {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}

/-- **The tie of `ap` to `a_q(E_ℓ)` in any `ThetaLeaves`** (PROVED): at a good prime `q` of the
stage `i`, if `a_q(E_ℓ)` satisfies the Hecke identity of one packet of `Λ` whose generic source
composite has infinite order, then `Λ.ap q = a_q(E_ℓ)`. -/
theorem ThetaLeaves.ap_eq_aqE (Λ : ThetaLeaves P hM hℓ I s hr sel) (i q : ℕ) (hq : q.Prime)
    (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) {x : (Λ.X i).Point}
    (hx : x ∈ (Λ.X i).ss)
    (hinf : PacketInfinite (Λ.G i) ((Λ.relations i).hecke q hq hg x hx))
    (hE : (Λ.G i).HeckeIdentity ((Λ.relations i).hecke q hq hg x hx) (aqE ℓ q)) :
    Λ.ap q = aqE ℓ q :=
  relations_ap_eq (Λ.G i) (Λ.relations i) hq hg hx hinf hE

/-- The faithful input carries the same eigenvalue (PROVED, `rfl`). -/
theorem ThetaLeaves.toFaithful_ap (Λ : ThetaLeaves P hM hℓ I s hr sel) :
    Λ.toFaithful.ap = Λ.ap := rfl

end Leaves

/-! ## Leaves with the eigenvalue fixed to `a_q(E_ℓ)` -/

/-- **The theta-side leaves with the Hecke eigenvalue of `E_ℓ`**: as `ThetaLeaves`, but with no
eigenvalue field; the Hecke packets of the rows are stated at `a_q(E_ℓ)`, the eigenvalue of the
manuscript's display (Proposition F.2, p. 112). -/
structure ThetaLeavesE (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπ I hr) (scaleQ I hr))
  /-- The Hecke packets of the rows, with the eigenvalue `a_q(E_ℓ)`. -/
  relations : ∀ i, (G i).Relations (aqE ℓ)
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReference I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ) (discAt s) (hmAt I) J O G relations sel i D hD

attribute [instance] ThetaLeavesE.ring ThetaLeavesE.alg

namespace ThetaLeavesE

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ} {hℓ : 0 < ℓ}
  {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
  (Λ : ThetaLeavesE P hM hℓ I s hr sel)

/-- The refined leaves give the theta-side leaves with `ap := a_q(E_ℓ)` (definition). -/
def toThetaLeaves : ThetaLeaves P hM hℓ I s hr sel where
  ap := aqE ℓ
  X := Λ.X
  J := Λ.J
  O := Λ.O
  R := Λ.R
  G := Λ.G
  relations := Λ.relations
  elkik := Λ.elkik
  kills := Λ.kills
  refs := Λ.refs

/-- **Faithfulness guard**: the eigenvalue of the theta side built from the refined leaves is the
`a_q` of `E_ℓ`, by definition (PROVED, `rfl`). -/
theorem toFaithful_ap : Λ.toThetaLeaves.toFaithful.ap = aqE ℓ := rfl

/-- The eigenvalue is the consumer newform's coefficient at every prime (PROVED). -/
theorem toFaithful_ap_coeff (q : ℕ) (hq : q.Prime) :
    ((Λ.toThetaLeaves.toFaithful.ap q : ℤ) : ℂ) =
      PrintsAnalytic.nfCoeff (consumerNewform I hM).form q :=
  (consumer_coeff (consumerNewform I hM) q hq.pos).symm

/-- The stage of the theta side from the refined leaves is the repository's actual stage, by
definition (PROVED, `rfl`). -/
theorem theta_S (i : ℕ) :
    Λ.toThetaLeaves.toFaithful.theta.S i = (actualFamily s (levelPos (ℓ := ℓ))
      (hcopAt s P hM hℓ) (discAt s) (consumerNewform I hM).signs (hmAt I)
      (fun i => adaptComparison (Λ.J i)) (fun i => adaptOperators (Λ.O i))
      (fibreRow I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr) Λ.G
        Λ.relations) i).visibility :=
  rfl

end ThetaLeavesE

open GenusData OddStagedLeaf in
/-- **The odd staged instance of `E_ℓ` from the refined theta-side leaves** (PROVED): as
`nonempty_oddStagedInstance_of_thetaLeaves`, with the Hecke eigenvalue of the theta side equal to
`a_q(E_ℓ)` by definition. -/
theorem nonempty_oddStagedInstance_of_thetaLeavesE (Lv : GenusLeaves)
    (hBFH : PrintsAnalytic.BFHTheorem) (hSerre : SerreThm3)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W)
    {Sunit : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit W.S)
    (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Λ : ThetaLeavesE Lv.P Lv.modularNewform hadm.1
      (leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (leafHr Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSel Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)) :
    Nonempty (OddStagedInstance (boundData
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (StageKummer.level ℓ))) :=
  nonempty_oddStagedInstance_of_thetaLeaves Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase
    hpq hp hq L₀ hL₀ Λ.toThetaLeaves

end ZInQ.Manuscript.RC.MsThetaCM
