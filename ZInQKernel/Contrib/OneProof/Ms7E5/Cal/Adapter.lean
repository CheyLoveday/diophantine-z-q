import ZInQKernel.Contrib.OneProof.Ms7E5.Point.Pin
import ZInQKernel.Contrib.OneProof.Ms7E5.Torsion.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Coordinate
import ZInQKernel.Contrib.OneProof.Ms7E5.Book

/-!
# Lane E5: adapters into MS6's calibration inputs

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141).

MS6's theorem `Ms6Final.restrictedConverseGenuine_of_leavesMS6` reads the calibration through

* the fields `c`, `hc : TwistTorsionUniform ℓ c` and `cal` (per-address inputs
  `Ms6AddressInputs`) of `Ms6Final.EmptyChain.PostLeavesMS6` (the successor of MS3's `hmodC`,
  `Ms3Calibration.PostLeavesMS3.hmodC`), and
* the field `hin` of the (3.5) inputs `Ms3Interface.Eq35InputsAll` (the ring-instance
  calibration).

Adapters here:

* `hc_of_mazur` (PROVED): `c := 4`, `hc` from `Torsion.MazurTorsionPrint` (no other input);
* `PinnedAddressInputs` (data): the per-address inputs together with a Heegner datum of the genus
  side and a `Point.RingClassPin` for it, and the equation `pt.P = pin.P`: the point of the
  point data is the ring-class point (the weak pin "`cal.pt`, `P` free" is closed);
* `PinnedAddressInputs.nP_spec` (PROVED): the coefficient of `pt.P` on the generator has
  `v₂ = j_rc` because `P` is the ring-class point (not only because the field `hj` says so);
* `cal_of_pinned` (PROVED): the field `cal` of `PostLeavesMS6` from pinned inputs;
* `hin_of_genuine` (PROVED): the field `hin` of `Eq35InputsAll` (with `G₀ = 8`) from
  `RingInstance.CalRIInputsM` (genuine `𝒜`, `ℬ` orders; Mazur; Mordell–Weil; the (4.6) coordinate
  valuation from its three central pieces).

Kinds: definitions, PROVED adapters.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Cal

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)

attribute [local instance] Nat.fact_prime_two

/-- **The fields `c`, `hc` of `PostLeavesMS6` from Mazur's theorem**: `c = 4` at every `ℓ > 0`.
Kind: PROVED. -/
theorem hc_of_mazur (hM : Torsion.MazurTorsionPrint) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    TwistTorsionUniform ℓ 4 :=
  Torsion.twistTorsionUniform_of_mazur_pos hM hℓ

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The per-address inputs with the point pinned to the ring-class point** (tex 3895–3986,
2411–2416): the inputs `M`, a Heegner datum `dat` of the genus side (the newform `f`, the period
lattice `Lat` and the constant `κ` of the analytic model; discriminant `D`, conductor `cc`,
`d₁`), a pin of the address's central point data to `dat`'s ring-class point at
`j = j_rc(h_x, k)`, and `M.pt.P = pin.P`. Kind: definition (data). -/
structure PinnedAddressInputs (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg) (hℓ : 0 < ℓ)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1 where
  /-- the per-address inputs of MS6 -/
  M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0
  /-- the newform of the analytic model -/
  f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma0 (CST.newformLevel (Ecurve ℓ)))) 2
  /-- the period lattice of the analytic model -/
  Lat : PeriodPair
  /-- the constant of the analytic model -/
  κ : ℂ
  /-- the discriminant of the datum -/
  D : ℤ
  /-- the conductor of the datum -/
  cc : ℕ
  /-- the character's discriminant -/
  d₁ : ℤ
  /-- the Heegner datum (tex 2404–2416) -/
  dat : GenusOdd.HeegnerDatum (Ecurve ℓ) f Lat κ D cc d₁
  /-- the pin of the central point to the datum's ring-class point, at `j = j_rc(h_x, k)` -/
  pin : letI := dat.field; letI := dat.nf; letI := dat.nz
    Point.RingClassPin (addrG W hℓ x (fam_h_ne_zero hF.1 x)) dat.K cc dat.χ dat.y
      (W.toRCData.jrc (F.h x) W.toRCData.kfin)
  /-- the point of the point data is the ring-class point -/
  hP : M.pt.P = (letI := dat.field; letI := dat.nf; letI := dat.nz; pin.P)

namespace PinnedAddressInputs

variable {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
  {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

/-- **The coefficient of the pinned point**: for the generator of the point data, `P − n gen` is
torsion, `n ≠ 0` and `v₂ n = j_rc(h_x, k)`, derived from the ring-class point (its index in its
native lattice) rather than read off the field `hj`. Kind: PROVED. -/
theorem nP_spec (I : PinnedAddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    ∃ n : ℤ, IsOfFinAddOrder (I.M.pt.P - n • I.M.pt.gen) ∧ n ≠ 0 ∧
      ((padicValInt 2 n : ℕ) : ℤ) = W.toRCData.jrc (F.h x) W.toRCData.kfin := by
  let _ := I.dat.field; let _ := I.dat.nf; let _ := I.dat.nz
  rw [I.hP]
  exact I.pin.exists_nP I.M.pt.hgen

end PinnedAddressInputs

/-- **The field `cal` of `PostLeavesMS6` from pinned inputs** (tex 3987–4141): at every address of
a final family with analytic ranks `(1, 0)`, pinned per-address inputs. Kind: PROVED. -/
theorem cal_of_pinned {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
    {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
    (H : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (PinnedAddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)) :
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :=
  fun Co Ce F hF x h1 h0 => ⟨(H Co Ce F hF x h1 h0).some.M⟩

/-- **The field `hin` of the (3.5) inputs from the ring-instance inputs with the central pieces**
(`G₀ = 8`): at `h ≠ 0`, `RingInstance.CalRIInputsM` (genuine `𝒜`, `ℬ` orders; Mazur;
Mordell–Weil; the coordinate valuation from the three central pieces); at `h = 0`, the tree's
inputs. Kind: PROVED. -/
theorem hin_of_genuine (hℓ : 0 < ℓ) {vL : ℤ} (hM : Torsion.MazurTorsionPrint)
    (hMW : MordellWeilNumberFieldPrint)
    (uOf : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W →
      FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hin : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, ∀ hne : r.h ≠ 0,
      Nonempty (RingInstance.CalRIInputsM W hℓ vL r.h r.k hne (uOf r)))
    (hin0 : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, r.h = 0 →
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r))) :
    ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W,
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL 8 r.h r.k (uOf r)) :=
  RingInstance.hin_of_inputsG hℓ hM hMW uOf (fun r hne => ⟨(hin r hne).some.toG⟩) hin0

end ZInQ.Contrib.OneProof.Ms7E5.Cal
