import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal
import ZInQKernel.Contrib.OneProof.RC.Height.Transfer

/-!
# Milne's identity at free generators does not depend on the pair

Manuscript `diophantine_zq.tex`, the calibration (tex 3987–4141), with Milne, *Arithmetic Duality
Theorems*, proof of I.7.3, (7.3.1).

The field `Ms6Final.EmptyChain.Ms6AddressInputs.hmilne` asks Milne's identity at EVERY pair of free
generators `(gA, gB)` of `𝒜(ℚ) = E^{(h)}(K)` and `ℬ(ℚ) = E^{(h)}(ℚ) × E^{(hk)}(ℚ)`. The identity
reads the pair only through the regulators `ĥ(gA)` and `heightB gB = ĥ(gB.1) + ĥ(gB.2)`, and these
do not depend on the choice of free generators: two free generators differ by a sign up to
torsion, and the canonical height is quadratic and blind to torsion. Hence the field is
equivalent to the identity at any one pair of free generators. Here:

* `IsFreeGenerator.exists_sq_eq_one` (PROVED): for free generators `g`, `g'`, `g' - n • g` is
  torsion for some `n` with `n ^ 2 = 1`;
* `canonicalHeight_eq_of_isFreeGenerator`, `heightB_eq_of_isFreeGenerator` (PROVED): the
  regulators agree at any two free generators;
* `forall_isFreeGenerator_iff` (PROVED): a property of the two regulators holds at every pair of
  free generators if and only if it holds at one pair;
* **`ms6Milne_forall_iff_pair`** (PROVED): the statement of `Ms6AddressInputs.hmilne` is equivalent
  to Milne's identity at one pair of free generators;
* `Ms6AddressInputs.milne_at_pair` (PROVED): the field read at one pair of free generators.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open ZInQ.Manuscript.RC.Height (IsFreeGenerator heightB)

section Generic

/-- **Two free generators differ by a sign up to torsion** (PROVED): if `g`, `g'` are free
generators, then `g' - n • g` is torsion for some `n` with `n ^ 2 = 1`. -/
theorem IsFreeGenerator.exists_sq_eq_one {G : Type*} [AddCommGroup G] {g g' : G}
    (hg : IsFreeGenerator g) (hg' : IsFreeGenerator g') :
    ∃ n : ℤ, n ^ 2 = 1 ∧ IsOfFinAddOrder (g' - n • g) := by
  obtain ⟨hg0, hgen⟩ := hg
  obtain ⟨-, hgen'⟩ := hg'
  obtain ⟨n, hn⟩ := hgen g'
  obtain ⟨m, hm⟩ := hgen' g
  refine ⟨n, ?_, hn⟩
  have h1 : IsOfFinAddOrder ((1 - m * n) • g) := by
    have e : (1 - m * n) • g = (g - m • g') + m • (g' - n • g) := by
      rw [sub_smul, one_smul, mul_smul, smul_sub]
      abel
    rw [e]
    exact hm.add hn.zsmul
  have hmn : m * n = 1 := by
    by_contra hne
    apply hg0
    obtain ⟨j, hj0, hj⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp h1
    refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨j * (1 - m * n), mul_ne_zero hj0 (sub_ne_zero.mpr (Ne.symm hne)), ?_⟩
    rw [mul_smul]
    exact hj
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

/-- **The canonical height agrees at any two free generators** (PROVED): `ĥ(±g + t) = ĥ(g)` for
torsion `t` (`ZInQ.Manuscript.RC.Height.canonicalHeight_add_of_isOfFinAddOrder`,
`WeierstrassCurve.Affine.Point.canonicalHeight_zsmul`). -/
theorem canonicalHeight_eq_of_isFreeGenerator {F : Type*} [Field F]
    [Height.AdmissibleAbsValues F] [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    {g g' : W.toAffine.Point} (hg : IsFreeGenerator g) (hg' : IsFreeGenerator g') :
    g'.canonicalHeight = g.canonicalHeight := by
  obtain ⟨n, hn, ht⟩ := IsFreeGenerator.exists_sq_eq_one hg hg'
  have e : g' = n • g + (g' - n • g) := by abel
  rw [e, ZInQ.Manuscript.RC.Height.canonicalHeight_add_of_isOfFinAddOrder _ ht,
    WeierstrassCurve.Affine.Point.canonicalHeight_zsmul]
  have hn' : ((n : ℝ)) ^ 2 = 1 := by exact_mod_cast hn
  rw [hn', one_mul]

/-- **`heightB` agrees at any two free generators of `ℬ(ℚ)`** (PROVED): componentwise, as
`canonicalHeight_eq_of_isFreeGenerator`, with the torsion of the product read on its factors. -/
theorem heightB_eq_of_isFreeGenerator {E : WeierstrassCurve ℚ} {h k : ℚ}
    [(ZInQ.Contrib.CloudB3RC53.qtwist E h).IsElliptic]
    [(ZInQ.Contrib.CloudB3RC53.qtwist E (h * k)).IsElliptic]
    {g g' : ((ZInQ.Contrib.CloudB3RC53.qtwist E h).baseChange ℚ).toAffine.Point ×
      ((ZInQ.Contrib.CloudB3RC53.qtwist E (h * k)).baseChange ℚ).toAffine.Point}
    (hg : IsFreeGenerator g) (hg' : IsFreeGenerator g') :
    heightB E h k g' = heightB E h k g := by
  obtain ⟨n, hn, ht⟩ := IsFreeGenerator.exists_sq_eq_one hg hg'
  have e1 : g'.1 = n • g.1 + (g' - n • g).1 := by
    rw [Prod.fst_sub, Prod.smul_fst]
    abel
  have e2 : g'.2 = n • g.2 + (g' - n • g).2 := by
    rw [Prod.snd_sub, Prod.smul_snd]
    abel
  have hn' : ((n : ℝ)) ^ 2 = 1 := by exact_mod_cast hn
  rw [ZInQ.Manuscript.RC.Height.heightB.eq_1, ZInQ.Manuscript.RC.Height.heightB.eq_1, e1, e2,
    ZInQ.Manuscript.RC.Height.canonicalHeight_add_of_isOfFinAddOrder _ ht.fst,
    ZInQ.Manuscript.RC.Height.canonicalHeight_add_of_isOfFinAddOrder _ ht.snd,
    WeierstrassCurve.Affine.Point.canonicalHeight_zsmul,
    WeierstrassCurve.Affine.Point.canonicalHeight_zsmul, hn', one_mul, one_mul]

/-- **At free generators, every pair is one pair** (PROVED): if the regulators `rA`, `rB` agree at
any two free generators, a property of the two regulators holds at every pair of free generators
if and only if it holds at one pair of free generators. -/
theorem forall_isFreeGenerator_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (rA : A → ℝ) (rB : B → ℝ)
    (hA : ∀ g g' : A, IsFreeGenerator g → IsFreeGenerator g' → rA g' = rA g)
    (hB : ∀ g g' : B, IsFreeGenerator g → IsFreeGenerator g' → rB g' = rB g)
    (P : ℝ → ℝ → Prop) {gA₀ : A} {gB₀ : B} (hA₀ : IsFreeGenerator gA₀)
    (hB₀ : IsFreeGenerator gB₀) :
    (∀ gA gB, IsFreeGenerator gA → IsFreeGenerator gB → P (rA gA) (rB gB)) ↔
      P (rA gA₀) (rB gB₀) :=
  ⟨fun h => h gA₀ gB₀ hA₀ hB₀, fun h gA gB hgA hgB => by
    rw [hA gA₀ gA hA₀ hgA, hB gB₀ gB hB₀ hgB]
    exact h⟩

end Generic

section Address

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

/-- **The statement of `Ms6AddressInputs.hmilne` is Milne's identity at one pair of free
generators** (PROVED): at the address data `(ℓ, h, k)` and the orders `shaA`, `tA`, the
pullback `aPull` and the real orders `gam`, `kap`, Milne's identity at every pair of free
generators of `E^{(h)}(K)`, `K = ℚ(√k)`, and of `E^{(h)}(ℚ) × E^{(hk)}(ℚ)` is equivalent to the
identity at any one such pair (`forall_isFreeGenerator_iff` with
`canonicalHeight_eq_of_isFreeGenerator`, `heightB_eq_of_isFreeGenerator`). -/
theorem ms6Milne_forall_iff_pair {ℓ : ℕ} {h k : ℤ} [(qtwist (Ecurve ℓ) (h : ℚ)).IsElliptic]
    [(qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).IsElliptic]
    (shaA tA : ℕ) (aPull : ℤ) (gam kap : ℕ)
    {gA₀ : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange (QuadraticField k)).toAffine.Point}
    {gB₀ : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point}
    (hA₀ : IsFreeGenerator gA₀) (hB₀ : IsFreeGenerator gB₀) :
    (∀ (gA : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange (QuadraticField k)).toAffine.Point)
      (gB : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange ℚ).toAffine.Point ×
        ((qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point),
      IsFreeGenerator gA → IsFreeGenerator gB →
      Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ h k) tA tA
        (Ms3Calibration.tB ℓ h k) (Ms3Calibration.tB ℓ h k)
        (∏ p ∈ k.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
        (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p)
        gA.canonicalHeight
        (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (h : ℚ) (k : ℚ) gB) 1
        ((rhoG aPull gam kap : ℚ) : ℝ)) ↔
      Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ h k) tA tA
        (Ms3Calibration.tB ℓ h k) (Ms3Calibration.tB ℓ h k)
        (∏ p ∈ k.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
        (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p)
        gA₀.canonicalHeight
        (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (h : ℚ) (k : ℚ) gB₀) 1
        ((rhoG aPull gam kap : ℚ) : ℝ) :=
  forall_isFreeGenerator_iff (fun gA => gA.canonicalHeight)
    (fun gB => ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (h : ℚ) (k : ℚ) gB)
    (fun _ _ hg hg' => canonicalHeight_eq_of_isFreeGenerator hg hg')
    (fun _ _ hg hg' => heightB_eq_of_isFreeGenerator hg hg')
    (fun RA RB => Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ h k) tA tA
      (Ms3Calibration.tB ℓ h k) (Ms3Calibration.tB ℓ h k)
      (∏ p ∈ k.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) RA RB 1
      ((rhoG aPull gam kap : ℚ) : ℝ)) hA₀ hB₀

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
  {Pr : Prints} {hK1 : KummerCorankOneGlue}
  {hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

/-- **The field `hmilne` read at one pair of free generators** (PROVED): the forward direction of
`ms6Milne_forall_iff_pair` at the field `Ms6AddressInputs.hmilne`; its type is the left side of
that equivalence at the address data. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.Ms6AddressInputs.milne_at_pair
    (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
    [(qtwist (Ecurve ℓ) (F.h x : ℚ)).IsElliptic]
    [(qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).IsElliptic]
    {gA₀ : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
      (QuadraticField W.toRCData.kfin)).toAffine.Point}
    {gB₀ : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).baseChange ℚ).toAffine.Point}
    (hA₀ : IsFreeGenerator gA₀) (hB₀ : IsFreeGenerator gB₀) :
    Central.MilneIsogenyInvariance M.shaA (Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin) M.tA
      M.tA (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin)
      (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ (F.h x : ℚ) p)
      gA₀.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (F.h x : ℚ) (W.toRCData.kfin : ℚ) gB₀) 1
      ((rhoG M.aPull M.gam M.kap : ℚ) : ℝ) :=
  (ms6Milne_forall_iff_pair M.shaA M.tA M.aPull M.gam M.kap hA₀ hB₀).mp M.hmilne

end Address

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
