import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124Two
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwistTr
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81Native
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEulerMinimal
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV210
import ZInQKernel.Contrib.OneProof.K16KatoTwistScope
import ZInQKernel.Contrib.OneProof.K16EllNoCM
import ZInQKernel.Contrib.OneProof.K16EllDet

/-!
# Kato's (12.4.2) at the twisted curves of the families

For a family `fam` and a member `x`, the twisted curve `E' = ellTwCurve ℓ fam x = qtwist (Ecurve ℓ) h`
(`h = fam.h x`, odd and squarefree) has its own newform. Kato's Theorem 12.4 (2) for that newform
(`KatoThm124TwoNF`) gives (12.4.2) at `(T₂E', κ⁻¹ · ρ_{E'})` for `M = ellFamilyM ℓ fam`, through
`kato1242Eta_of_newform`.

PROVED here:
* `eq_twistModel_of_map`, `lFunction_qtwist_good`: the integral models of `E'`, and the coefficients of
  `L(E', s)` at good primes as traces of Frobenius;
* `ellQIrred_of_serre`, **`ellQIrred_qtwist`**: the irreducibility of `ℚ₂ ⊗ T₂E` from the open image, and
  its transfer to a quadratic twist through the twist isomorphism `ellTateQtwistEquiv`;
* `kato1242Eta_twCurve_of`: the (12.4.2) statement at every twisted curve of every family, from the
  statement for newforms and a newform per twist (Milne's Proposition 8.3 for the twist is
  `milneEC2Prop83Tr_twistModel`);
* **`kato1242Eta_twCurve`**: the same with the newform of each twist from BCDT's Theorem A
  (`newform_qtwist_ecurve_of_odd`).

Local instances only.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.Kato124Two

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoDS ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.CloudB3RC53

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic

/-- An integral model with the same reduction to `ℚ` as `twistModel c` is `twistModel c` (PROVED). -/
theorem eq_twistModel_of_map (c : ℤ) (Wz : WeierstrassCurve ℤ)
    (h : Wz.map (Int.castRingHom ℚ) = (twistModel c).map (Int.castRingHom ℚ)) : Wz = twistModel c := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int (Int.castRingHom ℚ)
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h1 h2 h3 h4 h6
  ext
  · exact hinj h1
  · exact hinj h2
  · exact hinj h3
  · exact hinj h4
  · exact hinj h6

/-- **The coefficients of `L(qtwist (Ecurve ℓ) h, s)` at good primes are the traces of Frobenius of
every integral model** (PROVED). -/
theorem lFunction_qtwist_good (ℓ : ℕ) (h : ℤ) :
    ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = qtwist (Ecurve ℓ) (h : ℚ) →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ →
        (qtwist (Ecurve ℓ) (h : ℚ)).LFunction p = ellTraceOfFrob Wz' p := by
  intro Wz' hWz' p hp hΔ
  have hW : Wz' = twistModel ((ℓ : ℤ) * h) :=
    eq_twistModel_of_map _ _ (hWz'.trans (twistModel_map_eq_qtwist ℓ h).symm)
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hΔ
    rw [hW, ExpStar.twistModel_Δ]
    exact Dvd.dvd.mul_right (by norm_num) _
  exact KatoLS.LFunction_prime_eq_trace _ Wz' 1 (by rw [one_smul]; exact hWz'.symm) hp hΔ (Or.inl hp2)

/-- The irreducibility of `ℚ₂ ⊗ T₂E` from the open image (PROVED). -/
theorem ellQIrred_of_serre (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E) (hE : EllNoCMQbar E) : EllQIrred E :=
  katoEllQRep_irred E hS hE

/-- **Irreducibility passes to quadratic twists** (PROVED). The twist isomorphism
`ellTateQtwistEquiv` intertwines `χ_h · ρ_E` with `ρ_{E^h}`; `χ_h` is `±1`, so a `ρ_{E^h}`-stable
subspace pulls back to a `ρ_E`-stable subspace. -/
theorem ellQIrred_qtwist (E : WeierstrassCurve ℚ) [E.IsElliptic] (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0)
    (h : ℚ) (hh : h ≠ 0) [(qtwist E h).IsElliptic] (hE : EllQIrred E) : EllQIrred (qtwist E h) := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((h : katoGTOmega)) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, Rat.cast_eq_zero] at hs
    exact hh hs
  set ι := ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 with hι
  set ιQ : KatoVE E ≃ₗ[ℚ_[2]] KatoVE (qtwist E h) := LinearEquiv.baseChange ℤ_[2] ℚ_[2] _ _ ι with hιQ
  -- the sign `χ_h(σ)` as an element of `ℚ₂`
  have hsq : ∀ σ, ((((quadChar s hs hs0 σ : ℤˣ) : ℤ) : ℚ_[2])) *
      ((((quadChar s hs hs0 σ : ℤˣ) : ℤ) : ℚ_[2])) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (quadChar s hs hs0 σ) with h1 | h1 <;> simp [h1]
  have key : ∀ σ v, ιQ (katoEllQRep E σ v) =
      ((((quadChar s hs hs0 σ : ℤˣ) : ℤ) : ℚ_[2])) • katoEllQRep (qtwist E h) σ (ιQ v) := by
    intro σ v
    induction v using TensorProduct.inductionOn with
    | tmul q t =>
      rw [katoEllQRep_tmul, hιQ, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
        katoEllQRep_tmul, ← ellTateQtwistEquiv_rep E ha₁ ha₃ s hs hs0 σ t, map_zsmul,
        TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ_[2], smul_smul, hsq, one_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  intro W hW
  have hW' : ∀ σ, ∀ v ∈ W.comap ιQ.toLinearMap, katoEllQRep E σ v ∈ W.comap ιQ.toLinearMap := by
    intro σ v hv
    rw [Submodule.mem_comap] at hv ⊢
    rw [LinearEquiv.coe_toLinearMap] at hv ⊢
    rw [key]
    exact W.smul_mem _ (hW σ _ hv)
  rcases hE _ hW' with h0 | h1
  · left
    refine (Submodule.eq_bot_iff W).mpr fun w hw => ?_
    have hmem : ιQ.symm w ∈ W.comap ιQ.toLinearMap := by
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact hw
    rw [h0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    exact hmem
  · right
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    have hmem : ιQ.symm w ∈ W.comap ιQ.toLinearMap := h1 ▸ Submodule.mem_top
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hmem
    exact hmem

/-- **Kato's (12.4.2) at every twisted curve of every family, from a newform per twist** (PROVED):
from Kato's Theorem 12.4 (2) for newforms, the Deligne–Serre lemma, the open image and the absence of
CM for `E_ℓ`, Milne's Proposition 8.3 for `E_ℓ` (transported to each twist by
`milneEC2Prop83Tr_twistModel`), and a newform for each twist whose prime coefficients agree with the
coefficients of its `L`-function outside a finite set (`hNF`). Milne's Proposition 8.1 is
`milneEC2Prop81All_proved`. -/
theorem kato1242Eta_twCurve_of (hK : KatoThm124TwoNF) (hDS : DeligneSerre32) (ℓ : ℕ) [NeZero ℓ]
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hOpen : EllNoCMOpen)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hNF : ∀ h : ℤ, h ≠ 0 → Odd h → Squarefree h →
      ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
        ∃ Sf : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ Sf →
          ZInQ.Manuscript.PoleS12.HRankV1.coeffN f q =
            (((qtwist (Ecurve ℓ) (h : ℚ)).LFunction q : ℤ) : ℂ))
    {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
      (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)) := by
  have hodd : Odd (fam.h x) := fam.odd x
  have hh0 : fam.h x ≠ 0 := by
    rintro h0
    rw [h0] at hodd
    exact Int.not_odd_zero hodd
  have hsq : Squarefree (fam.h x) := fam.sqfree x
  have hEll : (ellTwCurve ℓ fam x).IsElliptic := qtwist_ecurve_isElliptic (NeZero.ne ℓ) hh0
  have hE : EllQIrred (Ecurve ℓ) := ellQIrred_of_serre (Ecurve ℓ) hSerre
    (ellNoCM_ecurve (h1 := hOpen) (ℓ := ℓ) (hℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)) (I := inferInstance))
  have hirr : EllQIrred (ellTwCurve ℓ fam x) :=
    ellQIrred_qtwist (Ecurve ℓ) rfl rfl ((fam.h x : ℤ) : ℚ) (Int.cast_ne_zero.mpr hh0) hE
  have hmap := twistModel_map_eq_qtwist ℓ (fam.h x)
  have : ((twistModel ((ℓ : ℤ) * fam.h x)).map (Int.castRingHom ℚ)).IsElliptic := by
    rw [hmap]
    exact hEll
  obtain ⟨Nf, hNf, f, hχ, Sf, hf⟩ := hNF (fam.h x) hh0 hodd hsq
  exact kato1242Eta_of_newform hK hDS hirr (twistModel ((ℓ : ℤ) * fam.h x)) hmap
    (AssembledV2.ellTwistS ℓ (fam.h x)) (by simp [AssembledV2.ellTwistS])
    (AssembledV2.ellTwistS_good ℓ (fam.h x) hodd) (milneEC2Prop83Tr_twistModel ℓ (fam.h x) hh0 hodd hTr)
    (Milne81Native.milneEC2Prop81All_proved _ _)
    (fun n => (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).LFunction n)
    (lFunction_qtwist_good ℓ (fam.h x)) f hχ Sf hf (ellFamilyM ℓ fam)

/-- **Kato's (12.4.2) at every twisted curve of every family** (PROVED): `kato1242Eta_twCurve_of` with
the newform of each twist from BCDT's Theorem A (`newform_qtwist_ecurve_of_odd`). This is the statement
consumed at `(ellTwCurve ℓ fam x, ellFamilyM ℓ fam)`. -/
theorem kato1242Eta_twCurve (hK : KatoThm124TwoNF)
    (hBCDT : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted) (hDS : DeligneSerre32)
    (ℓ : ℕ) [NeZero ℓ] (hℓodd : Odd (ℓ : ℤ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hOpen : EllNoCMOpen)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) {N : ℕ} :
    ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)) :=
  kato1242Eta_twCurve_of hK hDS ℓ hSerre hOpen hTr fun h hh0 hodd _ =>
    TwistNewform.newform_qtwist_ecurve_of_odd hBCDT ℓ hℓodd h hh0 hodd

end ZInQ.Manuscript.RC.Even.Kato124Two
