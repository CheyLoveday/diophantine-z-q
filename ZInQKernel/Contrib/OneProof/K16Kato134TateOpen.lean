import ZInQKernel.Contrib.OneProof.K16Kato134Two
import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-! # Kato 13.4 (2) for `T₂E(χ)` with (iv) and (v) discharged

PROVED: **`kato134Two_tate_open`**, which is `kato134Two_tate` with hypotheses (iv) and (v) replaced
by the printed open-image leaf `SerreOpenImage2 (ellWa a)` (Serre 1972, (4)) and the single OPEN
input `EllNoCMOpen` (transported to `W_a`, `a ≠ 0`, by
`ellNoCM_ellWa`). The remaining hypotheses are the node `Kato134Two` at the concrete localisation,
the Euler system, `KatoFrobPoly`, (i), and the Milne literature nodes.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16Kato134IVV

variable (M : ℕ) [NeZero M]

/-- (iv) for `T₂(W_a)(χ)` from the open-image leaf and `EllNoCMOpen`. -/
theorem kato134iv_ellWa {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) : Kato134iv (katoRTTwistRep (ellWa a) χ) :=
  k134_kato_iv (ellWa a) hS (ellNoCM_ellWa h1 ha) χ

/-- (v) for `T₂(W_a)(χ)` from the open-image leaf and `EllNoCMOpen`. -/
theorem kato134v_ellWa {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) : Kato134v (katoRTTwistRep (ellWa a) χ) :=
  k134_kato_v (ellWa a) hS (ellNoCM_ellWa h1 ha) χ

/-- **Kato 13.4 (2) for `T₂(W_a)(χ)`**, `χ = quadChar s` (PROVED from the node): (iv), (v) from
`SerreOpenImage2` and `EllNoCMOpen`; the setting, (ii), (iii) as in `kato134Two_tate`. -/
theorem kato134Two_tate_open {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0) (Wz : WeierstrassCurve ℤ)
    [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = ellWa a)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellWa a).Δ = 0)
    (hM81 : MilneEC2Prop81C (ellWa a) S) (h : ℤ) (hh : h ≠ 0) (s : katoGTOmega)
    (hs : s ^ 2 = ((h : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (Sg : Finset ℕ)
    (hSg : S ∪ insert 2 h.natAbs.primeFactors ⊆ Sg)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (hc : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)))
    (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (ellWa a) katoGTOmega)
      (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M D)
    {Hloc : Type} [AddCommGroup Hloc] [Module fullIwasawaRing Hloc]
    (loc : katoNATH M (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0))
      hc 2 →ₗ[fullIwasawaRing] Hloc)
    (hnode : Kato134Two (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M Sg tr z loc)
    (hES : KatoEulerSystemShap (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M (z 1))
    (𝔮 : Ideal KatoLam) [𝔮.IsPrime] (h𝔮 : 𝔮.height = 1) (h2𝔮 : (2 : KatoLam) ∉ 𝔮) :
    Module.length (Localization.AtPrime 𝔮)
        (LocalizedModule 𝔮.primeCompl
          (katoKerLoc (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M loc)) ≤
      Module.length (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸
          (iwasawaJ (katoZSHgen (ellTate (ellWa a) katoGTOmega)
            (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M 1) (z 1)).map
            (algebraMap KatoLam (Localization.AtPrime 𝔮))) :=
  kato134Two_tate M Wz hWz S h2 hΔ hM81 h hh s hs hs0 Sg hSg hgood hM83 hM94 hc tr hFr z loc hnode
    hES hi (kato134iv_ellWa ha hS h1 _) (kato134v_ellWa ha hS h1 _) 𝔮 h𝔮 h2𝔮

end ZInQ.Contrib.K16Kato134
