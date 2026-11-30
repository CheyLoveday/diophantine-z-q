import ZInQKernel.Contrib.OneProof.K16Kato134TateOpen
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LocTate

/-! # Kato 13.4 (2) at the concrete localisation, for `T₂E(χ)`

The node `Kato134Two` with `loc` fixed to the concrete localisation at `2` on Kato's object built
from `T = T₂E(χ)`: `katoR1LocTate M E χ hχ hc : 𝐇²(T) → 𝐇²_loc(T)` (the C2 lane; levelwise the
restriction to the generic point at `2`, read through the identification of coefficient towers), so
that `𝐇²(T)₀ = Ker(𝐇²(T) → 𝐇²_loc(T))` is a concrete submodule and no consumer can supply a different
map.

* `Kato134TwoTate M E χ hχ hc Sg tr z` (node, a hypothesis): `Kato134Two … (katoR1LocTate …)`;
* **`kato134TwoTate_open`** (PROVED from the node): (2) for `T₂(W_a)(χ)`, `χ = quadChar s`, with
  the setting, (ii), (iii), (iv), (v) discharged (Milne nodes, `SerreOpenImage2`, `EllNoCMOpen`); the
  remaining hypotheses are the node, the Euler system, `KatoFrobPoly` and (i).

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16Kato134IVV ZInQ.Contrib.K16CoeffSheaf

variable (M : ℕ) [NeZero M]

/-- **Kato 13.4 (2) at the concrete localisation** (node): `Kato134Two` with
`loc = katoR1LocTate`. -/
def Kato134TwoTate (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))
    (Sg : Finset ℕ) (tr : ℕ → ℤ) (z : ∀ D : ℕ+, katoZSHgen (ellTate E Qb) (katoRTTwistRep E χ) hc M D) :
    Prop :=
  Kato134Two (katoRTTwistRep E χ) hc M Sg tr z (katoR1LocTate M E χ hχ hc)

/-- **Kato 13.4 (2) for `T₂(W_a)(χ)` at the concrete localisation** (PROVED from the node). -/
theorem kato134TwoTate_open {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0) (Wz : WeierstrassCurve ℤ)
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
    (hnode : Kato134TwoTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M (z 1))
    (𝔮 : Ideal KatoLam) [𝔮.IsPrime] (h𝔮 : 𝔮.height = 1) (h2𝔮 : (2 : KatoLam) ∉ 𝔮) :
    Module.length (Localization.AtPrime 𝔮)
        (LocalizedModule 𝔮.primeCompl
          (katoKerLoc (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M
            (katoR1LocTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc))) ≤
      Module.length (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸
          (iwasawaJ (katoZSHgen (ellTate (ellWa a) katoGTOmega)
            (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc M 1) (z 1)).map
            (algebraMap KatoLam (Localization.AtPrime 𝔮))) :=
  kato134Two_tate_open M ha Wz hWz S h2 hΔ hM81 h hh s hs hs0 Sg hSg hgood hM83 hM94 hS h1 hc tr hFr
    z _ hnode hES hi 𝔮 h𝔮 h2𝔮

end ZInQ.Contrib.K16Kato134
