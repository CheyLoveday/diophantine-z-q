import ZInQKernel.Contrib.OneProof.K16Kato134TwoTate
import ZInQKernel.Contrib.OneProof.K16Kato134Dyadic
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1PsiTw

/-! # Kato 13.4 (2) for `T₂E(χ_x)`, `χ_x = ψ · χ_odd`, at the concrete localisation

PROVED: **`kato134TwoTate_dyadic`**. For `E = W_a`, `χ₀ = quadChar s` (the odd part) and any character
`χ₁` with `ρ_{χ₁} = ψ · ρ_{χ₀}` (`ψ = ψ̄ ∘ χ₁ ∘ q₁`, `ψ̄ : (ℤ/8)ˣ → ℤˣ`; e.g. `χ₋₄`), Kato 13.4 (2)
holds for `T₂E(χ₁)` with `𝐇²₀ = ker katoR1LocTate(χ₁)` and `J = iwasawaJ(𝐇¹(T₂E(χ₁)), Ψ(aug z₁))`,
at every height-one prime `𝔮 ∌ 2` of `Λ`. It combines `kato134TwoTate_open` (13.4 (2) for `χ₀`, from the
node `Kato134TwoTate` at `χ₀`) with `kato134Two_psi_transport`; the compatibility of the concrete local
maps with the twist is the C2 lane's `katoR1LocTate_ker_psiTw` (PROVED there).

Final forms with `J` computed on the cone's `𝐇¹ = katoNAH 1` (PROVED): **`kato134TwoTate_odd_nah`**
(class `katoR1TateEquiv (aug z₁)`) and **`kato134TwoTate_dyadic_nah`** (class
`katoR1TateEquiv (Ψ (aug z₁))`), via `iwasawaJ_aug` and `iwasawaJ_tateEquiv` (`J` is unchanged along a
`Λ`-linear equivalence).

Hypotheses: those of `kato134TwoTate_open` for `χ₀` (node, Euler system, `KatoFrobPoly`, (i), the
Milne nodes, `SerreOpenImage2`, `EllNoCMOpen`), the dyadic data `ψ̄, ψ, hψ, hρ`, and the augmentation
`aug : 𝐇¹(T ⊗ ℤ₂[(ℤ/1)ˣ]) ≃ₗ[Λ] 𝐇¹(T)` (lane (b)'s `katoShapAugEquiv`).

**Use of the localisation map.** The nodes `Kato134Two` / `Kato134TwoTate` and every theorem here use
`loc` ONLY through its kernel `katoKerLoc loc = {x | loc x = 0}` (Kato's `𝐇²(T)₀ =_def
Ker(𝐇²(T) → 𝐇²_loc(T))`, Thm 13.4, p. 226); no image, cokernel or further property of `𝐇²_loc` is
used, and the transport hypothesis is a statement about kernels only.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16Kato134IVV ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.KatoDeltaComponent

variable (M : ℕ) [NeZero M]

/-- **Kato 13.4 (2) for `T₂(W_a)(χ_x)`, `χ_x = ψ · χ_odd`, at the concrete localisation** (PROVED
from the node at `χ_odd`). -/
theorem kato134TwoTate_dyadic {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0) (Wz : WeierstrassCurve ℤ)
    [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = ellWa a)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellWa a).Δ = 0)
    (hM81 : MilneEC2Prop81C (ellWa a) S) (h : ℤ) (hh : h ≠ 0) (s : katoGTOmega)
    (hs : s ^ 2 = ((h : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (Sg : Finset ℕ)
    (hSg : S ∪ insert 2 h.natAbs.primeFactors ⊆ Sg)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (hc₀ : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)))
    (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (ellWa a) katoGTOmega)
      (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M D)
    (hnode : Kato134TwoTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M (z 1))
    (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
    (χ₁ : Gal(Qb/ℚ) →* ℤˣ) (hχ₁ : IsOpen (χ₁.ker : Set Gal(Qb/ℚ)))
    (hρ : ∀ σ, katoRTTwistRep (ellWa a) χ₁ σ =
      (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep (ellWa a) (quadChar s hs hs0) σ)
    (hc₁ : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) χ₁))
    (aug : katoZSHgen (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0))
      hc₀ M 1 ≃ₗ[fullIwasawaRing]
        katoNATH M (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ 1) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep (ellWa a) χ₁) hc₁ M (katoR1LocTate M (ellWa a) χ₁ hχ₁ hc₁))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNATH M (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) χ₁) hc₁ 1)
              (katoPsiTwH M 1 ψb ψ hψ (ellTate (ellWa a) katoGTOmega)
                (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) (katoRTTwistRep (ellWa a) χ₁) hρ hc₀ hc₁
                (aug (z 1)))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  refine kato134Two_psi_transport M ψb ψ hψ (ellTate (ellWa a) katoGTOmega)
    (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) (katoRTTwistRep (ellWa a) χ₁) hρ hc₀ hc₁
    (katoR1LocTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc₀)
    (katoR1LocTate M (ellWa a) χ₁ hχ₁ hc₁) ?_ (z 1) aug ?_
  · exact katoR1LocTate_ker_psiTw (M := M) (E := ellWa a) (ψb := ψb) (ψ := ψ) (hψ := hψ)
      (χ₀ := quadChar s hs hs0) (χ₁ := χ₁) (hχ₀ := isOpen_ker_quadChar s hs hs0) (hχ₁ := hχ₁)
      (hρ := hρ) (hc₀ := hc₀) (hc₁ := hc₁)
  · intro 𝔮 _ h𝔮 h2𝔮
    exact kato134TwoTate_open M ha Wz hWz S h2 hΔ hM81 h hh s hs hs0 Sg hSg hgood hM83 hM94 hS h1 hc₀
      tr hFr z hnode hES hi 𝔮 h𝔮 h2𝔮

/-! ## `J` computed on `katoNAH` (the cone's `𝐇¹`) -/

section NAH

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem katoIdeal_map_refl (I : Ideal KatoLam) : I.map (RingEquiv.refl KatoLam) = I := by
  ext x
  rw [Ideal.mem_map_of_equiv]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- `J` along the augmentation `𝐇¹(T ⊗ ℤ₂[(ℤ/1)ˣ]) ≃ 𝐇¹(T)` (any `Λ`-linear equivalence). -/
theorem iwasawaJ_aug {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)} {hc : KatoContinuous T ρ}
    (aug : katoZSHgen T ρ hc M 1 ≃ₗ[fullIwasawaRing] katoNATH M T ρ hc 1) (z : katoZSHgen T ρ hc M 1) :
    iwasawaJ (R := KatoLam) (katoZSHgen T ρ hc M 1) z =
      iwasawaJ (R := KatoLam) (katoNATH M T ρ hc 1) (aug z) := by
  have h := iwasawaJ_semilinearEquiv (RingEquiv.refl KatoLam)
    (katoLinEquivLam aug : _ ≃ₛₗ[((RingEquiv.refl KatoLam : KatoLam ≃+* KatoLam) :
      KatoLam →+* KatoLam)] _) z
  rw [katoIdeal_map_refl] at h
  exact h.symm

/-- `J` along C2's `katoR1TateEquiv : 𝐇¹(T₂E(χ)) ≃ katoNAH 1`. -/
theorem iwasawaJ_tateEquiv (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))
    (x : katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 1) :
    iwasawaJ (R := KatoLam) (katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 1) x =
      iwasawaJ (R := KatoLam) (katoNAH M E χ hχ 1) (katoR1TateEquiv M E χ hχ 1 hc x) := by
  let eL : katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 1 ≃ₛₗ[((RingEquiv.refl KatoLam :
      KatoLam ≃+* KatoLam) : KatoLam →+* KatoLam)] katoNAH M E χ hχ 1 :=
    { (katoR1TateEquiv M E χ hχ 1 hc).toAddEquiv with
      map_smul' := fun r y => (katoR1TateEquiv M E χ hχ 1 hc).map_smul (katoFullEquiv r) y }
  have h := iwasawaJ_semilinearEquiv (RingEquiv.refl KatoLam) eL x
  rw [katoIdeal_map_refl] at h
  exact h.symm

/-- **13.4 (2) for `T₂(W_a)(χ_odd)` with `J` on `katoNAH 1`** (PROVED): the class is
`katoR1TateEquiv (aug z₁)`. -/
theorem kato134TwoTate_odd_nah {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0) (Wz : WeierstrassCurve ℤ)
    [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = ellWa a)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellWa a).Δ = 0)
    (hM81 : MilneEC2Prop81C (ellWa a) S) (h : ℤ) (hh : h ≠ 0) (s : katoGTOmega)
    (hs : s ^ 2 = ((h : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (Sg : Finset ℕ)
    (hSg : S ∪ insert 2 h.natAbs.primeFactors ⊆ Sg)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (hc₀ : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)))
    (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (ellWa a) katoGTOmega)
      (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M D)
    (hnode : Kato134TwoTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M (z 1))
    (aug : katoZSHgen (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0))
      hc₀ M 1 ≃ₗ[fullIwasawaRing]
        katoNATH M (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ 1) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M
              (katoR1LocTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc₀))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNAH M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) 1)
              (katoR1TateEquiv M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) 1 hc₀
                (aug (z 1)))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  intro 𝔮 _ h𝔮 h2𝔮
  have key := kato134TwoTate_open M ha Wz hWz S h2 hΔ hM81 h hh s hs hs0 Sg hSg hgood hM83 hM94 hS h1
    hc₀ tr hFr z hnode hES hi 𝔮 h𝔮 h2𝔮
  rwa [iwasawaJ_aug M aug, iwasawaJ_tateEquiv M (ellWa a) (quadChar s hs hs0)
    (isOpen_ker_quadChar s hs hs0) hc₀] at key

/-- **13.4 (2) for `T₂(W_a)(χ_x)`, `χ_x = ψ · χ_odd`, with `J` on `katoNAH 1`** (PROVED): the class is
`katoR1TateEquiv (Ψ (aug z₁))`. This is the final form for (K15). -/
theorem kato134TwoTate_dyadic_nah {a : ℚ} [(ellWa a).IsElliptic] (ha : a ≠ 0) (Wz : WeierstrassCurve ℤ)
    [(Wz.map (Int.castRingHom ℚ)).IsElliptic] (hWz : Wz.map (Int.castRingHom ℚ) = ellWa a)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellWa a).Δ = 0)
    (hM81 : MilneEC2Prop81C (ellWa a) S) (h : ℤ) (hh : h ≠ 0) (s : katoGTOmega)
    (hs : s ^ 2 = ((h : ℚ) : katoGTOmega)) (hs0 : s ≠ 0) (Sg : Finset ℕ)
    (hSg : S ∪ insert 2 h.natAbs.primeFactors ⊆ Sg)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (ellWa a)) (h1 : EllNoCMOpen)
    (hc₀ : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)))
    (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (ellWa a) katoGTOmega)
      (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M D)
    (hnode : Kato134TwoTate M (ellWa a) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ M (z 1))
    (aug : katoZSHgen (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0))
      hc₀ M 1 ≃ₗ[fullIwasawaRing]
        katoNATH M (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) hc₀ 1)
    (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
    (χ₁ : Gal(Qb/ℚ) →* ℤˣ) (hχ₁ : IsOpen (χ₁.ker : Set Gal(Qb/ℚ)))
    (hρ : ∀ σ, katoRTTwistRep (ellWa a) χ₁ σ =
      (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep (ellWa a) (quadChar s hs hs0) σ)
    (hc₁ : KatoContinuous (ellTate (ellWa a) katoGTOmega) (katoRTTwistRep (ellWa a) χ₁)) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep (ellWa a) χ₁) hc₁ M (katoR1LocTate M (ellWa a) χ₁ hχ₁ hc₁))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNAH M (ellWa a) χ₁ hχ₁ 1)
              (katoR1TateEquiv M (ellWa a) χ₁ hχ₁ 1 hc₁
                (katoPsiTwH M 1 ψb ψ hψ (ellTate (ellWa a) katoGTOmega)
                  (katoRTTwistRep (ellWa a) (quadChar s hs hs0)) (katoRTTwistRep (ellWa a) χ₁) hρ hc₀ hc₁
                  (aug (z 1))))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  intro 𝔮 _ h𝔮 h2𝔮
  have key := kato134TwoTate_dyadic M ha Wz hWz S h2 hΔ hM81 h hh s hs hs0 Sg hSg hgood hM83 hM94 hS h1
    hc₀ tr hFr z hnode hES hi ψb ψ hψ χ₁ hχ₁ hρ hc₁ aug 𝔮 h𝔮 h2𝔮
  rwa [iwasawaJ_tateEquiv M (ellWa a) χ₁ hχ₁ hc₁] at key

end NAH

end ZInQ.Contrib.K16Kato134
