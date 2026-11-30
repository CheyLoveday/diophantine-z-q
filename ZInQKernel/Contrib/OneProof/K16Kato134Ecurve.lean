import ZInQKernel.Contrib.OneProof.K16Kato134TateDyadic

/-! # Kato 13.4 (2) for `E_ℓ(χ)` at the concrete localisation, for an arbitrary character

The forms needed by the (K15) composition at `E_ℓ = Ecurve ℓ`: the curve is `Ecurve ℓ` itself (the
transport along `Ecurve ℓ = W_ℓ` is done once here), the character `χ₀` is arbitrary (with its
unramifiedness outside `Sg` as a hypothesis), `𝐇¹` is the cone's `katoNAH M (Ecurve ℓ) χ hχ 1` and the
localisation is `katoR1LocTate M (Ecurve ℓ) χ hχ hc`. PROVED:

* `katoEcurve_eq_ellWa`: `Ecurve ℓ = W_ℓ`;
* `kato131Setting_twist`: the setting 13.1 for `T₂E(χ)` from the constrained Milne 8.1 for `E` and the
  unramifiedness of `χ` outside `Sg`;
* `kato134ii_of_eq`: (ii) for any `E = W_a`;
* `kato134TwoTate_gen`: 13.4 (2) for `T₂E(χ₀)` (any elliptic `E = W_a`, any `χ₀`) from the node, with the
  setting given and (ii)–(v) discharged;
* **`kato134TwoTate_odd_ecurve`**: 13.4 (2) for `T₂E_ℓ(χ₀)`, `J` on `katoNAH M (Ecurve ℓ) χ₀ hχ₀ 1` at
  the class `katoR1TateEquiv (aug (z 1))`;
* **`kato134TwoTate_dyadic_ecurve`**: 13.4 (2) for `T₂E_ℓ(χ₁)`, `ρ_{χ₁} = ψ · ρ_{χ₀}`, `J` on
  `katoNAH M (Ecurve ℓ) χ₁ hχ₁ 1` at the class `katoR1TateEquiv (Ψ (aug (z 1)))`; the compatibility of
  the local maps with the twist is the C2 lane's `katoR1LocTate_ker_psiTw` (a kernel equality; only
  `⊆` is needed).

With lane (b)'s family, `z = katoZDTwClass Z χo hχo ψ hψ`, `hES` from `katoZDTwClass_normc` (leaf
`KatoNorm812c`), and `aug = katoShapAugEquiv` (`katoShapAugEquiv_apply`: it is `katoShapAugH`).
The localisation map is used only through its kernel.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.K16Kato134IVV ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.CloudB3RC53

theorem katoEcurve_eq_ellWa (ℓ : ℕ) : Ecurve ℓ = ellWa (ℓ : ℚ) := by
  ext <;> simp [Ecurve, ZInQ.Manuscript.curve, ellWa]

/-- **13.1 for `T₂E(χ)`** (PROVED): from the constrained form of Milne 8.1 for `E` and the
unramifiedness of `χ` outside `Sg ⊇ S`, `2 ∈ S`. -/
theorem kato131Setting_twist (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hM : MilneEC2Prop81C E S)
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (Sg : Finset ℕ) (hSg : S ⊆ Sg)
    (hχun : ∀ p : ℕ, p.Prime → p ∉ Sg →
      ∀ P : Ideal (integralClosure ℤ katoGTOmega), P.IsPrime →
        P.comap (algebraMap ℤ (integralClosure ℤ katoGTOmega)) = Ideal.span {(p : ℤ)} →
        ∀ σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega,
          (∀ x : integralClosure ℤ katoGTOmega, ∃ y : integralClosure ℤ katoGTOmega,
            (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ∈ P) → χ σ = 1) :
    Kato131Setting (katoRTTwistRep E χ) Sg where
  free := inferInstance
  finite := finite_ellTate E katoGTOmega
  rank := finrank_ellTate _ _
  cont := katoContinuous_ellTateTwistRep E katoGTOmega _ hχ
  two_mem := hSg h2
  unram := by
    intro p hp hpSg P hP hcomap σ hσ
    have hpS0 : p ∉ S := fun hm => hpSg (hSg hm)
    have hpP : ((p : ℤ) : integralClosure ℤ katoGTOmega) ∈ P := by
      have hm := hcomap.ge (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
      rw [Ideal.mem_comap, eq_intCast] at hm
      exact hm
    have hσ' : ∀ x : integralClosure ℤ katoGTOmega, ∃ y : integralClosure ℤ katoGTOmega,
        (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ∈ P :=
      fun x => ⟨_, rfl, hσ x⟩
    have hU := hM W hW h2 hΔ
    have hρ := ellTateRep_eq_one_of_inertia E σ p hp P hP hpP hσ' (fun n => hU n p hp hpS0)
    have hχ1 := hχun p hp hpSg P hP hcomap σ hσ'
    apply LinearMap.ext
    intro t
    rw [katoRTTwistRep_apply, hχ1, Units.val_one, Int.cast_one, one_smul, hρ]
    rfl

/-- (ii) for `T₂E(χ)` with `E = W_a`. -/
theorem kato134ii_of_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] {a : ℚ} (hE : E = ellWa a)
    (χ : Gal(Qb/ℚ) →* ℤˣ) : Kato134ii (katoRTTwistRep E χ) qbConj := by
  subst hE
  exact kato134ii_ellWa χ

variable (M : ℕ) [NeZero M]

/-- **Kato 13.4 (2) for `T₂E(χ₀)`, any `E = W_a`, any `χ₀`** (PROVED from the node). -/
theorem kato134TwoTate_gen (E : WeierstrassCurve ℚ) [E.IsElliptic] {a : ℚ} (hE : E = ellWa a)
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E) (Sg : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 E) (hNoCM : EllNoCMQbar E)
    (χ₀ : Gal(Qb/ℚ) →* ℤˣ) (hχ₀ : IsOpen (χ₀.ker : Set Gal(Qb/ℚ)))
    (hc₀ : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ₀))
    (hset : Kato131Setting (katoRTTwistRep E χ₀) Sg) (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep E χ₀) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ M D)
    (hnode : Kato134TwoTate M E χ₀ hχ₀ hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep E χ₀) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep E χ₀) hc₀ M (z 1)) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep E χ₀) hc₀ M (katoR1LocTate M E χ₀ hχ₀ hc₀))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoZSHgen (ellTate E Qb) (katoRTTwistRep E χ₀) hc₀ M 1) (z 1)).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) :=
  hnode hset hFr hES hi (kato134ii_of_eq E hE χ₀)
    (kato134iii_of_milne' E Wz hWz χ₀ Sg hset.two_mem hgood hM83 hM94)
    (k134_kato_iv E hS hNoCM χ₀) (k134_kato_v E hS hNoCM χ₀)

/-- **Kato 13.4 (2) for `T₂E_ℓ(χ₀)`, `J` on `katoNAH M (Ecurve ℓ) χ₀ hχ₀ 1`** (PROVED from the node at
`χ₀`). -/
theorem kato134TwoTate_odd_ecurve (ℓ : ℕ) (hℓ : 0 < ℓ) [(Ecurve ℓ).IsElliptic]
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = Ecurve ℓ) (Sg : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (Ecurve ℓ)) (h1 : EllNoCMOpen)
    (χ₀ : Gal(Qb/ℚ) →* ℤˣ) (hχ₀ : IsOpen (χ₀.ker : Set Gal(Qb/ℚ)))
    (hc₀ : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀))
    (hset : Kato131Setting (katoRTTwistRep (Ecurve ℓ) χ₀) Sg) (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (Ecurve ℓ) χ₀) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M D)
    (hnode : Kato134TwoTate M (Ecurve ℓ) χ₀ hχ₀ hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M (z 1))
    (aug : katoZSHgen (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M 1 ≃ₗ[fullIwasawaRing]
      katoNATH M (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ 1) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M (katoR1LocTate M (Ecurve ℓ) χ₀ hχ₀ hc₀))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNAH M (Ecurve ℓ) χ₀ hχ₀ 1)
              (katoR1TateEquiv M (Ecurve ℓ) χ₀ hχ₀ 1 hc₀ (aug (z 1)))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  intro 𝔮 _ h𝔮 h2𝔮
  have key := kato134TwoTate_gen M (Ecurve ℓ) (katoEcurve_eq_ellWa ℓ) Wz hWz Sg hgood hM83 hM94 hS
    (ellNoCM_ecurve h1 hℓ _) χ₀ hχ₀ hc₀ hset tr hFr z hnode hES hi 𝔮 h𝔮 h2𝔮
  rwa [iwasawaJ_aug M aug, iwasawaJ_tateEquiv M (Ecurve ℓ) χ₀ hχ₀ hc₀] at key

/-- **Kato 13.4 (2) for `T₂E_ℓ(χ₁)`, `χ₁ = ψ · χ₀`, `J` on `katoNAH M (Ecurve ℓ) χ₁ hχ₁ 1`** (PROVED
from the node at `χ₀`). -/
theorem kato134TwoTate_dyadic_ecurve (ℓ : ℕ) (hℓ : 0 < ℓ) [(Ecurve ℓ).IsElliptic]
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = Ecurve ℓ) (Sg : Finset ℕ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ Sg → ¬ (p : ℤ) ∣ Wz.Δ)
    (hM83 : MilneEC2Prop83 Wz Sg) (hM94 : ∀ p, MilneEC2Thm94 Wz p)
    (hS : SerreOpenImage2 (Ecurve ℓ)) (h1 : EllNoCMOpen)
    (χ₀ : Gal(Qb/ℚ) →* ℤˣ) (hχ₀ : IsOpen (χ₀.ker : Set Gal(Qb/ℚ)))
    (hc₀ : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀))
    (hset : Kato131Setting (katoRTTwistRep (Ecurve ℓ) χ₀) Sg) (tr : ℕ → ℤ)
    (hFr : KatoFrobPoly (katoRTTwistRep (Ecurve ℓ) χ₀) Sg tr)
    (z : ∀ D : ℕ+, katoZSHgen (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M D)
    (hnode : Kato134TwoTate M (Ecurve ℓ) χ₀ hχ₀ hc₀ Sg tr z)
    (hES : KatoEulerSystemShap (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M Sg tr z)
    (hi : Kato134i (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M (z 1))
    (aug : katoZSHgen (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ M 1 ≃ₗ[fullIwasawaRing]
      katoNATH M (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀) hc₀ 1)
    (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
    (χ₁ : Gal(Qb/ℚ) →* ℤˣ) (hχ₁ : IsOpen (χ₁.ker : Set Gal(Qb/ℚ)))
    (hρ : ∀ σ, katoRTTwistRep (Ecurve ℓ) χ₁ σ =
      (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • katoRTTwistRep (Ecurve ℓ) χ₀ σ)
    (hc₁ : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₁)) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl
            (katoKerLoc (katoRTTwistRep (Ecurve ℓ) χ₁) hc₁ M (katoR1LocTate M (Ecurve ℓ) χ₁ hχ₁ hc₁))) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNAH M (Ecurve ℓ) χ₁ hχ₁ 1)
              (katoR1TateEquiv M (Ecurve ℓ) χ₁ hχ₁ 1 hc₁
                (katoPsiTwH M 1 ψb ψ hψ (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) χ₀)
                  (katoRTTwistRep (Ecurve ℓ) χ₁) hρ hc₀ hc₁ (aug (z 1))))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  intro 𝔮 _ h𝔮 h2𝔮
  have key := kato134Two_psi_transport M ψb ψ hψ (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) χ₀) (katoRTTwistRep (Ecurve ℓ) χ₁) hρ hc₀ hc₁
    (katoR1LocTate M (Ecurve ℓ) χ₀ hχ₀ hc₀) (katoR1LocTate M (Ecurve ℓ) χ₁ hχ₁ hc₁)
    (katoR1LocTate_ker_psiTw (M := M) (E := Ecurve ℓ) (ψb := ψb) (ψ := ψ) (hψ := hψ)
      (χ₀ := χ₀) (χ₁ := χ₁) (hχ₀ := hχ₀) (hχ₁ := hχ₁) (hρ := hρ) (hc₀ := hc₀) (hc₁ := hc₁))
    (z 1) aug
    (kato134TwoTate_gen M (Ecurve ℓ) (katoEcurve_eq_ellWa ℓ) Wz hWz Sg hgood hM83 hM94 hS
      (ellNoCM_ecurve h1 hℓ _) χ₀ hχ₀ hc₀ hset tr hFr z hnode hES hi) 𝔮 h𝔮 h2𝔮
  rwa [iwasawaJ_tateEquiv M (Ecurve ℓ) χ₁ hχ₁ hc₁] at key

end ZInQ.Contrib.K16Kato134
