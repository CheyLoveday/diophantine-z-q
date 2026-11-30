import ZInQKernel.Contrib.OneProof.GaloisSixTermAtK16S
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4

/-! # The canonical six-term witness transported to an equal place set: the structure maps

For `H : EllSixTermHyp hNp U` and `hS : ellS N h U = S'`, the central data `H.C` (over `ellS N h U`) is identified with the
six-term limits over `S'` for any invariant maps over `S'` heterogeneously equal to the witness's (e.g. `H.atS hS`'s,
`atS_invv_heq`, `atS_invR_heq`), compatibly with `C.a`, `C.π`, and with `H.eM` on the global comparison `globalCmpOf`:
`e9AtS_data` (PROVED, by `subst`; over `ellS N h U` all identifications are the identity, and `H.C.Tp`, `H.C.P`,
`H.C.H2p`, `H.C.M`, `H.C.a`, `H.C.π` are the six-term objects and the cone maps by definition).
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.EtaleGaloisComparison

variable {ℓ N : ℕ} {hNp : ZInQ.Manuscript.RC.Even.EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

namespace EllSixTermHyp

variable (H : EllSixTermHyp.{w} (h := h) hNp U)

/-- PROVED: the structure maps over `ellS N h U` (identities). -/
theorem e9AtS_data_base :
    ∃ (eT : H.C.Tp ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysHR 0
          (finiteCohReal_S (ellS N h U) H.invv H.invR)).L)
      (eP : H.C.P ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysQ 0 H.h1'
          (finiteCohReal_S (ellS N h U) H.invv H.invR)).L)
      (_eH : H.C.H2p ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysQ 1 H.h1'
          (finiteCohReal_S (ellS N h U) H.invv H.invR)).L)
      (eM : H.C.M ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysH 1 H.h1').L),
      (∀ t, eP (H.C.a t) = ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).coneAHom 0 H.h1'
          (finiteCohReal_S (ellS N h U) H.invv H.invR)).lim (eT t)) ∧
      (∀ b, eM ((H.C.π b : LinearMap.ker H.C.ρ) : H.C.M) =
          ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).coneBHom 0 1 rfl H.h1'
            (finiteCohReal_S (ellS N h U) H.invv H.invR)).lim (eP b)) ∧
      (∀ (M : ℕ) [NeZero M]
        (bridge : (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat) →
          ↑((katoK16HqU ℚ M 1).obj F) ≃+ F.H 1)
        (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
          (x : ↑((katoK16HqU ℚ M 1).obj F)),
          (bridge F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ M 1).map f)) x) = (Sheaf.H.map f 1) ((bridge F) x))
        (hMk hMk' : k16S M = ellS N h U) (hMe hMe' : ZInQ.Manuscript.RC.Even.MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
        (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2e h2e' : 2 ∈ ellS N h U)
        (hge hge' : ∀ p : ℕ, p.Prime → p ∉ ellS N h U → padicValRat p (ellE ℓ h).Δ = 0)
        (s : ZInQ.Contrib.K16CoeffSheaf.Qb) (hs : s ^ 2 = ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb)) (hs0 : s ≠ 0)
        (hE : EtaleGaloisExactE M) (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1) (y),
        eM (H.eM.symm (globalCmpOf ℓ h M bridge hnat (ellS N h U) hMk hMe W hW h2e hge s hs hs0 hE hB
          H.invv H.invR H.h1' y)) =
          globalCmpOf ℓ h M bridge hnat (ellS N h U) hMk' hMe' W hW h2e' hge' s hs hs0 hE hB H.invv H.invR H.h1' y) :=
  ⟨LinearEquiv.refl ℤ_[2] H.C.Tp, LinearEquiv.refl ℤ_[2] H.C.P, LinearEquiv.refl ℤ_[2] H.C.H2p,
    LinearEquiv.refl ℤ_[2] H.C.M, fun _ => rfl, fun _ => rfl, by intros; rfl⟩

/-- PROVED: **the transported structure maps**, for any six-term data over `S'` heterogeneously equal to the witness's. -/
theorem e9AtS_data {S' : Finset ℕ} (hS : ellS N h U = S')
    (invv : ∀ v : placesS S', Ext.{0} (trivialZDisc (GvS S' v)) ((pullbackDisc (φvS S' v)).obj (μS S')) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S')) ((pullbackDisc (subgroupIncl (HrealS S'))).obj (μS S')) 2 →+ Λ₂)
    (hv : HEq invv H.invv) (hr : HEq invR H.invR) (h1 : (gsDataS S' invv invR).FiniteCohGS) :
    ∃ (eT : H.C.Tp ≃ₗ[ℤ_[2]] ((gsTowerS S' (ellE ℓ h) invv invR).sysHR 0 (finiteCohReal_S S' invv invR)).L)
      (eP : H.C.P ≃ₗ[ℤ_[2]] ((gsTowerS S' (ellE ℓ h) invv invR).sysQ 0 h1 (finiteCohReal_S S' invv invR)).L)
      (_eH : H.C.H2p ≃ₗ[ℤ_[2]] ((gsTowerS S' (ellE ℓ h) invv invR).sysQ 1 h1 (finiteCohReal_S S' invv invR)).L)
      (eM : H.C.M ≃ₗ[ℤ_[2]] ((gsTowerS S' (ellE ℓ h) invv invR).sysH 1 h1).L),
      (∀ t, eP (H.C.a t) = ((gsTowerS S' (ellE ℓ h) invv invR).coneAHom 0 h1
          (finiteCohReal_S S' invv invR)).lim (eT t)) ∧
      (∀ b, eM ((H.C.π b : LinearMap.ker H.C.ρ) : H.C.M) =
          ((gsTowerS S' (ellE ℓ h) invv invR).coneBHom 0 1 rfl h1 (finiteCohReal_S S' invv invR)).lim (eP b)) ∧
      (∀ (M : ℕ) [NeZero M]
        (bridge : (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat) →
          ↑((katoK16HqU ℚ M 1).obj F) ≃+ F.H 1)
        (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat} (f : F ⟶ F')
          (x : ↑((katoK16HqU ℚ M 1).obj F)),
          (bridge F') ((AddCommGrpCat.Hom.hom ((katoK16HqU ℚ M 1).map f)) x) = (Sheaf.H.map f 1) ((bridge F) x))
        (hMk : k16S M = ellS N h U) (hMk' : k16S M = S') (hMe : ZInQ.Manuscript.RC.Even.MilneEC2Prop81C (ellE ℓ h) (ellS N h U)) (hMe' : ZInQ.Manuscript.RC.Even.MilneEC2Prop81C (ellE ℓ h) S')
        (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2e : 2 ∈ ellS N h U) (h2e' : 2 ∈ S')
        (hge : ∀ p : ℕ, p.Prime → p ∉ ellS N h U → padicValRat p (ellE ℓ h).Δ = 0) (hge' : ∀ p : ℕ, p.Prime → p ∉ S' → padicValRat p (ellE ℓ h).Δ = 0)
        (s : ZInQ.Contrib.K16CoeffSheaf.Qb) (hs : s ^ 2 = ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb)) (hs0 : s ≠ 0)
        (hE : EtaleGaloisExactE M) (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1) (y),
        eM (H.eM.symm (globalCmpOf ℓ h M bridge hnat (ellS N h U) hMk hMe W hW h2e hge s hs hs0 hE hB
          H.invv H.invR H.h1' y)) =
          globalCmpOf ℓ h M bridge hnat S' hMk' hMe' W hW h2e' hge' s hs hs0 hE hB invv invR h1 y) := by
  subst hS
  cases hv
  cases hr
  exact H.e9AtS_data_base

theorem atS_invv_heq {S' : Finset ℕ} (hS : ellS N h U = S') : HEq (H.atS hS).invv H.invv := by
  subst hS
  rfl

theorem atS_invR_heq {S' : Finset ℕ} (hS : ellS N h U = S') : HEq (H.atS hS).invR H.invR := by
  subst hS
  rfl

end EllSixTermHyp

end ZInQ.Contrib.GaloisPT
