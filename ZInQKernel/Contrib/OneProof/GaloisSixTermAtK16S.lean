import ZInQKernel.Contrib.OneProof.GaloisConeTorsionFree

/-! # The canonical six-term witness at any equal place set

The canonical six-term witness `H : EllSixTermHyp hNp U` of `E_ℓ^{(h)}` lives on the place set
`ellS N h U`. For any `S'` with `hS : ellS N h U = S'` (in the application `S' = k16S (ellFamilyM ℓ fam)` and
`hS = famS_eq_k16S …`), `H.atS hS : SixTermAt S' (ellE ℓ h)` packages the witness at `S'`:
* the invariant maps, the Weil family, `FiniteCohGS` / `FiniteCohLocal`, `2 ∈ S'`, every conjunct of the
  joint hypothesis, and `H³` injectivity at the real place, all at `S'`;
* the central data `C` with identifications `eP : C.P ≃ lim_n H⁰(G_{S'}, Q(E[2ⁿ]))`,
  `eH : C.H2p ≃ lim_n H¹(G_{S'}, Q(E[2ⁿ]))`, `eM : C.M ≃ lim_n H¹(G_{S'}, E[2ⁿ])`;
* the facts `s = shaLen`, `i = ℓ(L₂ ⧸ J₂)` at `S'`, `G = Σ_{p ∈ S'}`, `g`, `r₁ ≤ 2`, `p₀ = 0`.
`H.atS hS` is defined by matching `hS` against `rfl`, with the canonical witness's data and facts in the
branch: nothing is re-proved, and no cast appears in the statements at `S'`.
`H.CK hS := C.transportPH eP eH` is the central data whose `P` and `H2p` are DEFINITIONALLY the positive-cone
limits at `S'` (`CK_P`, `CK_H2p`), with all facts.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

/-- **The six-term witness of `E = E_ℓ^{(h)}` on the place set `S'`** (module docstring). -/
structure SixTermAt (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (S' : Finset ℕ) where
  invv : ∀ v : placesS S',
    Ext.{0} (trivialZDisc (GvS S' v)) ((pullbackDisc (φvS S' v)).obj (μS S')) 2 →+ Λ₂
  invR : Ext.{0} (trivialZDisc (HrealS S'))
    ((pullbackDisc (subgroupIncl (HrealS S'))).obj (μS S')) 2 →+ Λ₂
  ep : ∀ n, WeilPairingData S' (ellE ℓ h) n
  h2 : 2 ∈ S'
  h1 : (gsDataS S' invv invR).FiniteCohGS
  hloc : (gsDataS S' invv invR).FiniteCohLocal
  joint : (∀ v, (gsDataS S' invv invR).LocalDualityH2 v) ∧ (gsDataS S' invv invR).PoitouTate410b ∧
    (∀ v, (gsDataS S' invv invR).LocalDualityH1 v) ∧ (gsDataS S' invv invR).LocalDualityH1R ∧
    (gsDataS S' invv invR).PoitouTate410b_one ∧ KummerSelfAnnihilatingPR S' (ellE ℓ h) h2 ep invv invR ∧
    (gsDataS S' invv invR).ShaPairingPerfect
  hH3 : (gsDataS S' invv invR).H3RealInjective
  C : CentralLengthGalois
  eP : C.P ≃ₗ[ℤ_[2]]
    ((gsTowerS S' (ellE ℓ h) invv invR).sysQ 0 h1 (finiteCohReal_S S' invv invR)).L
  eH : C.H2p ≃ₗ[ℤ_[2]]
    ((gsTowerS S' (ellE ℓ h) invv invR).sysQ 1 h1 (finiteCohReal_S S' invv invR)).L
  eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS S' (ellE ℓ h) invv invR).sysH 1 h1).L
  s_eq : C.s = shaLen (Ecurve ℓ) h
  i_eq : C.i = flen (L₂ S' (ellE ℓ h) invv invR hloc h2 ⧸ J₂ S' (ellE ℓ h) invv invR hloc h1 h2)
  G_eq : (C.G : ℤ) = ∑ p ∈ S', (appEBdLocalTorsLen (ellE ℓ h) p : ℤ)
  g_eq : C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2))
  r₁_le : C.r₁ ≤ 2
  p₀_eq_zero : C.p₀ = 0

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

namespace EllSixTermHyp

variable (H : EllSixTermHyp (h := h) hNp U)

/-- **The canonical six-term witness on the place set `S'`**, for `hS : ellS N h U = S'`. -/
def atS {S' : Finset ℕ} (hS : ellS N h U = S') : SixTermAt ℓ h S' :=
  match S', hS with
  | _, rfl =>
    { invv := H.invv
      invR := H.invR
      ep := H.ep
      h2 := two_mem_ellS hNp.ne_zero h U
      h1 := H.h1'
      hloc := H.hloc'
      joint := H.joint
      hH3 := H.hH3 H.invv H.invR
      C := H.C
      eP := LinearEquiv.refl _ _
      eH := LinearEquiv.refl _ _
      eM := H.eM
      s_eq := H.s_eq
      i_eq := H.i_eq
      G_eq := H.G_eq
      g_eq := H.g_eq
      r₁_le := H.r₁_le
      p₀_eq_zero := H.p₀_eq_zero }

/-- At `S' = ellS N h U` with `rfl`, the central data is the canonical `H.C`. -/
theorem atS_rfl_C : (H.atS rfl).C = H.C := rfl

variable {S' : Finset ℕ} (hS : ellS N h U = S')

/-- **The central data at `S'`** with `P`, `H2p` the positive-cone limits at `S'`. -/
def CK : CentralLengthGalois := (H.atS hS).C.transportPH (H.atS hS).eP (H.atS hS).eH

theorem CK_P : (H.CK hS).P = ((gsTowerS S' (ellE ℓ h) (H.atS hS).invv (H.atS hS).invR).sysQ 0
    (H.atS hS).h1 (finiteCohReal_S S' (H.atS hS).invv (H.atS hS).invR)).L := rfl

theorem CK_H2p : (H.CK hS).H2p = ((gsTowerS S' (ellE ℓ h) (H.atS hS).invv (H.atS hS).invR).sysQ 1
    (H.atS hS).h1 (finiteCohReal_S S' (H.atS hS).invv (H.atS hS).invR)).L := rfl

theorem CK_M : (H.CK hS).M = (H.atS hS).C.M := rfl

theorem CK_s : (H.CK hS).s = shaLen (Ecurve ℓ) h := (H.atS hS).s_eq

theorem CK_i : (H.CK hS).i = flen (L₂ S' (ellE ℓ h) (H.atS hS).invv (H.atS hS).invR (H.atS hS).hloc
    (H.atS hS).h2 ⧸ J₂ S' (ellE ℓ h) (H.atS hS).invv (H.atS hS).invR (H.atS hS).hloc (H.atS hS).h1
    (H.atS hS).h2) := (H.atS hS).i_eq

theorem CK_G : ((H.CK hS).G : ℤ) = ∑ p ∈ S', (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) :=
  (H.atS hS).G_eq

theorem CK_g : (H.CK hS).g =
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) :=
  (H.atS hS).g_eq

theorem CK_r₁_le : (H.CK hS).r₁ ≤ 2 := (H.atS hS).r₁_le

theorem CK_p₀ : (H.CK hS).p₀ = 0 := (H.atS hS).p₀_eq_zero

theorem CK_lH2p : (H.CK hS).lH2p = (H.atS hS).C.lH2p := rfl

/-- The transported `a` (for `a₀ = a t₀`). -/
theorem CK_a_apply (t : (H.atS hS).C.Tp) : (H.CK hS).a t = (H.atS hS).eP ((H.atS hS).C.a t) := rfl

/-- The transported `π` (for the lift `b`). -/
theorem CK_π_apply (b : (H.atS hS).C.P) :
    (H.CK hS).π ((H.atS hS).eP b) = (H.atS hS).C.π b :=
  (H.atS hS).C.transportPH_π_apply (H.atS hS).eP (H.atS hS).eH b

end EllSixTermHyp

end ZInQ.Contrib.GaloisPT
