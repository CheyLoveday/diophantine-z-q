import ZInQKernel.Contrib.OneProof.GaloisCentralEllExposed

/-! # The canonical six-term witness of a constituent

`EllSixTermHyp` bundles the hypotheses of `centralLength_ell_corankZero_exposed`. From them the
witness is fixed once, by choice:
* the invariant maps `H.invv`, `H.invR` (`Classical.choose` of the joint hypothesis `hN`; by proof
  irrelevance they depend only on the statement, not on its proof);
* the Poitou–Tate isomorphisms `H.e` (`eOfPerfect`, a definition, natural by `H.he`);
and the central length input is a definition, `H.C := centralLengthE …` at that witness, with
`H.eM : H.C.M ≃ₗ (sysH 1).L` the identity. The facts (`H.s_eq`, `H.i_eq`, `H.G_eq`, `H.g_eq`,
`H.r₁_le`, `H.toInput_s`, `H.finite_L₂J₂`) are theorems about these definitions, so consumers can
refer to the one witness `H.C` (its `P`, `a`, `p₀`, `lH2p`, …) rather than to an arbitrary one.

**Which case.** The invariant maps must be chosen: the joint hypothesis `hN` is existential (NSW
with the canonical `inv_𝔭` satisfies every conjunct, so it is implied). `Classical.choose` is
used ONLY for `invv`, `invR`; everything else is a definition from them: `h1'`, `hloc'` (the same
proofs, read at the witness), the Poitou–Tate isomorphisms `H.e := eOfPerfect` (from the
perfectness conjunct; natural by `shaPairingNatural_of_perfect`), the Kummer conditions, `H.C` and
`H.eM`.

**What depends on the choice.** `gsDataS S invv invR` differs between choices only in its fields
`invv`, `invR`; the groups `G_S`, `G_v`, `G_ℝ`, the tower `E[2ⁿ](K_S)` and all its cohomology do not
involve them. Accordingly the modules of `H.C` — `X₂` (the dual Selmer limit), `X₃`, `Xloc`, `XR`,
`X₅`, `M`, `HR1`, `Tp`, `P`, `H2p` — and the maps among them built from restriction, coinduction
and the cone (`ρ`, `a`, `π`, `f₃`, `j₁`, `j₂`, `j₃`) are the same for every valid choice; the choice
enters only through the duality normalizations: the map `f₂ = θ ∘ σ` (through `e`) and hence the
submodule `X₁ = ker f₂`, and `f₄ = γ` (through `inv_v`, `inv_ℝ`). Hypotheses downstream about
`C.P`, `C.a`, `C.p₀`, `C.lH2p`, `C.M`, … are therefore statements about objects that do not
depend on the choice.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable {ℓ N : ℕ} (hNp : EllPinnedN ℓ N) {h : ℤ} (U : Finset ℕ) [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The joint hypothesis on the invariant maps (as in `centralLength_ell_corankZero_perfect`). -/
abbrev EllJoint (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n)
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂) : Prop :=
  (∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
    (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
    (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
    KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR ∧
    (gsDataS _ invv invR).ShaPairingPerfect

/-- **The hypotheses of the six-term construction for the constituent `E_ℓ^{(h)}`** (those of
`centralLength_ell_corankZero_perfect`). -/
structure EllSixTermHyp where
  hℓ : ℓ ≠ 0
  hh : h ≠ 0
  hU : ∀ p ∈ U, p.Prime
  hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U)
  ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n
  hLvl : WeilLevelCompat _ _ ep
  h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS
  hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal
  hH3 : ∀ invv invR, (gsDataS (ellS N h U) invv invR).H3RealInjective
  hcz : CorankZero (Ecurve ℓ) h
  hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ)
  hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v)
  hLR : MilneADT_I_3_7_real
  hN : ∃ invv invR, EllJoint hNp U ep invv invR

namespace EllSixTermHyp

variable {hNp U} (H : EllSixTermHyp (h := h) hNp U)
include H

/-- The chosen invariant maps at the finite places (the only choice in the construction). -/
def invv : ∀ v : placesS (ellS N h U),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂ :=
  Classical.choose H.hN

/-- The chosen invariant map at the real place. -/
def invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂ :=
  Classical.choose (Classical.choose_spec H.hN)

theorem joint : EllJoint hNp U H.ep H.invv H.invR :=
  Classical.choose_spec (Classical.choose_spec H.hN)

theorem hgood : ∀ p : ℕ, p.Prime → p ∉ ellS N h U → padicValRat p (ellE ℓ h).Δ = 0 :=
  hgood_ell H.hℓ hNp H.hh U

theorem hM3 : ∀ v : placesS (ellS N h U), MilneADT_I_3_3 v.1 :=
  fun v => milneADT_I_3_3_of_printed v.1 (H.hpr ⟨v.1, v.2.2⟩)

theorem hWP : ∀ n, WeilPairing (towerA (ellS N h U) (ellE ℓ h) n) (μS _) :=
  fun n => (H.ep n).weilPairing

theorem h1' : (gsDataS (ellS N h U) H.invv H.invR).FiniteCohGS := H.h1

theorem hloc' : (gsDataS (ellS N h U) H.invv H.invR).FiniteCohLocal := H.hloc

theorem hWc : WeilTowerCompat (ellS N h U) (ellE ℓ h) H.invv H.invR H.ep :=
  weilTowerCompat_of_levelCompat (ellS N h U) (ellE ℓ h) H.invv H.invR H.hM
    (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) H.hgood H.ep H.hLvl

/-- The Kummer local conditions at the chosen witness. -/
abbrev LC : (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).LocalConds :=
  kummerConds (ellS N h U) (ellE ℓ h) H.invv H.invR (two_mem_ellS hNp.ne_zero h U) H.ep H.hWc

/-- **The Poitou–Tate isomorphisms** at the witness: `eOfPerfect`, a definition from the
perfectness conjunct (no further choice). -/
def e : ∀ n, (gsDataS (ellS N h U) H.invv H.invR).Sha 2
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A n) ≃+
    ((gsDataS (ellS N h U) H.invv H.invR).Sha 1
      (dualTwo ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A n)
        ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).hA n).1
        (gsDataS (ellS N h U) H.invv H.invR).μ) →+ Λ₂) :=
  fun n => (gsDataS (ellS N h U) H.invv H.invR).eOfPerfect H.joint.2.2.2.2.2.2
    (H.hH3 H.invv H.invR) H.joint.2.1 (gsDataS_muTwoPrimary _ _ _)
    ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A n)
    ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).hA n)

theorem he : (gsDataS (ellS N h U) H.invv H.invR).ShaPairingNatural
    (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A
    (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).hA
    (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).u H.e :=
  (gsDataS (ellS N h U) H.invv H.invR).shaPairingNatural_of_perfect H.joint.2.2.2.2.2.2
    (H.hH3 H.invv H.invR) H.joint.2.1 (gsDataS_muTwoPrimary _ _ _)
    (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR)

theorem hmatch : SelmerLocalMatch (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) :=
  selmerLocalMatch_ell H.hℓ hNp H.hh U fun p _ => H.hpr p

theorem fin₂ : Finite ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysSd H.h1' (μS_fin _)
    H.LC).L :=
  fin₂_of_match H.hℓ hNp H.hh U H.hM H.ep H.hLvl H.h1 H.hmatch H.hcz H.invv H.invR

/-- **The canonical central length input of the constituent** (at the chosen witness). -/
def C : CentralLengthGalois :=
  centralLengthE (ellS N h U) H.invv H.invR (ellE ℓ h) H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) H.hgood H.hM3 H.hWP H.h1' H.hloc' H.joint.2.1 H.joint.1
    H.e H.he H.LC H.fin₂

/-- **`C.M` is the limit `lim_n H¹(G_S, E[2ⁿ](K_S))`** (the identity). -/
def eM : H.C.M ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysH 1 H.h1').L :=
  LinearEquiv.refl _ _

theorem hSA : KummerSelfAnnihilating (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) H.ep H.invv H.invR :=
  kummerSelfAnnihilating_of_PR (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) H.ep H.invv H.invR H.joint.2.2.2.2.2.1

theorem s_eq : H.C.s = shaLen (Ecurve ℓ) h :=
  kummerShaBridge_of_match H.hℓ hNp H.hh U H.hM H.ep H.hLvl H.h1 H.hmatch H.hcz H.invv H.invR

theorem i_eq : H.C.i = flen (L₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
    J₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' H.h1' (two_mem_ellS hNp.ne_zero h U)) :=
  centralLengthE_i (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' H.h1' (two_mem_ellS hNp.ne_zero h U) H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) H.hgood H.ep H.hWc H.hSA
    (fun v => odd_of_printed v.1 (H.hpr ⟨v.1, v.2.2⟩)) H.hLR H.joint.2.2.2.2.1
    H.joint.2.2.1 H.joint.2.2.2.1 H.e H.he H.hM3 H.hWP H.joint.2.1 H.joint.1 H.fin₂

theorem G_eq : (H.C.G : ℤ) = ∑ p ∈ ellS N h U, (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) :=
  centralLengthE_G_eq_sum_S (ellS N h U) H.invv H.invR (ellE ℓ h) H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) H.hgood H.hM3 H.hWP H.h1' H.hloc' H.joint.2.1 H.joint.1 H.e H.he _
    H.fin₂ H.hTop (prime_of_mem_ellS H.hU)

theorem g_eq : H.C.g =
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) :=
  centralLengthE_g_eq (ellS N h U) H.invv H.invR (ellE ℓ h) H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) H.hgood H.hM3 H.hWP H.h1' H.hloc' H.joint.2.1 H.joint.1 H.e H.he _
    H.fin₂

theorem r₁_le : H.C.r₁ ≤ 2 :=
  centralLengthE_r₁_le (ellS N h U) H.invv H.invR (ellE ℓ h) H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) H.hgood H.hM3 H.hWP H.h1' H.hloc' H.joint.2.1 H.joint.1 H.e H.he _
    H.fin₂

theorem toInput_s (v2u vfree e₂ v2exp : ℤ)
    (wedge : v2u = ((H.C.aₛ : ℤ) + 1 + vfree - H.C.m) + ((H.C.p₀ : ℤ) - H.C.lH2p))
    (expStar : v2exp = vfree + H.C.i + e₂) :
    (H.C.toInput v2u vfree e₂ v2exp wedge expStar).s = shaLen (Ecurve ℓ) h :=
  H.s_eq

theorem finite_L₂J₂ : Finite (L₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
    J₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' H.h1' (two_mem_ellS hNp.ne_zero h U)) := by
  have h2fin : Finite H.C.X₂ := H.fin₂
  have : Finite H.C.X₁ := Finite.of_injective _ H.C.ex₁
  exact @Finite.of_equiv _ _ this (centralLengthE_X1_equiv (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc'
    H.h1' (two_mem_ellS hNp.ne_zero h U) H.hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) H.hgood H.ep H.hWc H.hSA
    (fun v => odd_of_printed v.1 (H.hpr ⟨v.1, v.2.2⟩)) H.hLR H.joint.2.2.2.2.1
    H.joint.2.2.1 H.joint.2.2.2.1 H.e H.he H.hM3 H.hWP H.joint.2.1 H.joint.1 H.fin₂).toEquiv

end EllSixTermHyp

end ZInQ.Contrib.GaloisPT
