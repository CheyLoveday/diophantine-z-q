import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpAnnCert
import ZInQKernel.Contrib.OneProof.K16KatoSpTw

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the certificate on the native node

The node of design (B) is `katoNativeNode Zl fac zl := (Zl.withNativeSpTw fac).toZetaDataWith zl`:
lane (b)'s native node `Zl` with the native twisted specializations at the selected factorizations
`fac` (lane (b)'s constructor), and the per-coordinate localizations `zl` (an existential binder,
read as Kato's per-coordinate local classes) tied to the native tower by `KatoZlocNativeCompat Zl zl`.
On it the shared link is a THEOREM (lane (b)'s `katoSpTw_link_native` with
`katoTwistLinkOf_of_unit`), so the printed bundle reduces to its link-free part
`KatoYPrintedCharsDyNL`. All PROVED:

* `KatoYPrintedCharsDyNL` (the 13 fields of `KatoYPrintedCharsDy` other than `link`, verbatim, same
  parameters), `KatoYPrintedCharsDyNL.toFull`, `KatoYPrintedCharsDy.toNL`;
* `katoNativeNode_spTw`: the constructor equation at `fac χ = some F`;
* `katoNativeNode_linkF`, `katoNativeNode_link`: the shared link at the native node (at any selected
  factorization, and at the read-site form), from `KatoExpStarEquivariant Zl`,
  `KatoZlocNativeCompat Zl zl`, `finrank S(f) = 1`, `f₀ ≠ 0` and the `fac` equation;
* `katoNativeNode_semilinear`: the native specialization at any selected factorization is
  semilinear along `katoEvNat ψm ζ` (`ψm(−1) = −1`, `ψm(5) = 1`): the dyadic signs cancel;
* `katoNativeNode_bundle`: the full printed bundle `KatoYPrintedCharsDy` at every character with a
  selected factorization of the read-site form;
* **`katoSpAnn_certificate_native`**: `KatoSpAnn` at every class `katoZDDyNat … ψ̄ χ …` of the native
  node, from `KatoExpStarEquivariant Zl`, `KatoZlocNativeCompat Zl zl`, `finrank S(f) = 1`, `f₀ ≠ 0`,
  the `fac` equations at the two companions and the link-free printed inputs there.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.IwasawaLimit

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-! ## The link-free printed inputs -/

/-- **The printed inputs of `KatoYPrintedCharsDy` other than the shared link** (the 13 fields of
`KatoYPrintedCharsDy` except `link`, verbatim, with the same parameters: PRINTED statements on the
node's data and conjuncts of the cited setting). -/
structure KatoYPrintedCharsDyNL (Z : KatoZetaData W M)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ) (Y : katoNAH M E' χ hχ 1)
    (sp : katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : ZD.KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : ZD.KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The admissibility of `c, d_s` (part of the cited existential). -/
  hcd_disj : Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoSpecS W D)
  hcd_six : Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1
  hd_N : Int.gcd (Z.ds : ℤ) W.N = 1
  hc_one : (Z.c : ℤ) ≡ 1 [ZMOD W.N]
  hd_one : (Z.ds : ℤ) ≡ 1 [ZMOD W.N]
  hc_gt : 1 < |(Z.c : ℤ)|
  hd_gt : 1 < |(Z.ds : ℤ)|
  /-- The choice of `ξ` (Kato 13.6–13.7; tex 6923–6929). -/
  xi : ∀ ε : ℂ, ε ^ 2 = 1 → ZD.pmPart Z ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) ≠ 0
  /-- The newform setting. -/
  hN : W.N ≠ 0
  /-- The odd part of the conductor. -/
  hD : Odd (D : ℕ)

/-- **The full bundle from the link-free inputs and the link** (PROVED). -/
theorem KatoYPrintedCharsDyNL.toFull {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ} {Y : katoNAH M E' χ hχ 1}
    {sp : katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedCharsDyNL Z χ hχ D ψ ψ₂ Y sp)
    (hlink : ∀ ζ : katoOddChar,
      ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevelDy D ζ : ℕ) ℚ),
        katoTwistLinkOf Z (katoChrLevelDy D ζ : ℕ)
          (zlocXiZD Z (katoChrLevelDy D ζ : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))
          katoQbarToF (katoChiKDy D ψ ψ₂ ζ) g (sp ζ Y)) :
    KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp where
  h97 := h.h97
  h66 := h.h66
  h135 := h.h135
  link := hlink
  hcd_disj := h.hcd_disj
  hcd_six := h.hcd_six
  hd_N := h.hd_N
  hc_one := h.hc_one
  hd_one := h.hd_one
  hc_gt := h.hc_gt
  hd_gt := h.hd_gt
  xi := h.xi
  hN := h.hN
  hD := h.hD

/-- **The link-free part of a full bundle** (PROVED). -/
theorem KatoYPrintedCharsDy.toNL {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ} {Y : katoNAH M E' χ hχ 1}
    {sp : katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp) : KatoYPrintedCharsDyNL Z χ hχ D ψ ψ₂ Y sp where
  h97 := h.h97
  h66 := h.h66
  h135 := h.h135
  hcd_disj := h.hcd_disj
  hcd_six := h.hcd_six
  hd_N := h.hd_N
  hc_one := h.hc_one
  hd_one := h.hd_one
  hc_gt := h.hc_gt
  hd_gt := h.hd_gt
  xi := h.xi
  hN := h.hN
  hD := h.hD

/-! ## The native node -/

/-- **The node of design (B)**: lane (b)'s native twisted specializations at the factorizations
`fac`, with the per-coordinate localizations `zl`. -/
abbrev katoNativeNode (Zl : KatoZetaDataLoc W M Pd)
    (fac : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ),
      IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) → Option (KatoChiFac χ))
    (zl : Zl.ZlocCoord) : KatoZetaData W M :=
  (Zl.withNativeSpTw fac).toZetaDataWith zl

variable (Zl : KatoZetaDataLoc W M Pd)
  (fac : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ),
    IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) → Option (KatoChiFac χ))
  (zl : Zl.ZlocCoord)

/-- **The constructor equation** at `fac χ hχ = some F` (PROVED). -/
theorem katoNativeNode_spTw {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) {F : KatoChiFac χ}
    (hF : fac χ hχ = some F) (ζ : katoOddChar) (y : katoNAH M E' χ hχ 1) :
    (katoNativeNode Zl fac zl).spTw χ hχ ζ y =
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
        (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y) := by
  exact DFunLike.congr_fun (KatoZetaDataLoc.withNativeSpTw_spTw Zl fac hχ hF ζ) y

/-- **The shared link at the native node, as a theorem, at any selected factorization** (PROVED
from lane (b)'s `katoSpTw_link_native`, `u = φ(D) ≠ 0`, and `katoTwistLinkOf_of_unit`). -/
theorem katoNativeNode_linkF (hE : KatoExpStarEquivariant Zl) (hzl : KatoZlocNativeCompat Zl zl)
    (hr : Module.finrank ℚ Zl.Sf = 1) (hf : Zl.f₀ ≠ 0) {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) {F : KatoChiFac χ}
    (hF : fac χ hχ = some F) (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hψ : ∀ σ, χo σ = F.ψ (katoCycD F.D σ)) (hfac : ∀ σ, χ σ = χo σ * katoDyChar F.ψ₂ σ)
    (ζ : katoOddChar) :
    ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevelDy F.D ζ : ℕ) ℚ),
      katoTwistLinkOf (katoNativeNode Zl fac zl) (katoChrLevelDy F.D ζ : ℕ)
        (zlocXiZD (katoNativeNode Zl fac zl) (katoChrLevelDy F.D ζ : ℕ)
          ((katoNativeNode Zl fac zl).c : ℤ) ((katoNativeNode Zl fac zl).ds : ℤ) (katoSpecS W F.D))
        katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ) g
        ((katoNativeNode Zl fac zl).spTw χ hχ ζ
          (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo F.ψ₂ χ hχ hfac F.D F.ψ hψ)) := by
  obtain ⟨u, hu, heq⟩ := katoSpTw_link_native Zl zl hχ χo hχo F hψ hfac ζ hE hzl
  refine katoTwistLinkOf_of_unit (katoNativeNode Zl fac zl) _ _ katoQbarToF _ hr hf u _ hu ?_
  rw [katoNativeNode_spTw Zl fac zl hχ hF ζ]
  exact heq

/-- **The native specialization is semilinear along `katoEvNat ψm ζ`, at any selected factorization**
(PROVED): for every `ψm` with `ψm(−1) = −1`, `ψm(5) = 1` (on `(ℤ/8)ˣ` these force `ψm = χ₋₄`). The
dyadic sign `ψ₂(γ mod 8)` of lane (b)'s `katoSpVec_smul` cancels against the `ψ₂`-factor of
`χK(crt γ)` (`katoRhoSp_eq`), so the character is `ρ_w⁻¹` whatever `F`. -/
theorem katoNativeNode_semilinear (hE : KatoExpStarEquivariant Zl) (ψm : FullGroup 1 →* ℤˣ)
    (hψm : ψm (-1) = -1) (h5 : ψm (fullFive 1) = 1) {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) {F : KatoChiFac χ}
    (hF : fac χ hχ = some F) (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χ hχ 1) :
    (katoNativeNode Zl fac zl).spTw χ hχ ζ (l • m) =
      katoEvNat ψm ζ l • (katoNativeNode Zl fac zl).spTw χ hχ ζ m := by
  rw [katoNativeNode_spTw Zl fac zl hχ hF, katoNativeNode_spTw Zl fac zl hχ hF]
  exact katoTwScalar_semilinear_nat Zl.Sf Zl.f₀ F.D F.ψ F.ψ₂ ζ ψm hψm h5 (fun _ _ => rfl)
    (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _))
    (katoCrtUnit F.D F.hodd (katoOddCharLevel ζ + 1))
    (fun γ => katoCrtUnit_two F.D F.hodd (katoOddCharLevel ζ + 1) γ)
    (fun γ => katoCrtUnit_odd F.D F.hodd (katoOddCharLevel ζ + 1) γ)
    (fun s y => katoSpVec_smul Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) hE s y) l m

/-- **The shared link at the native node, as a theorem** (PROVED from lane (b)'s
`katoSpTw_link_native`, `u = φ(D) ≠ 0`, and `katoTwistLinkOf_of_unit`). -/
theorem katoNativeNode_link (hE : KatoExpStarEquivariant Zl) (hzl : KatoZlocNativeCompat Zl zl)
    (hr : Module.finrank ℚ Zl.Sf = 1) (hf : Zl.f₀ ≠ 0)
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    {d : ℕ+} (hodd : Odd (d : ℕ)) (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ)
    (hfacF : ∀ σ, χ σ = ψ (katoCycD d σ) * katoDyChar ψb σ)
    (hF : fac χ hχ = some ⟨d, hodd, ψ, ψb, hfacF⟩) (ζ : katoOddChar) :
    ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevelDy d ζ : ℕ) ℚ),
      katoTwistLinkOf (katoNativeNode Zl fac zl) (katoChrLevelDy d ζ : ℕ)
        (zlocXiZD (katoNativeNode Zl fac zl) (katoChrLevelDy d ζ : ℕ)
          ((katoNativeNode Zl fac zl).c : ℤ) ((katoNativeNode Zl fac zl).ds : ℤ) (katoSpecS W d))
        katoQbarToF (katoChiKDy d ψ ψb ζ) g
        ((katoNativeNode Zl fac zl).spTw χ hχ ζ
          (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψb χ hχ hfac d ψ hψ)) :=
  katoNativeNode_linkF Zl fac zl hE hzl hr hf hχ hF χo hχo hψ hfac ζ

/-- **The full printed bundle at the native node** (PROVED): the link-free inputs and the link
theorem, at every character with a selected factorization of the read-site form. -/
theorem katoNativeNode_bundle (hE : KatoExpStarEquivariant Zl) (hzl : KatoZlocNativeCompat Zl zl)
    (hr : Module.finrank ℚ Zl.Sf = 1) (hf : Zl.f₀ ≠ 0)
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    {d : ℕ+} (hodd : Odd (d : ℕ)) (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ)
    (hfacF : ∀ σ, χ σ = ψ (katoCycD d σ) * katoDyChar ψb σ)
    (hF : fac χ hχ = some ⟨d, hodd, ψ, ψb, hfacF⟩)
    (hNL : KatoYPrintedCharsDyNL (katoNativeNode Zl fac zl) χ hχ d ψ ψb
      (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψb χ hχ hfac d ψ hψ)
      ((katoNativeNode Zl fac zl).spTw χ hχ)) :
    KatoYPrintedCharsDy (katoNativeNode Zl fac zl) χ hχ d ψ ψb
      (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψb χ hχ hfac d ψ hψ)
      ((katoNativeNode Zl fac zl).spTw χ hχ) :=
  hNL.toFull (katoNativeNode_link Zl fac zl hE hzl hr hf χo hχo hodd ψ hψ ψb χ hχ hfac hfacF hF)

/-- **The `KatoSpAnn` certificate on the native node** (PROVED). Inputs, and nothing else:
`KatoExpStarEquivariant Zl` (the named residual), `KatoZlocNativeCompat Zl zl` (the node reading at
level `n`), `finrank S(f) = 1` and `f₀ ≠ 0`, the `fac` equations at the two companions (integration's
`chiFacP_*`), and the link-free printed inputs `KatoYPrintedCharsDyNL` at the companions (the link is
a theorem). Conclusion:
`KatoSpAnn` at `katoZDDyNat … ψ̄ χ …` for every `ψ̄`, `χ`. -/
theorem katoSpAnn_certificate_native (hE : KatoExpStarEquivariant Zl)
    (hzl : KatoZlocNativeCompat Zl zl) (hr : Module.finrank ℚ Zl.Sf = 1) (hf : Zl.f₀ ≠ 0)
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    {d : ℕ+} (hodd : Odd (d : ℕ)) (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (hfacFp : ∀ σ, χp σ = ψ (katoCycD d σ) * katoDyChar ψbp σ)
    (hFp : fac χp hχp = some ⟨d, hodd, ψ, ψbp, hfacFp⟩)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hfacFm : ∀ σ, χm σ = ψ (katoCycD d σ) * katoDyChar ψbm σ)
    (hFm : fac χm hχm = some ⟨d, hodd, ψ, ψbm, hfacFm⟩)
    (hNLp : KatoYPrintedCharsDyNL (katoNativeNode Zl fac zl) χp hχp d ψ ψbp
      (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψbp χp hχp hfacp d ψ hψ)
      ((katoNativeNode Zl fac zl).spTw χp hχp))
    (hNLm : KatoYPrintedCharsDyNL (katoNativeNode Zl fac zl) χm hχm d ψ ψbm
      (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψbm χm hχm hfacm d ψ hψ)
      ((katoNativeNode Zl fac zl).spTw χm hχm))
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    KatoSpAnn (katoNativeNode Zl fac zl) χ hχ
      (katoZDDyNat (katoNativeNode Zl fac zl) χo hχo ψb χ hχ hfac d ψ hψ) :=
  katoSpAnn_certificate (katoNativeNode Zl fac zl) χo hχo Zl hE ψ hψ ψbp ψbm hψbp hψbm χp hχp hfacp
    χm hχm hfacm ⟨d, hodd, ψ, ψbp, hfacFp⟩ ⟨d, hodd, ψ, ψbm, hfacFm⟩
    (katoNativeNode_spTw Zl fac zl hχp hFp) (katoNativeNode_spTw Zl fac zl hχm hFm)
    (katoNativeNode_bundle Zl fac zl hE hzl hr hf χo hχo hodd ψ hψ ψbp χp hχp hfacp hfacFp hFp hNLp)
    (katoNativeNode_bundle Zl fac zl hE hzl hr hf χo hχo hodd ψ hψ ψbm χm hχm hfacm hfacFm hFm hNLm)
    ψb χ hχ hfac

end ZInQ.Manuscript.RC.Even.AppE
