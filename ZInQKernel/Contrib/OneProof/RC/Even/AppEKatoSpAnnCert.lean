import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpNatSemi
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoSpAnnNat
import ZInQKernel.Contrib.OneProof.K16KatoSpVec

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the `KatoSpAnn` certificate for design (B)

The certificate: on a node `Z` whose twisted specializations at the companions `χ_p`, `χ_m` are
lane (b)'s native ones (the scalar `katoTwScalar` of `katoSpVec`, lane (b)'s constructor
equation at `fac χ = some F`), `KatoSpAnn` holds at every class `katoZDDyNat … ψ̄ χ …` twisted from
`z₁`, from `KatoExpStarEquivariant` and the printed bundles at `χ_p`, `χ_m` alone. All PROVED:

* `katoChi4`, `katoChi4_neg_one`, `katoChi4_five`: `χ₋₄` on `(ℤ/8)ˣ`;
* `katoSpVec_semilinear_nat`: the native scalar specialization is semilinear along
  `katoEvNat χ₋₄ ζ` (lane (b)'s `katoSpVec_smul`, under `KatoExpStarEquivariant`, with
  `katoTwScalar_semilinear_nat`);
* `katoTwistLinkOf_of_unit`: the shared link at `v = u · katoTwScalar(exp*(zl))`, `u ≠ 0`;
* **`katoSpAnn_certificate`**: `KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψ̄ χ hχ hfac d ψ hψ)` for
  every `ψ̄`, `χ`, from `KatoExpStarEquivariant Zl`, the constructor equations at `χ_p`, `χ_m`, and
  the printed bundles there (`ann_Λ(z₁) ⊆ (deltaSub) ∩ (deltaAdd)` is derived, not assumed).
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.IwasawaLimit

/-! ## `χ₋₄` on `(ℤ/8)ˣ` -/

/-- `χ₋₄` on `(ℤ/8)ˣ`. -/
def katoChi4 : FullGroup 1 →* ℤˣ :=
  ZMod.χ₄.toUnitHom.comp (ZMod.unitsMap (by norm_num : 4 ∣ 2 ^ (1 + 2)))

theorem katoChi4_neg_one : katoChi4 (-1) = -1 := by decide

theorem katoChi4_five : katoChi4 (fullFive 1) = 1 := by decide

/-! ## The native scalar specialization is semilinear along `katoEvNat` -/

section Native

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-- **The native scalar specialization is semilinear along `katoEvNat χ₋₄ ζ`** (PROVED from
`KatoExpStarEquivariant` via lane (b)'s `katoSpVec_smul`). -/
theorem katoSpVec_semilinear_nat (Zl : KatoZetaDataLoc W M Pd) {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (F : KatoChiFac χ)
    (hE : KatoExpStarEquivariant Zl) (ζ : katoOddChar) (l : KatoLam) (y : katoNAH M E' χ hχ 1) :
    katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
        (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) (l • y)) =
      katoEvNat katoChi4 ζ l •
        katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
          (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y) :=
  katoTwScalar_semilinear_nat Zl.Sf Zl.f₀ F.D F.ψ F.ψ₂ ζ katoChi4 katoChi4_neg_one katoChi4_five
    (fun _ _ => rfl) (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _))
    (katoCrtUnit F.D F.hodd (katoOddCharLevel ζ + 1))
    (fun γ => katoCrtUnit_two F.D F.hodd (katoOddCharLevel ζ + 1) γ)
    (fun γ => katoCrtUnit_odd F.D F.hodd (katoOddCharLevel ζ + 1) γ)
    (fun s y => katoSpVec_smul Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) hE s y) l y

end Native

/-! ## The shared link at a unit multiple of the scalar -/

section Link

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- **The shared link at `v = u · katoTwScalar(exp*(zl))`, `u ≠ 0`** (PROVED from
`katoTwistLinkOf_twScalar`): rescale `g` by `u⁻¹`. -/
theorem katoTwistLinkOf_of_unit (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m)
    {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (hr : Module.finrank ℚ Z.Sf = 1) (hf : Z.f₀ ≠ 0) (u v : AlgebraicClosure ℚ_[2]) (hu : u ≠ 0)
    (hv : v = u * katoTwScalar Z.Sf Z.f₀ m ιF χK (Z.expStarF m zl)) :
    ∃ g, katoTwistLinkOf Z m zl ιF χK g v := by
  obtain ⟨g, hg⟩ := katoTwistLinkOf_twScalar Z m zl ιF χK hr hf
  refine ⟨u⁻¹ • g, ?_⟩
  unfold katoTwistLinkOf at hg ⊢
  rw [katoLTensor_smul, smul_smul, hv, mul_comm u, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  exact hg

end Link

/-! ## The certificate -/

section Cert

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W} (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **Both generic sign components of `z₁` from finiteness at the companions** (PROVED): as
`ann_katoZDTwClass_of_natural`, with the finiteness of the vanishing specializations at `χ_p`,
`χ_m` as input in place of the printed bundles (each bundle edition gives it). -/
theorem ann_katoZDTwClass_of_natural_fin (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) {d : ℕ+}
    (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hsemp : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χp hχp 1),
      Z.spTw χp hχp ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χp hχp ζ m)
    (hsemm : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χm hχm ζ m)
    (hfinp : {ζ | Z.spTw χp hχp ζ (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) = 0}.Finite)
    (hfinm : {ζ | Z.spTw χm hχm ζ (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) = 0}.Finite)
    (s : KatoLam) (hs : s • katoZDTwClass Z χo hχo ψ hψ 1 = 0) :
    s ∈ Ideal.span {deltaSub} ∧ s ∈ Ideal.span {deltaAdd} := by
  have hinf : Infinite katoOddChar := infinite_katoOddChar
  have hC : ∀ (ζ : katoOddChar) (a : ℤ_[2]), katoEvPSNat (katoOddCharInv ζ) (PowerSeries.C a) =
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2))) a :=
    fun ζ a => katoEvPSNat_C (katoOddCharInv ζ) a
  have hX : Function.Injective fun ζ : katoOddChar => katoEvPSNat (katoOddCharInv ζ) PowerSeries.X :=
    fun ζ ζ' h => katoOddCharInv_injective (katoEvPointNat_injective (by
      have h' : katoEvPSNat (katoOddCharInv ζ) PowerSeries.X =
          katoEvPSNat (katoOddCharInv ζ') PowerSeries.X := h
      rwa [katoEvPSNat_X, katoEvPSNat_X] at h'))
  have hfinp' : {ζ | katoSpDy Z χo hχo ψbp χp hχp hfacp ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact hfinp
  have hfinm' : {ζ | katoSpDy Z χo hχo ψbm χm hχm hfacm ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact hfinm
  have hp := katoAug_tau_eq_zero_of_smul_eq_zero (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    (fun ζ => katoEvPSNat (katoOddCharInv ζ)) hC hX _ _
    (katoSpDy_smul_nat Z χo hχo ψm ψbp χp hχp hfacp hsemp) hfinp' s hs
  have hm := katoAug_tau_eq_zero_of_smul_eq_zero (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    (fun ζ => katoEvPSNat (katoOddCharInv ζ)) hC hX _ _
    (katoSpDy_smul_nat Z χo hχo ψm ψbm χm hχm hfacm hsemm) hfinm' s hs
  refine ⟨?_, ?_⟩
  · exact mem_span_deltaSub_of_psiTau_deltaAdd_minus ψbm hψbm
      (mem_span_deltaAdd_of_psiTau_minus ψm hψm (mem_span_deltaSub_of_katoAug_eq_zero hm))
  · exact mem_span_deltaAdd_of_psiTau_deltaAdd_plus ψbp hψbp
      (mem_span_deltaAdd_of_psiTau_minus ψm hψm (mem_span_deltaSub_of_katoAug_eq_zero hp))

/-- **The `KatoSpAnn` certificate, finiteness form** (PROVED). Inputs, and nothing else:
`KatoExpStarEquivariant Zl` (the named residual), lane (b)'s constructor equations at the
companions (`Z.spTw χ_p`, `Z.spTw χ_m` are the scalars of `katoSpVec Zl` at the selected
factorizations `Fp`, `Fm`), and the finiteness of the vanishing specializations at `χ_p`, `χ_m`
(which every printed-bundle edition gives: `spTw_finite_of_printedGen` and its `ξ`-forms). -/
theorem katoSpAnn_certificate_fin (Zl : KatoZetaDataLoc W M Pd) (hE : KatoExpStarEquivariant Zl)
    {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (Fp : KatoChiFac χp) (Fm : KatoChiFac χm)
    (hspp : ∀ (ζ : katoOddChar) (y : katoNAH M E' χp hχp 1), Z.spTw χp hχp ζ y =
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy Fp.D ζ : ℕ) katoQbarToF (katoChiKDy Fp.D Fp.ψ Fp.ψ₂ ζ)
        (katoSpVec Zl hχp Fp (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y))
    (hspm : ∀ (ζ : katoOddChar) (y : katoNAH M E' χm hχm 1), Z.spTw χm hχm ζ y =
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy Fm.D ζ : ℕ) katoQbarToF (katoChiKDy Fm.D Fm.ψ Fm.ψ₂ ζ)
        (katoSpVec Zl hχm Fm (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y))
    (hfinp : {ζ | Z.spTw χp hχp ζ (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) = 0}.Finite)
    (hfinm : {ζ | Z.spTw χm hχm ζ (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) = 0}.Finite)
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ) :=
  katoSpAnn_of_ann Z χo hχo ψb χ hχ hfac ψ hψ fun s hs =>
    ann_katoZDTwClass_of_natural_fin Z χo hχo katoChi4 katoChi4_neg_one ψ hψ ψbp ψbm hψbp hψbm
      χp hχp hfacp χm hχm hfacm
      (fun ζ l y => by
        rw [hspp, hspp]
        exact katoSpVec_semilinear_nat Zl hχp Fp hE ζ l y)
      (fun ζ l y => by
        rw [hspm, hspm]
        exact katoSpVec_semilinear_nat Zl hχm Fm hE ζ l y)
      hfinp hfinm s hs

/-- **The `KatoSpAnn` certificate for design (B)** (PROVED). Inputs, and nothing else:
* `KatoExpStarEquivariant Zl` (the named residual);
* lane (b)'s constructor equations at the companions: `Z.spTw χ_p` and `Z.spTw χ_m` are the
  scalars of `katoSpVec Zl` at the selected factorizations `Fp`, `Fm` (`fac χ = some F`);
* the printed bundles `KatoYPrintedCharsDy` at `χ_p`, `χ_m` (Kato 9.7, 6.6, 13.5 (2), the shared
  link, the admissibility of `c, d_s`, the choice of `ξ`).
Conclusion: `KatoSpAnn` at `katoZDDyNat … ψ̄ χ …` for every `ψ̄`, `χ` (in particular the three
classes of the assembly's constituent inputs). The δ = ±1 generic nonvanishing of `z₁` is derived
(`ann_katoZDTwClass_of_natural`). -/
theorem katoSpAnn_certificate (Zl : KatoZetaDataLoc W M Pd) (hE : KatoExpStarEquivariant Zl)
    {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (Fp : KatoChiFac χp) (Fm : KatoChiFac χm)
    (hspp : ∀ (ζ : katoOddChar) (y : katoNAH M E' χp hχp 1), Z.spTw χp hχp ζ y =
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy Fp.D ζ : ℕ) katoQbarToF (katoChiKDy Fp.D Fp.ψ Fp.ψ₂ ζ)
        (katoSpVec Zl hχp Fp (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y))
    (hspm : ∀ (ζ : katoOddChar) (y : katoNAH M E' χm hχm 1), Z.spTw χm hχm ζ y =
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy Fm.D ζ : ℕ) katoQbarToF (katoChiKDy Fm.D Fm.ψ Fm.ψ₂ ζ)
        (katoSpVec Zl hχm Fm (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) y))
    (hPp : KatoYPrintedCharsDy Z χp hχp d ψ ψbp
      (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDy Z χm hχm d ψ ψbm
      (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) (Z.spTw χm hχm))
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ) :=
  katoSpAnn_of_natural Z χo hχo katoChi4 katoChi4_neg_one ψ hψ ψbp ψbm hψbp hψbm χp hχp hfacp
    χm hχm hfacm
    (fun ζ l y => by
      rw [hspp, hspp]
      exact katoSpVec_semilinear_nat Zl hχp Fp hE ζ l y)
    (fun ζ l y => by
      rw [hspm, hspm]
      exact katoSpVec_semilinear_nat Zl hχm Fm hE ζ l y)
    hPp hPm ψb χ hχ hfac

end Cert

end ZInQ.Manuscript.RC.Even.AppE
