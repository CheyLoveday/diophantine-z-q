import ZInQKernel.Contrib.OneProof.K16KatoDyadic
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroPrinted
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoCharsDy

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` with a dyadic part

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222), for the
class `y_{2^∞}` of a constituent whose character `χ_x = ψ ∘ κ_d · ψ₂ ∘ κ_8` has a dyadic part
(`ψ₂ ∈ {1, χ₋₄}` for the present curve). The class is the data-only node's
`katoZDDyNat Z χo hχo ψ₂ χ hχ hfac d ψ hψ`: the twist `τ_{ψ₂}` of the odd-character class into
`𝐇¹(T(χ))`. Its image in the cone is `katoZDDyMj … e d ψ hψ`.

* `KatoYPrintedGen Z χ hχ D Y sp chr`: the printed and shared inputs of the finiteness step for an
  arbitrary class `Y ∈ 𝐇¹(T(χ))`. These are the fields of `KatoYPrintedZD`, with the shared twist link
  stated at the specialization values `sp i Y`.
* `spTw_finite_of_printedGen` (PROVED): only finitely many `sp i Y` vanish.
* `katoConeClass_ne_zero_of_finite` (PROVED): if only finitely many specializations of `Y` vanish,
  the cone class `e⁻¹(1 ⊗ Y)` is nonzero (from `hsmul`).
* `KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp`: the remaining inputs, at the constructed characters
  `katoChrDy D ψ ψ₂ ζ = ψ · ψ₂ · χ′`. Its fields: Kato 9.7, 6.6 and 13.5 (2); the shared link at
  `katoChiKDy`; the admissibility of `c, d_s`; the choice of `ξ`; `N ≠ 0`; `D` odd.
* `KatoYPrintedCharsDy.toGen` (PROVED): the bookkeeping of the characters (supports, distinctness,
  the number-field data `K = ℚ̄`).
* `katoZDDyMj_ne_zero_chars` (PROVED): `y_{2^∞} ≠ 0` from `hsmul` and `KatoYPrintedCharsDy`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The printed and shared inputs of the finiteness step for a class `Y`** (printed statements
asserted on the node's data, the shared link, and conjuncts of the cited setting; tex 7210–7217). -/
structure KatoYPrintedGen (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (Y : katoNAH M E' χ hχ 1) {ι : Type}
    (sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2])
    (chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : ZD.KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : ZD.KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The shared twist link (TRANSCRIPTION, tex 7211–7212) at each character, for the local class
  of the fixed combination `ξ`, at the specialization values of `Y`. -/
  link : ∀ i, ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ιF : K →+* AlgebraicClosure ℚ_[2])
    (ιC : K →+* ℂ) (χK : (ZMod ((chr i).1 : ℕ))ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField ((chr i).1 : ℕ) ℚ)),
    (∀ b : (ZMod ((chr i).1 : ℕ))ˣ, (chr i).2 b = ιC ((χK b : Kˣ) : K)) ∧
      katoTwistLinkOf Z ((chr i).1 : ℕ)
        (zlocXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D)) ιF χK g (sp i Y)
  /-- (5.1.1) at every level `m_i` with `S = prime(2Nd)`. -/
  side : ∀ i, SideS W ((chr i).1 : ℕ) (katoSpecS W D)
  /-- `2 ∈ S`. -/
  two_mem : 2 ∈ katoSpecS W D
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
  /-- The characters are pairwise distinct as primitive characters. -/
  chr_inj : Function.Injective fun i =>
    (⟨(chr i).2.conductor, (chr i).2.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m)

/-- **Finitely many vanishing specializations of `Y`** (PROVED from `KatoYPrintedGen`;
tex 7210–7217). -/
theorem spTw_finite_of_printedGen (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {Y : katoNAH M E' χ hχ 1} {ι : Type}
    {sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]}
    {chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m} (hP : KatoYPrintedGen Z χ hχ D Y sp chr) :
    {i | sp i Y = 0}.Finite := by
  have hS : ∀ p ∈ katoSpecS W D, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine finite_of_katoThm13_5_2 hP.h135 (katoSpecS W D) hS
    (fun i => ⟨((chr i).1 : ℕ), (chr i).2⟩) (fun i => (chr i).1.pos)
    (fun i p hp => (hP.side i).2.2 (by
      rw [Nat.primeFactors_mul (NeZero.ne _) hP.hN]
      exact Finset.mem_union_left _ hp)) hP.chr_inj _ (fun i hi => ?_)
  obtain ⟨K, _, _, ιF, ιC, χK, g, hchr, hlink⟩ := hP.link i
  obtain ⟨ιc, hι⟩ := exists_embedding_cycZeta ((chr i).1 : ℕ)
  have h97 := expStarF_zlocXiZD Z hP.h97 (chr i).1.pos (hP.side i) hP.two_mem hP.hcd_disj
    hP.hcd_six hP.hd_N
  have hv : (sp i Y) = 0 := hi
  unfold katoTwistLinkOf at hlink
  rw [hv, zero_smul, h97, ZD.pushF_tmul, map_one] at hlink
  have hsum0 : ∑ b : (ZMod ((chr i).1 : ℕ))ˣ, ιF ((χK b : Kˣ) : K) •
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ]
        (LinearMap.lTensor Z.Sf (cycSigma ((chr i).1 : ℕ) b).toLinearMap)
          (zdRXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))) = 0 := by
    rw [hlink]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.lTensor_tmul]
  have hC := sum_smul_eq_zero_of_baseChange ιF ιC (fun b => ((χK b : Kˣ) : K))
    (fun b => (LinearMap.lTensor Z.Sf (cycSigma ((chr i).1 : ℕ) b).toLinearMap)
      (zdRXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))) hsum0
    (((ZD.pmPart Z ((chr i).2 (-1))).restrictScalars ℚ).comp (ZD.perC Z ((chr i).1 : ℕ) ιc))
  simp only [← hchr] at hC
  have h66 := katoThm6_6_xiZD Z hP.h66 (chr i).2 ιc hι (hP.side i) hP.hcd_disj hP.hd_N
    hP.hc_one hP.hd_one
  refine eq_zero_of_smul_eq h66 hC ?_ (hP.xi _ (dirichlet_neg_one_sq _))
  exact mul_ne_zero (smoothing_ne_zero _ hP.hc_gt) (smoothing_ne_zero _ hP.hd_gt)

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **The cone class of `Y` is nonzero** (PROVED): from `hsmul` and the finiteness of the
vanishing specializations of `Y`. -/
theorem katoConeClass_ne_zero_of_finite (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (Y : katoNAH M E' χ hχ 1)
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (hfin : {ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar | Z.spTw χ hχ ζ Y = 0}.Finite) :
    katoConeClass e Y ≠ 0 := by
  have hinf : Infinite ZInQ.Manuscript.RC.Even.AppE.katoOddChar := infinite_katoOddChar
  have htm : (1 : R) ⊗ₜ[KatoLam] Y ≠ 0 :=
    tmul_ne_zero_of_katoLam iwasawaEquiv.toRingHom iwasawaEquiv.bijective
      (fun a => RingHom.congr_fun (katoNA_hψ R) a) S' h2 h0
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
      katoEvPS (fun ζ a => katoEvPS_C ζ a)
      (fun ζ ζ' h => katoEvPoint_injective (by
        have h' : katoEvPS ζ PowerSeries.X = katoEvPS ζ' PowerSeries.X := h
        rwa [katoEvPS_X, katoEvPS_X] at h'))
      (Z.spTw χ hχ) (fun ζ l m => hsmul ζ l m) Y hfin
  intro h0'
  apply htm
  rw [← katoConeClass_apply e Y, h0', map_zero]

/-- **The inputs of `y ≠ 0` with a dyadic part, at the constructed characters** (printed
statements on the node's data, the shared link, and conjuncts of the cited setting;
tex 7210–7217). -/
structure KatoYPrintedCharsDy (Z : KatoZetaData W M)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ) (Y : katoNAH M E' χ hχ 1)
    (sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : ZD.KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : ZD.KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The shared twist link (TRANSCRIPTION, tex 7211–7212) at the constructed character
  `ψ · ψ₂ · χ′`, for the local class of the fixed combination `ξ`. -/
  link : ∀ ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar,
    ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevelDy D ζ : ℕ) ℚ),
      katoTwistLinkOf Z (katoChrLevelDy D ζ : ℕ)
        (zlocXiZD Z (katoChrLevelDy D ζ : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))
        katoQbarToF (katoChiKDy D ψ ψ₂ ζ) g (sp ζ Y)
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

/-- **The bookkeeping of the characters with a dyadic part** (PROVED). -/
theorem KatoYPrintedCharsDy.toGen {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ} {Y : katoNAH M E' χ hχ 1}
    {sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp) :
    KatoYPrintedGen Z χ hχ D Y sp (katoChrDy D ψ ψ₂) where
  h97 := h.h97
  h66 := h.h66
  h135 := h.h135
  link ζ := by
    obtain ⟨g, hg⟩ := h.link ζ
    exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, katoQbarToF, katoQbarToC,
      katoChiKDy D ψ ψ₂ ζ, g, fun b => katoChrDy_apply D ψ ψ₂ ζ b, hg⟩
  side ζ := by
    refine ⟨⟨2, two_mem_primeFactors D W.N h.hN⟩,
      fun q hq => Nat.prime_of_mem_primeFactors hq, ?_⟩
    have hlev : ((katoChrDy D ψ ψ₂ ζ).1 : ℕ) * W.N =
        (D : ℕ) * 2 ^ ((katoOddCharLevel ζ + 2) + 1) * W.N := by
      rw [show (katoChrDy D ψ ψ₂ ζ).1 = katoChrLevelDy D ζ from rfl, katoChrLevelDy_coe]
    rw [hlev]
    exact primeFactors_level_subset D (katoOddCharLevel ζ + 2) W.N h.hN
  two_mem := two_mem_primeFactors D W.N h.hN
  hcd_disj := h.hcd_disj
  hcd_six := h.hcd_six
  hd_N := h.hd_N
  hc_one := h.hc_one
  hd_one := h.hd_one
  hc_gt := h.hc_gt
  hd_gt := h.hd_gt
  xi := h.xi
  hN := h.hN
  chr_inj := katoChrDy_injective D ψ ψ₂ h.hD

/-- **`y_{2^∞} ≠ 0` with a dyadic part** (PROVED from `hsmul` and `KatoYPrintedCharsDy`;
tex 7209–7222): the class `katoZDDyMj` of the constituent `χ = χ_odd · ψ₂ ∘ κ_8`. -/
theorem katoZDDyMj_ne_zero_chars (Z : KatoZetaData W M)
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ₂ : ZInQ.Manuscript.RC.Even.FullGroup 1 →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD D σ))
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (hP : KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ)
      (Z.spTw χ hχ)) :
    katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ ≠ 0 :=
  katoConeClass_ne_zero_of_finite Z S' h2 h0 e _ hsmul
    (spTw_finite_of_printedGen Z hP.toGen)

end ZInQ.Manuscript.RC.Even.AppE
