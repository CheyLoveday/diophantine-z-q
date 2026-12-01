import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroDyZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Xi

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` with a dyadic part, edition 2

Edition 2 of the dyadic chain of `AppEYNonzeroDyZD`. The only change is the Kato 9.7 input: it is
the combined statement `ZD.KatoThm9_7Xi Z` at the node's `(c, d_s)` and `S = prime(2mN)`, which is
weaker than the per-coordinate `ZD.KatoThm9_7 Z` (`ZD.katoThm9_7Xi_of_thm9_7`) and is what the node
with native local objects supplies (`ZD.katoThm9_7Loc_iff_xi`). Every other field keeps its name and type.

* `KatoYPrintedGenXi`: the fields of `KatoYPrintedGen`, with `h97 : ZD.KatoThm9_7Xi Z` and the new
  field `hS_eq` (`S = prime(2 m_i N)` at every level).
* `spTw_finite_of_printedGenXi` (PROVED): as `spTw_finite_of_printedGen`; one line changes.
* `KatoYPrintedCharsDyXi`: the fields of `KatoYPrintedCharsDy`, with `h97 : ZD.KatoThm9_7Xi Z`.
* `KatoYPrintedCharsDyXi.toGen` (PROVED): as `KatoYPrintedCharsDy.toGen`, with `hS_eq` from
  `ZD.katoXiS_mul_two_pow` (the levels are `D · 2^{n+3}`).
* `katoZDDyMj_ne_zero_charsXi` (PROVED): as `katoZDDyMj_ne_zero_chars`.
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
structure KatoYPrintedGenXi (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (Y : katoNAH M E' χ hχ 1) {ι : Type}
    (sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2])
    (chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m) : Prop where
  /-- Kato, Thm. 9.7, p. 189, for the combination `ξ` at the node's `(c, d_s)` and `S = prime(2mN)`
  (PRINTED, `ξ`-summed instance; `ZD.KatoThm9_7Xi`). -/
  h97 : ZD.KatoThm9_7Xi Z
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
  /-- `S = prime(2 m_i N)` at every level `m_i` (the premise of `ZD.KatoThm9_7Xi`). -/
  hS_eq : ∀ i, katoSpecS W D = (2 * ((chr i).1 : ℕ) * W.N).primeFactors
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

/-- **Finitely many vanishing specializations of `Y`** (PROVED from `KatoYPrintedGenXi`;
tex 7210–7217). -/
theorem spTw_finite_of_printedGenXi (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {Y : katoNAH M E' χ hχ 1} {ι : Type}
    {sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]}
    {chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m} (hP : KatoYPrintedGenXi Z χ hχ D Y sp chr) :
    {i | sp i Y = 0}.Finite := by
  have hS : ∀ p ∈ katoSpecS W D, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine finite_of_katoThm13_5_2 hP.h135 (katoSpecS W D) hS
    (fun i => ⟨((chr i).1 : ℕ), (chr i).2⟩) (fun i => (chr i).1.pos)
    (fun i p hp => (hP.side i).2.2 (by
      rw [Nat.primeFactors_mul (NeZero.ne _) hP.hN]
      exact Finset.mem_union_left _ hp)) hP.chr_inj _ (fun i hi => ?_)
  obtain ⟨K, _, _, ιF, ιC, χK, g, hchr, hlink⟩ := hP.link i
  obtain ⟨ιc, hι⟩ := exists_embedding_cycZeta ((chr i).1 : ℕ)
  have h97 := hP.h97 (chr i).1.pos (hP.hS_eq i) (hP.side i) hP.two_mem hP.hcd_disj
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

/-- **The inputs of `y ≠ 0` with a dyadic part, at the constructed characters** (printed
statements on the node's data, the shared link, and conjuncts of the cited setting;
tex 7210–7217). -/
structure KatoYPrintedCharsDyXi (Z : KatoZetaData W M)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ) (Y : katoNAH M E' χ hχ 1)
    (sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]) : Prop where
  /-- Kato, Thm. 9.7, p. 189, for the combination `ξ` at the node's `(c, d_s)` and `S = prime(2mN)`
  (PRINTED, `ξ`-summed instance; `ZD.KatoThm9_7Xi`). -/
  h97 : ZD.KatoThm9_7Xi Z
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
theorem KatoYPrintedCharsDyXi.toGen {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ} {Y : katoNAH M E' χ hχ 1}
    {sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedCharsDyXi Z χ hχ D ψ ψ₂ Y sp) :
    KatoYPrintedGenXi Z χ hχ D Y sp (katoChrDy D ψ ψ₂) where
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
  hS_eq ζ := (ZD.katoXiS_mul_two_pow W D (katoOddCharLevel ζ + 3)).symm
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

/-- **`y_{2^∞} ≠ 0` with a dyadic part** (PROVED from `hsmul` and `KatoYPrintedCharsDyXi`;
tex 7209–7222): the class `katoZDDyMj` of the constituent `χ = χ_odd · ψ₂ ∘ κ_8`. -/
theorem katoZDDyMj_ne_zero_charsXi (Z : KatoZetaData W M)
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
    (hP : KatoYPrintedCharsDyXi Z χ hχ D ψ ψ₂ (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ)
      (Z.spTw χ hχ)) :
    katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ ≠ 0 :=
  katoConeClass_ne_zero_of_finite Z S' h2 h0 e _ hsmul
    (spTw_finite_of_printedGenXi Z hP.toGen)


end ZInQ.Manuscript.RC.Even.AppE
