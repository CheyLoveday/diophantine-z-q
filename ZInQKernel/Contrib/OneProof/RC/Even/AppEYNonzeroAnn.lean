import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroDyZDXi

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` from the annihilator form of `hsmul`

The nonvanishing step of App E ¶7 (tex 7209–7222) uses the OPEN input `hsmul` (the twisted
specializations `sp_ζ` are semilinear along `katoEv ζ`) in exactly one way: if `s • Y = 0`, then
`katoEv ζ s • sp_ζ(Y) = 0`. Here that consequence, at the class `Y` only, is the input
(`KatoSpAnn`). It is still OPEN, a TRANSCRIPTION of the construction of (13.7.1), but weaker than
`hsmul`. `KatoSpAnn.of_hsmul` derives it from `hsmul`, so the statements with `hsmul` and their
instances stay valid. All results are PROVED.

* `tmul_ne_zero_of_katoLam_ann`: as `tmul_ne_zero_of_katoLam`, with the annihilator form at `y`
  in place of the semilinearity of the specializations.
* `KatoSpAnn Z χ hχ Y`, `KatoSpAnn.of_hsmul`: the input at one class, implied by `hsmul`.
  `annForm_not_imp_semilinear`: a generic example where the annihilator form at a class holds and
  semilinearity fails, so the form is strictly weaker.
* `katoConeClass_ne_zero_of_finite_ann`, `katoZDDyMj_ne_zero_charsXi_ann`: as
  `katoConeClass_ne_zero_of_finite`, `katoZDDyMj_ne_zero_charsXi`, with `KatoSpAnn` at the class in
  place of `hsmul`.
* `KatoYPrintedCharsDy.toXi`: the per-coordinate printed bundle gives the `ξ`-form bundle, so the
  earlier binder instantiates the `ξ`-form statements.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

/-- **`1 ⊗ y ≠ 0` over a localization of Kato's Iwasawa algebra, from the annihilator form**
(PROVED): as `tmul_ne_zero_of_katoLam`, with `s • y = 0 → ev_i(katoAug s) • sp_i(y) = 0` in place of
the semilinearity of the `sp_i`. -/
theorem tmul_ne_zero_of_katoLam_ann {Λ' : Type} [CommRing Λ'] {R : Type} [CommRing R]
    [Algebra KatoLam R] [Algebra Λ' R] (e : PowerSeries ℤ_[2] →+* Λ') (he : Function.Bijective e)
    (halg : ∀ a, algebraMap KatoLam R a = algebraMap Λ' R (e (katoAug a)))
    (S' : Submonoid Λ') [IsLocalization S' R] (h2 : e 2 ∈ S') (h0 : (0 : Λ') ∉ S')
    {H : Type} [AddCommGroup H] [Module KatoLam H]
    {ι : Type} [Infinite ι] {F : Type} [Field F] [CharZero F] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (ι₀ : ℤ_[2] →+* F)
    (ev : ι → PowerSeries ℤ_[2] →+* F) (hC : ∀ i (a : ℤ_[2]), ev i (PowerSeries.C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i PowerSeries.X) (sp : ∀ i, H →+ V i) (y : H)
    (hann : ∀ s : KatoLam, s • y = 0 → ∀ i, ev i (katoAug s) • sp i y = 0)
    (hy : {i | sp i y = 0}.Finite) : (1 : R) ⊗ₜ[KatoLam] y ≠ 0 := by
  have hloc := isLocalization_katoLam e he halg S' h2
  intro htm
  obtain ⟨s, hs, hsy⟩ := exists_smul_eq_zero_of_tmul_eq_zero (S'.comap (e.comp katoAug)) htm
  have hs0 : katoAug s ≠ 0 := fun h => h0 (by
    have hs' : e (katoAug s) ∈ S' := hs
    rwa [h, map_zero] at hs')
  have hcover : (Set.univ : Set ι) ⊆ {i | ev i (katoAug s) = 0} ∪ {i | sp i y = 0} := by
    intro i _
    rcases smul_eq_zero.mp (hann s hsy i) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  exact Set.infinite_univ (((finite_setOf_ev_eq_zero ι₀ ev hC hx hs0).union hy).subset hcover)

/-- **The annihilator form at one class is strictly weaker than semilinearity** (PROVED; a generic
example): over `ℚ[X]` acting on itself, with `ev = eval 0`, the additive map `coeff 1` satisfies the
annihilator form at `y = 1`, but is not semilinear along `ev`. -/
theorem annForm_not_imp_semilinear :
    ∃ (sp : Polynomial ℚ →+ ℚ) (y : Polynomial ℚ),
      (∀ s : Polynomial ℚ, s • y = 0 → Polynomial.eval 0 s • sp y = 0) ∧
        ¬ ∀ l m : Polynomial ℚ, sp (l • m) = Polynomial.eval 0 l • sp m := by
  refine ⟨(Polynomial.lcoeff ℚ 1).toAddMonoidHom, 1, fun s hs => ?_, fun h => ?_⟩
  · rw [smul_eq_mul, mul_one] at hs
    rw [hs, Polynomial.eval_zero, zero_smul]
  · have h1 := h Polynomial.X 1
    simp at h1

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The annihilator form of `hsmul` at a class `Y`** (OPEN, a TRANSCRIPTION of the construction of
(13.7.1); the form in which `hsmul` is used): if `s • Y = 0`, then `katoEv ζ s • sp_ζ(Y) = 0` for every
odd character `ζ`. -/
def KatoSpAnn (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (Y : katoNAH M E' χ hχ 1) :
    Prop :=
  ∀ s : KatoLam, s • Y = 0 → ∀ ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar,
    katoEv ζ s • Z.spTw χ hχ ζ Y = 0

/-- **`hsmul` gives the annihilator form at every class** (PROVED). -/
theorem KatoSpAnn.of_hsmul {Z : KatoZetaData W M} {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (Y : katoNAH M E' χ hχ 1) : KatoSpAnn Z χ hχ Y := fun s hs ζ => by
  rw [← hsmul, hs, map_zero]

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **The cone class of `Y` is nonzero** (PROVED): from `KatoSpAnn` at `Y` and the finiteness of the
vanishing specializations of `Y`. -/
theorem katoConeClass_ne_zero_of_finite_ann (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (Y : katoNAH M E' χ hχ 1)
    (hann : KatoSpAnn Z χ hχ Y)
    (hfin : {ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar | Z.spTw χ hχ ζ Y = 0}.Finite) :
    katoConeClass e Y ≠ 0 := by
  have hinf : Infinite ZInQ.Manuscript.RC.Even.AppE.katoOddChar := infinite_katoOddChar
  have htm : (1 : R) ⊗ₜ[KatoLam] Y ≠ 0 :=
    tmul_ne_zero_of_katoLam_ann iwasawaEquiv.toRingHom iwasawaEquiv.bijective
      (fun a => RingHom.congr_fun (katoNA_hψ R) a) S' h2 h0
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
      katoEvPS (fun ζ a => katoEvPS_C ζ a)
      (fun ζ ζ' h => katoEvPoint_injective (by
        have h' : katoEvPS ζ PowerSeries.X = katoEvPS ζ' PowerSeries.X := h
        rwa [katoEvPS_X, katoEvPS_X] at h'))
      (Z.spTw χ hχ) Y (fun s hs ζ => hann s hs ζ) hfin
  intro h0'
  apply htm
  rw [← katoConeClass_apply e Y, h0', map_zero]

/-- **The per-coordinate bundle gives the `ξ`-form bundle** (PROVED, by lane (e)'s
`ZD.katoThm9_7Xi_of_thm9_7`): the binder `KatoYPrintedCharsDy` instantiates `KatoYPrintedCharsDyXi`. -/
theorem KatoYPrintedCharsDy.toXi {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ} {Y : katoNAH M E' χ hχ 1}
    {sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedCharsDy Z χ hχ D ψ ψ₂ Y sp) : KatoYPrintedCharsDyXi Z χ hχ D ψ ψ₂ Y sp where
  h97 := ZD.katoThm9_7Xi_of_thm9_7 h.h97
  h66 := h.h66
  h135 := h.h135
  link := h.link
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

/-- **`y_{2^∞} ≠ 0` with a dyadic part, from the annihilator form** (PROVED from `KatoSpAnn` at the
class and `KatoYPrintedCharsDyXi`; tex 7209–7222): as `katoZDDyMj_ne_zero_charsXi`. -/
theorem katoZDDyMj_ne_zero_charsXi_ann (Z : KatoZetaData W M)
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
    (hann : KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ))
    (hP : KatoYPrintedCharsDyXi Z χ hχ D ψ ψ₂ (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ)
      (Z.spTw χ hχ)) :
    katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ ≠ 0 :=
  katoConeClass_ne_zero_of_finite_ann Z S' h2 h0 e _ hann
    (spTw_finite_of_printedGenXi Z hP.toGen)

end ZInQ.Manuscript.RC.Even.AppE
