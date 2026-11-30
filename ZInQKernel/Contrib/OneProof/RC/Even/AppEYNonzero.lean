import ZInQKernel.Contrib.OneProof.K16KatoE1Cone
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLocalization

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` in `C.Mj`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222):

> "There are infinitely many `ρ` of each parity. A torsion Iwasawa class can have a nonzero
> specialization at only finitely many such characters, since a nonzero annihilating power series
> has only finitely many cyclotomic zeros. Hence both generic sign components are nonzero."

Here `y = katoYMj Z e D ψ hψ ∈ Mj` is the class `e⁻¹(1 ⊗ y_{2^∞})` of the zeta-system node, for
any `R`-linear identification `e : Mj ≃ R ⊗_{KatoLam} 𝐇¹(T(χ))`, for example the cone comparison of
the `K16` cone. `R` is any localization of the cyclotomic Iwasawa ring whose denominators contain
`2` and not `0`, as a `KatoLam`-algebra through the untwisted projection (`katoNAAlgLamOfCyc`). At
`R = A_𝔭` the localization statement is `isLocalization_atPrime_cyc`.

* `KatoYInputs Z χ hχ D ψ hψ`: the Kato inputs, as `Prop`s on the zeta-system node `Z`
  (Kato, Astérisque 295, Prop. 13.7 with (13.7.1), p. 227; Thm. 13.5 (2), p. 227).
* `katoYMj_ne_zero` (PROVED from `KatoYInputs`): `y ≠ 0`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular PowerSeries

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The Kato inputs of `y ≠ 0`** (INPUTS on the zeta-system node `Z`; the quotes below are Kato,
Astérisque 295, Prop. 13.7 and (13.7.1), p. 227, with Thm. 13.5 (2), p. 227). Superseded:
`infinite` and the three `ev` fields are PROVED for `katoOddChar` / `katoEv` on the data-only node
(`AppEYNonzeroZD.lean`); `spTw_y_finite` is DERIVED (`spTw_y_finite_of_printed`,
`spTw_y_finite_of_printedZD`) from Kato 9.7, 6.6, 13.5 (2) and the shared twist link; `spTw_smul`
is OPEN, a TRANSCRIPTION of the construction of (13.7.1).

Kato, Prop. 13.7, p. 227 (verbatim, from the page render): "Define Z ⊂ **H**¹(V_{O_λ}(f)) as in
Thm. 12.6. Then Z_𝔮 ≠ 0 for any prime ideal 𝔮 of Λ of height 0. Proof. — Let ± be + (resp. −) if
the image of −σ_{−1} in Λ_𝔮 is 1 (resp. −1). … Then by Thm. 6.6, Thm. 9.7, and by Thm. 13.5, for
almost all homomorphisms χ : G_∞ → F̄_λ^× of finite order such that χ(−1) = ±, the element
(_{c,d}**z**_{p^n}^{(p)}(f, k, j, α, prime(pN)))_{n⩾1} ∈ Z ⊂ **H**¹(V_{O_λ}(f)) (12.6) is sent to a
non-zero element by the homomorphism (13.7.1) **H**¹(V_{O_λ}(f)) ≃ **H**¹(V_{O_λ}(f)(1)) →
H¹(ℚ_p(ζ_{p^n}), V_{F_λ}(f)(1)) —exp*→ S(f) ⊗_F F_λ —χ→ S(f) ⊗_F F̄_λ where n ⩾ 0 is an integer
such that χ factors through G_∞ → G_n, and the last arrow in (13.7.1) is a ↦ Σ_{σ∈G_n} σ(a) ⊗ χ(σ).
The composite map (13.7.1) factors through **H**¹(V_{F_λ}(f))/𝔭**H**¹(V_{F_λ}(f)) where 𝔭 is the
kernel of the ring homomorphism Λ → F̄_λ which sends σ ∈ G_∞ to κ(σ)^{−1}χ(σ)^{−1}."

Kato, Thm. 13.5 (2), p. 227 (verbatim): "(Rohrlich [Ro2]). Assume k is even. Let S be a finite set
of prime numbers. Then the set {χ ∈ ⋃_{m⩾1, prime(m)⊂S} Hom((ℤ/m)^×, ℂ^×) ; L_S(f, χ, k/2) = 0}
is finite."

Transcription (ours). `Z.chiIdx` indexes the finite-order characters `χ′` of the relevant parity,
`Z.ev i` is the ring map `Λ → F̄_λ`, `σ ↦ κ(σ)⁻¹χ′(σ)⁻¹`, and `Z.spTw χ hχ i` is (13.7.1) on
`𝐇¹(T(χ))` through the `χχ′`-sum (the twisted form of the same argument, with `prime(pNd)`).
* `infinite`: there are infinitely many such characters (tex 7209).
* `ev_ker`, `ev_C`, `ev_X_inj`: the parity makes `ev i` kill `δ − 1`, so it factors through the
  augmentation `δ ↦ 1`. It is `ℤ₂`-linear on constants, and the values `ev i (T)` are pairwise
  distinct.
* `spTw_smul`: (13.7.1) is semilinear along `ev i`. This is our form of "factors through
  `𝐇¹/𝔭𝐇¹`".
* `spTw_y_finite`: for almost all `χ′` the class `y_{2^∞}` is sent to a nonzero element. This is
  not a literal instance of the sentence of Prop. 13.7 (which concerns `f`'s own zeta elements); it is
  DERIVED from Thms. 9.7, 6.6 and 13.5 (2) and the shared link in `AppEYNonzeroPrinted.lean`. -/
structure KatoYInputs (Z : KatoZetaSystem W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) : Prop where
  infinite : Infinite Z.chiIdx
  ev_ker : ∀ i (x : KatoLam), katoAug x = 0 → Z.ev i x = 0
  ev_C : ∀ i (a : ℤ_[2]), Z.ev i (katoIncl (C a)) = algebraMap ℚ_[2] Z.Fbar (a : ℚ_[2])
  ev_X_inj : Function.Injective fun i => Z.ev i (katoIncl X)
  spTw_smul : ∀ i (l : KatoLam) (m : katoNAH M E' χ hχ 1),
    Z.spTw χ hχ i (l • m) = Z.ev i l • Z.spTw χ hχ i m
  spTw_y_finite : {i | Z.spTw χ hχ i (katoYNat Z χ hχ D ψ hψ) = 0}.Finite

/-- `ev i = (ev i ∘ katoIncl) ∘ katoAug` when `ev i` kills the kernel of the augmentation
(PROVED). -/
theorem ev_eq_comp_katoAug {F : Type} [CommRing F] (ev : KatoLam →+* F)
    (hker : ∀ x : KatoLam, katoAug x = 0 → ev x = 0) :
    ev = (ev.comp katoIncl).comp katoAug := by
  refine RingHom.ext fun x => ?_
  have h : katoAug (x - katoIncl (katoAug x)) = 0 := by
    rw [map_sub, katoAug_katoIncl, sub_self]
  have h' := hker _ h
  rw [map_sub, sub_eq_zero] at h'
  exact h'

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`y_{2^∞} ≠ 0` in `Mj`** (PROVED from `KatoYInputs`; tex 7209–7222). `R` is a localization of
the cyclotomic Iwasawa ring at a submonoid `S'` containing `iwasawaEquiv 2` and not `0`. It is a
`KatoLam`-algebra through the untwisted projection, and `e : Mj ≃ R ⊗_{KatoLam} 𝐇¹(T(χ))` is
`R`-linear. -/
theorem katoYMj_ne_zero (Z : KatoZetaSystem W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) (hK : KatoYInputs Z χ hχ D ψ hψ) :
    katoYMj Z e D ψ hψ ≠ 0 := by
  have hinf := hK.infinite
  have hchar : CharZero Z.Fbar :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[2] Z.Fbar).injective
  have htm : (1 : R) ⊗ₜ[KatoLam] katoYNat Z χ hχ D ψ hψ ≠ 0 :=
    tmul_ne_zero_of_katoLam iwasawaEquiv.toRingHom iwasawaEquiv.bijective
      (fun a => RingHom.congr_fun (katoNA_hψ R) a) S' h2 h0
      ((algebraMap ℚ_[2] Z.Fbar).comp (PadicInt.Coe.ringHom (p := 2)))
      (fun i => (Z.ev i).comp katoIncl) (fun i a => hK.ev_C i a) hK.ev_X_inj
      (Z.spTw χ hχ) (fun i l m => by
        rw [hK.spTw_smul i l m, ← ev_eq_comp_katoAug (Z.ev i) (hK.ev_ker i)])
      (katoYNat Z χ hχ D ψ hψ) hK.spTw_y_finite
  intro h0'
  apply htm
  rw [← katoYMj_apply Z e D ψ hψ, h0', map_zero]

end ZInQ.Manuscript.RC.Even.AppE
