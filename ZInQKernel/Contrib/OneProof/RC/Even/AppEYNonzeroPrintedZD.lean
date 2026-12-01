import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroPrinted
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` on the data-only node from printed
results and the shared twist link

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222), on lane
(b)'s data-only node `Z : KatoZetaData W M`. This file derives the finiteness `hfin` of
`katoZDYMj_ne_zero`, so that `y_{2^∞} ≠ 0` takes only the semilinearity `hsmul` of the
specializations and the printed / shared inputs `KatoYPrintedZD`:

* Kato's Theorems 9.7 (p. 189) and 6.6 (p. 163), in lane (d)'s verbatim statements on
  `KatoZetaData` (`ExpStar.ZD.KatoThm9_7`, `ExpStar.ZD.KatoThm6_6`), and Kato's Theorem 13.5 (2)
  (p. 227; `KatoThm13_5_2`);
* the shared twist link (TRANSCRIPTION, tex 7211–7212), in lane (d)'s equality form, for the
  local class of the fixed combination `ξ` (`katoTwistLinkOf` at `zlocXiZD`, in the shared file
  `AppEKatoTwistShared.lean`, with 9.7 and 6.6 for the combination).
  At each character `chr i`, with values `ιC ∘ χK` through a number field `K`, the specialization
  value `v = spTw i (y)` satisfies
  `v · (f₀ ⊗ g) = Σ_b ιF(χK(b)) · σ_b(exp*_f(z_m))` in `ℚ̄₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`;
* the admissibility of `c, d_s` (part of the cited existential), the choice of `ξ`, and the
  bookkeeping of the characters.

All results are PROVED.

* `spTw_y_finite_of_printedZD`: only finitely many `spTw i (y_{2^∞})` vanish. If `v = 0`, the
  weighted sum of `exp*(z_m)` vanishes; by 9.7 it is the base change of the de Rham sum; by
  `sum_smul_eq_zero_of_baseChange` the complex sum vanishes; by 6.6 this is
  `L_S(f, χ, 1) · (smoothing) · δ(f, 1, ξ)^±`; by 13.5 (2), finitely many.
* `katoZDYMj_ne_zero_of_printed`: `y_{2^∞} ≠ 0`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The printed and shared inputs of `y ≠ 0` on the data-only node** (printed statements asserted
on the node's data, the shared
link, and conjuncts of the cited setting; tex 7210–7217). -/
structure KatoYPrintedZD (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) {ι : Type}
    (sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2])
    (chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : ZD.KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : ZD.KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The shared twist link (TRANSCRIPTION, tex 7211–7212), at each character, for the local class
  of the fixed combination `ξ`, with the character's values through a number field `K`. -/
  link : ∀ i, ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ιF : K →+* AlgebraicClosure ℚ_[2])
    (ιC : K →+* ℂ) (χK : (ZMod ((chr i).1 : ℕ))ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField ((chr i).1 : ℕ) ℚ)),
    (∀ b : (ZMod ((chr i).1 : ℕ))ˣ, (chr i).2 b = ιC ((χK b : Kˣ) : K)) ∧
      katoTwistLinkOf Z ((chr i).1 : ℕ)
        (zlocXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D)) ιF χK g
        (sp i (katoZDYNat Z χ hχ D ψ hψ))
  /-- (5.1.1) at every level `m_i` with `S = prime(2Nd)`. -/
  side : ∀ i, SideS W ((chr i).1 : ℕ) (katoSpecS W D)
  /-- `2 ∈ S`. -/
  two_mem : 2 ∈ katoSpecS W D
  /-- The admissibility of `c, d_s` ((8.1.2), (5.2.2), 6.6; part of the cited existential). -/
  hcd_disj : Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoSpecS W D)
  hcd_six : Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1
  hd_N : Int.gcd (Z.ds : ℤ) W.N = 1
  hc_one : (Z.c : ℤ) ≡ 1 [ZMOD W.N]
  hd_one : (Z.ds : ℤ) ≡ 1 [ZMOD W.N]
  hc_gt : 1 < |(Z.c : ℤ)|
  hd_gt : 1 < |(Z.ds : ℤ)|
  /-- The choice of `ξ`: both sign projections of `δ(f, 1, ξ)` are nonzero (Kato 13.6–13.7;
  tex 6923–6929). -/
  xi : ∀ ε : ℂ, ε ^ 2 = 1 → ZD.pmPart Z ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) ≠ 0
  /-- The level is positive (the newform setting). -/
  hN : W.N ≠ 0
  /-- The characters are pairwise distinct as primitive characters. -/
  chr_inj : Function.Injective fun i =>
    (⟨(chr i).2.conductor, (chr i).2.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m)

/-- **Finitely many vanishing specializations on the data-only node** (PROVED from
`KatoYPrintedZD`; tex 7210–7217). -/
theorem spTw_y_finite_of_printedZD (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {hψ : ∀ σ, χ σ = ψ (katoCycD D σ)} {ι : Type}
    {sp : ι → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]}
    {chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m} (hP : KatoYPrintedZD Z χ hχ D ψ hψ sp chr) :
    {i | sp i (katoZDYNat Z χ hχ D ψ hψ) = 0}.Finite := by
  have hS : ∀ p ∈ katoSpecS W D, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine finite_of_katoThm13_5_2 hP.h135 (katoSpecS W D) hS
    (fun i => ⟨((chr i).1 : ℕ), (chr i).2⟩) (fun i => (chr i).1.pos)
    (fun i p hp => (hP.side i).2.2 (by
      rw [Nat.primeFactors_mul (NeZero.ne _) hP.hN]
      exact Finset.mem_union_left _ hp)) hP.chr_inj _ (fun i hi => ?_)
  obtain ⟨K, _, _, ιF, ιC, χK, g, hchr, hlink⟩ := hP.link i
  obtain ⟨ιc, hι⟩ := exists_embedding_cycZeta ((chr i).1 : ℕ)
  -- the weighted sum of the dual exponentials vanishes
  have h97 := expStarF_zlocXiZD Z hP.h97 (chr i).1.pos (hP.side i) hP.two_mem hP.hcd_disj
    hP.hcd_six hP.hd_N
  have hv : (sp i (katoZDYNat Z χ hχ D ψ hψ)) = 0 := hi
  unfold katoTwistLinkOf at hlink
  rw [hv, zero_smul, h97, ZD.pushF_tmul, map_one] at hlink
  have hsum0 : ∑ b : (ZMod ((chr i).1 : ℕ))ˣ, ιF ((χK b : Kˣ) : K) •
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ]
        (LinearMap.lTensor Z.Sf (cycSigma ((chr i).1 : ℕ) b).toLinearMap)
          (zdRXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))) = 0 := by
    rw [hlink]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.lTensor_tmul]
  -- the complex weighted sum vanishes
  have hC := sum_smul_eq_zero_of_baseChange ιF ιC (fun b => ((χK b : Kˣ) : K))
    (fun b => (LinearMap.lTensor Z.Sf (cycSigma ((chr i).1 : ℕ) b).toLinearMap)
      (zdRXiZD Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))) hsum0
    (((ZD.pmPart Z ((chr i).2 (-1))).restrictScalars ℚ).comp (ZD.perC Z ((chr i).1 : ℕ) ιc))
  simp only [← hchr] at hC
  -- Theorem 6.6 and the cancellation
  have h66 := katoThm6_6_xiZD Z hP.h66 (chr i).2 ιc hι (hP.side i) hP.hcd_disj hP.hd_N
    hP.hc_one hP.hd_one
  refine eq_zero_of_smul_eq h66 hC ?_ (hP.xi _ (dirichlet_neg_one_sq _))
  exact mul_ne_zero (smoothing_ne_zero _ hP.hc_gt) (smoothing_ne_zero _ hP.hd_gt)

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`y_{2^∞} ≠ 0` on the data-only node** (PROVED from `hsmul` and `KatoYPrintedZD`;
tex 7209–7222). -/
theorem katoZDYMj_ne_zero_of_printed (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (chr : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → Σ m : ℕ+, DirichletCharacter ℂ m)
    (hP : KatoYPrintedZD Z χ hχ D ψ hψ (Z.spTw χ hχ) chr) :
    katoZDYMj Z e D ψ hψ ≠ 0 :=
  katoZDYMj_ne_zero Z S' h2 h0 e D ψ hψ hsmul (spTw_y_finite_of_printedZD Z hP)

end ZInQ.Manuscript.RC.Even.AppE
