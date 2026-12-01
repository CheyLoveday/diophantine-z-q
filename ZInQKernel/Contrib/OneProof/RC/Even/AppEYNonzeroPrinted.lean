import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzero
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStar
import ZInQKernel.Contrib.OneProof.RC.Even.AppELValueFinite
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEval

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the finiteness input of `y ≠ 0` from printed results

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7210–7217):

> "For a finite-order cyclotomic character `ρ`, corestriction and the `ρ`-sum combine into the
> single `(χρ)`-weighted sum on the original class. Theorems 6.6 and 9.7 apply with the same
> `ξ, c, d_s`. Their smoothing factors are nonzero, since `c, d_s > 1` cannot be roots of unity.
> Theorem 13.5(2), p. 227, gives only finitely many zero `L`-values among characters supported on
> the fixed finite set `prime(2Nd)`."

This file derives the field `spTw_y_finite` of `KatoYInputs` (only finitely many specializations of
`y_{2^∞}` vanish) from

* Kato's Theorem 9.7 (p. 189) and Theorem 6.6 (p. 163), as stated verbatim on the zeta-system node
  by lane (d) (`ExpStar.KatoThm9_7`, `ExpStar.KatoThm6_6`);
* Kato's Theorem 13.5 (2) (p. 227), stated verbatim (`KatoThm13_5_2`);
* one named link `KatoSpecLink`, TRANSCRIPTION of tex 7211–7212: the specialization at `ρ`
  vanishes only if the `(χρ)`-weighted sum of the dual exponentials of the original class
  vanishes;
* the side conditions of (5.1.1), (5.2.1)–(5.2.2), (8.1.2) for the fixed `c, d_s`, the choice of the
  combination `ξ` (both sign projections of `δ(f, 1, ξ)` are nonzero, tex 6923–6929), and the
  bookkeeping of the characters (levels supported in `prime(2Nd)`; distinct primitive characters).

The zeta elements of the fixed combination `ξ = Σ n_g g` are the corresponding combinations
(`zlocXi`, `zdRXi`, `deltaXi`), and Theorems 9.7 and 6.6 pass to them by linearity
(`expStarF_zlocXi`, `katoThm6_6_xi`, PROVED).

`spTw_y_finite_of_printed` (PROVED) is the derivation; `katoYMj_ne_zero_of_printed` (PROVED) feeds
it into `katoYMj_ne_zero`. The smoothing factors are nonzero (`smoothing_ne_zero`, PROVED). The embedding `ℚ(ζ_m) → ℂ` sending
the chosen root to `e^{2πi/m}` exists (`exists_embedding_cycZeta`, PROVED).
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- The fixed finite set `prime(2Nd)` of the family (tex 7216). -/
def katoSpecS (W : KatoNewformRep E') (D : ℕ+) : Finset ℕ :=
  (2 * (D : ℕ) * W.N).primeFactors

/-- `_{c,d}z_m^{(2)}(f, 1, 1, ξ, S)` for the fixed combination `ξ = Σ n_g g` (extended by
linearity in `ξ`). -/
def zlocXi (Z : KatoZetaSystem W M) (m : ℕ) (c d : ℤ) (S : Finset ℕ) : Z.H1loc m :=
  Z.ξ.sum fun g n => n • Z.zloc m c d g S

/-- `_{c,d}z_m(f, 1, 1, ξ, S)` for the fixed combination `ξ`. -/
def zdRXi (Z : KatoZetaSystem W M) (m : ℕ) (c d : ℤ) (S : Finset ℕ) :
    TensorProduct ℚ Z.Sf (CyclotomicField m ℚ) :=
  Z.ξ.sum fun g n => n • Z.zdR m c d g S

/-- `δ(f, 1, ξ)` for the fixed combination `ξ`. -/
def deltaXi (Z : KatoZetaSystem W M) : Z.VB :=
  Z.ξ.sum fun g n => n • Z.δ g

/-- **The named link** (TRANSCRIPTION, tex 7211–7212: "corestriction and the `ρ`-sum combine into
the single `(χρ)`-weighted sum on the original class"). For each index `i` with character
`chr i = χ_x ρ_i` at level `m_i = D·2ⁿ`: if the specialization `spTw i` of `y_{2^∞}` vanishes, then
the `(χρ_i)`-weighted sum of the complex periods of the Galois conjugates of any rational `X` with
`1 ⊗ X = exp*(z_{m_i}^{(2)})` vanishes. -/
def KatoSpecLink (Z : KatoZetaSystem W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) {ι F : Type} [AddCommGroup F]
    (sp : ι → katoNAH M E' χ hχ 1 →+ F) (chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m) : Prop :=
  ∀ (i : ι) (X : TensorProduct ℚ Z.Sf (CyclotomicField ((chr i).1 : ℕ) ℚ))
    (ι : CyclotomicField ((chr i).1 : ℕ) ℚ →ₐ[ℚ] ℂ),
    ι (cycZeta ((chr i).1 : ℕ)) = Complex.exp (2 * Real.pi * Complex.I / ((chr i).1 : ℕ)) →
    (1 : ℚ_[2]) ⊗ₜ[ℚ] X = Z.expStarF ((chr i).1 : ℕ)
      (zlocXi Z ((chr i).1 : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D)) →
    sp i (katoYNat Z χ hχ D ψ hψ) = 0 →
    ∑ b : (ZMod ((chr i).1 : ℕ))ˣ, (chr i).2 b • pmPart Z ((chr i).2 (-1))
      (perC Z ((chr i).1 : ℕ) ι
        (LinearMap.lTensor Z.Sf (cycSigma ((chr i).1 : ℕ) b).toLinearMap X)) = 0

/-- **The printed inputs of the finiteness step** (printed statements asserted on the node's data,
the link, and side conditions; tex
7210–7217). -/
structure KatoYPrinted (Z : KatoZetaSystem W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) {ι F : Type} [AddCommGroup F]
    (sp : ι → katoNAH M E' χ hχ 1 →+ F) (chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The link of tex 7211–7212 (TRANSCRIPTION). -/
  link : KatoSpecLink Z χ hχ D ψ hψ sp chr
  /-- (5.1.1) at every level `m_i` with `S = prime(2Nd)`. -/
  side : ∀ i, SideS W ((chr i).1 : ℕ) (katoSpecS W D)
  /-- `2 ∈ S`. -/
  two_mem : 2 ∈ katoSpecS W D
  /-- (5.2.2) and (8.1.2) for the fixed `c, d_s`. -/
  hcd_disj : Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoSpecS W D)
  hcd_six : Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1
  hd_N : Int.gcd (Z.ds : ℤ) W.N = 1
  hc_one : (Z.c : ℤ) ≡ 1 [ZMOD W.N]
  hd_one : (Z.ds : ℤ) ≡ 1 [ZMOD W.N]
  /-- The smoothing integers are `> 1` (tex 7214). -/
  hc_gt : 1 < |(Z.c : ℤ)|
  hd_gt : 1 < |(Z.ds : ℤ)|
  /-- The choice of `ξ`: both sign projections of `δ(f, 1, ξ)` are nonzero (tex 6923–6929). -/
  xi : ∀ ε : ℂ, ε ^ 2 = 1 → pmPart Z ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXi Z) ≠ 0
  /-- The level is positive. -/
  hN : W.N ≠ 0
  /-- The characters are pairwise distinct as primitive characters. -/
  chr_inj : Function.Injective fun i =>
    (⟨(chr i).2.conductor, (chr i).2.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m)

/-- `χ(−1)² = 1` (PROVED). -/
theorem dirichlet_neg_one_sq {m : ℕ} (χ : DirichletCharacter ℂ m) : χ (-1) ^ 2 = 1 := by
  rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]

/-- **The embedding `ℚ(ζ_m) → ℂ` with `ζ ↦ e^{2πi/m}`** (PROVED). -/
theorem exists_embedding_cycZeta (m : ℕ) [NeZero m] :
    ∃ ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ,
      ι (cycZeta m) = Complex.exp (2 * Real.pi * Complex.I / m) := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζ : IsPrimitiveRoot (cycZeta m) m := IsCyclotomicExtension.zeta_spec m ℚ _
  have hexp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m))
  let pb := hζ.powerBasis ℚ
  have hgen : pb.gen = cycZeta m := hζ.powerBasis_gen ℚ
  have hmin : minpoly ℚ pb.gen = Polynomial.cyclotomic m ℚ := by
    rw [hgen]
    exact (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hroot : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m))
      (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff.mpr hexp)
  refine ⟨pb.lift _ hroot, ?_⟩
  rw [← hgen, PowerBasis.lift_gen]

omit [E'.IsElliptic] in
/-- **Theorem 9.7 for the combination `ξ`** (PROVED from `KatoThm9_7`, by linearity). -/
theorem expStarF_zlocXi (Z : KatoZetaSystem W M) (h97 : KatoThm9_7 Z) {m : ℕ} {c d : ℤ}
    {S : Finset ℕ} (hm : 1 ≤ m) (hS : SideS W m S) (h2 : 2 ∈ S)
    (hdisj : Disjoint (c * d).natAbs.primeFactors S) (h6 : Int.gcd (c * d) 6 = 1)
    (hdN : Int.gcd d W.N = 1) :
    Z.expStarF m (zlocXi Z m c d S) = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXi Z m c d S := by
  unfold zlocXi zdRXi Finsupp.sum
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, h97 m c d g S hm hS h2 hdisj h6 hdN, TensorProduct.tmul_smul]

omit [E'.IsElliptic] in
/-- **Theorem 6.6 for the combination `ξ`** (PROVED from `KatoThm6_6`, by linearity). -/
theorem katoThm6_6_xi (Z : KatoZetaSystem W M) (h66 : KatoThm6_6 Z) {m : ℕ} [NeZero m]
    {S : Finset ℕ} {c d : ℤ} (χ' : DirichletCharacter ℂ m) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ)
    (hι : ι (cycZeta m) = Complex.exp (2 * Real.pi * Complex.I / m)) (hS : SideS W m S)
    (hdisj : Disjoint (c * d).natAbs.primeFactors S) (hdN : Int.gcd d W.N = 1)
    (hc : c ≡ 1 [ZMOD W.N]) (hd : d ≡ 1 [ZMOD W.N]) :
    ∑ b : (ZMod m)ˣ, χ' b • pmPart Z (χ' (-1))
        (perC Z m ι (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap (zdRXi Z m c d S))) =
      Z.LS S m χ' • ((((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ' (c : ZMod m))) *
          ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ' (d : ZMod m)))) •
        pmPart Z (χ' (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXi Z)) := by
  unfold zdRXi deltaXi Finsupp.sum
  simp only [map_sum, map_zsmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := h66 m g S c d χ' ι hι hS hdisj hdN hc hd
  rw [map_smul] at h
  simp only [smul_comm (χ' _) (Z.ξ g)]
  rw [← Finset.smul_sum, h, smul_comm (Z.ξ g) (Z.LS S m χ'), smul_comm (Z.ξ g) (_ : ℂ)]

/-- **Finitely many vanishing specializations from the printed results** (PROVED from
`KatoYPrinted`; tex 7210–7217). -/
theorem spTw_y_finite_of_printed (Z : KatoZetaSystem W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {hψ : ∀ σ, χ σ = ψ (katoCycD D σ)} {ι F : Type} [AddCommGroup F]
    {sp : ι → katoNAH M E' χ hχ 1 →+ F} {chr : ι → Σ m : ℕ+, DirichletCharacter ℂ m}
    (hP : KatoYPrinted Z χ hχ D ψ hψ sp chr) :
    {i | sp i (katoYNat Z χ hχ D ψ hψ) = 0}.Finite := by
  have hS : ∀ p ∈ katoSpecS W D, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine finite_of_katoThm13_5_2 hP.h135 (katoSpecS W D) hS
    (fun i => ⟨((chr i).1 : ℕ), (chr i).2⟩) (fun i => (chr i).1.pos)
    (fun i p hp => (hP.side i).2.2 (by
      rw [Nat.primeFactors_mul (NeZero.ne _) hP.hN]
      exact Finset.mem_union_left _ hp)) hP.chr_inj _ (fun i hi => ?_)
  obtain ⟨ιc, hι⟩ := exists_embedding_cycZeta ((chr i).1 : ℕ)
  have h97 := expStarF_zlocXi Z hP.h97 (chr i).1.pos (hP.side i) hP.two_mem hP.hcd_disj
    hP.hcd_six hP.hd_N
  have hsum := hP.link i _ ιc hι h97.symm hi
  have h66 := katoThm6_6_xi Z hP.h66 (chr i).2 ιc hι (hP.side i) hP.hcd_disj hP.hd_N hP.hc_one
    hP.hd_one
  refine eq_zero_of_smul_eq h66 hsum ?_ (hP.xi _ (dirichlet_neg_one_sq _))
  exact mul_ne_zero (smoothing_ne_zero _ hP.hc_gt) (smoothing_ne_zero _ hP.hd_gt)

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`y_{2^∞} ≠ 0` in `Mj` from the printed results** (PROVED from `KatoYPrinted` and the
remaining fields of `KatoYInputs`; tex 7209–7222). -/
theorem katoYMj_ne_zero_of_printed (Z : KatoZetaSystem W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) (chr : Z.chiIdx → Σ m : ℕ+, DirichletCharacter ℂ m)
    (hP : KatoYPrinted Z χ hχ D ψ hψ (Z.spTw χ hχ) chr) (hinf : Infinite Z.chiIdx)
    (hker : ∀ i (x : KatoLam), katoAug x = 0 → Z.ev i x = 0)
    (hC : ∀ i (a : ℤ_[2]), Z.ev i (katoIncl (PowerSeries.C a)) = algebraMap ℚ_[2] Z.Fbar (a : ℚ_[2]))
    (hX : Function.Injective fun i => Z.ev i (katoIncl PowerSeries.X))
    (hsmul : ∀ i (l : KatoLam) (m : katoNAH M E' χ hχ 1),
      Z.spTw χ hχ i (l • m) = Z.ev i l • Z.spTw χ hχ i m) :
    katoYMj Z e D ψ hψ ≠ 0 :=
  katoYMj_ne_zero Z S' h2 h0 e D ψ hψ
    ⟨hinf, hker, hC, hX, hsmul, spTw_y_finite_of_printed Z hP⟩

/-- **`y_{2^∞} ≠ 0` with Kato's evaluation maps** (PROVED from `KatoYPrinted` and the
semilinearity `hsmul` of the specializations; tex 7209–7222). The characters are the odd
finite-order characters `katoOddChar` and the evaluations are `katoEv` (Kato 13.7: `σ ↦ κ(σ)⁻¹χ(σ)⁻¹`),
so the infinitude of the characters and the properties of the evaluations are PROVED. The
specializations `sp` are those of the zeta-system node (`(13.7.1)` on `𝐇¹(T(χ))`). -/
theorem katoYMj_ne_zero_katoEv (Z : KatoZetaSystem W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (sp : katoOddChar → katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2])
    (hsmul : ∀ ζ (l : KatoLam) (m : katoNAH M E' χ hχ 1), sp ζ (l • m) = katoEv ζ l • sp ζ m)
    (chr : katoOddChar → Σ m : ℕ+, DirichletCharacter ℂ m)
    (hP : KatoYPrinted Z χ hχ D ψ hψ sp chr) :
    katoYMj Z e D ψ hψ ≠ 0 := by
  have hinf : Infinite katoOddChar := infinite_katoOddChar
  have htm : (1 : R) ⊗ₜ[KatoLam] katoYNat Z χ hχ D ψ hψ ≠ 0 :=
    tmul_ne_zero_of_katoLam iwasawaEquiv.toRingHom iwasawaEquiv.bijective
      (fun a => RingHom.congr_fun (katoNA_hψ R) a) S' h2 h0
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
      katoEvPS (fun ζ a => katoEvPS_C ζ a)
      (fun ζ ζ' h => katoEvPoint_injective (by
        have h' : katoEvPS ζ PowerSeries.X = katoEvPS ζ' PowerSeries.X := h
        rwa [katoEvPS_X, katoEvPS_X] at h'))
      sp (fun ζ l m => hsmul ζ l m) (katoYNat Z χ hχ D ψ hψ) (spTw_y_finite_of_printed Z hP)
  intro h0'
  apply htm
  rw [← katoYMj_apply Z e D ψ hψ, h0', map_zero]

end ZInQ.Manuscript.RC.Even.AppE
