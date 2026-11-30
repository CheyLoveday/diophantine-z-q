import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.GaloisCentralEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonCentral
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Final
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3FinalAt
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarSpecConversion
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarLocalCompare
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarKernel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarSixTerm
import ZInQKernel.Contrib.OneProof.RC.Even.KatoSignLinkProof
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Lvl
import ZInQKernel.Contrib.OneProof.RC.Even.EllLocalTwoBK
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarSquareClass
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarLocalTwoII5
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoLevel
import ZInQKernel.Contrib.OneProof.K16KatoPeriodDatumDR
import ZInQKernel.Contrib.OneProof.K16KatoExpStarNative

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the shared Kato structure and the `const` field for `E_ℓ`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, the central calibration (tex 7641–7775) and
Proposition `ex:app-kato-system` (tex 6846–6889). This file assembles the receivers' field
`EllFamilyInputs.const` at one corank-zero constituent of a family for `E = E_ℓ`.

## The two structures (shared with lane (e))

* `EllKatoUniform ℓ N hℓ hNp L cE`: the data fixed before the family and the constituent. Every
  quantity entering the uniform constants `CE` (the bound of `ε_rec`) and `Ce` (the bound of `e₂`)
  lives here. Fields and labels:
  - `W`, `Mk`: the newform witness of `E_ℓ` (lane (a)) and the tower level of Kato's data node.
  - `hLev`: lane (a)'s level support `KatoLevelBCDT W`: a PRINTED chain (BCDT condition (2) and EC2 p. 194)
    plus one residual TRANSCRIPTION (the step "p ∣ N ⟺ bad reduction at p", the identification of `W`'s
    level with the level of BCDT's newform, and the good reduction of `E_ℓ` outside prime(6ℓ)); `hWN0`, `hWN`
    are PROVED from it (`katoLevel_ne_zero`, `katoLevel_primeFactors_subset`): the level is nonzero and its
    primes divide `6ℓ`, hence `2N` under the conductor pin.
  - `hAdm`: the manuscript's admissibility `Adm ℓ` (CONSUMER: Theorem 5.3's own domain, filled from the
    headline's hypothesis; not a literature node).
  - `rp`, `rm`: the rational period factors, fixed before `h` (tex 7137–7146).
  - `bε`, `hxi`: the coordinates of `δ(f, 1, ξ)` for both signs, and the choice of `ξ` with both
    sign parts of `δ(f, 1, ξ)` nonzero (CHOICE, Kato 13.6–13.7); `b_ε ≠ 0` at the sign of each
    constituent is PROVED from `hxi` and `hδ` (`EllKatoConstituent.bε_ne_zero_at`).
  - `BF`, `Bs`: bounds for `|v₂ F_E(0)|` (`F_E` is fixed before the family, tex 6868–6869) and for
    the smoothing valuations (with `e` fixed once from the level, `Bs := 2e + 2` serves every family).
  - `loc2`: for every odd `h`, the `S`-independent local data at `2` of `E_ℓ^{(h)}` in the six-term
    lane's form `EllLocalTwoII5`: finiteness of the levels (cited, as the six-term lane's `hloc`), the dual
    exponential `dexpΩ`, Bloch–Kato's local data with `dexpΩ = expStarV ∘ rat`, Kato's formula data with
    Berger Prop. II.5, p. 116 (with p. 101) and Bloch–Kato (3.7.2), p. 353 (PRINTED; the kernel remark
    `ker exp* = H¹_g` is PROVED from them), Bloch–Kato Example 3.11, (3.11.2), p. 361 and Bloch–Kato p. 352
    with (3.7.3), p. 354 (PRINTED). The kernel facts on the six-term objects are PROVED from it
    (`dexpKillsKummer_comap`, `dexpKerLeKummer_comap`).
  - `hres`: TRANSCRIPTION (`ExpStarCurveIsoNaturalII5`): for odd `h, h'` and `c ∈ ℤ₂^×` with `c² = h'/h`,
    the dual exponentials of `E^h`, `E^{h'}` correspond under the isomorphism `Ψ_c` induced by
    `(x, y) ↦ (c²x, c³y)`, up to `c^{±1}`; the square-class naturality `hNat` (mod 8 form, as
    `SquareClassNatural`) is PROVED from it (`squareClassNatural_of_curveIsoII5`).
* `EllKatoConstituent K fam x invv invR h1 hloc C eM`: the per-constituent data, parametrized by
  the six-term witness (`invv`, `invR`, `h1`, `hloc`, the held-free input `C`, and the
  identification `eM` of `C.M` with the six-term global `H¹`, which the six-term lane exposes).
  - `Zl`, `zl` (with `Z := Zl.toZetaDataWith zl`, a definition), `hDR2`, `h97`, `h66`: lane (b)'s native
    data node `KatoZetaDataLoc` with its per-coordinate local classes (free data, read only through
    `Z`; Theorem 9.7 enters at the native level-`0` class `Zl.zlocLvlAt |h|`), and the PRINTED Kato §6.3
    (pp. 161–162), Theorem 9.7 (p. 189; at `m = 4|h|`, lane (e)'s `KatoThm9_7Lvl`) and Theorem 6.6
    (p. 163). The smoothing integers of (K5),
    `c = d_s = 1 + 2^e·3N_odd·F`, depend on the family (tex 6931–6939), so the node is not uniform;
    `hcd6`, `hdN`, `hcN`, `hdN'`, `hc2`, `hd2`, `hBs` are CHOICE conjuncts of the cited existential,
    dischargeable from a (K5) choice (`smoothBound_of_K5`, `k5_*`, bundled as `k5_fields`) and
    satisfiable for every constituent with `e` fixed once from `W.N` and `Bs := 2e + 2`
    (`k5Shape_exists`).
  - `hcompat`, `hper`, `hδ`, `heB`: the period data of `Z` against the uniform `rp`, `rm`, `bε`
    (TRANSCRIPTION, tex 7128–7146), in the sign-`h` part.
  - `D := 4|h|` (a definition; `hDdvd` is PROVED), `s`, `hs`, `hs2`, `ι`, `hι`: `√h` in `ℚ(ζ_{4|h|})`
    (CHOICE; satisfiable: lane (b)'s `gaussSqrt_exists_cyclotomicField`, module
    `ZInQKernel.Contrib.OneProof.RC.Even.GaussSqrtCyc`, not imported here) and the complex embedding,
    normalized as in Kato §6.3 relative to the complex embedding of lane (b)'s base-point reading. The conductor of
    `χ_h` divides `4|h|` (`quadChar_factors_odd`). The character is DEFINED from `s`:
    `χK := cycQuadChar D s hs h hs2` and `χ := cycQuadDirichlet D s hs h hs2`, so `hχ` and the
    sign link are PROVED (`cycQuadDirichlet_apply`, `ZD.katoSignLink_cycQuad`).
  - Kato's place set is DEFINED as `S = prime(2DN)` (N the newform level; `S = katoXiS W |h|`,
    `Sk_eq`), and the smoothing integers are Kato's `Z.c`, `Z.ds`. `hcdS`, `prime(c d) ∩ S = ∅`: a
    CHOICE conjunct, dischargeable from the (K5) choice with `|h| ∣ F` (`k5_hcdS`).
  - `F`, `hF`: an entire continuation of `L(E^h, s)`; the receivers' anchor gives `hanchor`.
  - `csq`, `m`, `hcsq`, `hm`, `hℓh`: the squarefree part of `ℓh`, so the `L`-function identity is
    only ever asserted at the minimal model.
  - `hLfun`: OPEN (`KatoLFunIdentitySq`, one named input).
  - `κ`, `hT`: TRANSCRIPTION, the shared twist link (lane (c)) at the native level-`0` class
    `Zl.zlocLvlAt (ellOddLevel h) _` (Kato's `z_{4|h|}`, the level-`0` component of the odd tower;
    `D = 4|h|`), with `χK` as above.
  - `FE0`, `hFE0`, `hBF`: `F_E(0) ≠ 0` and its uniform bound.
  - `hM`: Milne's Proposition 8.1 in constrained form for the six-term place set (six-term input).
  - `z`, `b`, `hb`, `t₀`, `ht₀`, `e₁`, `e₂`, `hbasis`, `Dv`, `hDalt`, `hDtors`, `hDe`: the central
    objects of the wedge (tex 7641–7654): the integral retained class `z = 2^{c_E} F_E(Z_F)_h`, the lift
    `b` of `2z`, a generator of `T⁺`, a basis of `P/P_tors` and its determinant form. These are
    choices; their existence is manuscript text (tex 7737–7747).
  - `hcyc`: `M/M_tors` is cyclic at corank zero. Discharged at the six-term witness by `ellKato_hcyc`
    (PROVED: the six-term `EllSixTermHyp.hcyc` with the local embedding `L₂_embed_Z₂`).
  - `hE1`: `2^{−c_E} · exp*(loc₂ z) = F_E(0) · ∏_{q unused} (#E^h(𝔽_q)/q) · κ`. The left side is the
    dual exponential of the rational class `F_E(Z_F)_h = 2^{−c_E} z` (tex 6863, 7755). The field
    asserts, part by part (Kato's Theorems 9.7 and 6.6 are not part of it: they are the separate
    fields `h97`, `h66`, used alongside through `hT` and `ZD.k3Value_eq_of_kato_final`):
    (a) PRINTED (lane (b)): the (E.1) / Proposition 8.12 norm relation for the retained class in global
        Iwasawa cohomology (`katoZDE1_hE1`, under `KatoNorm812`);
    (c) TRANSCRIPTION: Kato's `zloc` is the localization at `2` of his global zeta classes (9.7 is
        printed for the image of the global zeta element), so the localization of the tower class is the
        native level-`0` class `Zl.zlocLvlAt (ellOddLevel h) _` (Kato's `z_{4|h|}`, `D = 4|h|`); route:
        level-0 restriction to `G_{ℚ(ζ_D) ⊗ ℚ₂}`, rationalized;
    (d) DERIVABLE, NOT YET PROVED: (d1) the control / specialization step: `z` (in the six-term `H¹`)
        is the level-0 specialization of Kato's Iwasawa class `2^{c_E} F_E(Z_F)` at the character `x`
        and `t = 0` (tex 7755), compatibly with localization at `2`; (d2) the cross-lane
        identification: `z` and `b` are free fields, so the existential is satisfiable only with `z`
        that specialized class and `b` its lift, and this `b` is the same one that enters lane (c)'s
        `CentralAt` (through `C.a t₀ ∧ b`). `CentralAt` does not supply this. Natively `z` becomes a
        definition (the follow-up plan);
    (e) TRANSCRIPTION: `dexp` (the dual exponential of `E^h` over `ℚ₂` in its fixed basis) is the
        `χ_h`-component of Kato's `exp*_f` after the twist by `√h`, in the basis `f₀ ⊗ √h` (the quadratic
        twist differential, tex 7199–7200); with `hT` this gives the coordinate `κ`;
    (f) COMPUTATIONS: (f1) Kato's Euler factors at the unused primes, evaluated at the constituent,
        give `#E^h(𝔽_q)/q`. The scalar identity `1 − a_q χ⁻¹ q⁻¹ + χ⁻² q⁻¹ = #E^h(𝔽_q)/q` with
        `χ = (h/q)` is PROVED (`eulerFactor_twist_eq`, from `natCard_point_ecurveTwist`); the evaluation
        of the Iwasawa-algebra factor at `x`, `t = 0` as this scalar is part of the assumed content.
        (f2) `F_E` at `t = 0` gives `FE0`: part of the assumed content (definitional once `F_E ∈ Λ` is
        in scope).
    A native version (Kato's local cohomology, `zloc` and `exp*_f` defined from the local `H¹` at `2`)
    is a follow-up after assembly.

## Consistency of `exp*`

`EllKatoConstituent.dexp`, whose valuation (K3) computes, is the dual exponential of `E^h` over `ℚ₂`
transported to the six-term local module. Kato's Theorem 9.7 (`h97`) is about `exp*_f` on
`H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1))` (the node's `expStarF`). They are different maps, linked by `hT` (Kato's
side: the twisted corestriction of `exp*_f(zloc)` is `κ`) and by part (e) of `hE1` (the six-term side).

## Why every uniform bound is satisfiable at every constituent

* `hBs`: a CHOICE conjunct. For Kato's choice (K5), `c = d_s = 1 + 2^e·3N_odd F`, `smoothBound c d =
  2e + 2` for every family (`smoothBound_of_K5`); with `e` fixed once from `W.N`, take `Bs := 2e + 2`.
  The choice exists for every family (`k5Shape_exists`).
* `hBF`: `F_E` is fixed before `F` and `G` (tex 6868–6869), so `F_E(0)` is one number for all
  constituents; take `BF := |v₂ F_E(0)|` (`hBF_of_eq`).
* `bε`, `rp`, `rm` are uniform fields: the combination `ξ` is fixed once (tex 6923–6929) and the de Rham
  and Betti data depend only on `f`, so every family's node can carry the same values.
* The (K5) facts `hcd6`, `hdN`, `hcN`, `hdN'`, `hc2`, `hd2`, `hcdS` are CHOICE conjuncts, dischargeable
  from the same choice with `D ∣ 4|h|` and `|h| ∣ F` (`k5_fields`).

## Results

* `EllKatoConstituent.dexp`: the six-term dual exponential `dexpΩ ∘ compareLocal` (a definition).
* `EllKatoConstituent.dexpKillsKummer`, `EllKatoConstituent.dexpKerLeKummer` (PROVED from the
  printed leaves through `compareLocal`).
* `EllKatoConstituent.dexp_eq_zero_iff` (PROVED): `exp*(loc₂ z) = 0 ↔ L_*(h) = 0`.
* `EllKatoConstituent.central_eq_zero_iff` (PROVED): `central (charEval u x) = 0 ↔ z` is torsion in
  the six-term global `H¹`, for lane (c)'s central conjuncts `CentralAt`.
* `EllKatoUniform.CE`, `EllKatoUniform.Ce`: the explicit uniform constants.
* `ellConst_of_kato` (PROVED: assembly): the receivers' `const` conclusion at the constituent, from
  the six-term witness, `EllKatoUniform`, `EllKatoConstituent` and `CentralAt`.
-/

universe u v w

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

/-! ## Generic transport lemmas -/

section Transport

variable {M : Type u} {M' : Type v} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup M']
  [Module ℤ_[2] M']

/-- A linear isomorphism preserves torsion (PROVED). -/
theorem mem_torsion_equiv_iff (e : M ≃ₗ[ℤ_[2]] M') (y : M) :
    e y ∈ Submodule.torsion ℤ_[2] M' ↔ y ∈ Submodule.torsion ℤ_[2] M := by
  constructor
  · intro hy
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hy
    refine (Submodule.mem_torsion_iff _).mpr ⟨r, ?_⟩
    apply e.injective
    rw [Submonoid.smul_def] at hr ⊢
    rw [map_smul, hr, map_zero]
  · intro hy
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hy
    refine (Submodule.mem_torsion_iff _).mpr ⟨r, ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [← map_smul, hr, map_zero]

/-- Cyclicity of the free part transports along a linear isomorphism (PROVED). -/
theorem cyc_equiv (e : M ≃ₗ[ℤ_[2]] M')
    (hcyc : ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M) :
    ∃ g : M', ∀ y : M', ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M' := by
  obtain ⟨g, hg⟩ := hcyc
  refine ⟨e g, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hg (e.symm y)
  refine ⟨c, ?_⟩
  have h1 : e (e.symm y - c • g) = y - c • e g := by
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]
  rw [← h1]
  exact (mem_torsion_equiv_iff e _).mpr hc

/-- `v_free` is invariant under a linear isomorphism, at a non-torsion class with cyclic free part
(PROVED). -/
theorem vfreeOf_equiv (e : M ≃ₗ[ℤ_[2]] M')
    (hcyc : ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M) {z : M}
    (hz : z ∉ Submodule.torsion ℤ_[2] M) : vfreeOf (e z) = vfreeOf z := by
  obtain ⟨g, hg⟩ := hcyc
  obtain ⟨c, hc⟩ := hg z
  have hgt : g ∉ Submodule.torsion ℤ_[2] M := by
    intro hgt
    apply hz
    have h1 : z = (z - c • g) + c • g := by abel
    rw [h1]
    exact Submodule.add_mem _ hc (Submodule.smul_mem _ c hgt)
  have hgt' : e g ∉ Submodule.torsion ℤ_[2] M' := fun h => hgt ((mem_torsion_equiv_iff e g).mp h)
  have hcyc' : ∀ y : M', ∃ c : ℤ_[2], y - c • e g ∈ Submodule.torsion ℤ_[2] M' := by
    intro y
    obtain ⟨c', hc'⟩ := hg (e.symm y)
    refine ⟨c', ?_⟩
    have h1 : e (e.symm y - c' • g) = y - c' • e g := by
      rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]
    rw [← h1]
    exact (mem_torsion_equiv_iff e _).mpr hc'
  have hc' : e z - c • e g ∈ Submodule.torsion ℤ_[2] M' := by
    have h1 : e (z - c • g) = e z - c • e g := by rw [map_sub, map_smul]
    rw [← h1]
    exact (mem_torsion_equiv_iff e _).mpr hc
  rw [vfreeOf_eq hgt' hcyc' hc', vfreeOf_eq hgt hg hc]

/-- A `ℚ₂`-valued linear map kills torsion (PROVED). -/
theorem dexp_eq_zero_of_torsion (dexp : M →ₗ[ℤ_[2]] ℚ_[2]) {y : M}
    (hy : y ∈ Submodule.torsion ℤ_[2] M) : dexp y = 0 := by
  obtain ⟨⟨r, hr⟩, hry⟩ := (Submodule.mem_torsion_iff _).mp hy
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have h1 : r • dexp y = 0 := by
    rw [← map_smul]
    have : r • y = 0 := hry
    rw [this, map_zero]
  rw [smul_eq_coe_mul] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (PadicInt.coe_eq_zero.mp h) hr0
  · exact h

end Transport

/-- **Bloch–Kato local data pulled back along a linear isomorphism** (a definition). -/
def BlochKatoLocalData.comap {HT : Type u} {HT' : Type w} [AddCommGroup HT] [Module ℤ_[2] HT]
    [AddCommGroup HT'] [Module ℤ_[2] HT'] (D : BlochKatoLocalData.{u, v} HT)
    (e : HT' ≃ₗ[ℤ_[2]] HT) : BlochKatoLocalData.{w, v} HT' where
  HV := D.HV
  rat := D.rat.comp (e : HT' →ₗ[ℤ_[2]] HT).toAddMonoidHom
  rat_smul c y := by
    show D.rat (e (c • y)) = (c : ℚ_[2]) • D.rat (e y)
    rw [map_smul, D.rat_smul]
  rat_ker y hy := (mem_torsion_equiv_iff e y).mp (D.rat_ker (e y) hy)
  expStarV := D.expStarV
  He := D.He
  Hf := D.Hf
  Hg := D.Hg

theorem BlochKatoLocalData.comap_rat {HT : Type u} {HT' : Type w} [AddCommGroup HT]
    [Module ℤ_[2] HT] [AddCommGroup HT'] [Module ℤ_[2] HT'] (D : BlochKatoLocalData.{u, v} HT)
    (e : HT' ≃ₗ[ℤ_[2]] HT) (y : HT') : (D.comap e).rat y = D.rat (e y) := rfl

/-- The printed Example (3.11.1) transports along an isomorphism carrying `K` onto `K'` (PROVED). -/
theorem BlochKatoLocalData.comap_ex3111 {HT : Type u} {HT' : Type w} [AddCommGroup HT]
    [Module ℤ_[2] HT] [AddCommGroup HT'] [Module ℤ_[2] HT'] (D : BlochKatoLocalData.{u, v} HT)
    (e : HT' ≃ₗ[ℤ_[2]] HT) {K : Submodule ℤ_[2] HT} {K' : Submodule ℤ_[2] HT'}
    (hK : K'.map (e : HT' →ₗ[ℤ_[2]] HT) = K) (h : D.BlochKatoEx3111 K) :
    (D.comap e).BlochKatoEx3111 K' := by
  have himg : (D.comap e).rat '' (K' : Set HT') = D.rat '' (K : Set HT) := by
    rw [← hK]
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨e k, ⟨k, hk, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
  show Submodule.span ℚ_[2] ((D.comap e).rat '' K') = D.He
  rw [himg]
  exact h

/-! ## Local data at `2` for one curve -/

/-- **The `S`-independent local data at `2` of one elliptic curve `E`**: finiteness of the levels
of `lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))` (cited, like the six-term lane's local finiteness), the dual exponential
`dexpΩ`, and Bloch–Kato's local data with `dexpΩ = expStarV ∘ rat` and the printed kernel leaves. -/
structure EllLocalTwo (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) where
  /-- the levels are finite (cited, as the six-term lane's local finiteness) -/
  hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)
  /-- the dual exponential in a fixed basis of `D⁰_dR` -/
  dexpΩ : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2]
  /-- Bloch–Kato's local data -/
  BK : BlochKatoLocalData.{0, 0} (sysΩ2 E hfin).L
  /-- `dexpΩ = expStarV ∘ rat` -/
  hdexp : ∀ y, dexpΩ y = BK.expStarV (BK.rat y)
  /-- the kernel remark `ker exp* = H¹_g` (at the constituents supplied by `EllLocalTwoBK.hB`, DERIVED from
  Bloch–Kato Prop. 3.8, Def. 3.10 and Berger p. 101; Berger p. 116 is a cross-check only) -/
  hB : BK.BergerKernelRemark
  /-- Bloch–Kato, Example 3.11, (3.11.2), p. 361 (PRINTED) -/
  hBK2 : BK.BlochKatoEx3112
  /-- Bloch–Kato, Example 3.11, (3.11.1), p. 361 (PRINTED; the Kummer image reading is TRANSCRIPTION) -/
  hBK1 : BK.BlochKatoEx3111 (KΩ2 E hfin)

namespace EllLocalTwo

variable {E : WeierstrassCurve ℚ} {hE : E.IsElliptic} (T : EllLocalTwo E hE)

/-- The local module `H = lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`. -/
abbrev H : Type := (sysΩ2 E T.hfin).L

/-- Its Kummer submodule `H¹_f(ℚ₂, T)`. -/
abbrev K : Submodule ℤ_[2] T.H := KΩ2 E T.hfin

/-- `exp*` kills the Kummer image (PROVED from the printed leaves). -/
theorem killsKummer : T.K ≤ LinearMap.ker T.dexpΩ :=
  T.BK.dexpKillsKummer_of_printed T.K T.dexpΩ T.hdexp T.hB T.hBK2 T.hBK1

/-- The local `e₂` of `E`. -/
def e2 : ℤ := e2Of T.K T.dexpΩ

end EllLocalTwo

namespace EllLocalTwoBK

variable {E : WeierstrassCurve ℚ} {hE : E.IsElliptic} (T : EllLocalTwoBK E hE)

/-- **The local data at `2` from the Bloch–Kato leaves** (a definition): `hB` is
`EllLocalTwoBK.hB` (DERIVED from Bloch–Kato Prop. 3.8, Def. 3.10 and Berger p. 101); the other fields are
copied. -/
def toEllLocalTwo : EllLocalTwo E hE where
  hfin := T.hfin
  dexpΩ := T.dexpΩ
  BK := T.BK
  hdexp := T.hdexp
  hB := T.hB
  hBK2 := T.hBK2
  hBK1 := T.hBK1

theorem toEllLocalTwo_dexpΩ : T.toEllLocalTwo.dexpΩ = T.dexpΩ :=
  rfl

theorem toEllLocalTwo_BK : T.toEllLocalTwo.BK = T.BK :=
  rfl

/-- The local module `H = lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))` (a definition, through `toEllLocalTwo`). -/
abbrev H : Type := T.toEllLocalTwo.H

/-- The Kummer submodule (a definition, through `toEllLocalTwo`). -/
abbrev K : Submodule ℤ_[2] T.H := T.toEllLocalTwo.K

/-- `exp*` kills the Kummer submodule (PROVED, through `toEllLocalTwo`). -/
theorem killsKummer : T.K ≤ LinearMap.ker T.dexpΩ :=
  T.toEllLocalTwo.killsKummer

/-- `e₂` of the local data (a definition, through `toEllLocalTwo`). -/
def e2 : ℤ := T.toEllLocalTwo.e2

end EllLocalTwoBK

/-- `E_ℓ^{(h)}` is elliptic at odd `h` (PROVED). -/
theorem ellE_isElliptic_of_odd {ℓ : ℕ} (hℓ : ℓ ≠ 0) {h : ℤ} (hh : Odd h) : (ellE ℓ h).IsElliptic :=
  qtwist_ecurve_isElliptic hℓ (fun h0 => by
    have h2 := Int.odd_iff.mp hh
    rw [h0] at h2
    norm_num at h2)

/-! ## The sign parts of `δ(f, 1, ξ)` at the period datum -/

/-- **The sign-`ε` part of `δ(f, 1, ξ) = Σ ξ(γ) δ(γ)` at a period datum** (a definition): the
expression of `ZD.pmPart Z ε (1 ⊗ deltaXiZD Z)` with every ingredient read off the datum. -/
def pdPmDeltaXi {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}
    (Pd : KatoPeriodDatum W) (ε : ℂ) : ℂ ⊗[ℚ] Pd.VB :=
  (((1 / 2 : ℂ) • (LinearMap.id + ε • LinearMap.baseChange ℂ Pd.ιB) :
      (ℂ ⊗[ℚ] Pd.VB) →ₗ[ℂ] (ℂ ⊗[ℚ] Pd.VB)))
    ((1 : ℂ) ⊗ₜ[ℚ] Pd.ξ.sum (fun g n => n • Pd.δ g))

/-- **The sign parts of `δ(f, 1, ξ)` at a node depend only on its period datum** (PROVED, `rfl`). -/
theorem pmPart_deltaXiZD_eq_pd {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}
    {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W} (Zl : KatoZetaDataLoc W M Pd)
    (zl : Zl.ZlocCoord) (ε : ℂ) :
    ZD.pmPart (Zl.toZetaDataWith zl) ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
      pdPmDeltaXi Pd ε :=
  rfl

/-- **A coordinate of a nonzero sign part is nonzero** (PROVED): if both sign parts of `δ(f, 1, ξ)`
are nonzero at the datum and the sign-`h` part at a node over it is `b · (1 ⊗ e_B)`, then
`b ≠ 0`. -/
theorem ne_zero_of_pmPart_deltaXi {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}
    (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
    (hxi : ∀ ε : ℂ, ε ^ 2 = 1 → pdPmDeltaXi Pd ε ≠ 0) (h : ℤ) (b : ℚ)
    (hδ : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
        (b : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h)))) :
    b ≠ 0 := by
  intro hb
  have hsq : (if 0 < h then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  apply hxi _ hsq
  rw [← pmPart_deltaXiZD_eq_pd Zl zl, hδ, hb, Rat.cast_zero, zero_smul]
  exact rfl

/-! ## The uniform structure -/

/-- **The Kato-side data of `E_ℓ` fixed before the family** (module docstring). -/
structure EllKatoUniform (ℓ N : ℕ) (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) [(Ecurve ℓ).IsElliptic]
    (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ) where
  /-- the newform of `E_ℓ` (lane (a)) -/
  W : KatoNewformRep (Ecurve ℓ)
  /-- the period and de Rham datum of the newform with Kato's de Rham comparison (Kato 9.4, p. 188), held once: every
  constituent's node is over its period datum `K.Pd` -/
  PdDR : ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatumDR W
  /-- lane (a)'s level support: a PRINTED chain (BCDT condition (2) and EC2 p. 194) plus one residual
  TRANSCRIPTION ("p ∣ N ⟺ bad reduction at p", the identification of the level with that of BCDT's
  newform, and the good reduction of `E_ℓ` outside prime(6ℓ)) -/
  hLev : ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W
  /-- the admissibility of `ℓ` (CONSUMER: Theorem 5.3's own domain, filled from the headline's hypothesis) -/
  hAdm : Adm ℓ
  /-- the tower level of Kato's data node -/
  Mk : ℕ
  [hMk : NeZero Mk]
  /-- the rational factor of `Ω^+` (fixed before `h`) -/
  rp : ℚ
  /-- the rational factor of `Ω^-` (fixed before `h`) -/
  rm : ℚ
  /-- the coordinates `b_ε` of `δ(f, 1, ξ)` in the rational bases (both signs); uniform because `ξ` is
  fixed once (tex 6923–6929) and the Betti data depend only on `f` -/
  bε : Bool → ℚ
  /-- the choice of `ξ` (CHOICE, tex 6923–6929): both sign parts of `δ(f, 1, ξ)` are nonzero. Kato,
  Astérisque 295, 13.6–13.7, pp. 226–227, prints that such a `ξ` exists, so the hypotheses stay
  satisfiable. It is exactly the per-family condition `xi` of the printed Kato bundle read at the
  period datum: the sign parts at any node over the datum are these (`pmPart_deltaXiZD_eq_pd`, by
  `rfl`), so no new content enters. `b_ε ≠ 0` at the sign of each constituent follows from it and
  `hδ` (`EllKatoConstituent.bε_ne_zero_at`) -/
  hxi : ∀ ε : ℂ, ε ^ 2 = 1 → pdPmDeltaXi PdDR.toKatoPeriodDatum ε ≠ 0
  /-- a bound for `|v₂ F_E(0)|`; satisfiable with `BF := |v₂ F_E(0)|` because `F_E` is fixed before
  the family (tex 6868–6869) -/
  BF : ℤ
  /-- a bound for the smoothing valuations; with `e` fixed once from `W.N`, `Bs := 2e + 2` serves every
  family (`smoothBound_of_K5`) -/
  Bs : ℤ
  /-- the local data at `2` for every odd twist, in the Bloch–Kato p. 352 / Berger Prop. II.5 form (finiteness
  cited; Prop. II.5 with p. 101, (3.7.2), (3.11.2) and p. 352 with (3.7.3) PRINTED; the kernel remark PROVED
  from them; the reading of the fields as Bloch–Kato's and Berger's objects TRANSCRIPTION) -/
  loc2 : ∀ (h : ℤ) (hh : Odd h), EllLocalTwoII5 (ellE ℓ h) (ellE_isElliptic_of_odd hℓ hh)
  /-- the dual exponentials of `E^h` and `E^{h'}` correspond under `Ψ_c` (`(x, y) ↦ (c²x, c³y)`, `c² = h'/h`, `c` a
  `2`-adic unit) up to `c^{±1}` (TRANSCRIPTION; tex 7199–7200: the twist differential scales by the unit `c⁻¹`) -/
  hres : ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd hℓ hh) loc2

attribute [scoped instance] EllKatoUniform.hMk

namespace EllKatoUniform

/-- **The period datum of the uniform data** (the period part of `PdDR`; every constituent's node is over it). -/
abbrev Pd {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
    {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} (K : EllKatoUniform ℓ N hℓ hNp L cE) :
    ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum K.W :=
  K.PdDR.toKatoPeriodDatum

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} (K : EllKatoUniform ℓ N hℓ hNp L cE)

open Classical in
/-- `e₂` at an odd parameter (junk `0` at an even one). -/
def e2odd (r : ℤ) : ℤ := if hr : Odd r then (K.loc2 r hr).e2 else 0

/-- **The uniform bound of `e₂`**: `Σ_{0 ≤ r < 8} |e₂(r)|`. -/
def Ce : ℤ := ∑ r ∈ Finset.range 8, |K.e2odd (r : ℤ)|

/-- **The uniform bound of `ε_rec`**: `|BF| + |Bs| + Σ_σ |v₂ b_ε(σ)| + Σ_{p ∣ 2N} (log₂(p²+1) + 1) +
|v₂ r₊| + |v₂ r₋|`. -/
def CE : ℤ :=
  |K.BF| + |K.Bs| + (|padicValRat 2 (K.bε true)| + |padicValRat 2 (K.bε false)|) +
    (∑ p ∈ (2 * N).primeFactors, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1)) +
    (|padicValRat 2 K.rp| + |padicValRat 2 K.rm|)

theorem Ce_nonneg : 0 ≤ K.Ce := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem CE_nonneg : 0 ≤ K.CE := by
  unfold CE
  have h1 : (0 : ℤ) ≤ ∑ p ∈ (2 * N).primeFactors, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have := abs_nonneg K.BF
  have := abs_nonneg (padicValRat 2 (K.bε true))
  have := abs_nonneg (padicValRat 2 (K.bε false))
  have := abs_nonneg (padicValRat 2 K.rp)
  have := abs_nonneg (padicValRat 2 K.rm)
  have := abs_nonneg K.Bs
  linarith

/-- The level is nonzero (PROVED from `hLev`: `katoLevel_ne_zero`; the statement of the former field). -/
theorem hWN0 : K.W.N ≠ 0 :=
  katoLevel_ne_zero hℓ K.W K.hLev

/-- The primes of the level are fixed places (PROVED from `hLev`: `katoLevel_primeFactors_subset`; the
statement of the former field). -/
theorem hWN : K.W.N.primeFactors ⊆ (2 * N).primeFactors :=
  katoLevel_primeFactors_subset hℓ hNp K.W K.hLev

/-- **The square-class naturality of `exp*`, mod-8 form** (PROVED from `hres`,
`squareClassNatural_of_curveIsoII5`; the statement of the former field `hNat`). -/
theorem hNat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h'), h ≡ h' [ZMOD 8] →
    ∃ (Ψ : (K.loc2 h hh).H ≃ₗ[ℤ_[2]] (K.loc2 h' hh').H) (u : ℤ_[2]ˣ),
      (K.loc2 h hh).K.map (Ψ : (K.loc2 h hh).H →ₗ[ℤ_[2]] (K.loc2 h' hh').H) = (K.loc2 h' hh').K ∧
        ∀ y, (K.loc2 h' hh').dexpΩ (Ψ y) = (u : ℤ_[2]) • (K.loc2 h hh).dexpΩ y :=
  squareClassNatural_of_curveIsoII5 (fun _ hh => ellE_isElliptic_of_odd hℓ hh) K.loc2 K.hres

/-- `e₂` depends only on the class of the odd parameter mod `8` (PROVED from `hNat` and the
printed kernel leaves). -/
theorem e2_eq_of_modEq {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (hc : h ≡ h' [ZMOD 8]) :
    (K.loc2 h hh).e2 = (K.loc2 h' hh').e2 := by
  obtain ⟨Ψ, u, hΨK, hΨd⟩ := K.hNat h h' hh hh' hc
  exact e2Of_congr (K.loc2 h hh).killsKummer (K.loc2 h' hh').killsKummer Ψ hΨK u hΨd

/-- **`e₂Bd`** (PROVED): `|e₂(h)| ≤ Ce` for every odd `h`. -/
theorem abs_e2_le (h : ℤ) (hh : Odd h) : |(K.loc2 h hh).e2| ≤ K.Ce := by
  have h8 : (0 : ℤ) < 8 := by norm_num
  set r := h % 8 with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg h (by norm_num)
  have hr8 : r < 8 := Int.emod_lt_of_pos h h8
  have hro : Odd r := by
    have h' := hh
    rw [Int.odd_iff] at h' ⊢
    rw [hr, Int.emod_emod_of_dvd h (by norm_num : (2 : ℤ) ∣ 8)]
    exact h'
  have hcong : h ≡ r [ZMOD 8] := (Int.mod_modEq h 8).symm
  have he := K.e2_eq_of_modEq hh hro hcong
  have hodd : K.e2odd r = (K.loc2 r hro).e2 := by
    unfold e2odd
    rw [dite_eq_left hro]
  have hmem : r.toNat ∈ Finset.range 8 := by
    rw [Finset.mem_range]
    omega
  have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hle : |K.e2odd ((r.toNat : ℕ) : ℤ)| ≤ K.Ce :=
    Finset.single_le_sum (f := fun r : ℕ => |K.e2odd (r : ℤ)|) (fun _ _ => abs_nonneg _) hmem
  rw [hcast, hodd] at hle
  rw [he]
  exact hle

end EllKatoUniform

/-! ## The per-constituent structure -/

/-- The smoothing valuations bounded by `Bs`: `Σ_{n ∈ {c, d}} (|v₂(n² − n)| + |v₂(n² + n)|)`. -/
def smoothBound (c d : ℕ) : ℤ :=
  |padicValRat 2 ((((c : ℤ) : ℚ)) ^ 2 - ((c : ℤ) : ℚ))| +
    |padicValRat 2 ((((c : ℤ) : ℚ)) ^ 2 + ((c : ℤ) : ℚ))| +
    |padicValRat 2 ((((d : ℤ) : ℚ)) ^ 2 - ((d : ℤ) : ℚ))| +
    |padicValRat 2 ((((d : ℤ) : ℚ)) ^ 2 + ((d : ℤ) : ℚ))|

/-- The six-term place set `act ∪ unused ∪ fix` of a constituent. -/
abbrev famS (N : ℕ) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : Finset ℕ :=
  ellS N (fam.h x) (unusedPrimes fam.support (fam.h x))

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The six-term dual exponential at a constituent**: `dexpΩ ∘ compareLocal` (a definition). -/
def ellDexp (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x)) :
    (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L →ₗ[ℤ_[2]]
      ℚ_[2] :=
  (K.loc2 (fam.h x) (fam.odd x)).dexpΩ ∘ₗ
    ((compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) hM
      (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (K.loc2 (fam.h x) (fam.odd x)).hfin) :
      (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
        →ₗ[ℤ_[2]] (K.loc2 (fam.h x) (fam.odd x)).H)

/-- The odd level `|h|` of a constituent, as a positive natural number (a definition). -/
def ellOddLevel (h : ℤ) (h0 : h ≠ 0) : ℕ+ :=
  ⟨h.natAbs, Int.natAbs_pos.mpr h0⟩

theorem ellOddLevel_coe (h : ℤ) (h0 : h ≠ 0) : ((ellOddLevel h h0 : ℕ+) : ℕ) = h.natAbs :=
  rfl

/-- The odd level is odd (PROVED). -/
theorem ellOddLevel_odd {h : ℤ} (h0 : h ≠ 0) (hodd : Odd h) : Odd ((ellOddLevel h h0 : ℕ+) : ℕ) :=
  Int.natAbs_odd.mpr hodd

/-- `4|h| ≠ 0` for a constituent (PROVED). -/
theorem four_natAbs_neZero {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    NeZero (4 * (fam.h x).natAbs) :=
  ⟨Nat.mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero)⟩

attribute [scoped instance] four_natAbs_neZero

/-- **The node with Kato's native `exp*_f`**: the pre-node `Zl₀` completed by `katoExpStarFNative K.PdDR Zl₀`
(Kato 9.3's `exp*` through the bridge, under the headline's leaf binders `TateSenH1` and `V2DeRhamLeaf`). -/
abbrev katoNodeOf (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W K.Mk K.Pd) :
    ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLoc K.W K.Mk K.Pd :=
  Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)

/-- **The per-constituent Kato data for `E_ℓ`**, parametrized by the six-term witness (module
docstring). -/
structure EllKatoConstituent (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (C : CentralLengthGalois)
    (eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) where
  /-- Kato's native data node of the family (lane (b)'s `KatoZetaDataLoc`); the node of the family is
  `Z := Zl.toZetaDataWith zl` (a definition); its smoothing integers are those of (K5) -/
  Zl₀ : KatoZetaDataLocPre K.W K.Mk K.Pd
  /-- the per-coordinate local classes (free data; read only through `Z := Zl.toZetaDataWith zl`; no
  field of this structure reads them, and Theorem 9.7 enters at the native class `Zl.zlocLvlAt`) -/
  zl : (katoNodeOf K Zl₀).ZlocCoord
  /-- Kato §6.3, pp. 161–162 (PRINTED, with TRANSCRIPTION steps) -/
  hDR2 : ZD.KatoDeRhamFacts2 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- Kato, Theorem 9.7, p. 189, at the level `m = 4D′` for the combination `ξ`, on lane (b)'s native
  level-`0` class `Zl.zlocLvlAt D′` (PRINTED, `ξ`-summed instance; lane (e)'s `ZD.KatoThm9_7Lvl`), about
  Kato's `exp*_f`; it reaches `dexp` only through `hT` and part (e) of `hE1` -/
  h97 : ZD.KatoThm9_7Lvl (katoNodeOf K Zl₀)
  /-- Kato, Theorem 6.6, p. 163 (PRINTED, verbatim) -/
  h66 : ZD.KatoThm6_6 ((katoNodeOf K Zl₀).toZetaDataWith zl)
  /-- (K5) for `Z.c`, `Z.ds` (CHOICE conjunct, dischargeable from a (K5) choice: `k5_fields`) -/
  hcd6 : Int.gcd ((((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ)) 6 = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN : Int.gcd (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) K.W.N = 1
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hcN : (((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- (K5) (CHOICE conjunct: `k5_fields`) -/
  hdN' : (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N]
  /-- `c² ≠ 1` ((K5): `c > 1`; CHOICE conjunct: `k5_fields`) -/
  hc2 : (((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1
  /-- `d² ≠ 1` ((K5): `d_s > 1`; CHOICE conjunct: `k5_fields`) -/
  hd2 : (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1
  /-- the smoothing valuations are bounded uniformly (CHOICE conjunct, dischargeable from a (K5)
  choice: `smoothBound_of_K5` gives `2e + 2` for every family, with `e` fixed once; `k5_fields`) -/
  hBs : smoothBound ((katoNodeOf K Zl₀).toZetaDataWith zl).c ((katoNodeOf K Zl₀).toZetaDataWith zl).ds ≤ K.Bs
  /-- the period comparison with the uniform factors at the sign of `h` (TRANSCRIPTION, tex 7137–7146, at the
  sign of `h`; derived by Route A, `EllKatoUniform.routeA_compatAt`) -/
  hcompat : ZD.KatoPeriodCompatAt ((katoNodeOf K Zl₀).toZetaDataWith zl) L.Ωp L.Ωm K.rp K.rm (fam.h x)
  /-- the period of `f₀` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hper : ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) (((katoNodeOf K Zl₀).toZetaDataWith zl).perf ((katoNodeOf K Zl₀).toZetaDataWith zl).f₀) =
    ((katoNodeOf K Zl₀).toZetaDataWith zl).Ωper (decide (0 < fam.h x)) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the coordinate of `δ(f, 1, ξ)` in the sign-`h` part (TRANSCRIPTION, tex 7128–7146) -/
  hδ : ZD.pmPart ((katoNodeOf K Zl₀).toZetaDataWith zl) (if 0 < fam.h x then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD ((katoNodeOf K Zl₀).toZetaDataWith zl)) =
    (K.bε (decide (0 < fam.h x)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)))
  /-- the rational basis vector of the sign-`h` part is nonzero (TRANSCRIPTION) -/
  heB : ((katoNodeOf K Zl₀).toZetaDataWith zl).eB (decide (0 < fam.h x)) ≠ 0
  /-- `√h ∈ ℚ(ζ_D)`, `D = 4|h|` (CHOICE; satisfiable: lane (b)'s `gaussSqrt_exists_cyclotomicField`,
  module `ZInQKernel.Contrib.OneProof.RC.Even.GaussSqrtCyc`, not imported here) -/
  s : CyclotomicField (4 * (fam.h x).natAbs) ℚ
  /-- `s ≠ 0` -/
  hs : s ≠ 0
  /-- `s² = h` -/
  hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField (4 * (fam.h x).natAbs) ℚ) ((fam.h x : ℤ) : ℚ)
  /-- the complex embedding of `ℚ(ζ_D)` -/
  ι : CyclotomicField (4 * (fam.h x).natAbs) ℚ →ₐ[ℚ] ℂ
  /-- `ι(ζ_D) = e^{2πi/D}` (the convention of Kato §6.3) -/
  hι : ι (cycZeta (4 * (fam.h x).natAbs)) = Complex.exp (2 * Real.pi * Complex.I / ((4 * (fam.h x).natAbs : ℕ) : ℂ))
  /-- CHOICE: (K5) disjointness from the place set `S = prime(2DN)` at which Kato's statements are
  instantiated -/
  hcdS : Disjoint ((((katoNodeOf K Zl₀).toZetaDataWith zl).c : ℤ) * (((katoNodeOf K Zl₀).toZetaDataWith zl).ds : ℤ)).natAbs.primeFactors (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors
  /-- an entire continuation of `L(E^h, s)` -/
  F : ℂ → ℂ
  /-- `F` continues `L(E^h, s)` (the receivers' anchor applies to it) -/
  hF : IsLContinuation (qtwist (Ecurve ℓ) (fam.h x)) F
  /-- the squarefree part of `ℓh` -/
  csq : ℤ
  /-- `ℓh = csq · m²` -/
  m : ℤ
  /-- `csq` is squarefree (the minimal model) -/
  hcsq : Squarefree csq
  /-- `m ≠ 0` -/
  hm : m ≠ 0
  /-- `ℓh = csq · m²` -/
  hℓh : (ℓ : ℤ) * fam.h x = csq * m ^ 2
  /-- the `L`-function identity at the minimal model (OPEN; one named input) -/
  hLfun : ZD.KatoLFunIdentitySq ((katoNodeOf K Zl₀).toZetaDataWith zl) (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors (4 * (fam.h x).natAbs)
    (cycQuadDirichlet (4 * (fam.h x).natAbs) s hs ((fam.h x : ℤ) : ℚ) hs2) (F 1) csq
  /-- the coordinate of the level-`D` specialization -/
  κ : ℚ_[2]
  /-- the shared twist link at the native level-`0` class `Zl.zlocLvlAt |h|` (TRANSCRIPTION, tex
  7211–7212) -/
  hT : katoTwistLinkOf ((katoNodeOf K Zl₀).toZetaDataWith zl) (4 * (fam.h x).natAbs)
    ((katoNodeOf K Zl₀).zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar (4 * (fam.h x).natAbs) s hs ((fam.h x : ℤ) : ℚ) hs2)
    ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)
  /-- `F_E(0)` -/
  FE0 : ℚ_[2]
  /-- `F_E(0) ≠ 0` (tex 6868) -/
  hFE0 : FE0 ≠ 0
  /-- the uniform bound of `|v₂ F_E(0)|` -/
  hBF : |FE0.valuation| ≤ K.BF
  /-- Milne's Proposition 8.1, constrained form, at the six-term place set (six-term input) -/
  hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x)
  /-- the integral retained class `z = 2^{c_E} F_E(Z_F)_h` in `H¹_glob` (tex 7755) -/
  z : C.M
  /-- the lift `b` of `2z` to `P = H¹(C_h⁺)` (tex 7519–7521) -/
  b : C.P
  /-- `π b = 2z` -/
  hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) = (2 : ℤ_[2]) • z
  /-- a generator of `T⁺` (manuscript text, tex 7737) -/
  t₀ : C.Tp
  /-- `T⁺ = ℤ₂ t₀` -/
  ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤
  /-- a basis of `P/P_tors` (manuscript text, tex 7645) -/
  e₁ : C.P
  /-- a basis of `P/P_tors` -/
  e₂ : C.P
  /-- `(e₁, e₂)` spans `P` modulo torsion -/
  hbasis : ∀ v : C.P, ∃ c₁ c₂ : ℤ_[2], v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P
  /-- the determinant form of `P/P_tors` in the basis `(e₁, e₂)` (a choice) -/
  Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2]
  /-- alternating -/
  hDalt : ∀ v, Dv v v = 0
  /-- kills torsion -/
  hDtors : ∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0
  /-- normalized -/
  hDe : Dv e₁ e₂ = 1
  /-- `H¹_glob/tors` is cyclic at corank zero (discharged at the six-term witness by `ellKato_hcyc`) -/
  hcyc : ∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M
  /-- the central (E.1) for the rational class `2^{−c_E} z`. Parts (module docstring): (a) PRINTED, lane
  (b)'s (E.1) / 8.12 in global Iwasawa cohomology; (c) TRANSCRIPTION, `zloc` is the localization of the
  global zeta classes; (d) DERIVABLE, NOT YET PROVED, specialization of the Iwasawa class to the
  six-term class `z` at `x`, `t = 0`, compatibly with localization, together with the cross-lane
  identification of the free `z`, `b` with that class and its lift (the `b` of `CentralAt`); (e)
  TRANSCRIPTION, `dexp` is the `χ_h`-component of `exp*_f` in the basis `f₀ ⊗ √h`; (f) computations:
  Euler factors at the constituent (scalar identity PROVED, `eulerFactor_twist_eq`; evaluation
  assumed) and `F_E(0)` (assumed). Kato 9.7 / 6.6 are the separate fields `h97`, `h66`. -/
  hE1 : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc hM
      ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM z)) =
    FE0 * (∏ q ∈ unusedPrimes fam.support (fam.h x),
      (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2])) * κ

/-- **The node of the structure**: `Zl₀` with Kato's native `exp*_f` (`katoNodeOf`). -/
abbrev EllKatoConstituent.Zl {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOf K Kx.Zl₀

/-! ## Facts about the unused primes -/

/-- An unused prime is prime (PROVED). -/
theorem prime_of_mem_unused {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {q : ℕ}
    (hq : q ∈ unusedPrimes fam.support (fam.h x)) : q.Prime := by
  simp only [unusedPrimes, BinaryFamily.support, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Nat.mem_primeFactors] at hq
  obtain ⟨⟨_, hqp, -, -⟩, -⟩ := hq
  exact hqp

/-- An unused prime is odd (PROVED: `2` is a fixed place). -/
theorem odd_of_mem_unused {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    {q : ℕ} (hq : q ∈ unusedPrimes fam.support (fam.h x)) : Odd q := by
  rcases (prime_of_mem_unused fam x hq).eq_two_or_odd' with h2 | h2
  · exact absurd (h2 ▸ two_mem_fix hN) (Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq)
  · exact h2

/-- The point counts at the unused primes are positive (PROVED). -/
theorem reductionCount_ne_zero {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (W : WeierstrassCurve ℤ) {q : ℕ} (hq : q ∈ unusedPrimes fam.support (fam.h x)) :
    ellReductionCount W q ≠ 0 := by
  have _inst : Fact q.Prime := ⟨prime_of_mem_unused fam x hq⟩
  exact (natCard_point_pos W).ne'

/-- The values of `cycQuadChar` are `±1` (PROVED). -/
theorem cycQuadChar_val {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = 1 ∨ ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = -1 := by
  classical
  unfold cycQuadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · left; rfl
  · right; rfl

namespace EllKatoConstituent

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
  (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)

/-- **O1 at the constituent** (PROVED from the leaves `TateSenH1`, `V2DeRhamLeaf (Ecurve ℓ)`; no posit): the node's
`exp*_f` is Galois-equivariant (`katoExpStarEquivariant_native`). -/
theorem katoExpStarEquivariant (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1) (hLC : V2DeRhamLeaf (Ecurve ℓ)) :
    ZInQ.Manuscript.RC.KatoSupport.KatoExpStarEquivariant Kx.Zl :=
  ZInQ.Manuscript.RC.KatoSupport.katoExpStarEquivariant_native K.PdDR Kx.Zl₀ hTS hLC

/-- **`b_ε ≠ 0` at the constituent's sign** (PROVED from the choice of `ξ`, `K.hxi`, and `hδ`). -/
theorem bε_ne_zero_at (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) :
    K.bε (decide (0 < fam.h x)) ≠ 0 :=
  ne_zero_of_pmPart_deltaXi (katoNodeOf K Kx.Zl₀) Kx.zl K.hxi (fam.h x) _ Kx.hδ

/-- **Kato's data node of the family** (a definition): `Zl.toZetaDataWith zl`. -/
abbrev Z : KatoZetaData K.W K.Mk :=
  Kx.Zl.toZetaDataWith Kx.zl

/-- **The level of the character**, `D = 4|h|` (a definition). -/
abbrev D (_Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) : ℕ :=
  4 * (fam.h x).natAbs

/-- `D ∣ 4|h|` (PROVED; `D = 4|h|`). -/
theorem hDdvd : Kx.D ∣ 4 * (fam.h x).natAbs :=
  dvd_rfl

/-- The odd level `|h|` (a definition). -/
abbrev Dodd (_Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) : ℕ+ :=
  ellOddLevel (fam.h x) (fam.sqfree x).ne_zero

/-- **K3's local class**: lane (b)'s native level-`0` class at `D = 4|h|` (a definition). -/
abbrev zl₀ : Kx.Z.H1loc Kx.D :=
  Kx.Zl.zlocLvlAt Kx.Dodd (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x))

/-- **The six-term dual exponential of the constituent** (a definition, `dexpΩ ∘ compareLocal`). It is
the dual exponential of `E^h` over `ℚ₂`, not Kato's `exp*_f`; the two are linked by `hT` and part (e) of
`hE1`. -/
def dexp : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
      →ₗ[ℤ_[2]] ℚ_[2] :=
  ellDexp K fam x invv invR hloc Kx.hM

/-- The comparison of the local modules at `2` (Milne hypotheses). -/
abbrev cmp : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
      ≃ₗ[ℤ_[2]] (K.loc2 (fam.h x) (fam.odd x)).H :=
  compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) Kx.hM
    (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (K.loc2 (fam.h x) (fam.odd x)).hfin

theorem dexp_apply (y : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L) :
    Kx.dexp y = (K.loc2 (fam.h x) (fam.odd x)).dexpΩ (Kx.cmp y) := rfl

/-- `compareLocal` carries `K₂` onto the Kummer submodule (PROVED). -/
theorem map_K₂_cmp :
    (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))).map
      (Kx.cmp : _ →ₗ[ℤ_[2]] (K.loc2 (fam.h x) (fam.odd x)).H) = (K.loc2 (fam.h x) (fam.odd x)).K :=
  map_K₂_compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) Kx.hM
    (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (K.loc2 (fam.h x) (fam.odd x)).hfin

/-- Bloch–Kato's local data on the six-term local module (pulled back along `compareLocal`). -/
def bk : BlochKatoLocalData.{0, 0} (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L :=
  (K.loc2 (fam.h x) (fam.odd x)).BK.comap Kx.cmp

theorem dexp_eq_bk (y : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L) :
    Kx.dexp y = Kx.bk.expStarV (Kx.bk.rat y) :=
  (K.loc2 (fam.h x) (fam.odd x)).hdexp (Kx.cmp y)

/-- **`exp*` kills `K₂ = H¹_f(ℚ₂, T)`** on the six-term objects (PROVED from the printed leaves, through
`compareLocal`: `dexpKillsKummer_comap`). -/
theorem dexpKillsKummer : DexpKillsKummer Kx.dexp (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR
    hloc (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) :=
  (K.loc2 (fam.h x) (fam.odd x)).dexpKillsKummer_comap Kx.cmp Kx.map_K₂_cmp

/-- **`ker exp* ≤ K₂`** on the six-term objects (PROVED from the printed leaves, through `compareLocal`:
`dexpKerLeKummer_comap`; no torsion-freeness hypothesis). -/
theorem dexpKerLeKummer : DexpKerLeKummer Kx.dexp (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR
    hloc (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) :=
  (K.loc2 (fam.h x) (fam.odd x)).dexpKerLeKummer_comap Kx.cmp Kx.map_K₂_cmp

/-- **The six-term `e₂` is the uniform family's `e₂`** (PROVED: `e₂` does not depend on `S`). -/
theorem e2_eq : e2Of (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) Kx.dexp =
      (K.loc2 (fam.h x) (fam.odd x)).e2 :=
  e2Of_K₂_eq (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) Kx.hM
    (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (K.loc2 (fam.h x) (fam.odd x)).hfin (K.loc2 (fam.h x) (fam.odd x)).dexpΩ
    (K.loc2 (fam.h x) (fam.odd x)).killsKummer

/-! ### The character, the smoothing factor and Kato's place set -/

/-- Kato's place set `S = prime(2DN)`. -/
abbrev Sk : Finset ℕ := (2 * Kx.D * K.W.N).primeFactors

/-- The quadratic character of `√h` (DEFINED from `s`). -/
abbrev χK : (ZMod Kx.D)ˣ →* ℚˣ := cycQuadChar Kx.D Kx.s Kx.hs ((fam.h x : ℤ) : ℚ) Kx.hs2

/-- Its `ℂ`-valued Dirichlet character. -/
abbrev χ : DirichletCharacter ℂ Kx.D := cycQuadDirichlet Kx.D Kx.s Kx.hs ((fam.h x : ℤ) : ℚ) Kx.hs2

theorem Z_c_ne_zero : Kx.Z.c ≠ 0 := by
  intro h0
  have h := Kx.hcd6
  rw [h0] at h
  norm_num at h

theorem Z_ds_ne_zero : Kx.Z.ds ≠ 0 := by
  intro h0
  have h := Kx.hcd6
  rw [h0] at h
  norm_num at h

theorem c_sq_ne_one : (((Kx.Z.c : ℤ) : ℚ)) ^ 2 ≠ 1 := by
  intro h
  apply Kx.hc2
  exact_mod_cast h

theorem d_sq_ne_one : (((Kx.Z.ds : ℤ) : ℚ)) ^ 2 ≠ 1 := by
  intro h
  apply Kx.hd2
  exact_mod_cast h

theorem WD_ne_zero : 2 * Kx.D * K.W.N ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne Kx.D)) K.hWN0

/-- `c` and `d` are prime to the conductor (PROVED from (K5)). -/
theorem coprime_of_mem {n : ℕ} (hn : n = Kx.Z.c ∨ n = Kx.Z.ds) : Nat.Coprime n Kx.D := by
  have hcd0 : ((Kx.Z.c : ℤ) * (Kx.Z.ds : ℤ)).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact mul_ne_zero (by exact_mod_cast Kx.Z_c_ne_zero) (by exact_mod_cast Kx.Z_ds_ne_zero)
  apply Nat.coprime_of_dvd
  intro p hp hpn hpD
  have hcd : n ∣ ((Kx.Z.c : ℤ) * (Kx.Z.ds : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rcases hn with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have h1 : p ∈ ((Kx.Z.c : ℤ) * (Kx.Z.ds : ℤ)).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpn.trans hcd, hcd0⟩
  have h2 : p ∈ (2 * Kx.D * K.W.N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpD.trans ⟨2 * K.W.N, by ring⟩, Kx.WD_ne_zero⟩
  exact Finset.disjoint_left.mp Kx.hcdS h1 h2

/-- `χ(c)` as a rational number. -/
def qc : ℚ := ((Kx.χK (ZMod.unitOfCoprime Kx.Z.c (Kx.coprime_of_mem (Or.inl rfl))) : ℚˣ) : ℚ)

/-- `χ(d)` as a rational number. -/
def qd : ℚ := ((Kx.χK (ZMod.unitOfCoprime Kx.Z.ds (Kx.coprime_of_mem (Or.inr rfl))) : ℚˣ) : ℚ)

/-- The smoothing factor `s_F = (c² − c χ(c)) (d² − d χ(d))` (tex (K6)). -/
def sF : ℚ :=
  ((((Kx.Z.c : ℤ) : ℚ)) ^ 2 - ((Kx.Z.c : ℤ) : ℚ) * Kx.qc) *
    ((((Kx.Z.ds : ℤ) : ℚ)) ^ 2 - ((Kx.Z.ds : ℤ) : ℚ) * Kx.qd)

theorem χ_c : Kx.χ (((Kx.Z.c : ℤ)) : ZMod Kx.D) = (Kx.qc : ℂ) := by
  have h1 : (((Kx.Z.c : ℤ)) : ZMod Kx.D) =
      ((ZMod.unitOfCoprime Kx.Z.c (Kx.coprime_of_mem (Or.inl rfl)) : (ZMod Kx.D)ˣ) : ZMod Kx.D) := by
    rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
  rw [h1]
  exact cycQuadDirichlet_apply Kx.hs Kx.hs2 _

theorem χ_d : Kx.χ (((Kx.Z.ds : ℤ)) : ZMod Kx.D) = (Kx.qd : ℂ) := by
  have h1 : (((Kx.Z.ds : ℤ)) : ZMod Kx.D) =
      ((ZMod.unitOfCoprime Kx.Z.ds (Kx.coprime_of_mem (Or.inr rfl)) : (ZMod Kx.D)ˣ) : ZMod Kx.D) := by
    rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
  rw [h1]
  exact cycQuadDirichlet_apply Kx.hs Kx.hs2 _

theorem hsF : (((Kx.Z.c : ℤ) : ℂ) ^ 2 - ((Kx.Z.c : ℤ) : ℂ) * starRingEnd ℂ (Kx.χ (((Kx.Z.c : ℤ)) : ZMod Kx.D))) *
      (((Kx.Z.ds : ℤ) : ℂ) ^ 2 - ((Kx.Z.ds : ℤ) : ℂ) * starRingEnd ℂ (Kx.χ (((Kx.Z.ds : ℤ)) : ZMod Kx.D))) =
      (Kx.sF : ℂ) :=
  smoothing_eq_rat Kx.χ (Kx.Z.c : ℤ) (Kx.Z.ds : ℤ) Kx.qc Kx.qd Kx.χ_c Kx.χ_d

/-- One smoothing factor `n² − n q` with `q = ±1`, `n² ≠ 1`, is nonzero and its valuation is bounded by
the two candidates (PROVED). -/
theorem smoothing_factor {n q : ℚ} (hq : q = 1 ∨ q = -1) (hn0 : n ≠ 0) (hn2 : n ^ 2 ≠ 1) :
    n ^ 2 - n * q ≠ 0 ∧
      |padicValRat 2 (n ^ 2 - n * q)| ≤
        |padicValRat 2 (n ^ 2 - n)| + |padicValRat 2 (n ^ 2 + n)| := by
  have hnq : n ≠ q := by
    rintro rfl
    rcases hq with h | h <;> rw [h] at hn2 <;> norm_num at hn2
  refine ⟨?_, ?_⟩
  · have : n ^ 2 - n * q = n * (n - q) := by ring
    rw [this]
    exact mul_ne_zero hn0 (sub_ne_zero.mpr hnq)
  · rcases hq with rfl | rfl
    · rw [mul_one]
      have := abs_nonneg (padicValRat 2 (n ^ 2 + n))
      linarith
    · rw [show n ^ 2 - n * -1 = n ^ 2 + n by ring]
      have := abs_nonneg (padicValRat 2 (n ^ 2 - n))
      linarith

theorem qc_val : Kx.qc = 1 ∨ Kx.qc = -1 := cycQuadChar_val Kx.hs Kx.hs2 _

theorem qd_val : Kx.qd = 1 ∨ Kx.qd = -1 := cycQuadChar_val Kx.hs Kx.hs2 _

theorem sF_ne_zero : Kx.sF ≠ 0 :=
  mul_ne_zero
    (smoothing_factor Kx.qc_val (by exact_mod_cast Kx.Z_c_ne_zero) Kx.c_sq_ne_one).1
    (smoothing_factor Kx.qd_val (by exact_mod_cast Kx.Z_ds_ne_zero) Kx.d_sq_ne_one).1

/-- **`|v₂ s_F| ≤ Bs`** (PROVED). -/
theorem abs_sF_le : |padicValRat 2 Kx.sF| ≤ K.Bs := by
  have hc := smoothing_factor Kx.qc_val (by exact_mod_cast Kx.Z_c_ne_zero) Kx.c_sq_ne_one
  have hd := smoothing_factor Kx.qd_val (by exact_mod_cast Kx.Z_ds_ne_zero) Kx.d_sq_ne_one
  have hB := Kx.hBs
  unfold smoothBound at hB
  unfold sF
  rw [padicValRat.mul hc.1 hd.1]
  have := abs_add_le (padicValRat 2 ((((Kx.Z.c : ℤ) : ℚ)) ^ 2 - ((Kx.Z.c : ℤ) : ℚ) * Kx.qc))
    (padicValRat 2 ((((Kx.Z.ds : ℤ) : ℚ)) ^ 2 - ((Kx.Z.ds : ℤ) : ℚ) * Kx.qd))
  linarith [hc.2, hd.2, hB]

/-- Kato's side conditions on `S = prime(2DN)` (PROVED). -/
theorem sideS : SideS K.W Kx.D Kx.Sk :=
  ⟨⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨Kx.D * K.W.N, by ring⟩, Kx.WD_ne_zero⟩⟩,
    fun _ hq => Nat.prime_of_mem_primeFactors hq,
    Nat.primeFactors_mono ⟨2, by ring⟩ Kx.WD_ne_zero⟩

theorem two_mem_Sk : 2 ∈ Kx.Sk :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨Kx.D * K.W.N, by ring⟩, Kx.WD_ne_zero⟩

/-- Kato's place set is `katoXiS W |h|` (PROVED: `prime(2·4|h|·N) = prime(2|h|N)`). -/
theorem Sk_eq : Kx.Sk = ZD.katoXiS K.W Kx.Dodd :=
  ZD.katoXiS_four_mul K.W Kx.Dodd

/-- **Theorem 9.7 at K3's local class** (PROVED from the field `h97`, lane (e)'s `KatoThm9_7Lvl` at
`D′ = |h|`): `exp*_f(zl₀) = 1 ⊗ Σ_g ξ(g) zdR_{4|h|}(c, d_s, g, prime(2|h|N))`. -/
theorem h97₀ : Kx.Z.expStarF Kx.D Kx.zl₀ =
    (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Kx.Z Kx.D (Kx.Z.c : ℤ) (Kx.Z.ds : ℤ) Kx.Sk := by
  have h := Kx.h97 Kx.Dodd (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x))
    (Kx.Sk_eq ▸ Kx.sideS) (Kx.Sk_eq ▸ Kx.two_mem_Sk) (Kx.Sk_eq ▸ Kx.hcdS) Kx.hcd6 Kx.hdN
  rw [← Kx.Sk_eq] at h
  exact h

/-- Every prime of `S = prime(2DN)` is a fixed place or divides `h` (PROVED). -/
theorem Sk_cover : ∀ p ∈ Kx.Sk, p ∈ (2 * N).primeFactors ∨ (p : ℤ) ∣ fam.h x := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h2 : 2 ∈ (2 * N).primeFactors := two_mem_fix hNp.ne_zero
  rcases (Nat.Prime.dvd_mul hpp).mp hpd with h12 | hW
  · rcases (Nat.Prime.dvd_mul hpp).mp h12 with h2' | hD
    · left
      rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2']
      exact h2
    · rcases (Nat.Prime.dvd_mul hpp).mp (hD.trans Kx.hDdvd) with h4 | hh
      · left
        have h4' : p ∣ 2 ^ 2 := by norm_num; exact h4
        rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h4')]
        exact h2
      · right
        exact Int.natCast_dvd.mpr hh
  · left
    exact K.hWN (Nat.mem_primeFactors.mpr ⟨hpp, hW, K.hWN0⟩)

/-! ### (K3) -/

/-- **The (K3) value at the constituent** (PROVED from the named inputs through
`ZD.k3Value_eq_of_kato_final`, with `k = 0` and the rational class `2^{−c_E} z`). -/
theorem k3_value :
    0 < eulerAtS (twistModel Kx.csq) Kx.Sk ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      ((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM Kx.z)) =
        k3Value 0 Kx.FE0 (unusedPrimes fam.support (fam.h x))
          (fun q => ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) Kx.sF
          (K.bε (decide (0 < fam.h x)))
          (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))
          (L.Lstar (fam.h x)) (fam.h x) := by
  have hh0 : fam.h x ≠ 0 := (fam.sqfree x).ne_zero
  have hs2' : Kx.s ^ 2 = ((fam.h x : ℤ) : CyclotomicField Kx.D ℚ) := by
    rw [Kx.hs2]
    exact map_intCast _ _
  have hanchor : ((L.Lstar (fam.h x) : ℚ) : ℂ) = (Real.sqrt |((fam.h x : ℤ) : ℝ)| : ℂ) * Kx.F 1 /
      (((if 0 < fam.h x then L.Ωp else L.Ωm : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_ratCast]
    exact L.anchor (fam.h x) hh0 Kx.F Kx.hF
  have hE1 : ((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      h1 (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM Kx.z)) =
      ((2 : ℚ_[2]) ^ 0)⁻¹ * Kx.FE0 * (∏ q ∈ unusedPrimes fam.support (fam.h x),
        (((((fun q => ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) q : ℕ) : ℚ) / q : ℚ) : ℚ_[2])) *
          Kx.κ := by
    rw [pow_zero, inv_one, one_mul]
    exact Kx.hE1
  exact ZD.k3Value_eq_of_kato_final_at Kx.Z Kx.hDR2 Kx.h66 L.Ωp L.Ωm L.Ωp_pos L.Ωm_pos K.rp K.rm
    Kx.D (Kx.Z.c : ℤ) (Kx.Z.ds : ℤ) Kx.Sk Kx.zl₀ Kx.h97₀ Kx.sideS Kx.two_mem_Sk Kx.hcdS Kx.hcd6
    Kx.hdN Kx.hcN
    Kx.hdN' Kx.χ Kx.χK (cycQuadDirichlet_apply Kx.hs Kx.hs2) (fam.h x) hh0 Kx.hcompat
    (ZD.katoSignLink_cycQuad Kx.ι Kx.hs hh0 Kx.hs2) Kx.ι Kx.hι Kx.s Kx.hs hs2'
    (K.bε (decide (0 < fam.h x))) Kx.hper Kx.hδ Kx.heB Kx.sF Kx.hsF (L.Lstar (fam.h x)) (Kx.F 1)
    hanchor Kx.csq Kx.hLfun _ 0 Kx.FE0 (unusedPrimes fam.support (fam.h x))
    (fun q => ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) Kx.κ Kx.hT hE1

theorem lh_ne_zero {ε : ℚ} (hε : ε = 1 ∨ ε = -1) :
    eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε) ≠ 0 := by
  have hP : 0 < eulerAtS (twistModel Kx.csq) Kx.Sk :=
    eulerAtS_twistModel_pos Kx.csq Kx.Sk fun _ hq => Nat.prime_of_mem_primeFactors hq
  have hr : (if 0 < fam.h x then K.rp else K.rm) ≠ 0 := Kx.hcompat.1
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact div_ne_zero hP.ne' (mul_ne_zero hr hε0)

/-- **`|v₂ ℓ_h|` is bounded uniformly** (PROVED from the squarefree-part model). -/
theorem abs_lh_le {ε : ℚ} (hε : ε = 1 ∨ ε = -1) :
    |padicValRat 2 (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))| ≤
      (∑ p ∈ (2 * N).primeFactors, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1)) +
        (|padicValRat 2 K.rp| + |padicValRat 2 K.rm|) := by
  have hP : 0 < eulerAtS (twistModel Kx.csq) Kx.Sk :=
    eulerAtS_twistModel_pos Kx.csq Kx.Sk fun _ hq => Nat.prime_of_mem_primeFactors hq
  have hr : (if 0 < fam.h x then K.rp else K.rm) ≠ 0 := Kx.hcompat.1
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεv : padicValRat 2 ε = 0 := by
    rcases hε with rfl | rfl
    · exact padicValRat.one
    · rw [padicValRat.neg, padicValRat.one]
  have hPb := abs_padicValRat_eulerAtS_twistModel_le (ℓ : ℤ) (fam.h x) Kx.csq Kx.m (fam.sqfree x)
    Kx.hℓh Kx.Sk (2 * N).primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
    (fun p hp hpl => by
      have hpl' : p ∣ ℓ := Int.natCast_dvd_natCast.mp hpl
      have hmem := hNp.primeFactors_subset (Nat.mem_primeFactors.mpr ⟨hp, hpl', hℓ⟩)
      exact Nat.mem_primeFactors.mpr ⟨hp, (Nat.dvd_of_mem_primeFactors hmem).trans
        (dvd_mul_left N 2), mul_ne_zero two_ne_zero hNp.ne_zero⟩)
    Kx.Sk_cover
  have hrb : |padicValRat 2 (if 0 < fam.h x then K.rp else K.rm)| ≤
      |padicValRat 2 K.rp| + |padicValRat 2 K.rm| := by
    have := abs_nonneg (padicValRat 2 K.rp)
    have := abs_nonneg (padicValRat 2 K.rm)
    split_ifs <;> linarith
  rw [padicValRat.div hP.ne' (mul_ne_zero hr hε0), padicValRat.mul hr hε0, hεv, add_zero]
  rw [abs_le] at hPb hrb ⊢
  constructor <;> linarith [hPb.1, hPb.2, hrb.1, hrb.2]

/-- **(K3), zero form** (PROVED): `exp*(loc₂ z) = 0 ↔ L_*(h) = 0`. -/
theorem dexp_eq_zero_iff :
    Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM Kx.z)) = 0 ↔ L.Lstar (fam.h x) = 0 := by
  obtain ⟨-, ε, hε, hx⟩ := Kx.k3_value
  have h2k : ((2 : ℚ_[2]) ^ cE)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hiff : Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM Kx.z)) = 0 ↔
      ((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM Kx.z)) = 0 :=
    ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left h2k⟩
  rw [hiff, hx]
  exact value_eq_zero_iff 0 Kx.FE0 _ _ Kx.sF _ _ _ _ Kx.hFE0
    (fun q hq => reductionCount_ne_zero fam x _ hq)
    (fun q hq => (prime_of_mem_unused fam x hq).ne_zero) Kx.sF_ne_zero Kx.bε_ne_zero_at
    (Kx.lh_ne_zero hε) (fam.sqfree x).ne_zero

/-! ### The central criterion -/

/-- **The central criterion at the constituent** (PROVED): for lane (c)'s central conjuncts,
`central (charEval u x) = 0` if and only if the retained class is torsion in the six-term global `H¹`. -/
theorem central_eq_zero_iff {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    {E : EvenCommonModel Mw hΛ ΛG toOuter} {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ C.P C.H2p (C.a Kx.t₀) Kx.b C.p₀ C.lH2p) :
    central (charEval Mw.u x) = 0 ↔
      eM Kx.z ∈ Submodule.torsion ℤ_[2] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L := by
  obtain ⟨c₀, hc₀, hθ, -⟩ := Cc.detLattice Kx.e₁ Kx.e₂ Kx.hbasis
  have hspec := spec_of_wedge Kx.Dv Kx.hDalt Kx.e₁ Kx.e₂ Kx.hDe Cc.θ₀ c₀ hθ (C.a Kx.t₀) Kx.b cE _
    Cc.hwedge
  have hcen := _root_.ZInQ.Manuscript.RC.Even.ExpStar.central_eq_zero_iff C.ρ C.a C.π C.exa C.exaπ
    C.exπ C.torsFree C.aₛ C.m C.lenSat C.lenFree Kx.t₀ Kx.ht₀ Kx.hcyc Kx.Dv Kx.hDalt Kx.hDtors
    Kx.e₁ Kx.e₂ Kx.hDe Kx.hbasis Kx.z Kx.b Kx.hb cE _ c₀ hc₀ hspec
  rw [mem_torsion_equiv_iff eM Kx.z, ← hcen, Mw.charEval_u x]
  rfl

end EllKatoConstituent

/-! ## The `const` field -/

/-- **The receivers' `const` conclusion at one constituent of a family for `E_ℓ`** (PROVED:
assembly). From the six-term witness (`hCs`, `hCi`, `hCG`, `hCg`, `hCr`, `eM`, finiteness of
`L₂/J₂`), the uniform Kato data `K`, the constituent data `Kx`, lane (c)'s central conjuncts `Cc`,
Milne ADT I 3.3 (`hM33`) and the uniform global torsion bound `hgB`: there is a concrete output with
`len.v2u = v₂ central(u_x)`, `v2L = v₂ L_*(h)`, `len.s = Ш-length`, and the uniform constants
`CE := K.CE`, `Cr := 2`, `Ce := K.Ce`. -/
theorem ellConst_of_kato {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)
    (hM33 : ∀ (v : ℕ) [Fact v.Prime], MilneADT_I_3_3 v) (Cg : ℤ)
    (hgB : ∀ h : ℤ, h ≠ 0 →
      ((Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (qtwist (Ecurve ℓ) h).toAffine.Point 2)) :
        ℕ) : ℤ) ≤ Cg)
    (hCs : C.s = shaLen (Ecurve ℓ) (fam.h x))
    (hCi : C.i = flen (L₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) ⧸
      J₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))))
    (hCG : (C.G : ℤ) = ∑ p ∈ famS N fam x, (appEBdLocalTorsLen (ellE ℓ (fam.h x)) p : ℤ))
    (hCg : C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (ellE ℓ (fam.h x)).toAffine.Point 2)))
    (hCr : C.r₁ ≤ 2)
    [Finite (L₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) ⧸
      J₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))]
    (hL : L.Lstar (fam.h x) ≠ 0)
    {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    {E : EvenCommonModel Mw hΛ ΛG toOuter} {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ C.P C.H2p (C.a Kx.t₀) Kx.b C.p₀ C.lH2p) :
    ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors K.CE Cg 2 K.Ce,
      O.len.v2u = (central (charEval Mw.u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x) := by
  have hh0 : fam.h x ≠ 0 := (fam.sqfree x).ne_zero
  obtain ⟨-, ε, hε, hx⟩ := Kx.k3_value
  have h2k : ((2 : ℚ_[2]) ^ cE)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hval := valuation_value_eq 0 Kx.FE0 (unusedPrimes fam.support (fam.h x))
    (fun q => ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) Kx.sF (K.bε (decide (0 < fam.h x)))
    (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))
    (L.Lstar (fam.h x)) (fam.h x) Kx.hFE0 (fun q hq => reductionCount_ne_zero fam x _ hq)
    (fun q hq => odd_of_mem_unused hNp.ne_zero fam x hq) Kx.sF_ne_zero Kx.bε_ne_zero_at
    (Kx.lh_ne_zero hε) (fam.odd x) hL
  have hkne : k3Value 0 Kx.FE0 (unusedPrimes fam.support (fam.h x))
      (fun q => ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q) Kx.sF (K.bε (decide (0 < fam.h x)))
      (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))
      (L.Lstar (fam.h x)) (fam.h x) ≠ 0 := fun h0 =>
    hL ((value_eq_zero_iff 0 Kx.FE0 _ _ Kx.sF _ _ _ _ Kx.hFE0
      (fun q hq => reductionCount_ne_zero fam x _ hq)
      (fun q hq => (prime_of_mem_unused fam x hq).ne_zero) Kx.sF_ne_zero Kx.bε_ne_zero_at
      (Kx.lh_ne_zero hε) hh0).mp h0)
  have hy : Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM Kx.z)) ≠ 0 := by
    intro h0
    apply hkne
    rw [← hx, h0, mul_zero]
  have hz6 : eM Kx.z ∉ Submodule.torsion ℤ_[2]
      ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L := fun ht =>
    hy (dexp_eq_zero_of_torsion (Kx.dexp ∘ₗ (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      h1 (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim)
      ht)
  have hzC : Kx.z ∉ Submodule.torsion ℤ_[2] C.M := fun ht =>
    hz6 ((mem_torsion_equiv_iff eM Kx.z).mpr ht)
  have hsix := sixTerm_valuation_dexp_eq (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) h1 Kx.dexp
    Kx.dexpKillsKummer (cyc_equiv eM Kx.hcyc) (eM Kx.z) hy
  have hexp : (((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR
      hloc h1 (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM Kx.z))).valuation =
      (vfreeOf (eM Kx.z) - cE) + C.i + e2Of (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) Kx.dexp := by
    rw [Padic.valuation_mul h2k hy, valuation_inv_two_pow, hsix, hCi]
    ring
  obtain ⟨c₀, hc₀, hθ, hvalc⟩ := Cc.detLattice Kx.e₁ Kx.e₂ Kx.hbasis
  have hw := wedge_value_of_wedge C.ρ C.a C.π C.exa C.exaπ C.exπ C.torsFree C.aₛ C.m C.lenSat
    C.lenFree Kx.t₀ Kx.ht₀ Kx.hcyc Kx.Dv Kx.hDalt Kx.hDtors Kx.e₁ Kx.e₂ Kx.hDe Kx.hbasis Kx.z hzC
    Kx.b Kx.hb C.p₀ C.lH2p cE _ c₀ hc₀ hvalc Cc.θ₀ hθ Cc.hwedge
  have hvf : vfreeOf (eM Kx.z) = vfreeOf Kx.z := vfreeOf_equiv eM Kx.hcyc hzC
  have hcen : central (charEval Mw.u x) = PowerSeries.coeff 0 (Mw.ux x) := by
    rw [Mw.charEval_u x]
    rfl
  have hwedge : (central (charEval Mw.u x)).valuation =
      ((C.aₛ : ℤ) + 1 + (vfreeOf (eM Kx.z) - cE) - C.m) + ((C.p₀ : ℤ) - C.lH2p) := by
    rw [hcen, hw, hvf]
  -- the bound of `ε_rec`
  have hrec : |epsRec 0 Kx.FE0 Kx.sF (K.bε (decide (0 < fam.h x)))
      (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))| ≤ K.CE := by
    have hF := Kx.hBF
    have hBF := le_abs_self K.BF
    have hBs := le_abs_self K.Bs
    have hs := Kx.abs_sF_le
    have hl := Kx.abs_lh_le hε
    have hb : |padicValRat 2 (K.bε (decide (0 < fam.h x)))| ≤
        |padicValRat 2 (K.bε true)| + |padicValRat 2 (K.bε false)| := by
      have := abs_nonneg (padicValRat 2 (K.bε true))
      have := abs_nonneg (padicValRat 2 (K.bε false))
      cases decide (0 < fam.h x) <;> linarith
    unfold epsRec EllKatoUniform.CE
    rw [abs_le] at hF hs hl hb ⊢
    push_cast
    constructor <;> linarith [hF.1, hF.2, hs.1, hs.2, hl.1, hl.2, hb.1, hb.2, hBF, hBs]
  refine ⟨{ len := C.toInput (central (charEval Mw.u x)).valuation (vfreeOf (eM Kx.z) - cE)
              (e2Of (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
                (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) Kx.dexp)
              ((((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR
                hloc h1 (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x)
                  (unusedPrimes fam.support (fam.h x))))).lim (eM Kx.z))).valuation)
              hwedge hexp
            v2L := padicValRat 2 (L.Lstar (fam.h x))
            εrec := epsRec 0 Kx.FE0 Kx.sF (K.bε (decide (0 < fam.h x)))
              (eulerAtS (twistModel Kx.csq) Kx.Sk / ((if 0 < fam.h x then K.rp else K.rm) * ε))
            sumG := ?_
            fin := ellLocalPrimaryFinite_all hℓ hh0 hM33 _
            K3 := ?_
            recBd := hrec
            gBd := ?_
            r₁Bd := ?_
            e₂Bd := ?_ }, rfl, rfl, hCs⟩
  · show (C.G : ℤ) = _
    rw [hCG]
    rfl
  · show (((2 : ℚ_[2]) ^ cE)⁻¹ * Kx.dexp ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM Kx.z))).valuation = _
    rw [hx]
    exact hval
  · show (C.g : ℤ) ≤ Cg
    rw [hCg]
    exact hgB (fam.h x) hh0
  · show (C.r₁ : ℤ) ≤ 2
    exact_mod_cast hCr
  · show |e2Of (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) Kx.dexp| ≤ K.Ce
    rw [Kx.e2_eq]
    exact K.abs_e2_le (fam.h x) (fam.odd x)

end ZInQ.Manuscript.RC.Even.ExpStar
