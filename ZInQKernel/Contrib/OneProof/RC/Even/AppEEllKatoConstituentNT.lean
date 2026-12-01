import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSkeleton
import ZInQKernel.Contrib.OneProof.K16KatoHTConstituent

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the core and the constituent without `κ`, `hT`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E. Lane (b) proved the shared twist link: at the node
`Z := Zl.toZetaDataWith zl`, level `D = 4|h|`, native level-`0` class `Zl.zlocLvlAt |h|` and `√h = s`, the
`ℚ₂`-coordinate `katoHTCoord` of Kato's `χ`-sum satisfies the link (`katoHT_of_coord`) and is the only
coordinate that does (`katoHTCoord_unique`); at a constituent, `EllKatoConstituent.κCoord`, `hT_coord` and
`κ_eq_κCoord`. So the fields `κ`, `hT` of `EllKatoCore` and `EllKatoConstituent` are determined by the other
fields. This file states both structures without them:

* `EllKatoCoreNT`: the fields of `EllKatoCore` other than `κ`, `hT`, with the same statements.
* `EllKatoConstituentNT`: the fields of `EllKatoConstituent` other than `κ`, `hT`, with the same statements,
  except that `hE1` is stated at the coordinate.
* `κCoord` (a definition, an abbreviation): `katoHTCoord` at the node, `D = 4|h|`, `Zl.zlocLvlAt |h|`, `s`.
  `hT_coord` (PROVED, `katoHT_of_coord`): the former field `hT` at `κ := κCoord`.
* `toFull` (`κ := κCoord`, `hT := hT_coord`) and `ofFull` (forget `κ`, `hT`; for the constituent, `hE1` is
  transported along `κ_eq_κCoord`), with `ofFull_toFull`, `toFull_ofFull` (PROVED) and the equivalences
  `equivFull`. The read sites of `κ` in the control files (`EllControlData.hTr`, the native identification)
  are stated at `P.κ` for `P : EllKatoCore`; at `P := Pn.toFull` this is `Pn.κCoord` by definition
  (`toFull_κ`).
* `EllKatoCoreNT.toConstituent` (a definition) and `toFull_toConstituent` (PROVED): the square
  `toFull ∘ toConstituent = toConstituent ∘ toFull` commutes, so the path through `Pn.toFull` and the
  constituent-level path give the same constituent.

The shared-link TRANSCRIPTION is not a field of either structure; every other field keeps its statement and
its label.
-/

universe u v w

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-! ## The core without `κ`, `hT` -/

/-- **The per-constituent data without `z`, `b`, `hb`, `hE1`, `κ`, `hT`**: the fields of `EllKatoCore` other
than `κ`, `hT`, with the same statements. -/
structure EllKatoCoreNT (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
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
  /-- the per-coordinate local classes (free data; read only through `Z := Zl.toZetaDataWith zl`) -/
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
  /-- **Kato's `L_S(f, χ, 1)`** (TRANSCRIPTION, Kato, Astérisque 295 (2004), §6.2, p. 161, verbatim: "For m ⩾ 1
  and for a finite set S of prime numbers such that prime(m) ⊂ S, and for a character χ : (ℤ/m)^× → ℂ^×, let
  L_S(f, χ, s) = Σ_{(n,S)=1} a_nχ(n)n^{−s} = ∏_{ℓ∉S} (1 − a_ℓχ(ℓ)ℓ^{−s} + ε(ℓ)χ²(ℓ)ℓ^{k−1−2s})^{−1}. These zeta
  functions converge absolutely when Re(s) > (k + 1)/2, and are extended as holomorphic functions to the whole
  s-plane."), read at `m = D = 4|h|`, `S = prime(2DN)`, `χ` the quadratic character of `√h`
  (`KatoLS.KatoLSReading`); the `L`-function identity `hLfun` is PROVED from it -/
  hread : ZInQ.Manuscript.RC.Even.KatoLS.KatoLSReading ((katoNodeOf K Zl₀).toZetaDataWith zl)
    (2 * (4 * (fam.h x).natAbs) * K.W.N).primeFactors (4 * (fam.h x).natAbs)
    (cycQuadDirichlet (4 * (fam.h x).natAbs) s hs ((fam.h x : ℤ) : ℚ) hs2)
  /-- `F_E(0)` -/
  FE0 : ℚ_[2]
  /-- `F_E(0) ≠ 0` (tex 6868) -/
  hFE0 : FE0 ≠ 0
  /-- the uniform bound of `|v₂ F_E(0)|` -/
  hBF : |FE0.valuation| ≤ K.BF
  /-- Milne's Proposition 8.1, constrained form, at the six-term place set (six-term input) -/
  hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x)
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

/-- **The node of the structure**: `Zl₀` with Kato's native `exp*_f` (`katoNodeOf`). -/
abbrev EllKatoCoreNT.Zl {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoCoreNT K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOf K Kx.Zl₀


/-! ## The constituent without `κ`, `hT` -/

/-- **The per-constituent Kato data for `E_ℓ` without `κ`, `hT`**: the fields of `EllKatoConstituent` other
than `κ`, `hT`, with the same statements; `hE1` is stated at the coordinate `κCoord`. -/
structure EllKatoConstituentNT (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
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
  assumed) and `F_E(0)` (assumed). Kato 9.7 / 6.6 are the separate fields `h97`, `h66`.
  Here `κ` is the coordinate `katoHTCoord` (the abbreviation `κCoord`); the statement is otherwise that
  of `EllKatoConstituent.hE1`. -/
  hE1 : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc hM
      ((resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
          (eM z)) =
    FE0 * (∏ q ∈ unusedPrimes fam.support (fam.h x),
      (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2])) *
      katoHTCoord ((katoNodeOf K Zl₀).toZetaDataWith zl) hDR2 (4 * (fam.h x).natAbs)
        ((katoNodeOf K Zl₀).zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
          (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
        s hs ((fam.h x : ℤ) : ℚ) hs2

/-- **The node of the structure**: `Zl₀` with Kato's native `exp*_f` (`katoNodeOf`). -/
abbrev EllKatoConstituentNT.Zl {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) : KatoZetaDataLoc K.W K.Mk K.Pd :=
  katoNodeOf K Kx.Zl₀


section Full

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

namespace EllKatoCoreNT

/-- **The coordinate** (a definition): lane (b)'s `katoHTCoord` at the node, `D = 4|h|`, the native class
`Zl.zlocLvlAt |h|` and `√h = s`. -/
abbrev κCoord (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) : ℚ_[2] :=
  katoHTCoord (Pn.Zl.toZetaDataWith Pn.zl) Pn.hDR2 (4 * (fam.h x).natAbs)
    (Pn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    Pn.s Pn.hs ((fam.h x : ℤ) : ℚ) Pn.hs2

/-- **The twist link at the coordinate** (PROVED, lane (b)'s `katoHT_of_coord`): the former field `hT`. -/
theorem hT_coord (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) :
    katoTwistLinkOf (Pn.Zl.toZetaDataWith Pn.zl) (4 * (fam.h x).natAbs)
      (Pn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
        (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
      (algebraMap ℚ (AlgebraicClosure ℚ_[2]))
      (cycQuadChar (4 * (fam.h x).natAbs) Pn.s Pn.hs ((fam.h x : ℤ) : ℚ) Pn.hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] Pn.s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) Pn.κCoord) :=
  katoHT_of_coord _ Pn.hDR2 _ _ Pn.s Pn.hs _ Pn.hs2

/-- **The full core** (a definition): `κ := κCoord`, `hT := hT_coord`. -/
def toFull (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) :
    EllKatoCore K fam x invv invR h1 hloc C eM where
  Zl₀ := Pn.Zl₀
  zl := Pn.zl
  hDR2 := Pn.hDR2
  h97 := Pn.h97
  h66 := Pn.h66
  hcd6 := Pn.hcd6
  hdN := Pn.hdN
  hcN := Pn.hcN
  hdN' := Pn.hdN'
  hc2 := Pn.hc2
  hd2 := Pn.hd2
  hBs := Pn.hBs
  hcompat := Pn.hcompat
  hper := Pn.hper
  hδ := Pn.hδ
  heB := Pn.heB
  s := Pn.s
  hs := Pn.hs
  hs2 := Pn.hs2
  ι := Pn.ι
  hι := Pn.hι
  hcdS := Pn.hcdS
  F := Pn.F
  hF := Pn.hF
  csq := Pn.csq
  m := Pn.m
  hcsq := Pn.hcsq
  hm := Pn.hm
  hℓh := Pn.hℓh
  hread := Pn.hread
  FE0 := Pn.FE0
  hFE0 := Pn.hFE0
  hBF := Pn.hBF
  hM := Pn.hM
  t₀ := Pn.t₀
  ht₀ := Pn.ht₀
  e₁ := Pn.e₁
  e₂ := Pn.e₂
  hbasis := Pn.hbasis
  Dv := Pn.Dv
  hDalt := Pn.hDalt
  hDtors := Pn.hDtors
  hDe := Pn.hDe
  hcyc := Pn.hcyc
  κ := Pn.κCoord
  hT := Pn.hT_coord

/-- **Forgetting `κ`, `hT`** (a definition). -/
def ofFull (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    EllKatoCoreNT K fam x invv invR h1 hloc C eM where
  Zl₀ := P.Zl₀
  zl := P.zl
  hDR2 := P.hDR2
  h97 := P.h97
  h66 := P.h66
  hcd6 := P.hcd6
  hdN := P.hdN
  hcN := P.hcN
  hdN' := P.hdN'
  hc2 := P.hc2
  hd2 := P.hd2
  hBs := P.hBs
  hcompat := P.hcompat
  hper := P.hper
  hδ := P.hδ
  heB := P.heB
  s := P.s
  hs := P.hs
  hs2 := P.hs2
  ι := P.ι
  hι := P.hι
  hcdS := P.hcdS
  F := P.F
  hF := P.hF
  csq := P.csq
  m := P.m
  hcsq := P.hcsq
  hm := P.hm
  hℓh := P.hℓh
  hread := P.hread
  FE0 := P.FE0
  hFE0 := P.hFE0
  hBF := P.hBF
  hM := P.hM
  t₀ := P.t₀
  ht₀ := P.ht₀
  e₁ := P.e₁
  e₂ := P.e₂
  hbasis := P.hbasis
  Dv := P.Dv
  hDalt := P.hDalt
  hDtors := P.hDtors
  hDe := P.hDe
  hcyc := P.hcyc

/-- `κ` of the full core is the coordinate (PROVED, by definition). -/
theorem toFull_κ (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) :
    Pn.toFull.κ = Pn.κCoord :=
  rfl

/-- `ofFull ∘ toFull = id` (PROVED, by definition). -/
theorem ofFull_toFull (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) :
    ofFull Pn.toFull = Pn :=
  rfl

/-- `κ` of a full core is the coordinate of its other fields (PROVED, lane (b)'s `katoHTCoord_unique`). -/
theorem κ_eq_κCoord (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    P.κ = (ofFull P).κCoord :=
  katoHTCoord_unique _ P.hDR2 _ _ P.s P.hs _ P.hs2 P.κ P.hT

/-- `toFull ∘ ofFull = id` (PROVED: `κ` is determined, `κ_eq_κCoord`). -/
theorem toFull_ofFull (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    (ofFull P).toFull = P := by
  have hκ : P.κ = (ofFull P).κCoord := κ_eq_κCoord P
  cases P
  dsimp only [toFull, ofFull, κCoord] at hκ ⊢
  congr 1
  exact hκ.symm

/-- **The equivalence** (PROVED). -/
def equivFull :
    EllKatoCoreNT K fam x invv invR h1 hloc C eM ≃ EllKatoCore K fam x invv invR h1 hloc C eM where
  toFun := toFull
  invFun := ofFull
  left_inv := ofFull_toFull
  right_inv := toFull_ofFull

end EllKatoCoreNT

namespace EllKatoConstituentNT

/-- **The coordinate** (a definition), as for the core. -/
abbrev κCoord (Kn : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) : ℚ_[2] :=
  katoHTCoord (Kn.Zl.toZetaDataWith Kn.zl) Kn.hDR2 (4 * (fam.h x).natAbs)
    (Kn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
      (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    Kn.s Kn.hs ((fam.h x : ℤ) : ℚ) Kn.hs2

/-- **The twist link at the coordinate** (PROVED, lane (b)'s `katoHT_of_coord`): the former field `hT`. -/
theorem hT_coord (Kn : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) :
    katoTwistLinkOf (Kn.Zl.toZetaDataWith Kn.zl) (4 * (fam.h x).natAbs)
      (Kn.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
        (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
      (algebraMap ℚ (AlgebraicClosure ℚ_[2]))
      (cycQuadChar (4 * (fam.h x).natAbs) Kn.s Kn.hs ((fam.h x : ℤ) : ℚ) Kn.hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] Kn.s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) Kn.κCoord) :=
  katoHT_of_coord _ Kn.hDR2 _ _ Kn.s Kn.hs _ Kn.hs2

/-- **The full constituent** (a definition): `κ := κCoord`, `hT := hT_coord`. -/
def toFull (Kn : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM where
  Zl₀ := Kn.Zl₀
  zl := Kn.zl
  hDR2 := Kn.hDR2
  h97 := Kn.h97
  h66 := Kn.h66
  hcd6 := Kn.hcd6
  hdN := Kn.hdN
  hcN := Kn.hcN
  hdN' := Kn.hdN'
  hc2 := Kn.hc2
  hd2 := Kn.hd2
  hBs := Kn.hBs
  hcompat := Kn.hcompat
  hper := Kn.hper
  hδ := Kn.hδ
  heB := Kn.heB
  s := Kn.s
  hs := Kn.hs
  hs2 := Kn.hs2
  ι := Kn.ι
  hι := Kn.hι
  hcdS := Kn.hcdS
  F := Kn.F
  hF := Kn.hF
  csq := Kn.csq
  m := Kn.m
  hcsq := Kn.hcsq
  hm := Kn.hm
  hℓh := Kn.hℓh
  hLfun := Kn.hLfun
  FE0 := Kn.FE0
  hFE0 := Kn.hFE0
  hBF := Kn.hBF
  hM := Kn.hM
  z := Kn.z
  b := Kn.b
  hb := Kn.hb
  t₀ := Kn.t₀
  ht₀ := Kn.ht₀
  e₁ := Kn.e₁
  e₂ := Kn.e₂
  hbasis := Kn.hbasis
  Dv := Kn.Dv
  hDalt := Kn.hDalt
  hDtors := Kn.hDtors
  hDe := Kn.hDe
  hcyc := Kn.hcyc
  hE1 := Kn.hE1
  κ := Kn.κCoord
  hT := Kn.hT_coord

/-- **Forgetting `κ`, `hT`** (a definition): `hE1` is transported along lane (b)'s `κ_eq_κCoord`. -/
def ofFull (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) :
    EllKatoConstituentNT K fam x invv invR h1 hloc C eM where
  Zl₀ := Kx.Zl₀
  zl := Kx.zl
  hDR2 := Kx.hDR2
  h97 := Kx.h97
  h66 := Kx.h66
  hcd6 := Kx.hcd6
  hdN := Kx.hdN
  hcN := Kx.hcN
  hdN' := Kx.hdN'
  hc2 := Kx.hc2
  hd2 := Kx.hd2
  hBs := Kx.hBs
  hcompat := Kx.hcompat
  hper := Kx.hper
  hδ := Kx.hδ
  heB := Kx.heB
  s := Kx.s
  hs := Kx.hs
  hs2 := Kx.hs2
  ι := Kx.ι
  hι := Kx.hι
  hcdS := Kx.hcdS
  F := Kx.F
  hF := Kx.hF
  csq := Kx.csq
  m := Kx.m
  hcsq := Kx.hcsq
  hm := Kx.hm
  hℓh := Kx.hℓh
  hLfun := Kx.hLfun
  FE0 := Kx.FE0
  hFE0 := Kx.hFE0
  hBF := Kx.hBF
  hM := Kx.hM
  z := Kx.z
  b := Kx.b
  hb := Kx.hb
  t₀ := Kx.t₀
  ht₀ := Kx.ht₀
  e₁ := Kx.e₁
  e₂ := Kx.e₂
  hbasis := Kx.hbasis
  Dv := Kx.Dv
  hDalt := Kx.hDalt
  hDtors := Kx.hDtors
  hDe := Kx.hDe
  hcyc := Kx.hcyc
  hE1 := by
    have h := Kx.hE1
    rw [EllKatoConstituent.κ_eq_κCoord Kx] at h
    exact h

/-- `κ` of the full constituent is the coordinate, which is lane (b)'s `κCoord` (PROVED, by definition). -/
theorem toFull_κ (Kn : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) :
    Kn.toFull.κ = Kn.κCoord ∧ Kn.toFull.κ = EllKatoConstituent.κCoord Kn.toFull :=
  ⟨rfl, rfl⟩

/-- `ofFull ∘ toFull = id` (PROVED, by definition). -/
theorem ofFull_toFull (Kn : EllKatoConstituentNT K fam x invv invR h1 hloc C eM) :
    ofFull Kn.toFull = Kn :=
  rfl

/-- `toFull ∘ ofFull = id` (PROVED: `κ` is determined, lane (b)'s `EllKatoConstituent.κ_eq_κCoord`). -/
theorem toFull_ofFull (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM) :
    (ofFull Kx).toFull = Kx := by
  have hκ : Kx.κ = EllKatoConstituent.κCoord Kx := EllKatoConstituent.κ_eq_κCoord Kx
  cases Kx
  dsimp only [toFull, ofFull, κCoord, EllKatoConstituent.κCoord] at hκ ⊢
  congr 1
  exact hκ.symm

/-- **The equivalence** (PROVED). -/
def equivFull :
    EllKatoConstituentNT K fam x invv invR h1 hloc C eM ≃ EllKatoConstituent K fam x invv invR h1 hloc C eM where
  toFun := toFull
  invFun := ofFull
  left_inv := ofFull_toFull
  right_inv := toFull_ofFull

end EllKatoConstituentNT

namespace EllKatoCoreNT

/-- **The constituent of an NT core** (a definition): the full constructor `EllKatoCore.toConstituent` at
`Pn.toFull`, with `κ`, `hT` forgotten. -/
def toConstituent (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) (Q : EllControlData Pn.toFull)
    (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) : EllKatoConstituentNT K fam x invv invR h1 hloc C eM :=
  EllKatoConstituentNT.ofFull (Pn.toFull.toConstituent Q h2)

/-- **The square commutes** (PROVED): the full constituent of the NT constituent is the full core's
constituent, `(Pn.toConstituent Q h2).toFull = Pn.toFull.toConstituent Q h2`. -/
theorem toFull_toConstituent (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) (Q : EllControlData Pn.toFull)
    (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    (Pn.toConstituent Q h2).toFull = Pn.toFull.toConstituent Q h2 :=
  EllKatoConstituentNT.toFull_ofFull _

/-- The retained class of the NT constituent is `sp (FE • yF)` (PROVED, by definition). -/
theorem toConstituent_z (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) (Q : EllControlData Pn.toFull)
    (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    (Pn.toConstituent Q h2).z = Q.sp (Q.FE • Q.yF) :=
  rfl

/-- The NT constituent's coordinate is the NT core's (PROVED, by definition). -/
theorem toConstituent_κCoord (Pn : EllKatoCoreNT K fam x invv invR h1 hloc C eM) (Q : EllControlData Pn.toFull)
    (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    (Pn.toConstituent Q h2).κCoord = Pn.κCoord :=
  rfl

end EllKatoCoreNT

end Full

end ZInQ.Manuscript.RC.Even.ExpStar
