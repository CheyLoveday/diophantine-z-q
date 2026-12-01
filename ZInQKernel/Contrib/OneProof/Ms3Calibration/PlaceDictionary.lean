import ZInQKernel.Contrib.OneProof.Ms2Final.Cal

/-!
# The two place dictionaries of the calibration leaf

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4005–4021).

The rank-one field of the calibration model is proved from Milne I.3.8, a fixed-level reading of
Milne I.6.5 and two GLUE statements, `KcPlaceDictionary` and `KcPlaceDictionaryS`, which compare
the localization `locK` at an embedding `τ : ℚˢ → ℚ_pˢ` (decomposition group of `τ`, points over
`ℚ_pˢ`) with the localization at a place `w` of `K = ℚ(√k)` (the local Galois group `G_{K_w}`,
points over `K̄_w`, through `locMap` and `compPt`). This file

* `locK_infl_eq_zero_iff` (PROVED): the localization at `τ` of the inflated class vanishes iff
  the cocycle `h ↦ τ(f(ρ h))` of the decomposition group is a coboundary, `ρ = kcGal ∘ decompHom`.
* `KcPlaceComparison` (definition, data): a **comparison datum** at `τ` and `w`, the
  group-theoretic content of "the decomposition group at `τ` is the local Galois group at `w`":
  a homomorphism `φ` from the decomposition group to `G_{K_w}`, an equivariant point map
  `ψ : E(K̄_w) → E(ℚ_pˢ)`, and `g ∈ G_{K,S}` with `locMap (φ h) · g = g · ρ h` and
  `ψ (compPt (g P)) = τ (kcPt P)` on `E(K_S)[2^n]`.
* `compPt_lev_smul`, `levAct`, `localizedCocycle_conj` (PROVED; over a general number field):
  the localized cocycle at `φ h`, after `ψ`, is `ψ(compPt (g f(x))) + B − h B`,
  `B = ψ(compPt f(g))`, when `locMap (φ h) · g = g · x` (cocycle identity).
* `kcPlaceDictionary_of_comparison`, `kcPlaceDictionaryS_of_comparison` (PROVED): the two GLUE
  statements from comparison data (for `KcPlaceDictionaryS`, with `φ` surjective and `ψ`
  bijective). The proof is the conjugation invariance of the coboundary condition.
* `cal2RankOneInputs_of_comparison` (PROVED): the bundle `Cal2RankOneInputs k` from Milne I.3.8,
  the reading of Milne I.6.5 and the two comparison statements.

The comparison statements `KcEmbeddingComparison`, `KcPlaceComparisonS` are the remaining
input (GLUE, not proved here). Classically (UNREAD here): for a finite place `w` of a number
field `K` and an embedding `ι : K̄ → ℚ_pˢ` inducing `w`, the closure of `ι(K)` is a completion
`K_w`, the decomposition group of `ι` is `Gal(ℚ_pˢ / K_w)` and an isomorphism of algebraic
closures `K̄_w ≅ ℚ_pˢ` extending the completion map exists; two `K`-embeddings of `K̄` differ by
an element of `Gal(K̄/K)` (Neukirch, *Algebraic Number Theory*, Ch. II, §8 (8.1) and §9;
locators not checked).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open NumberField IsDedekindDomain CategoryTheory
open TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.RC53Assist.DiskOrders.Limit (levelIncl selmerLevelK)
open ZInQ.Contrib.RC53Assist.Finiteness (cochainFun cochainFun_d continuous_cochainFun)
open ZInQ.Manuscript.RC.CalibrationLeaf

attribute [local instance] levTop continuousSMul_lev

variable (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ)

/-! ### The localization at an embedding of an inflated class -/

/-- **The localization at `τ` of the inflated class vanishes iff the pulled-back cocycle is a
coboundary**: `locK τ [infl f] = 0` iff there is `Q ∈ E(ℚ_pˢ)` with
`τ(f(ρ h)) = h Q − Q` for every `h` in the decomposition group of `τ`, `ρ = kcGal ∘ decompHom`.
PROVED. -/
theorem locK_infl_eq_zero_iff {m : ℕ}
    {f : (contCochains ℤ (GKS (QuadraticField k) S)
      (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).X 1}
    (hf : ((contCochains ℤ (GKS (QuadraticField k) S)
      (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).d 1 2).hom f = 0)
    (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) :
    locK (sqrtK k) τ E (levelIncl (sqrtK k) E m
        (kerToH1 (k := ℤ) ⟨((kcInfl k S E m).f 1).hom f, kcInfl_mem_ker k S E hf⟩)) = 0 ↔
      ∃ Q : (E.baseChange (QpCompletion p)).PointCoeff, ∀ h : decomp (sqrtK k) τ,
        E.pointCoeffBaseChange τ (kcPt k S E ((cochainFun f
          (fun _ => kcGal k S (decompHom (sqrtK k) τ h)) :
            Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
              Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))) = h • Q - Q := by
  unfold levelIncl locK
  rw [kerToH1_apply, QuotientAddGroup.mk'_apply]
  erw [explicitMap1_mk, H1pi_eq_zero_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, fun h => (congrFun hQ h).symm⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, funext fun h => (hQ h).symm⟩

/-! ### The comparison datum -/

/-- `compPt` is equivariant along `locMap` on `E(K_S)[2^n]`. PROVED. -/
theorem compPt_lev_smul {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (σ : Gloc K v) {n : ℕ}
    (P : Lev K S W n) :
    compPt W v ((locMap K S v σ • P : Lev K S W n) : Pt K S W) = σ • compPt W v (P : Pt K S W) := by
  rw [← compPt_smul]
  rfl

/-- The action of `G_{K,S}` on `E(K_S)[2^n]`, as a named map (so that it is elaborated once, over
a general number field). Kind: definition. -/
def levAct {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    {W : WeierstrassCurve K} {n : ℕ} (g : GKS K S) (P : Lev K S W n) : Lev K S W n :=
  g • P

/-- **Conjugation invariance of the localized cocycle up to a coboundary** (over a general
number field): if `locMap (φ h) · g = g · x`, then, after an equivariant map `ψ`, the localized
cocycle at `φ h` is `ψ(compPt (g f(x))) + B − h B` with `B = ψ(compPt f(g))`. PROVED. -/
theorem localizedCocycle_conj {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (W : WeierstrassCurve K) (w : HeightOneSpectrum (𝓞 K))
    {m : ℕ} {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1}
    (hf : ((contCochains ℤ (GKS K S) (Lev K S W m)).d 1 2).hom f = 0)
    {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N] [SMul H N]
    (φ : H →* Gloc K w) (ψ : PtAlg (w.adicCompletion K) (W.baseChange (w.adicCompletion K)) →+ N)
    (hψ : ∀ h P, ψ (φ h • P) = h • ψ P) (g x : GKS K S) (h : H)
    (hx : locMap K S w (φ h) * g = g * x) :
    ψ (localizedCocycle W w f (φ h)) =
      ψ (compPt W w ((levAct g (cochainFun f (fun _ => x)) : Lev K S W m) : Pt K S W)) +
        ψ (compPt W w ((cochainFun f (fun _ => g) : Lev K S W m) : Pt K S W)) -
        h • ψ (compPt W w ((cochainFun f (fun _ => g) : Lev K S W m) : Pt K S W)) := by
  have e1 := cochainFun_mul W hf (locMap K S w (φ h)) g
  have e2 := cochainFun_mul W hf g x
  rw [hx, e2] at e1
  have e3 : cochainFun f (fun _ => locMap K S w (φ h)) =
      cochainFun f (fun _ => g) + g • cochainFun f (fun _ => x) -
        locMap K S w (φ h) • cochainFun f (fun _ => g) := by
    rw [e1]; abel
  unfold localizedCocycle levAct
  rw [e3, AddSubgroup.coe_sub, AddSubgroup.coe_add, map_sub, map_add, map_sub, map_add,
    compPt_lev_smul, hψ]
  abel


/-- **A comparison datum at an embedding `τ : ℚˢ → ℚ_pˢ` and a place `w` of `K = ℚ(√k)`**: a
homomorphism `φ` from the decomposition group of `τ` to `G_{K_w}`, a point map
`ψ : E(K̄_w) → E(ℚ_pˢ)` equivariant along `φ`, and `g ∈ G_{K,S}` such that
`locMap (φ h) · g = g · ρ h` (`ρ = kcGal ∘ decompHom`) and `ψ (compPt (g P)) = τ (kcPt P)` for
`P ∈ E(K_S)[2^n]`. Classically it comes from an isomorphism `K̄_w ≅ ℚ_pˢ` extending the completion
of `K` at the place of `τ`; then `φ` is conjugation by it, `ψ` its point map, and `g` measures
the difference of the two embeddings of `K_S`. Kind: definition (data). -/
structure KcPlaceComparison {p : Nat.Primes} (τ : SepEmb ℚ (QpCompletion p))
    (w : HeightOneSpectrum (𝓞 (QuadraticField k))) : Type where
  /-- the decomposition group of `τ` into the local Galois group at `w` -/
  φ : decomp (sqrtK k) τ →* Gloc (QuadraticField k) w
  /-- the point map `E(K̄_w) → E(ℚ_pˢ)` -/
  ψ : PtAlg (w.adicCompletion (QuadraticField k))
      ((E.baseChange (QuadraticField k)).baseChange (w.adicCompletion (QuadraticField k))) →+
    (E.baseChange (QpCompletion p)).PointCoeff
  /-- `ψ` is equivariant along `φ` -/
  ψ_smul : ∀ (h : decomp (sqrtK k) τ) P, ψ (φ h • P) = h • ψ P
  /-- the conjugating element -/
  g : GKS (QuadraticField k) S
  /-- `locMap ∘ φ` is `ρ` conjugated by `g` -/
  locMap_φ : ∀ h : decomp (sqrtK k) τ,
    locMap (QuadraticField k) S w (φ h) * g = g * kcGal k S (decompHom (sqrtK k) τ h)
  /-- the two point maps agree up to `g` (on `E(K_S)[2^n]`) -/
  ψ_compPt : ∀ (n : ℕ) (P : Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) n),
    ψ (compPt (E.baseChange (QuadraticField k)) w
      ((levAct g P : Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) n) :
        Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))) =
      E.pointCoeffBaseChange τ (kcPt k S E
        (P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))))

variable {k S E}

/-- **The localized cocycle at `w`, transported by a comparison datum, is the pulled-back
cocycle at `τ` up to the coboundary of `B = ψ(compPt f(g))`.** PROVED. -/
theorem KcPlaceComparison.ψ_localizedCocycle {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)}
    {w : HeightOneSpectrum (𝓞 (QuadraticField k))} (C : KcPlaceComparison k S E τ w) {m : ℕ}
    {f : (contCochains ℤ (GKS (QuadraticField k) S)
      (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).X 1}
    (hf : ((contCochains ℤ (GKS (QuadraticField k) S)
      (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).d 1 2).hom f = 0)
    (h : decomp (sqrtK k) τ) :
    C.ψ (localizedCocycle (E.baseChange (QuadraticField k)) w f (C.φ h)) =
      E.pointCoeffBaseChange τ (kcPt k S E ((cochainFun f
          (fun _ => kcGal k S (decompHom (sqrtK k) τ h)) :
            Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
              Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))) +
        C.ψ (compPt (E.baseChange (QuadraticField k)) w ((cochainFun f (fun _ => C.g) :
            Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
              Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))) -
        h • C.ψ (compPt (E.baseChange (QuadraticField k)) w ((cochainFun f (fun _ => C.g) :
            Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
              Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))) := by
  rw [localizedCocycle_conj _ w hf C.φ C.ψ C.ψ_smul C.g _ h (C.locMap_φ h), C.ψ_compPt m]

/-! ### The two dictionaries from comparison data -/

variable (k S E)

/-- **Comparison data at every embedding** (the remaining input of `KcPlaceDictionary`; GLUE, not
proved here): under the premises of `KcPlaceDictionary`, every embedding `τ : ℚˢ → ℚ_pˢ` has a
place `w` of `K` above `p` and a comparison datum at `τ` and `w`. Kind: definition (the
statement). -/
def KcEmbeddingComparison : Prop :=
  E.IsElliptic → k < 0 → S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)), (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal →
      v ∈ S) →
    (∀ n : ℕ, FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) →
    ∀ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      ∃ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
        ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧ Nonempty (KcPlaceComparison k S E τ w)

/-- **Bijective comparison data above every place of `S`** (the remaining input of
`KcPlaceDictionaryS`; GLUE, not proved here): under the premises of `KcPlaceDictionaryS`, every
`v ∈ S` lies above a prime `p` and has an embedding `τ : ℚˢ → ℚ_pˢ` with a comparison datum at
`τ` and `v` whose group map is surjective and whose point map is bijective. Kind: definition
(the statement). -/
def KcPlaceComparisonS : Prop :=
  E.IsElliptic → k < 0 → S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)), (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal →
      v ∈ S) →
    (∀ n : ℕ, FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) →
    ∀ v : Places (QuadraticField k) S, ∃ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ v.1.asIdeal ∧
        ∃ C : KcPlaceComparison k S E τ v.1, Function.Surjective C.φ ∧ Function.Bijective C.ψ

/-- **`KcPlaceDictionary` from comparison data.** At the place `w` of the datum, if the localized
cocycle is the coboundary of `R`, the pulled-back cocycle at `τ` is the coboundary of
`ψ R + B`. PROVED. -/
theorem kcPlaceDictionary_of_comparison (hC : KcEmbeddingComparison k S E) :
    KcPlaceDictionary k S E := by
  intro hE hk hS h2 hF m f hf p τ
  obtain ⟨w, hw, ⟨C⟩⟩ := hC hE hk hS h2 hF p τ
  refine ⟨w, hw, fun ⟨R, hR⟩ => ?_⟩
  rw [locK_infl_eq_zero_iff k S E hf p τ]
  refine ⟨C.ψ R + C.ψ (compPt (E.baseChange (QuadraticField k)) w ((cochainFun f
    (fun _ => C.g) : Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
      Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))), fun h => ?_⟩
  have e := C.ψ_localizedCocycle hf h
  rw [hR, map_sub, C.ψ_smul] at e
  rw [← sub_eq_zero] at e
  rw [smul_add, ← sub_eq_zero, ← neg_eq_zero, ← e]
  abel

/-- **`KcPlaceDictionaryS` from bijective comparison data.** If the pulled-back cocycle at `τ` is
the coboundary of `Q`, the localized cocycle at `v` is the coboundary of `ψ⁻¹(Q − B)`: compare
after `ψ` (injective) at `φ h` (`φ` surjective). PROVED. -/
theorem kcPlaceDictionaryS_of_comparison (hC : KcPlaceComparisonS k S E) :
    KcPlaceDictionaryS k S E := by
  intro hE hk hS h2 hF m f hf v
  obtain ⟨p, τ, hv, C, hφ, hψ⟩ := hC hE hk hS h2 hF v
  refine ⟨p, τ, hv, fun h0 => ?_⟩
  obtain ⟨Q, hQ⟩ := (locK_infl_eq_zero_iff k S E hf p τ).1 h0
  obtain ⟨R, hR⟩ := hψ.2 (Q - C.ψ (compPt (E.baseChange (QuadraticField k)) v.1 ((cochainFun f
    (fun _ => C.g) : Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m) :
      Pt (QuadraticField k) S (E.baseChange (QuadraticField k)))))
  refine ⟨R, fun σ => ?_⟩
  obtain ⟨h, rfl⟩ := hφ σ
  apply hψ.1
  rw [C.ψ_localizedCocycle hf h, hQ h, map_sub, C.ψ_smul, hR, smul_sub]
  abel

/-! ### The bundle behind `rank_one` -/

/-- **`Cal2RankOneInputs k` from Milne I.3.8 (PRINT, UNREAD), the fixed-level reading of Milne
I.6.5 (READING, UNREAD) and the two comparison statements** (GLUE): the two place dictionaries
are PROVED from the comparison statements. PROVED. -/
theorem cal2RankOneInputs_of_comparison (k : ℤ) (milne38 : MilneADT_I_3_8_GoodReduction)
    (milne65 : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      MilneADT_I_6_5_FixedLevelReading k S (curve t))
    (hC : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      KcEmbeddingComparison k S (curve t))
    (hCS : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      KcPlaceComparisonS k S (curve t)) :
    ZInQ.Contrib.OneProof.Ms2Final.Cal2RankOneInputs k where
  milne38 := milne38
  dict S t := kcPlaceDictionary_of_comparison k S (curve t) (hC S t)
  milne65 := milne65
  dictS S t := kcPlaceDictionaryS_of_comparison k S (curve t) (hCS S t)

end ZInQ.Contrib.OneProof.Ms3Calibration
