import ZInQKernel.Contrib.OneProof.GaloisSelmerH1
import ZInQKernel.Contrib.OneProof.GaloisInflationGQ
import ZInQKernel.Contrib.OneProof.GaloisInflatedGood
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-! # The local Selmer conditions of the two models of Galois cohomology agree

Let `S` be a finite set of primes, `K_S ⊆ ℚ̄` the maximal subextension unramified outside `S`,
`G_S = Gal(K_S/ℚ)`, `E/ℚ` an elliptic curve and `A n = E[2ⁿ](K_S)` (`towerA S E n`). There are two
models of the local Selmer conditions of a class `y ∈ H¹(G_S, A n)`:

* **the `G_ℚ` model** (the one of `selmerAt`): inflate `y` to `c = inflGQ y ∈ H¹(G_ℚ, E[2ⁿ](ℚˢ))`
  (`G_ℚ = Gal(ℚˢ/ℚ)`), map it to `H¹(G_ℚ, E(ℚˢ))` and restrict along the fixed embedding of
  separable closures `ℚˢ → ℚ_vˢ` (`embFin p`, `embInf ()`) to `H¹(G_{ℚ_v}, E(ℚ_vˢ))`;
* **the `G_S` model** (the one of `SelH1`): restrict `y` to the local group (`G_p = Gal(ℚ̄_p/ℚ_p)`
  acting through `locMap`, resp. the real decomposition group `HrealS S ≅ Gal(ℂ/ℝ)`) and push it
  to `H¹(G_v, E(Ω_v))` (`Ω_p = ℚ̄_p`, `Ω_∞ = ℂ`) along `E[2ⁿ](K_S) → E(Ω_v)` (`selLocV`, `selLocR`).

**Main results.** The two local conditions agree: `pointRes_embFin_eq_zero_iff` (a prime `p ∈ S`),
`pointRes_embInf_eq_zero_iff` (the real place), with the Kummer-image forms
`torsionRes_embFin_mem_range_iff`, `torsionRes_embInf_mem_range_iff`. Combined with the
automatic Selmer condition at the primes outside `S` (`inflGQ_mem_selmerGroup_iff`, which uses
Milne's *Arithmetic Duality Theorems*, I Lemma 3.3, in its printed form at the primes `p ∉ S`):
`inflGQ y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n` (`inflGQ_mem_selmerAt_iff`).

**Method.** Fix a place, with completion `L` (`ℚ_p` or `ℝ`), an algebraically closed field `Ω ⊇ L`
(`ℚ̄_p` or `ℂ`) and an `L`-isomorphism `ι : Lˢ ≃ Ω` (in characteristic zero the separable closure is
an algebraic closure). Let `H` be the local group of the `G_S` model, acting on `Ω` through
`ρ : H → Gal(Ω/L)`, with `φ_S : H → G_S` the local map (`φ_S h` is characterised by
`j (φ_S h x) = ρ h (j x)` on `K_S`, `j = qbarEmb Ω`), and let `φ : H ≃ G_L = Gal(Lˢ/L)` be an
isomorphism with `ι (φ h x) = ρ h (ι x)`.

1. *The embedding.* By independence of the embedding (`pointRes_eq_pointRes`) the fixed embedding
   may be replaced by `τ = ι⁻¹ ∘ j|_{ℚˢ} : ℚˢ → Lˢ` (`tauEmb`). Then the restriction to `K_S` of
   the image of `φ h` in `G_ℚ` is `φ_S h`: `resGQ (τ^*(φ h)) = φ_S h`
   (`resGQ_absoluteGaloisGroupMap`), since both act on `j(K_S)` as `ρ h`.
2. *The coefficients.* `ι` induces an isomorphism `E(Lˢ) ≃ E(Ω)` (`ptsEquiv`), equivariant along
   `φ` (`ptsEquiv_smul`), hence an isomorphism `H¹(G_L, E(Lˢ)) ≃ H¹(H, E(Ω))` on explicit continuous
   cohomology (`h1Equiv`). On `E[2ⁿ](K_S)` the composite
   `E[2ⁿ](K_S) → E[2ⁿ](ℚˢ) → E(ℚˢ) →(τ) E(Lˢ) →(ι) E(Ω)` is the map `P ↦ j(P)` used by the `G_S`
   model (`ptsEquiv_coeff`), because `ι ∘ τ = j` on `ℚˢ`.
3. *Cocycles.* For a cocycle `c` of `G_S` both models give, at `h ∈ H`, the point
   `j (c (φ_S h))` (`h1Equiv_pointRes`); as `h1Equiv` is an isomorphism, one class vanishes iff
   the other does (`pointRes_eq_zero_iff`).

At a prime `p ∈ S`: `L = ℚ_p`, `Ω = ℚ̄_p`, `ι` the inclusion of the separable closure (bijective),
`H = G_p`, `ρ = id`, `φ` conjugation by `ι` (`galSepEquiv`), `φ_S = locMap S p`. At the real
place: `L = ℝ`, `Ω = ℂ`, `ι` the inclusion followed by an `ℝ`-isomorphism `ℝ̄ ≃ ℂ`,
`H = HrealS S`, `ρ = ρR` (the inverse of `Gal(ℂ/ℝ) ≃ HrealS S`, which needs `2 ∈ S`), `φ_S` the
inclusion. Milne's Proposition 8.1 is not needed for the local comparison.
-/

open CategoryTheory WeierstrassCurve TauCeti TauCeti.ContCohomology ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- A `K`-embedding of separable closures `Kˢ → Lˢ` from a ring homomorphism compatible with the
`K`-structures. It is elaborated over a general `K`, so that its type carries the algebra structure
`Algebra K Lˢ` induced by `L/K`, the one of the fixed embeddings `embFin`, `embInf`. -/
def sepEmbMk (K L : Type*) [Field K] [Field L] [Algebra K L]
    (f : SeparableClosure K →+* SeparableClosure L)
    (hf : ∀ k : K, f (algebraMap K (SeparableClosure K) k) = algebraMap K (SeparableClosure L) k) :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  { f with commutes' := hf }

theorem sepEmbMk_apply (K L : Type*) [Field K] [Field L] [Algebra K L]
    (f : SeparableClosure K →+* SeparableClosure L) (hf) (x : SeparableClosure K) :
    sepEmbMk K L f hf x = f x := rfl

section Generic

variable (L : Type) [Field L] [CharZero L] [Algebra ℚ L] (Ω : Type) [Field Ω] [CharZero Ω]
  [Algebra L Ω] [IsAlgClosed Ω] (ιe : SeparableClosure L ≃ₐ[L] Ω)

/-- **`Gal(Ω/L) ≃ G_L = Gal(Lˢ/L)`**: conjugation by an `L`-isomorphism `ι : Lˢ ≃ Ω`. It is
continuous in both directions for the Krull topologies. -/
def galSepEquiv : (Ω ≃ₐ[L] Ω) ≃ₜ* AbsoluteGaloisGroup L where
  toMulEquiv := AlgEquiv.autCongr ιe.symm
  continuous_toFun := continuous_autCongr ιe.symm
  continuous_invFun := continuous_autCongr ιe

omit [CharZero L] [Algebra ℚ L] [CharZero Ω] [IsAlgClosed Ω] in
/-- `ι (σ' x) = σ (ι x)` for the image `σ'` of `σ` in `G_L`. -/
theorem galSepEquiv_apply (σ : Ω ≃ₐ[L] Ω) (x : SeparableClosure L) :
    ιe (galSepEquiv L Ω ιe σ x) = σ (ιe x) :=
  ιe.apply_symm_apply _

/-- The ring map `ℚˢ → ℚ̄ → Ω → Lˢ` (inclusion, `qbarEmb Ω`, `ι⁻¹`). -/
def tauRingHom : SeparableClosure ℚ →+* SeparableClosure L :=
  ιe.symm.toRingEquiv.toRingHom.comp
    ((qbarEmb Ω).toRingHom.comp (separableClosure ℚ Qbar).val.toRingHom)

/-- **The embedding `τ : ℚˢ → Lˢ`** adapted to the local map `locMapGen`: `ι ∘ τ = j` on `ℚˢ`,
where `j = qbarEmb Ω : ℚ̄ → Ω` (`ιe_tauEmb`). Its type is the one of `embFin p` (resp.
`embInf ()`) at `L = ℚ_p` (resp. `ℝ`). -/
def tauEmb :=
  sepEmbMk ℚ L (tauRingHom L Ω ιe) fun k =>
    (eq_ratCast ((tauRingHom L Ω ιe).comp (algebraMap ℚ (SeparableClosure ℚ))) k).trans
      (eq_ratCast _ k).symm

omit [CharZero L] in
/-- `ι (τ w) = j w`. -/
theorem ιe_tauEmb (w : SeparableClosure ℚ) :
    ιe (tauEmb L Ω ιe w) = qbarEmb Ω (w : Qbar) :=
  ιe.apply_symm_apply _

end Generic

section Coeff

attribute [local instance] omegaDecEq
attribute [local instance high] ksDecEq

variable (L : Type) [Field L] [CharZero L] [Algebra ℚ L] (Ω : Type) [Field Ω] [CharZero Ω]
  [Algebra L Ω] [IsAlgClosed Ω] (ιe : SeparableClosure L ≃ₐ[L] Ω)
  (E : WeierstrassCurve ℚ)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ρ : H →* (Ω ≃ₐ[L] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[L] Ω) z : Set (Ω ≃ₐ[L] Ω))))

omit [CharZero L] [IsAlgClosed Ω] in
/-- `(E/L)/Ω = E/Ω`: both are the base change of `E` along a ring map `ℚ → Ω`, and there is only
one such map. -/
theorem curveEq : (E.baseChange L).baseChange Ω = E.baseChange Ω := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

open scoped Classical in
/-- **The coefficient isomorphism `E(Lˢ) ≃ E(Ω)`** induced by `ι` (on coordinates), with values in
the coefficient group `E(Ω)` of the `G_S` model (`ptsMod`). -/
def ptsEquiv : (E.baseChange L).PointCoeff ≃+ DiscMod.tauV (ptsMod E ρ hρ) :=
  (E.baseChange L).pointCoeffEquiv.symm.trans
    ((Affine.Point.mapEquiv (E.baseChange L) ιe).trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve Ω => V.toAffine.Point) (curveEq L Ω E)))

omit [CharZero L] [IsAlgClosed Ω] in
open scoped Classical in
/-- `ptsEquiv` applies `ι` to the coordinates, then transports along `curveEq`. -/
theorem ptsEquiv_apply (P : ((E.baseChange L).baseChange (SeparableClosure L)).toAffine.Point) :
    ptsEquiv L Ω ιe E ρ hρ ((E.baseChange L).pointCoeffEquiv P) =
      (cast (congrArg (fun V : WeierstrassCurve Ω => V.toAffine.Point) (curveEq L Ω E))
        (Affine.Point.map ιe.toAlgHom P) : DiscMod.tauV (ptsMod E ρ hρ)) := by
  rw [ptsEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

omit [CharZero L] [IsAlgClosed Ω] in
open scoped Classical in
/-- `ptsEquiv (x, y) = (ι x, ι y)`. -/
theorem ptsEquiv_some {x y : SeparableClosure L}
    (h : ((E.baseChange L).baseChange (SeparableClosure L)).toAffine.Nonsingular x y) :
    ∃ h', ptsEquiv L Ω ιe E ρ hρ ((E.baseChange L).pointCoeffEquiv (.some x y h)) =
      (Affine.Point.some (ιe x) (ιe y) h' : DiscMod.tauV (ptsMod E ρ hρ)) := by
  exact ⟨_, (ptsEquiv_apply L Ω ιe E ρ hρ _).trans (Affine.Point.cast_some (curveEq L Ω E) _)⟩

variable (φ : H ≃ₜ* AbsoluteGaloisGroup L) (hφρ : ∀ (h : H) (x : SeparableClosure L),
  ιe (φ h x) = ρ h (ιe x))

omit [CharZero L] [IsAlgClosed Ω] in
open scoped Classical in
include hφρ in
/-- **`ptsEquiv` is equivariant along `φ : H ≃ G_L`**: from `ι (φ h x) = ρ h (ι x)` on
coordinates. -/
theorem ptsEquiv_smul (h : H) (P : (E.baseChange L).PointCoeff) :
    ptsEquiv L Ω ιe E ρ hρ (φ h • P) = h • ptsEquiv L Ω ιe E ρ hρ P := by
  obtain ⟨Q, rfl⟩ := (E.baseChange L).pointCoeffEquiv.surjective P
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, smul_zero, map_zero, smul_zero]
  · rw [smul_pointCoeffEquiv, Affine.Point.map_some]
    rw [(ptsEquiv_some L Ω ιe E ρ hρ _).choose_spec, (ptsEquiv_some L Ω ιe E ρ hρ hxy).choose_spec]
    refine Eq.trans ?_ ((galPt_some E (ρ h) _).choose_spec).symm
    change @Eq (Affine.baseChange E Ω).Point _ _
    rw [Affine.Point.some.injEq]
    exact ⟨hφρ h x, hφρ h y⟩

/-- **The comparison `H¹(G_L, E(Lˢ)) ≃ H¹(H, E(Ω))`** on explicit continuous cohomology, induced
by the compatible pair `(φ, ptsEquiv)` of isomorphisms. -/
def h1Equiv : H1 (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff ≃+
    DiscMod.H1 (ptsMod E ρ hρ) :=
  explicitMap1Equiv (AbsoluteGaloisGroup L) (E.baseChange L).PointCoeff H
    (DiscMod.tauV (ptsMod E ρ hρ)) φ (ptsEquiv L Ω ιe E ρ hρ) continuous_of_discreteTopology
    continuous_of_discreteTopology (ptsEquiv_smul L Ω ιe E ρ hρ φ hφρ)

variable (S : Finset ℕ) (φS : H →ₜ* GS S) (hφ : ∀ h, φS h = locMapGen L Ω S (ρ h))

omit [IsTopologicalGroup H] in
include hφρ hφ in
/-- **The group maps agree**: the restriction to `K_S` of the image of `φ h` in `G_ℚ` along `τ`
is `φ_S h`. Both act on `j(K_S) ⊆ Ω` as `ρ h`: `j (resGQ (τ^* g) x) = ι (τ (τ^* g x)) =
ι (g (τ x)) = ρ h (ι (τ x)) = ρ h (j x)` for `g = φ h`, and `j (φ_S h x) = ρ h (j x)` by the
characterisation of the local map (`qbarEmb_locMapGen`); `j` is injective. -/
theorem resGQ_absoluteGaloisGroupMap (h : H) :
    resGQ S (absoluteGaloisGroupMap (tauEmb L Ω ιe) (φ h)) = φS h := by
  refine AlgEquiv.ext fun x => Subtype.ext ((qbarEmb Ω).injective ?_)
  change qbarEmb Ω _ = qbarEmb Ω _
  rw [coe_resGQ_apply, ← ιe_tauEmb L Ω ιe, absoluteGaloisGroupMap_commutes, hφρ, ιe_tauEmb, hφ]
  exact (qbarEmb_locMapGen L Ω S (ρ h) x).symm

/-- **The coefficient maps agree**: on `P ∈ E[2ⁿ](K_S)`, the composite
`E[2ⁿ](K_S) → E[2ⁿ](ℚˢ) → E(ℚˢ) →(τ) E(Lˢ) →(ι) E(Ω)` is the coefficient map of the `G_S` model,
`P ↦ j(P)` (`torsCompare` followed by `torsIncl`), since `ι ∘ τ = j` on coordinates. -/
theorem ptsEquiv_coeff (n : ℕ) (P : DiscMod.tauV (towerA S E n)) :
    ptsEquiv L Ω ιe E ρ hρ
        (E.pointCoeffBaseChange (tauEmb L Ω ιe) (torsCoeffMap S E n P : E.PointCoeff)) =
      DiscMod.tauMap (torsCompare S E ρ hρ φS hφ n ≫ torsIncl E ρ hρ n) P := by
  rw [coe_torsCoeffMap]
  change _ = (ptCompare S E (Ω := Ω) ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S)) :
    DiscMod.tauV (ptsMod E ρ hρ))
  generalize ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S)) = Q
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
    rfl
  · obtain ⟨h1, e1⟩ : ∃ h1, ksPointCoeff S E (Affine.Point.some x y hxy) =
        E.pointCoeffEquiv (Affine.Point.some (ksSep S x) (ksSep S y) h1) := ⟨_, rfl⟩
    obtain ⟨h2, e2⟩ : ∃ h2, (ptCompare S E (Ω := Ω) (Affine.Point.some x y hxy) :
        DiscMod.tauV (ptsMod E ρ hρ)) =
        (Affine.Point.some (ksToΩ S x) (ksToΩ S y) h2 : DiscMod.tauV (ptsMod E ρ hρ)) := ⟨_, rfl⟩
    rw [e1, e2, pointCoeffBaseChange_pointCoeffEquiv_some,
      (ptsEquiv_some L Ω ιe E ρ hρ _).choose_spec]
    change @Eq (Affine.baseChange E Ω).Point _ _
    rw [Affine.Point.some.injEq]
    exact ⟨ιe_tauEmb L Ω ιe _, ιe_tauEmb L Ω ιe _⟩

include hφρ in
/-- **The two local classes correspond**: `h1Equiv` carries the `G_ℚ`-model local class of
`inflGQ y` (restriction along `τ` of its image in `H¹(G_ℚ, E(ℚˢ))`) to the `G_S`-model local class
(restriction to `H`, then the coefficient map to `E(Ω)`). On a cocycle `c` both are
`h ↦ j (c (φ_S h))`, by `resGQ_absoluteGaloisGroupMap` and `ptsEquiv_coeff`. -/
theorem h1Equiv_pointRes (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    h1Equiv L Ω ιe E ρ hρ φ hφρ (E.pointRes (tauEmb L Ω ιe)
        (explicitCoeff1 _ _ (E.torsionCoeffIncl (2 ^ n)) continuous_of_discreteTopology
          (inflGQ S E n y))) =
      DiscMod.H1Map (torsCompare S E ρ hρ φS hφ n ≫ torsIncl E ρ hρ n)
        (DiscMod.H1Res φS (towerA S E n) y) := by
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    refine congrArg (fun z : Z1 H (DiscMod.tauV (ptsMod E ρ hρ)) => (z : DiscMod.H1 (ptsMod E ρ hρ)))
      (Subtype.ext (funext fun h => ?_))
    change ptsEquiv L Ω ιe E ρ hρ (E.pointCoeffBaseChange (tauEmb L Ω ιe)
        (torsCoeffMap S E n ((c : GS S → DiscMod.tauV (towerA S E n))
          (resGQ S (absoluteGaloisGroupMap (tauEmb L Ω ιe) (φ h)))) : E.PointCoeff)) =
      DiscMod.tauMap (torsCompare S E ρ hρ φS hφ n ≫ torsIncl E ρ hρ n)
        ((c : GS S → DiscMod.tauV (towerA S E n)) (φS h))
    rw [resGQ_absoluteGaloisGroupMap L Ω ιe ρ φ hφρ S φS hφ h]
    exact ptsEquiv_coeff L Ω ιe E ρ hρ S φS hφ n _

include hφρ in
/-- **The local conditions agree** (generic place): the `G_ℚ`-model local class vanishes iff the
`G_S`-model local class does (`h1Equiv` is an isomorphism). -/
theorem pointRes_eq_zero_iff (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    E.pointRes (tauEmb L Ω ιe)
        (explicitCoeff1 _ _ (E.torsionCoeffIncl (2 ^ n)) continuous_of_discreteTopology
          (inflGQ S E n y)) = 0 ↔
      DiscMod.H1Map (torsCompare S E ρ hρ φS hφ n ≫ torsIncl E ρ hρ n)
        (DiscMod.H1Res φS (towerA S E n) y) = 0 := by
  rw [← (h1Equiv L Ω ιe E ρ hρ φ hφρ).map_eq_zero_iff, h1Equiv_pointRes]

end Coeff

/-! ## The finite places -/

section Finite

/-- **`Lˢ = L̄` in characteristic zero**: the inclusion of the separable closure into the
algebraic closure is bijective (every algebraic element is separable). -/
def sepAlgEquiv (L : Type) [Field L] [CharZero L] : SeparableClosure L ≃ₐ[L] AlgebraicClosure L :=
  AlgEquiv.ofBijective (separableClosure L (AlgebraicClosure L)).val
    ⟨Subtype.val_injective, fun z =>
      ⟨⟨z, mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable L z)⟩, rfl⟩⟩

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- **The local conditions at a prime `p ∈ S` agree**: the restriction to `ℚ_p` (along the fixed
embedding `embFin p`) of the image of `inflGQ y` in `H¹(G_ℚ, E(ℚˢ))` vanishes iff
`selLocV y = H¹(κ_p)(res_p y) ∈ H¹(G_p, E(ℚ̄_p))` vanishes. -/
theorem pointRes_embFin_eq_zero_iff (p : Nat.Primes) (hp : (p : ℕ) ∈ S) (n : ℕ)
    (y : DiscMod.H1 (towerA S E n)) :
    E.pointRes (embFin p)
        (explicitCoeff1 _ _ (E.torsionCoeffIncl (2 ^ n)) continuous_of_discreteTopology
          (inflGQ S E n y)) = 0 ↔
      selLocV S E ⟨p, hp, p.2⟩ n y = 0 := by
  rw [← E.pointRes_eq_pointRes (tauEmb (QpCompletion p) (AlgebraicClosure (QpCompletion p))
    (sepAlgEquiv (QpCompletion p)))]
  exact pointRes_eq_zero_iff (QpCompletion p) (AlgebraicClosure (QpCompletion p))
    (sepAlgEquiv (QpCompletion p)) E (MonoidHom.id _) (isOpen_stab_finite S ⟨p, hp, p.2⟩)
    (galSepEquiv _ _ (sepAlgEquiv (QpCompletion p)))
    (fun h x => galSepEquiv_apply _ _ _ h x) S (φvS S ⟨p, hp, p.2⟩) (fun _ => rfl) n y

/-- `pointRes_embFin_eq_zero_iff`, indexed by a place `v` of `S`. -/
theorem pointRes_embFin_eq_zero_iff' (v : placesS S) (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    E.pointRes (embFin ⟨v.1, v.2.2⟩)
        (explicitCoeff1 _ _ (E.torsionCoeffIncl (2 ^ n)) continuous_of_discreteTopology
          (inflGQ S E n y)) = 0 ↔
      selLocV S E v n y = 0 :=
  pointRes_embFin_eq_zero_iff S E ⟨v.1, v.2.2⟩ v.2.1 n y

end Finite

/-! ## The real place -/

section Real

/-- `ℝˢ ≃ ℂ`: `ℝˢ = ℝ̄`, and `ℂ` is an algebraic closure of `ℝ`. -/
def sepComplexEquiv : SeparableClosure ℝ ≃ₐ[ℝ] ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  (sepAlgEquiv ℝ).trans (IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ)

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) (h2 : 2 ∈ S)

/-- `HrealS S ≃ₜ* Gal(ℂ/ℝ)` (both groups are discrete), the inverse of the local map at the real
place (`2 ∈ S`). Its underlying map is `ρR S h2`. -/
def hrealContEquiv : HrealS S ≃ₜ* GR where
  toMulEquiv := (hrealEquiv S h2).symm
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- `HrealS S ≃ₜ* G_ℝ = Gal(ℝˢ/ℝ)`: through `Gal(ℂ/ℝ)` and conjugation by `ℝˢ ≃ ℂ`. -/
def hrealSepEquiv : HrealS S ≃ₜ* AbsoluteGaloisGroup ℝ :=
  (hrealContEquiv S h2).trans (galSepEquiv ℝ ℂ sepComplexEquiv)

/-- **The local conditions at the real place agree**: the restriction to `ℝ` (along `embInf ()`)
of the image of `inflGQ y` in `H¹(G_ℚ, E(ℚˢ))` vanishes iff
`selLocR y ∈ H¹(HrealS S, E(ℂ))` vanishes. -/
theorem pointRes_embInf_eq_zero_iff (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    E.pointRes (embInf ())
        (explicitCoeff1 _ _ (E.torsionCoeffIncl (2 ^ n)) continuous_of_discreteTopology
          (inflGQ S E n y)) = 0 ↔
      selLocR S E h2 n y = 0 := by
  rw [← E.pointRes_eq_pointRes (tauEmb ℝ ℂ sepComplexEquiv)]
  exact pointRes_eq_zero_iff ℝ ℂ sepComplexEquiv E (ρR S h2) (isOpen_stab_real S h2)
    (hrealSepEquiv S h2) (fun h x => galSepEquiv_apply _ _ _ _ x) S (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) n y

end Real

/-! ## The Selmer groups -/

section Selmer

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

open scoped Classical in
/-- **Kummer-image form at a prime `p ∈ S`**: the restriction of `inflGQ y` to `ℚ_p` is a local
Kummer class iff `selLocV y = 0` (the local condition of
`mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap`: the image of the local Kummer map
is the kernel of `H¹(ℚ_p, E[2ⁿ]) → H¹(ℚ_p, E)`, and restriction commutes with that map). -/
theorem torsionRes_embFin_mem_range_iff (p : Nat.Primes) (hp : (p : ℕ) ∈ S) (n : ℕ)
    (y : DiscMod.H1 (towerA S E n)) :
    E.torsionRes (embFin p) (2 ^ n) (inflGQ S E n y) ∈
        ((E.baseChange (QpCompletion p)).kummerMap (2 ^ n) (by simp)).range ↔
      selLocV S E ⟨p, hp, p.2⟩ n y = 0 := by
  rw [WeierstrassCurve.range_kummerMap, AddMonoidHom.mem_ker,
    ← WeierstrassCurve.pointRes_torsionCoeffIncl]
  exact pointRes_embFin_eq_zero_iff S E p hp n y

open scoped Classical in
/-- **Kummer-image form at the real place**. -/
theorem torsionRes_embInf_mem_range_iff (h2 : 2 ∈ S) (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    E.torsionRes (embInf ()) (2 ^ n) (inflGQ S E n y) ∈
        ((E.baseChange (RealCompletion ())).kummerMap (2 ^ n) (by simp)).range ↔
      selLocR S E h2 n y = 0 := by
  rw [WeierstrassCurve.range_kummerMap, AddMonoidHom.mem_ker,
    ← WeierstrassCurve.pointRes_torsionCoeffIncl]
  exact pointRes_embInf_eq_zero_iff S E h2 n y

variable (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

include hW hgood in
/-- **The Selmer groups of the two models correspond under inflation**: for an integral model `W`
with good reduction outside `S`, `2 ∈ S`, and Milne's Lemma 3.3 (printed form) at the primes
outside `S`, `inflGQ y ∈ Sel_{2ⁿ}(E/ℚ)` iff `y ∈ SelH1 n`. At `p ∉ S` the Selmer condition holds
for every inflated class (`inflGQ_mem_selmerGroup_iff`); at `p ∈ S` and at the real place the
conditions agree (`torsionRes_embFin_mem_range_iff`, `pointRes_embInf_eq_zero_iff`). -/
theorem inflGQ_mem_selmerAt_iff
    (hpr : ∀ p : Nat.Primes, (p : ℕ) ∉ S → MilneADT_I_3_3_printed (p : ℕ)) (n : ℕ)
    (y : DiscMod.H1 (towerA S E n)) :
    inflGQ S E n y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n := by
  rw [selmerAt, AddSubgroup.mem_inf, inflGQ_mem_selmerGroup_iff S E W hW h2 hgood hpr y,
    WeierstrassCurve.mem_selmerGroup_iff, WeierstrassCurve.mem_shafarevichTateGroup_iff, SelH1,
    AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
  refine and_congr ⟨fun h v => ?_, fun h p hp => ?_⟩ ⟨fun h => ?_, fun h i => ?_⟩
  · rw [AddMonoidHom.mem_ker]
    exact (torsionRes_embFin_mem_range_iff S E ⟨v.1, v.2.2⟩ v.2.1 n y).1 (h _ v.2.1)
  · exact (torsionRes_embFin_mem_range_iff S E p hp n y).2 (h ⟨p, hp, p.2⟩)
  · rw [AddMonoidHom.mem_ker]
    exact (pointRes_embInf_eq_zero_iff S E h2 n y).1 (h ())
  · exact (pointRes_embInf_eq_zero_iff S E h2 n y).2 h

end Selmer

end ZInQ.Contrib.GaloisPT
