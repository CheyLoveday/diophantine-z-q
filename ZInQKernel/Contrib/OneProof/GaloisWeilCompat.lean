import ZInQKernel.Contrib.OneProof.GaloisKummerLocal
import ZInQKernel.Contrib.OneProof.GaloisConcreteIncl

/-! # Compatibility of the Weil pairings across levels

**Literature form** (`WeilLevelCompat`): for the family `eₙ` of pairings on `E[2ⁿ]`,
`2 · e_{n+1}(a, a′) = eₙ(2a, 2a′)` for `a, a′ ∈ E[2ⁿ⁺¹]` (written additively in `μ`). This is
Milne, "Abelian Varieties", §16 in Cornell–Silverman (eds.), *Arithmetic Geometry* (1986),
p. 131: "Lemma 16.1. Let m and n be integers not divisible by the characteristic of k. Then for
all a ∈ A_mn(k̄) and a′ ∈ A^∨_mn(k̄), ē_mn(a, a′)^n = ē_m(na, na′)", with `m = 2ⁿ`, `n = 2`, for
the pairings `ē^λ` of the principal polarization of `E` (= its own Jacobian: "Jacobian Varieties",
same volume, Thm 6.6 p. 186, p. 189 "the canonical polarization", p. 199 "all elliptic curves are
their own Jacobians"; `ē^λ_m(a, a′) = ē_m(a, λa′)`, p. 132). Nondegeneracy and Galois
equivariance (the `WeilPairingData` conditions) are p. 131: "this can be identified with a
nondegenerate pairing of Gal(k̄/k)-modules ē_m: A_m(k̄) × A^∨_m(k̄) → k̄^×"; bilinearity is part
of "pairing" in Milne's usage. The family `eₙ` is used as "the Weil pairing" both of Milne §16
and of Poonen–Rains §4 (the Kummer leaf); identifying those two constructions is implicit in
using one family.

**Our step** (`weilTowerCompat_of_levelCompat`): with `towerU` surjective (every `P ∈ E[2ⁿ]` is
`2P′`), bilinearity gives `e_{n+1}(P, Q) = e_{n+1}(2P′, Q) = 2 e_{n+1}(P′, Q) = eₙ(2P′, 2Q) =
eₙ(P, 2Q)`, i.e. `WeilTowerCompat`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- **Milne, Abelian Varieties, Lemma 16.1** for the family of pairings (see the module
docstring): `2 · e_{n+1}(a, a′) = eₙ(2a, 2a′)`. -/
def WeilLevelCompat (ep : ∀ n, WeilPairingData S E n) : Prop :=
  ∀ n (a a' : (towerA S E (n + 1)).obj.V),
    (2 : ℕ) • (ep (n + 1)).1 a a' =
      (ep n).1 ((towerU S E n).hom.hom.hom a) ((towerU S E n).hom.hom.hom a')

/-- **`WeilTowerCompat` from Lemma 16.1** (our step: divisibility and bilinearity). -/
theorem weilTowerCompat_of_levelCompat (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (ep : ∀ n, WeilPairingData S E n) (h : WeilLevelCompat S E ep) :
    WeilTowerCompat S E invv invR ep := by
  rw [weilTowerCompat_iff]
  intro n P Q
  obtain ⟨P₀, rfl⟩ := towerU_surjective S E hM W hW h2 hgood n P
  let P' : (towerA S E (n + 1)).obj.V := P₀
  have hi : (towerI S E n).hom.hom.hom ((towerU S E n).hom.hom.hom P') = (2 : ℕ) • P' :=
    congrArg (fun f : towerA S E (n + 1) ⟶ towerA S E (n + 1) => f.hom.hom.hom P')
      (towerU_comp_towerI S E n)
  have h3 : (ep (n + 1)).1 ((2 : ℕ) • P') Q = (2 : ℕ) • (ep (n + 1)).1 P' Q :=
    DFunLike.congr_fun (map_nsmul (ep (n + 1)).1 2 P') Q
  exact ((congrArg (fun z => (ep (n + 1)).1 z Q) hi).trans h3).trans (h n P' Q)

end ZInQ.Contrib.GaloisPT
