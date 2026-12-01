import ZInQKernel.Contrib.OneProof.RC.FibreDuality.Cyclotomic2
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Cochains
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Galois
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.Dual

/-!
# The Poitou–Tate tail in degree two (shared print row)

Print: J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Theorem 4.10(b) at
`r = 2` (p. 57): for a finite `G_S`-module `M` whose order is a unit in `R_{K,S}`, the map
`γ² : ⊕_{v ∈ S} H²(K_v, M) → H⁰(G_S, M^D)^∨` (defined on p. 56: local duality (2.3), p. 28,
followed by the dual of `β⁰`) fits in the exact sequence
`H²(G_S, M) → ⊕_{v ∈ S} H²(K_v, M) → H⁰(G_S, M^D)^∨ → 0`.

Reading of the hypotheses:

* the archimedean terms vanish (p. 55: `H⁰(ℂ, M) = 0` in the modified sense) because `K` has no
  real place (`IsTotallyComplex`);
* "order a unit in `R_{K,S}`" is read as: `S` contains the places above `2` and `M` is a
  `2`-group;
* the dual `M^D = Hom(M, μ)` is given as an explicit finite `N` with a perfect pairing
  `β : M × N → T`, where `T ≅ ℤ/2ⁿ` with `G_S` acting through the `2`-adic cyclotomic character
  `cyc2` (that is, `T ≅ μ_{2ⁿ}`); since `β` is perfect into `ℤ/2ⁿ`, `M` is killed by `2ⁿ`, so
  no separate torsion hypothesis is needed;
* the local maps `lam v : H²(G_v, M) → H⁰(G_v, N)^∨` are quantified existentially (no local
  class field theory in Lean): bijective (local duality, (2.3)), compatible with the
  `R`-structure (the cup product is `R`-bilinear), and such that the sequence is exact at
  `⊕_v H²` and surjective onto `H⁰(G_S, N)^∨`.

Cohomology is that of the continuous cochains (`contCochains`), with restriction
`resCochains (locMap K S v)`. Degree `≥ 3` vanishing is a separate row
(`MilneGlobalDimensionTwo`).

Kinds: definitions (a statement: the cited row).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

/-- `H^i(G, M)` of the continuous cochains, as an `R`-module. Kind: definition. -/
abbrev contH (R : Type) [CommRing R] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (i : ℤ) : Type :=
  ↑((natCx (contCochains R G M)).toCC.homology i)

/-- **The Poitou–Tate tail in degree two** (Milne, ADT I.4.10(b), `r = 2`, p. 57; `γ²` p. 56).
Kind: definition (a statement; the cited row). -/
def PoitouTateH2Tail : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
  ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
  (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) → ∀ [HasTwoPowerRoots K S],
  ∀ (n : ℕ) (R : Type) [CommRing R]
    (M N T : Type) [AddCommGroup M] [Module R M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (GKS K S) M]
    [AddCommGroup N] [Module R N] [DistribMulAction (GKS K S) N]
    [SMulCommClass (GKS K S) R N] [TopologicalSpace N] [DiscreteTopology N]
    [ContinuousSMul (GKS K S) N]
    [AddCommGroup T] [DistribMulAction (GKS K S) T] [TopologicalSpace T] [DiscreteTopology T]
    [ContinuousSMul (GKS K S) T],
    Finite M → Finite N →
    ∀ e : T ≃+ ZMod (2 ^ n),
    (∀ (g : GKS K S) (a : T), e (g • a) = PadicInt.toZModPow n (cyc2 K S g : ℤ_[2]) * e a) →
    ∀ β : M →+ N →+ T,
    (∀ (g : GKS K S) (m : M) (y : N), β (g • m) (g • y) = g • β m y) →
    (∀ (r : R) (m : M) (y : N), β (r • m) y = β m (r • y)) →
    Function.Bijective (fun m : M => e.toAddMonoidHom.comp (β m)) →
    Function.Bijective (fun y : N => e.toAddMonoidHom.comp (β.flip y)) →
    ∃ lam : ∀ v : Places K S,
        contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2 →+
          (contH R (Gloc K v.1) (ResMod (locMap K S v.1) N) 0 →+ ZMod (2 ^ n)),
      (∀ v, Function.Bijective (lam v)) ∧
      (∀ v (r : R) c y, lam v (r • c) y = lam v c (r • y)) ∧
      (∀ c : ∀ v : Places K S, contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2,
        (∃ z : contH R (GKS K S) M 2, ∀ v,
            (HomologicalComplex.homologyMap
              (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
              (natHom (resCochains (k := R) (M := M) (locMap K S v.1)))) 2).hom z = c v) ↔
          ∀ y : contH R (GKS K S) N 0,
            ∑ᶠ v, lam v (c v) ((HomologicalComplex.homologyMap
              (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
              (natHom (resCochains (k := R) (M := N) (locMap K S v.1)))) 0).hom y) = 0) ∧
      (∀ φ : contH R (GKS K S) N 0 →+ ZMod (2 ^ n),
        ∃ c : ∀ v : Places K S, contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2,
          ∀ y, ∑ᶠ v, lam v (c v) ((HomologicalComplex.homologyMap
              (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
              (natHom (resCochains (k := R) (M := N) (locMap K S v.1)))) 0).hom y) = φ y)

end ZInQ.Contrib.OneProof.Ms7Mx.E6
