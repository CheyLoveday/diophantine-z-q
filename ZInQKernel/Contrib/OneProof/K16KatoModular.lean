import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The modular representation attached to an elliptic curve, in Kato's normalisation

Let `E'/ℚ` be an elliptic curve. A `KatoNewformRep E'` is a two-dimensional `ℚ₂`-representation
`(V, ρ)` of `Gal(ℚ̄/ℚ)` together with an isomorphism `e : ℚ₂ ⊗_{ℤ₂} T₂E' ≅ V` under which
`ρ(σ) = κ(σ)⁻¹ · ρ_{E'}(σ)`, `κ` the `2`-adic cyclotomic character: `V ≅ V₂E'(−1)`, i.e.
`V₂E' ≅ V(1)`.

`KatoModularWith E' P` says that some `W : KatoNewformRep E'` satisfies the property `P`. It is the
leaf through which Kato's printed theorems on `V_{F_λ}(f)` (for the weight-two newform `f` attached
to `E'`, `F = ℚ`, `λ = 2`, `F_λ = ℚ₂`, `O_λ = ℤ₂`) enter: each use instantiates `P` with a defined
`Prop` quoting Kato's statement for every lattice of `W.V`. Lanes that need several of Kato's
statements about the same `f` conjoin them inside one `P`.

## The composite leaf: classification of its pieces (quoted from page renders)

PRINTED:
* BCDT, *On the modularity of elliptic curves over ℚ: wild 3-adic exercises*, J. AMS 14 (2001)
  (author manuscript; the published page range differs between sources, Kato's bibliography gives
  849–939), Theorem A: "If E/ℚ is an elliptic curve, then E is modular." In the introduction
  "modular" is any of six equivalent conditions, among them "(4) For all primes ℓ, the
  representation ρ_{E,ℓ} is modular", where `ρ_{f,λ}` is the unique irreducible representation with
  `tr ρ_{f,λ}(Frob_p) = a_p(f)` for `p ∤ Nℓ`.
* Kato, Astérisque 295 (2004), p. 119: "all elliptic curves over ℚ are modular ([Wi] [BCDT])".
* Kato, (14.10.3), p. 240: "det(1 − Fr_ℓ^{−1}u ; H⁰(ℚ_ℓ^{ur}, V_{F_λ}(f))) = 1 − a_ℓu + ε(ℓ)ℓ^{k−1}u²"
  (`Fr_ℓ` arithmetic); proof of Thm 12.4 (2), p. 228: the representation on `V_{F_λ}(f)` "is
  irreducible and is not abelian".
* Kato, 17.5, p. 274: "In the case f of weight 2 and T = (T_pE)(−1) for an elliptic curve E over
  ℚ, …": Kato uses `(T_pE)(−1)` as a `Gal(ℚ̄/ℚ)`-stable lattice of `V_{F_λ}(f)`.

TRANSCRIPTION (our step, not printed as one statement): matching BCDT's `Frob_p` convention with
Kato's arithmetic `Fr_ℓ⁻¹`, and the twist `V_{ℚ₂}(f) ≅ V₂E'(−1)`. Both sides are irreducible
two-dimensional representations, unramified at almost all `ℓ`; at `k = 2`, `ε = 1`, the arithmetic
Frobenius on `V(f)(1)` has trace `a_ℓ` and determinant `ℓ`, as on `V₂E'` (Milne, *Elliptic
Curves*, 2nd ed., V Prop. 8.3); Chebotarev and Brauer–Nesbitt give the isomorphism. This matches
Example 13.3, p. 225, at `k = 2`, `r = 1` (`P_ℓ(t) = 1 − a_ℓ t + ℓ t²` for `T = V_{O_λ}(f)(1)`).

So `KatoModularWith` is a named composite input, never proved here, and only ever used with a
literal, defined `P` quoting a printed theorem of Kato for every lattice of `W.V`.

## Lattices

`KatoLattice W` is a `Gal(ℚ̄/ℚ)`-stable `ℤ₂`-lattice of `W.V` (Kato's "Gal(ℚ̄/ℚ)-stable O_λ-lattice
T of V_{F_λ}", p. 221): a finitely generated `ℤ₂`-submodule spanning `V` over `ℚ₂`, stable under
every `ρ(σ)`. `KatoLattice.rep` is the induced action.

## Local instances

The structure's module fields are made instances locally (`attribute [local instance]` on
`KatoNewformRep.acg`, `.modQ`, `.modZ`, `.tower`, `.fin`); no global instance is declared.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Contrib.K16KatoModular

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport

/-- The `2`-adic cyclotomic character `κ : Gal(ℚ̄/ℚ) → ℤ₂ˣ`, `σ(ζ) = ζ^{κ(σ)}` for every
`2`-power root of unity `ζ` (Mathlib's `cyclotomicCharacter`). -/
def katoKappa : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤ_[2]ˣ :=
  (cyclotomicCharacter katoGTOmega 2).comp
    (MulSemiringAction.toRingAut (katoGTOmega ≃ₐ[ℚ] katoGTOmega) katoGTOmega)

/-- **Kato's `V_{ℚ₂}(f)` for the newform attached to `E'`, with `V₂E' ≅ V(1)`.** A two-dimensional
`ℚ₂`-representation `(V, ρ)` of `Gal(ℚ̄/ℚ)` and an isomorphism `e : ℚ₂ ⊗ T₂E' ≅ V` with
`ρ(σ) ∘ e = e ∘ κ(σ)⁻¹ ρ_{E'}(σ)`. -/
structure KatoNewformRep (E' : WeierstrassCurve ℚ) where
  /-- The underlying space. -/
  V : Type
  [acg : AddCommGroup V]
  [modQ : Module ℚ_[2] V]
  [modZ : Module ℤ_[2] V]
  [tower : IsScalarTower ℤ_[2] ℚ_[2] V]
  [fin : FiniteDimensional ℚ_[2] V]
  /-- Dimension two. -/
  finrank_eq : Module.finrank ℚ_[2] V = 2
  /-- The action of `Gal(ℚ̄/ℚ)`. -/
  ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (V →ₗ[ℚ_[2]] V)
  /-- The comparison `ℚ₂ ⊗_{ℤ₂} T₂E' ≅ V`. -/
  e : (ℚ_[2] ⊗[ℤ_[2]] ellTate E' katoGTOmega) ≃ₗ[ℚ_[2]] V
  /-- `ρ(σ) = κ(σ)⁻¹ · ρ_{E'}(σ)` under `e`: `V ≅ V₂E'(−1)`. -/
  equivariant : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E' katoGTOmega),
    ρ σ (e (1 ⊗ₜ t)) = ((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) •
      e (1 ⊗ₜ ellTateRep E' katoGTOmega σ t)
  /-- The level `N` of the newform `f`. -/
  N : ℕ
  /-- The Fourier coefficients `a_n` of `f` (`F = ℚ`). -/
  a : ℕ → ℤ
  /-- Kato (14.10.3), p. 240, at `k = 2`, `ε = 1`: for a prime `ℓ ∤ 2N` and an arithmetic
  Frobenius `σ` at `ℓ`, `det(1 − Fr_ℓ⁻¹ u; V) = 1 − a_ℓ u + ℓ u²`, i.e. the characteristic
  polynomial of `ρ(σ)⁻¹` is `X² − a_ℓ X + ℓ`. -/
  frob : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ 2 * N → ∀ σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega,
    IsGalArithFrobAt katoGTOmega σ ℓ →
      (ρ σ⁻¹).charpoly = Polynomial.X ^ 2 - Polynomial.C ((a ℓ : ℤ) : ℚ_[2]) * Polynomial.X +
        Polynomial.C ((ℓ : ℕ) : ℚ_[2])
  /-- `a_p(f) = p + 1 − #Ẽ'(𝔽_p)` at every prime `p` of good reduction of an integral model. -/
  a_good : ∀ Wz : WeierstrassCurve ℤ, Wz.map (Int.castRingHom ℚ) = E' →
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ}

/-- **A `Gal(ℚ̄/ℚ)`-stable `ℤ₂`-lattice of `W.V`**: finitely generated, spanning `V` over `ℚ₂`,
stable under every `ρ(σ)`. -/
structure KatoLattice (W : KatoNewformRep E') where
  /-- The lattice. -/
  L : Submodule ℤ_[2] W.V
  fg : L.FG
  span_eq : Submodule.span ℚ_[2] (L : Set W.V) = ⊤
  stable : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega), ∀ v ∈ L, W.ρ σ v ∈ L

variable {W : KatoNewformRep E'}

/-- `ρ(σ)` as a `ℤ₂`-linear map of `V`. -/
def KatoNewformRep.rhoZ (W : KatoNewformRep E') (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    W.V →ₗ[ℤ_[2]] W.V :=
  (W.ρ σ).restrictScalars ℤ_[2]

/-- The action of `Gal(ℚ̄/ℚ)` on a stable lattice. -/
def KatoLattice.rep (Λ : KatoLattice W) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (Λ.L →ₗ[ℤ_[2]] Λ.L) where
  toFun σ := (W.rhoZ σ).restrict (fun v hv => Λ.stable σ v hv)
  map_one' := by
    ext v
    simp [KatoNewformRep.rhoZ]
  map_mul' σ τ := by
    ext v
    simp [KatoNewformRep.rhoZ]

theorem KatoLattice.rep_apply (Λ : KatoLattice W) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (v : Λ.L) :
    ((Λ.rep σ v : Λ.L) : W.V) = W.ρ σ v :=
  rfl

variable (M : ℕ) [NeZero M]

/-- **Kato, Theorem 12.4 (1), for the lattices of `W.V`.** Astérisque 295, p. 221 (setting 12.3:
"Let k, N and f = Σ_{n⩾1} a_n q^n be as in the beginning of Chap. III, and let F = ℚ(a_n ; n ⩾ 1)
be as before. Let λ be a place of F lying over p, F_λ the local field of F at λ, O_λ the valuation
ring of F_λ, m_λ the maximal ideal of O_λ, and let Λ = O_λ[[G_∞]]. Consider the two dimensional
representation V_{F_λ}(f) of Gal(ℚ̄/ℚ) over F_λ associated to f (8.3)."):

"Theorem 12.4. — Take any Gal(ℚ̄/ℚ)-stable O_λ-lattice T of V_{F_λ}. Then:
(1) 𝐇²(T) is a torsion Λ-module."

No `p ≠ 2` and no non-CM condition occurs in (1) (only in (3)); Remark 12.8, p. 223: "The proofs
of Thm. 12.4, 12.5, 12.6 are given in §13 in the case f has no CM and in §15 in the case f has
CM." Here `p = 2`, `F = ℚ`, `O_λ = ℤ₂`, `Λ = ℤ₂[[G_∞]] = KatoLam`, and
`𝐇²(T) = katoNATH M T ρ_T _ 2` (Kato's object built from `T`, natural action). -/
def Kato124One (W : KatoNewformRep E') : Prop :=
  ∀ (Λ : KatoLattice W) (hc : KatoContinuous Λ.L Λ.rep), KatoH2Torsion (katoNATH M Λ.L Λ.rep hc)

/-- **The leaf**: some `W : KatoNewformRep E'` has the property `P` (modularity of `E'` with
Kato's normalisation, and Kato's statement `P` for the newform). -/
def KatoModularWith (E' : WeierstrassCurve ℚ) (P : KatoNewformRep E' → Prop) : Prop :=
  ∃ W : KatoNewformRep E', P W

theorem KatoModularWith.mono {E' : WeierstrassCurve ℚ} {P Q : KatoNewformRep E' → Prop}
    (h : KatoModularWith E' P) (hPQ : ∀ W, P W → Q W) : KatoModularWith E' Q := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, hPQ W hW⟩

end ZInQ.Contrib.K16KatoModular
