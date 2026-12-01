import ZInQKernel.Contrib.OneProof.K16KatoModular
import ZInQKernel.Contrib.OneProof.K16KatoH2Torsion

/-! # Kato's `V_{ℚ₂}(f)` without the comparison isomorphism, and Deligne–Serre's Lemme 3.2

The node `KatoNewformRep E'` carries an isomorphism `e : ℚ₂ ⊗ T₂E' ≅ V` with
`ρ(σ) = κ(σ)⁻¹ ρ_{E'}(σ)` as a datum. Here the node is restated without `e`. Its new fields are
printed facts about Kato's `V_{F_λ}(f)` (Kato, Astérisque 295, 2004; `F = ℚ`, `λ = 2`, `k = 2`):

* `continuous_ρ` — Kato 13.1 / Example 13.3, pp. 224–225: "a free `O_L`-module of finite rank
  endowed with a continuous `O_L`-linear action of `Gal(ℚ̄/ℚ)`", applied to `T = V_{O_λ}(f)(k − r)`;
  13.8 applies it to `V_{O_λ}(f)`. Stated for the `2`-adic topology through a lattice (see
  `KatoRepContinuous`).
* `frob₀` — Kato (14.10.3), p. 240, LITERALLY: "For any prime number `ℓ` which is not divided by
  `λ`, `det_{F_λ}(1 − Fr_ℓ^{−1}u ; H⁰(ℚ_ℓ^{ur}, V_{F_λ}(f))) = 1 − a_ℓu + ε(ℓ)ℓ^{k−1}u²`. Here `Fr_ℓ` is
  the arithmetic Frobenius of `ℓ`. (`H⁰(ℚ_ℓ^{ur}, )` means the fixed part by the inertia subgroup of
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`.)" With `ε` trivial (`ε(ℓ) = 0` for `ℓ ∣ N`, p. 161). The field states it for
  `ℓ ∤ 2N` only: every consumer below uses it only there.
* `irred` — Kato p. 226, condition (iv) in the case of 13.3: "`T ⊗_{O_L} L` is irreducible as a
  representation of `Gal(ℚ̄/ℚ)` over `L`" (due to Ribet; the CM caveat there concerns (v) only).

PROVED from them:
* `KatoNewformRep₀.inertiaInv_eq_top` / `rho_inertia`: for `ℓ ∤ 2N` the polynomial has degree `2`,
  so the inertia invariants are all of `V`: `ρ` is unramified at `ℓ` (the degree step);
* `KatoNewformRep₀.frob`: the node's previous field, `charpoly ρ(σ)⁻¹ = X² − a_ℓX + ℓ`;
* `KatoNewformRep₀.trace_rho`: `Tr ρ(σ) = a_ℓ/ℓ`.

The Deligne–Serre leaf `DeligneSerre32` (Ann. sci. ÉNS (4) 7, 1974, Lemme 3.2, p. 513) is stated
with `X` the primes outside a finite set (their Remarque 3.3) and the arithmetic Frobenius (their
footnote (¹)).

Also PROVED: the `2`-adic cyclotomic character `κ` at an arithmetic Frobenius at an odd prime `ℓ` is
`ℓ`, and `κ` is trivial on inertia at odd primes (`katoKappa_eq_of_cong`).
-/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace ZInQ.Contrib.K16KatoDS

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular

/-- `Gal(ℚ̄/ℚ)`. -/
abbrev KatoGal : Type := katoGTOmega ≃ₐ[ℚ] katoGTOmega

/-- `𝒪_{ℚ̄}`. -/
abbrev KatoOk : Type := integralClosure ℤ katoGTOmega

/-! ### Inertia and Frobenius at a prime of `𝒪_{ℚ̄}` -/

/-- `τ` lies in the inertia group of `𝔓`: `τ x ≡ x (mod 𝔓)` for all `x ∈ 𝒪_{ℚ̄}`. -/
def IsGalInertiaAt (τ : KatoGal) (𝔓 : Ideal KatoOk) : Prop :=
  ∀ x : KatoOk, ∃ y : KatoOk, (y : katoGTOmega) = τ (x : katoGTOmega) ∧ y - x ∈ 𝔓

/-- `σ` is an arithmetic Frobenius at the prime `𝔓` above `p`: `σ x ≡ x^p (mod 𝔓)`. -/
def IsGalArithFrobAtP (σ : KatoGal) (𝔓 : Ideal KatoOk) (p : ℕ) : Prop :=
  𝔓.IsPrime ∧ ((p : ℤ) : KatoOk) ∈ 𝔓 ∧
    ∀ x : KatoOk, ∃ y : KatoOk, (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ^ p ∈ 𝔓

theorem isGalArithFrobAt_iff (σ : KatoGal) (p : ℕ) :
    IsGalArithFrobAt katoGTOmega σ p ↔ ∃ 𝔓, IsGalArithFrobAtP σ 𝔓 p :=
  Iff.rfl

theorem isIntegral_galAct (g : KatoGal) (x : KatoOk) : IsIntegral ℤ (g (x : katoGTOmega)) :=
  IsIntegral.map (g.toAlgHom.restrictScalars ℤ) x.2

/-- An arithmetic Frobenius at `𝔓` normalises the inertia group of `𝔓`. -/
theorem IsGalInertiaAt.conj {σ τ : KatoGal} {𝔓 : Ideal KatoOk} {p : ℕ} (hp : 0 < p)
    (hσ : IsGalArithFrobAtP σ 𝔓 p) (hτ : IsGalInertiaAt τ 𝔓) : IsGalInertiaAt (σ * τ * σ⁻¹) 𝔓 := by
  intro x
  let w : KatoOk := ⟨σ⁻¹ (x : katoGTOmega), isIntegral_galAct σ⁻¹ x⟩
  obtain ⟨y, hy, hyP⟩ := hτ w
  obtain ⟨z, hz, hzP⟩ := hσ.2.2 (y - w)
  have hzm : z ∈ 𝔓 := by
    have h1 := 𝔓.pow_mem_of_mem hyP p hp
    have h2 := 𝔓.add_mem hzP h1
    rwa [sub_add_cancel] at h2
  refine ⟨x + z, ?_, by rwa [add_sub_cancel_left]⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hy]
  rw [Subalgebra.coe_add, hz, Subalgebra.coe_sub, map_sub]
  change (x : katoGTOmega) + (σ (y : katoGTOmega) - σ (σ⁻¹ (x : katoGTOmega))) = σ (y : katoGTOmega)
  rw [← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
  ring

section Rep

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

/-- **`H⁰(ℚ_ℓ^{ur}, V)`**: the vectors fixed by the inertia group of `𝔓`. -/
def katoInertiaInv (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) (𝔓 : Ideal KatoOk) : Submodule ℚ_[2] V where
  carrier := {v | ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ v = v}
  add_mem' {u v} hu hv τ hτ := by rw [map_add, hu τ hτ, hv τ hτ]
  zero_mem' τ _ := map_zero _
  smul_mem' c v hv τ hτ := by rw [map_smul, hv τ hτ]

theorem katoInertiaInv_frob_mem (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) {σ : KatoGal} {𝔓 : Ideal KatoOk}
    {p : ℕ} (hp : 0 < p) (hσ : IsGalArithFrobAtP σ 𝔓 p) (v : V) (hv : v ∈ katoInertiaInv ρ 𝔓) :
    ρ σ⁻¹ v ∈ katoInertiaInv ρ 𝔓 := by
  intro τ hτ
  have h : τ * σ⁻¹ = σ⁻¹ * (σ * τ * σ⁻¹) := by group
  rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hv _ (hτ.conj hp hσ)]

/-- `Fr_ℓ^{−1}` acting on `H⁰(ℚ_ℓ^{ur}, V)`. -/
def katoFrobOnInv (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) {σ : KatoGal} {𝔓 : Ideal KatoOk} {p : ℕ}
    (hp : 0 < p) (hσ : IsGalArithFrobAtP σ 𝔓 p) :
    katoInertiaInv ρ 𝔓 →ₗ[ℚ_[2]] katoInertiaInv ρ 𝔓 :=
  (ρ σ⁻¹).restrict fun v hv => katoInertiaInv_frob_mem ρ hp hσ v hv

end Rep

/-- **`det(1 − f·u)`** for an endomorphism of a finite-dimensional `ℚ₂`-space, in the variable `u`. -/
def katoDetOneMinus {W : Type*} [AddCommGroup W] [Module ℚ_[2] W] [FiniteDimensional ℚ_[2] W]
    (f : W →ₗ[ℚ_[2]] W) : ℚ_[2][X] :=
  Matrix.charpolyRev (LinearMap.toMatrix (Module.finBasis ℚ_[2] W) (Module.finBasis ℚ_[2] W) f)

theorem katoDetOneMinus_eq {W : Type*} [AddCommGroup W] [Module ℚ_[2] W] [FiniteDimensional ℚ_[2] W]
    (f : W →ₗ[ℚ_[2]] W) : katoDetOneMinus f = f.charpoly.reverse := by
  rw [katoDetOneMinus, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]

/-- The trivial character modulo `N`, extended by zero: `ε(ℓ) = 0` for `ℓ ∣ N` (Kato p. 161). -/
def katoEps (N ℓ : ℕ) : ℚ_[2] := if ℓ ∣ N then 0 else 1

/-! ### Continuity, unramifiedness, semisimplicity -/

section Notions

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]

/-- **Continuity for the `2`-adic topology.** There is a lattice `L` (finitely generated over `ℤ₂`,
with `2^k v ∈ L` for every `v`) such that for every `v` and `n` the set of `σ` with
`ρ(σ)v − v ∈ 2ⁿL` is a neighbourhood of `1`. For a homomorphism to `GL(V)` this is continuity of
every orbit map, i.e. continuity of `ρ` (`V` finite-dimensional, the sets `v + 2ⁿL` a basis of
neighbourhoods of `v`). -/
def KatoRepContinuous (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) : Prop :=
  ∃ L : Submodule ℤ_[2] V, L.FG ∧ (∀ v : V, ∃ k : ℕ, (2 : ℤ_[2]) ^ k • v ∈ L) ∧
    ∀ (v : V) (n : ℕ), {σ : KatoGal | ∃ u ∈ L, ρ σ v - v = (2 : ℤ_[2]) ^ n • u} ∈ nhds (1 : KatoGal)

/-- **Unramified outside `S`**: for `p ∉ S`, `ρ` is trivial on the inertia group of each prime
`𝔓 | p` of `𝒪_{ℚ̄}` at which there is an arithmetic Frobenius. (Every prime above `p` has one, since
the decomposition group maps onto `Gal(𝔽̄_p/𝔽_p)`; so this is Deligne–Serre's "triviale sur le groupe
d'inertie d'une place de `ℚ̄` prolongeant `p`".) -/
def KatoRepUnramOutside (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk), IsGalArithFrobAtP σ 𝔓 p →
    ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ = 1

end Notions

/-- **Semisimple**: every subrepresentation has a complementary subrepresentation. -/
def KatoRepSemisimple {V : Type} [AddCommGroup V] [Module ℚ_[2] V]
    (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) : Prop :=
  ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, ρ σ v ∈ W) →
    ∃ W' : Submodule ℚ_[2] V, IsCompl W W' ∧ ∀ σ, ∀ v ∈ W', ρ σ v ∈ W'

theorem katoRepSemisimple_of_irred {V : Type} [AddCommGroup V] [Module ℚ_[2] V]
    (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V))
    (h : ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    KatoRepSemisimple ρ := by
  intro W hW
  rcases h W hW with rfl | rfl
  · exact ⟨⊤, isCompl_bot_top, fun _ _ _ => Submodule.mem_top⟩
  · exact ⟨⊥, isCompl_top_bot, fun σ v hv => by
      rw [Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]⟩

/-- **Deligne–Serre, *Formes modulaires de poids 1*, Ann. sci. ÉNS (4) 7 (1974), Lemme 3.2,
p. 513** (PRINTED): "Soit `X` un ensemble de nombres premiers de densité `1` et soient `ρ` et `ρ′`
deux représentations linéaires semi-simples de `G`. Supposons que, pour tout `p ∈ X`, `ρ` et `ρ′`
soient non ramifiées, et que … `Tr(F_{ρ,p}) = Tr(F_{ρ′,p})` lorsque `k` est de caractéristique `0`.
Alors `ρ` et `ρ′` sont isomorphes." Here `G = Gal(ℚ̄/ℚ)`, `k = ℚ₂` (their case (c)),
"représentation linéaire" = continuous homomorphism to `GL_n(k)` (§3.1), `X` = the primes outside a
finite set `S` (their 3.3), and `F_{ρ,p}` the arithmetic Frobenius (their footnote (¹), Artin's
convention), for every choice of it. -/
def DeligneSerre32 : Prop :=
  ∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℚ_[2] V₁] [Module ℤ_[2] V₁]
    [IsScalarTower ℤ_[2] ℚ_[2] V₁] [FiniteDimensional ℚ_[2] V₁] [AddCommGroup V₂] [Module ℚ_[2] V₂]
    [Module ℤ_[2] V₂] [IsScalarTower ℤ_[2] ℚ_[2] V₂] [FiniteDimensional ℚ_[2] V₂] (ρ₁ : KatoGal →* (V₁ →ₗ[ℚ_[2]] V₁))
    (ρ₂ : KatoGal →* (V₂ →ₗ[ℚ_[2]] V₂)) (S : Finset ℕ),
    KatoRepContinuous ρ₁ → KatoRepContinuous ρ₂ → KatoRepSemisimple ρ₁ → KatoRepSemisimple ρ₂ →
    KatoRepUnramOutside ρ₁ S → KatoRepUnramOutside ρ₂ S →
    (∀ p : ℕ, p.Prime → p ∉ S → ∀ σ : KatoGal, IsGalArithFrobAt katoGTOmega σ p →
      LinearMap.trace ℚ_[2] V₁ (ρ₁ σ) = LinearMap.trace ℚ_[2] V₂ (ρ₂ σ)) →
    ∃ e : V₁ ≃ₗ[ℚ_[2]] V₂, ∀ σ v, e (ρ₁ σ v) = ρ₂ σ (e v)

/-! ### The node -/

/-- **Kato's `V_{ℚ₂}(f)` for the newform attached to `E'`, without the comparison with `T₂E'`.** -/
structure KatoNewformRep₀ (E' : WeierstrassCurve ℚ) where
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
  ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)
  /-- The level `N` of the newform `f`. -/
  N : ℕ
  /-- The level is positive. -/
  N_pos : 0 < N
  /-- The Fourier coefficients `a_n` of `f` (`F = ℚ`). -/
  a : ℕ → ℤ
  /-- **Kato (14.10.3), p. 240**, at `k = 2`, `F_λ = ℚ₂`, `ε` trivial modulo `N`, restricted to the
  primes `ℓ ∤ 2N` (the only primes any consumer uses): for every such prime `ℓ` and every arithmetic
  Frobenius `σ` at a prime `𝔓 | ℓ`, `det(1 − ρ(σ)⁻¹u ; V^{I_𝔓}) = 1 − a_ℓu + ε(ℓ)ℓu²`. -/
  frob₀ : ∀ ℓ : ℕ, ∀ hℓ : ℓ.Prime, ¬ ℓ ∣ 2 * N → ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk)
    (hσ : IsGalArithFrobAtP σ 𝔓 ℓ),
      katoDetOneMinus (katoFrobOnInv ρ hℓ.pos hσ) =
        1 - C ((a ℓ : ℤ) : ℚ_[2]) * X + C (katoEps N ℓ * (ℓ : ℚ_[2])) * X ^ 2
  /-- `a_p(f) = p + 1 − #Ẽ'(𝔽_p)` at every prime `p` of good reduction of an integral model. -/
  a_good : ∀ Wz : WeierstrassCurve ℤ, Wz.map (Int.castRingHom ℚ) = E' →
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p
  /-- **Continuity** (Kato 13.1 / Example 13.3, pp. 224–225; 13.8). -/
  continuous_ρ : KatoRepContinuous ρ
  /-- **Irreducibility over `ℚ₂`** (Kato p. 226, (iv), in the case of 13.3). -/
  irred : ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤

namespace KatoNewformRep₀

attribute [local instance] acg modQ modZ tower fin

variable {E' : WeierstrassCurve ℚ} (W : KatoNewformRep₀ E')

theorem natDegree_frobPoly (a c : ℚ_[2]) (hc : c ≠ 0) :
    (1 - C a * X + C c * X ^ 2 : ℚ_[2][X]).natDegree = 2 := by
  have h : (1 - C a * X + C c * X ^ 2 : ℚ_[2][X]) = C c * X ^ 2 + C (-a) * X + C 1 := by
    rw [C_neg, C_1]
    ring
  rw [h]
  exact natDegree_quadratic hc

theorem coeff_frobPoly_one (a c : ℚ_[2]) : (1 - C a * X + C c * X ^ 2 : ℚ_[2][X]).coeff 1 = -a := by
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem coeff_frobPoly_two (a c : ℚ_[2]) : (1 - C a * X + C c * X ^ 2 : ℚ_[2][X]).coeff 2 = c := by
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

theorem coeff_charPoly2 (a c : ℚ_[2]) (n : ℕ) : (X ^ 2 - C a * X + C c : ℚ_[2][X]).coeff n =
    if n = 0 then c else if n = 1 then -a else if n = 2 then 1 else 0 := by
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · norm_num
  · norm_num
  · norm_num
  · have h3 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
    simp only [h3.1, h3.2.1, h3.2.2, ite_false]
    simp only [show (1 = n) = False from propext ⟨fun h => by omega, False.elim⟩, ite_false]
    ring

theorem ne_two_of_not_dvd {ℓ : ℕ} (h2N : ¬ ℓ ∣ 2 * W.N) : ℓ ≠ 2 := by
  rintro rfl
  exact h2N (dvd_mul_right 2 _)

theorem eps_eq_one {ℓ : ℕ} (h2N : ¬ ℓ ∣ 2 * W.N) : katoEps W.N ℓ = 1 := by
  have h : ¬ ℓ ∣ W.N := fun h => h2N (dvd_mul_of_dvd_right h 2)
  simp [katoEps, h]

/-- **The degree step**: for `ℓ ∤ 2N`, `H⁰(ℚ_ℓ^{ur}, V) = V`. -/
theorem inertiaInv_eq_top {ℓ : ℕ} (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * W.N) {σ : KatoGal}
    {𝔓 : Ideal KatoOk} (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) : katoInertiaInv W.ρ 𝔓 = ⊤ := by
  have h := W.frob₀ ℓ hℓ h2N σ 𝔓 hσ
  rw [katoDetOneMinus_eq, W.eps_eq_one h2N, one_mul] at h
  have hc : ((ℓ : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hle := (reverse_natDegree_le (katoFrobOnInv W.ρ hℓ.pos hσ).charpoly).trans
    (LinearMap.charpoly_natDegree _).le
  rw [h, natDegree_frobPoly _ _ hc] at hle
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (katoInertiaInv W.ρ 𝔓)
  rw [W.finrank_eq] at this ⊢
  omega

/-- **`ρ` is unramified at every `ℓ ∤ 2N`** (at each prime carrying an arithmetic Frobenius). -/
theorem rho_inertia {ℓ : ℕ} (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * W.N) {σ : KatoGal}
    {𝔓 : Ideal KatoOk} (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) {τ : KatoGal} (hτ : IsGalInertiaAt τ 𝔓) :
    W.ρ τ = 1 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ katoInertiaInv W.ρ 𝔓 := by
    rw [W.inertiaInv_eq_top hℓ h2N hσ]
    exact Submodule.mem_top
  exact hv τ hτ

/-- **The node's previous `frob` field**: `charpoly ρ(σ)⁻¹ = X² − a_ℓX + ℓ` for `ℓ ∤ 2N`. -/
theorem frob (ℓ : ℕ) (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * W.N) (σ : KatoGal)
    (hσ : IsGalArithFrobAt katoGTOmega σ ℓ) :
    (W.ρ σ⁻¹).charpoly = X ^ 2 - C ((W.a ℓ : ℤ) : ℚ_[2]) * X + C ((ℓ : ℕ) : ℚ_[2]) := by
  obtain ⟨𝔓, hσ⟩ := hσ
  have htop := W.inertiaInv_eq_top hℓ h2N hσ
  have h := W.frob₀ ℓ hℓ h2N σ 𝔓 hσ
  rw [katoDetOneMinus_eq, W.eps_eq_one h2N, one_mul] at h
  set e := LinearEquiv.ofTop _ htop
  have hconj : e.conj (katoFrobOnInv W.ρ hℓ.pos hσ) = W.ρ σ⁻¹ := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply]
    rfl
  have hch : (katoFrobOnInv W.ρ hℓ.pos hσ).charpoly = (W.ρ σ⁻¹).charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  rw [hch] at h
  set p := (W.ρ σ⁻¹).charpoly with hp
  have hmon : p.Monic := LinearMap.charpoly_monic _
  have hdeg : p.natDegree = 2 := by rw [hp, LinearMap.charpoly_natDegree, W.finrank_eq]
  have hc0 : p.coeff 0 = (ℓ : ℚ_[2]) := by
    have := congrArg (fun q => coeff q 2) h
    simp only [coeff_reverse, hdeg, revAt_le (le_refl 2), Nat.sub_self] at this
    rw [this, coeff_frobPoly_two]
  have hc1 : p.coeff 1 = -((W.a ℓ : ℤ) : ℚ_[2]) := by
    have := congrArg (fun q => coeff q 1) h
    simp only [coeff_reverse, hdeg, revAt_le (show 1 ≤ 2 by omega)] at this
    rw [this, coeff_frobPoly_one]
  have hc2 : p.coeff 2 = 1 := by
    have := hmon.coeff_natDegree
    rwa [hdeg] at this
  ext n
  rw [coeff_charPoly2]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · rw [hc0]
    simp
  · rw [hc1]
    simp
  · rw [hc2]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have h3 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
    simp [h3.1, h3.2.1, h3.2.2]

/-- **`Tr ρ(σ) = a_ℓ / ℓ`** at an arithmetic Frobenius at `ℓ ∤ 2N`. -/
theorem trace_rho (ℓ : ℕ) (hℓ : ℓ.Prime) (h2N : ¬ ℓ ∣ 2 * W.N) (σ : KatoGal)
    (hσ : IsGalArithFrobAt katoGTOmega σ ℓ) :
    (ℓ : ℚ_[2]) * LinearMap.trace ℚ_[2] W.V (W.ρ σ) = ((W.a ℓ : ℤ) : ℚ_[2]) := by
  set A := W.ρ σ⁻¹
  set B := W.ρ σ
  have hch := W.frob ℓ hℓ h2N σ hσ
  have hAB : A * B = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hCH : A * A - ((W.a ℓ : ℤ) : ℚ_[2]) • A + ((ℓ : ℕ) : ℚ_[2]) • (1 : Module.End ℚ_[2] W.V) = 0 := by
    have := LinearMap.aeval_self_charpoly A
    rw [hch] at this
    simpa [map_sub, map_add, aeval_X_pow, aeval_C, Algebra.algebraMap_eq_smul_one, pow_two,
      smul_eq_mul, Algebra.smul_def] using this
  have hB : ((ℓ : ℕ) : ℚ_[2]) • B = ((W.a ℓ : ℤ) : ℚ_[2]) • (1 : Module.End ℚ_[2] W.V) - A := by
    have h1 := congrArg (· * B) hCH
    simp only [sub_mul, add_mul, zero_mul, smul_mul_assoc, one_mul, mul_assoc, hAB, mul_one] at h1
    rw [← sub_eq_zero, ← h1]
    abel
  have htrA : LinearMap.trace ℚ_[2] W.V A = ((W.a ℓ : ℤ) : ℚ_[2]) := by
    have : Nonempty (Fin (Module.finrank ℚ_[2] W.V)) := ⟨⟨0, by rw [W.finrank_eq]; norm_num⟩⟩
    rw [LinearMap.trace_eq_matrix_trace ℚ_[2] (Module.finBasis ℚ_[2] W.V),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, hch, Fintype.card_fin,
      W.finrank_eq, coeff_charPoly2]
    simp
  have h := congrArg (LinearMap.trace ℚ_[2] W.V) hB
  rw [map_smul, map_sub, map_smul, LinearMap.trace_one, W.finrank_eq, htrA, smul_eq_mul,
    smul_eq_mul] at h
  rw [h]
  push_cast
  ring

end KatoNewformRep₀

/-! ### The cyclotomic character at Frobenius and inertia -/

theorem two_not_mem {𝔓 : Ideal KatoOk} (h𝔓 : 𝔓.IsPrime) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq𝔓 : ((q : ℤ) : KatoOk) ∈ 𝔓) : (2 : KatoOk) ∉ 𝔓 := by
  intro h2
  have hco : IsCoprime (2 : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  obtain ⟨u, w, huw⟩ := hco
  apply h𝔓.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * 2 + w * q : ℤ) : KatoOk) = 1 := by rw [huw, Int.cast_one]
  rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  exact 𝔓.add_mem (𝔓.mul_mem_left _ h2) (𝔓.mul_mem_left _ hq𝔓)

/-- A `2`-power root of unity congruent to `1` modulo a prime above an odd prime is `1`. -/
theorem eq_one_of_two_pow {𝔓 : Ideal KatoOk} (h𝔓 : 𝔓.IsPrime) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq𝔓 : ((q : ℤ) : KatoOk) ∈ 𝔓) :
    ∀ (m : ℕ) (η : KatoOk), η ^ 2 ^ m = 1 → η - 1 ∈ 𝔓 → η = 1
  | 0, η, h, _ => by simpa using h
  | m + 1, η, h, hP => by
    have h2 : η ^ 2 = 1 := by
      refine eq_one_of_two_pow h𝔓 hq hq2 hq𝔓 m (η ^ 2) ?_ ?_
      · rw [← pow_mul, ← pow_succ']
        exact h
      · have : η ^ 2 - 1 = (η - 1) * (η + 1) := by ring
        rw [this]
        exact 𝔓.mul_mem_right _ hP
    have hfac : (η - 1) * (η + 1) = 0 := by
      have : (η - 1) * (η + 1) = η ^ 2 - 1 := by ring
      rw [this, h2, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact sub_eq_zero.mp h0
    · exfalso
      have hη : η = -1 := eq_neg_of_add_eq_zero_left h0
      apply two_not_mem h𝔓 hq hq2 hq𝔓
      have : (2 : KatoOk) = -(η - 1) := by rw [hη]; ring
      rw [this]
      exact 𝔓.neg_mem hP

/-- **`κ(σ) = a`** when `σ ζ ≡ ζ^a` modulo a prime above an odd prime: `κ(Fr_ℓ) = ℓ` (`a = ℓ`), and
`κ` is trivial on inertia at odd primes (`a = 1`). -/
theorem katoKappa_eq_of_cong (σ : KatoGal) {𝔓 : Ideal KatoOk} (h𝔓 : 𝔓.IsPrime) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq𝔓 : ((q : ℤ) : KatoOk) ∈ 𝔓) (a : ℕ)
    (ha : ∀ x : KatoOk, ∃ y : KatoOk, (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ^ a ∈ 𝔓) :
    ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = (a : ℤ_[2]) := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot katoGTOmega (2 ^ n)
  have hζint : IsIntegral ℤ ζ :=
    IsIntegral.of_pow (pow_pos two_pos n) (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let ζO : KatoOk := ⟨ζ, hζint⟩
  have hζO : ζO ^ 2 ^ n = 1 := Subtype.ext (by simp [ζO, hζ.pow_eq_one])
  set k := (PadicInt.toZModPow n ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])).val with hk
  have hspec : σ ζ = ζ ^ k :=
    cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut KatoGal katoGTOmega σ) ζ hζ.pow_eq_one
  obtain ⟨y, hy, hyP⟩ := ha ζO
  have hyk : y = ζO ^ k := Subtype.ext (by rw [hy]; exact hspec)
  rw [hyk] at hyP
  set η : KatoOk := ζO ^ k * ζO ^ (a * (2 ^ n - 1)) with hη
  have hinv : ζO ^ a * ζO ^ (a * (2 ^ n - 1)) = 1 := by
    have harith : a + a * (2 ^ n - 1) = 2 ^ n * a := by
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 :=
        ⟨2 ^ n - 1, (Nat.succ_pred_eq_of_pos (pow_pos two_pos n)).symm⟩
      rw [hm, Nat.add_sub_cancel]
      ring
    rw [← pow_add, harith, pow_mul, hζO, one_pow]
  have hηpow : η ^ 2 ^ n = 1 := by
    rw [hη, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm (a * _), pow_mul, pow_mul, hζO,
      one_pow, one_pow, mul_one]
  have hηP : η - 1 ∈ 𝔓 := by
    have : η - 1 = (ζO ^ k - ζO ^ a) * ζO ^ (a * (2 ^ n - 1)) := by
      rw [hη, sub_mul, hinv]
    rw [this]
    exact 𝔓.mul_mem_right _ hyP
  have hη1 := eq_one_of_two_pow h𝔓 hq hq2 hq𝔓 n η hηpow hηP
  have hpow : ζO ^ k = ζO ^ a := by
    calc ζO ^ k = η * ζO ^ a := by rw [hη, mul_assoc, mul_comm (ζO ^ (a * _)), hinv, mul_one]
      _ = ζO ^ a := by rw [hη1, one_mul]
  have hpowΩ : ζ ^ k = ζ ^ a := congrArg Subtype.val hpow
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder (pow_ne_zero n two_ne_zero)
  have hmod := (hfin.pow_eq_pow_iff_modEq).mp hpowΩ
  rw [← hζ.eq_orderOf] at hmod
  rw [map_natCast, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n _), ← hk]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

/-- `κ` at an arithmetic Frobenius at an odd prime `ℓ` is `ℓ`. -/
theorem katoKappa_frob {σ : KatoGal} {𝔓 : Ideal KatoOk} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) : ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = (ℓ : ℤ_[2]) :=
  katoKappa_eq_of_cong σ hσ.1 hℓ hℓ2 hσ.2.1 ℓ hσ.2.2

/-- `κ` is trivial on inertia at an odd prime. -/
theorem katoKappa_inertia {τ : KatoGal} {𝔓 : Ideal KatoOk} (h𝔓 : 𝔓.IsPrime) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq𝔓 : ((q : ℤ) : KatoOk) ∈ 𝔓) (hτ : IsGalInertiaAt τ 𝔓) :
    katoKappa τ = 1 := by
  apply Units.ext
  rw [katoKappa_eq_of_cong τ h𝔓 hq hq2 hq𝔓 1 (fun x => by simpa only [pow_one] using hτ x)]
  simp

end ZInQ.Contrib.K16KatoDS
