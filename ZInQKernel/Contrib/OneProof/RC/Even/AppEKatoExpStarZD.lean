import ZInQKernel.Contrib.OneProof.K16KatoZetaData
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStar

/-!
# App E, lane (d): the exp*-side predicates on the data-only zeta node `KatoZetaData`

This file restates, on lane (b)'s data-only `KatoZetaData W M`, the predicates of
`AppEKatoExpStar` and `AppEKatoTwistLink`, in the sub-namespace `ZD`:
* `perC`, `pmPart`: the extended period map and the `±`-projection;
* **`KatoDeRhamFacts Z`**: the four shape facts formerly carried as fields of the zeta node, as one
  conjunct of lane (d)'s `P_d`, each labelled:
  1. `Module.finrank ℚ Z.Sf = 1` — TRANSCRIPTION: `S(f)` is the line spanned by the newform `f`
     (`F = ℚ`), Kato §6.3 / §9.4; no page render of the dimension statement is on file;
  2. `Z.f₀ ≠ 0` — TRANSCRIPTION: the choice of the de Rham generator (tex 7137);
  3. `Module.finrank ℚ Z.VB = 2` — PRINTED: Kato, Astérisque 295, p. 162: "dim_F(V_F(f)) = 2,
     dim_F(V_F(f)^+) = dim_F(V_F(f)^−) = 1";
  4. `∀ v, Z.ιB (Z.ιB v) = v` — TRANSCRIPTION: `ι` is complex conjugation on the Betti realization
     (p. 162: "( )^± means the part on which ι acts as ±1");
* `KatoThm9_7 Z`, `KatoThm6_6 Z` — PRINTED (verbatim docstrings as in `AppEKatoExpStar`);
* `pushF`, `KatoTwistLinkAt` (with coefficients in `ℚ̄₂ = AlgebraicClosure ℚ_[2]`, the value field
  of lane (c)'s `sp`, `spTw`), and `hcor_of_twistLink` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular Polynomial TensorProduct

section System

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `per_f` extended to `S(f) ⊗ ℚ(ζ_m)` through an embedding `ι : ℚ(ζ_m) → ℂ`:
`x ⊗ y ↦ ι(y) · per_f(x)`. -/
def perC (Z : KatoZetaData W M) (m : ℕ) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ) :
    TensorProduct ℚ Z.Sf (CyclotomicField m ℚ) →ₗ[ℚ] TensorProduct ℚ ℂ Z.VB :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y => (ι y) • Z.perf x)
    (fun x x' y => by rw [map_add, smul_add])
    (fun c x y => by rw [map_smul, smul_comm])
    (fun x y y' => by rw [map_add, add_smul])
    (fun c x y => by rw [map_rat_smul ι c y, smul_assoc]))

/-- The `±`-part of `ℂ ⊗ V_ℚ(f)` for the sign `ε = ±1`: `x^ε = (x + ε · ι_B x) / 2`, where `ι_B`
acts on the Betti factor (a `ℂ`-linear map). -/
def pmPart (Z : KatoZetaData W M) (ε : ℂ) :
    TensorProduct ℚ ℂ Z.VB →ₗ[ℂ] TensorProduct ℚ ℂ Z.VB :=
  (1 / 2 : ℂ) • (LinearMap.id + ε • LinearMap.baseChange ℂ Z.ιB)

/-- **The de Rham / Betti shape facts** (one conjunct of lane (d)'s `P_d`; labels in the module
docstring): `dim S(f) = 1`, `f₀ ≠ 0`, `dim V_ℚ(f) = 2`, `ι_B² = 1`. -/
def KatoDeRhamFacts (Z : KatoZetaData W M) : Prop :=
  Module.finrank ℚ Z.Sf = 1 ∧ Z.f₀ ≠ 0 ∧ Module.finrank ℚ Z.VB = 2 ∧ ∀ v, Z.ιB (Z.ιB v) = v

/-- **Kato, Theorem 9.7, p. 189** (`k = 2`, `r = r′ = 1`, `p = 2`, `F_λ = ℚ₂`). Verbatim: "Theorem 9.7. — Let
the notation be as in (8.1.3). Assume 1 ⩽ r ⩽ k − 1, and at least one of r, r′ is k − 1. Let F, λ, F_λ be
as in 8.3. Then the map exp*_f : H¹(ℚ(ζ_m) ⊗ ℚ_p, V_{F_λ}(f)(k − r)) → S(f) ⊗_F F_λ ⊗ ℚ(ζ_m) sends the
image of _{c,d}z_m^{(p)}(f, r, r′, ξ, S) to _{c,d}z_m(f, r, r′, ξ, S) ∈ S(f) ⊗ ℚ(ζ_m) ⊂ S(f) ⊗_F F_λ ⊗
ℚ(ζ_m). This follows from Thm. 9.6."
(8.1.2)–(8.1.3), p. 180: "… where N, m ⩾ 1, ξ, S are as in (5.1.1), p ∈ S, and r, r′, c, d are integers
satisfying 1 ⩽ r′ ⩽ k − 1, prime(cd) ∩ S = ∅, (cd, 6) = 1, (d, N) = 1. (8.1.3) _{c,d}z_m^{(p)}(f, r, r′,
ξ, S) ∈ H¹(ℤ[1/p, ζ_m], V_{O_λ}(f)(k − r)) where m ⩾ 1, f … is a normalized newform …, ξ, S, r, r′, c, d
are as in (8.1.2)". -/
def KatoThm9_7 (Z : KatoZetaData W M) : Prop :=
  ∀ (m : ℕ) (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ),
    1 ≤ m → SideS W m S → 2 ∈ S → Disjoint (c * d).natAbs.primeFactors S →
      Int.gcd (c * d) 6 = 1 → Int.gcd d W.N = 1 →
        Z.expStarF m (Z.zloc m c d ξ S) = (1 : ℚ_[2]) ⊗ₜ[ℚ] Z.zdR m c d ξ S

/-- **Kato, Theorem 6.6 (1), second display, p. 163** (`k = 2`, `r = r′ = 1`, `ξ ∈ SL₂(ℤ)`). Verbatim:
"Theorem 6.6. — Let ξ, S be as in (5.1.1). Let χ : (ℤ/m)^× → ℂ^× be a character. … Next let r, r′, c, d be
integers satisfying (5.2.1) (5.2.2). In the case ξ ∈ SL₂(ℤ), assume c ≡ d ≡ 1 mod N. Let ± = (−1)^{k−r−1}
χ(−1) and let u, v ∈ ℤ be as in (4.2.4). Then Σ_{b∈(ℤ/m)^×} χ(b) per_f(σ_b(_{c,d}z_m(f, r, r′, ξ, S)))^± =
L_S(f*, χ, r) · (2πi)^{k−r−1} · γ^± where … γ = (c² − c^u χ̄(c))(d² − d^v χ̄(d))δ(f, r′, ξ) in the case
ξ ∈ SL₂(ℤ)." (5.2.2), p. 153: "prime(cd) ∩ S = ∅, and (d, N) = 1." (4.2.4), p. 143: "(u, v) = (r + 2 − k, r)
if r′ = k − 1, (k − r′, r′) if r = k − 1." At `k = 2`, `r = r′ = 1`: `± = χ(−1)`, `(u, v) = (1, 1)`,
`(2πi)^{k−r−1} = 1`. (The misprint "δ(f, r, r′, a(A))" of the source is in the case `ξ = a(A)`, not used.)
The embedding `ι` is any one sending the chosen primitive root to `e^{2πi/m}` (the statement is the same
for all such `ι`). -/
def KatoThm6_6 (Z : KatoZetaData W M) : Prop :=
  ∀ (m : ℕ) [NeZero m] (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) (c d : ℤ)
    (χ : DirichletCharacter ℂ m) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ),
    ι (cycZeta m) = Complex.exp (2 * Real.pi * Complex.I / m) →
    SideS W m S → Disjoint (c * d).natAbs.primeFactors S → Int.gcd d W.N = 1 →
      c ≡ 1 [ZMOD W.N] → d ≡ 1 [ZMOD W.N] →
        ∑ b : (ZMod m)ˣ, χ b • pmPart Z (χ (-1))
            (perC Z m ι (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap (Z.zdR m c d ξ S))) =
          Z.LS S m χ • pmPart Z (χ (-1))
            ((((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod m))) *
                ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod m)))) •
              ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ))

/-- Base change `ℚ₂ ⊗ X → F̄_λ ⊗ X` along `ℚ₂ → F̄_λ` (a `ℚ`-linear map). -/
def pushF (X : Type) [AddCommGroup X] [Module ℚ X] :
    TensorProduct ℚ ℚ_[2] X →ₗ[ℚ] TensorProduct ℚ (AlgebraicClosure ℚ_[2]) X :=
  LinearMap.rTensor X (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toAddMonoidHom.toRatLinearMap

theorem pushF_tmul (X : Type) [AddCommGroup X] [Module ℚ X] (a : ℚ_[2])
    (x : X) : pushF X (a ⊗ₜ[ℚ] x) = (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) a) ⊗ₜ[ℚ] x :=
  rfl

/-- The base change `ℚ₂ ⊗ X → F̄_λ ⊗ X` is injective (`ℚ₂ → F̄_λ` is injective and `X` is flat over
`ℚ`) (PROVED). -/
theorem pushF_injective (X : Type) [AddCommGroup X] [Module ℚ X] :
    Function.Injective (pushF X) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective

/-- **The twist link at level `m`** (TRANSCRIPTION; see the module docstring): the specialization
value `v ∈ F̄_λ` of the class at the character `χK`, in the basis `f₀ ⊗ g` of the `χ`-isotypic line,
satisfies `v · (f₀ ⊗ g) = Σ_{b ∈ (ℤ/m)^×} ιF(χK(b)) · σ_b(exp*_f(z_m))` in `F̄_λ ⊗ (S(f) ⊗ ℚ(ζ_m))`,
where `z_m = _{c,d}z_m^{(2)}(f, 1, 1, ξ, S)` localized at `2`. -/
def KatoTwistLinkAt (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (c d : ℤ)
    (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) {K : Type} [Field K]
    (ιF : K →+* (AlgebraicClosure ℚ_[2])) (χK : (ZMod m)ˣ →* Kˣ) (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField m ℚ))
    (v : (AlgebraicClosure ℚ_[2])) : Prop :=
  v • (LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (TensorProduct.mk ℚ Z.Sf (CyclotomicField m ℚ) Z.f₀)) g =
    ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      (LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap))
        (pushF _ (Z.expStarF m (Z.zloc m c d ξ S)))

/-- **The central instance of the twist link is `hcor`** (PROVED): for `K = ℚ`, a rational character
`χK`, the eigenvector `1 ⊗ s` and the value `κ ∈ ℚ₂`, `KatoTwistLinkAt` gives
`κ • (1 ⊗ (f₀ ⊗ s)) = Σ_b χK(b) • σ_b(exp*_f(z_D))` in `ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_D))`. -/
theorem hcor_of_twistLink (Z : KatoZetaData W M) (D : ℕ) [NeZero D] (c d : ℤ)
    (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) (χK : (ZMod D)ˣ →* ℚˣ)
    (s : CyclotomicField D ℚ) (κ : ℚ_[2])
    (hT : KatoTwistLinkAt Z D c d ξ S (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK ((1 : (AlgebraicClosure ℚ_[2])) ⊗ₜ[ℚ] s)
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)) :
    κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)) := by
  apply pushF_injective
  -- the left side
  have hL : pushF _ (κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s))) =
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ) • (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
        (TensorProduct.mk ℚ Z.Sf (CyclotomicField D ℚ) Z.f₀)) ((1 : (AlgebraicClosure ℚ_[2])) ⊗ₜ[ℚ] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, pushF_tmul, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- the right side
  have hR : pushF _ (∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S))) =
      ∑ b : (ZMod D)ˣ, (algebraMap ℚ (AlgebraicClosure ℚ_[2])) ((χK b : ℚˣ) : ℚ) •
        (LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap))
          (pushF _ (Z.expStarF D (Z.zloc D c d ξ S))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, algebraMap_smul]
    congr 1
    have hcomm := congrArg (fun F => F (Z.expStarF D (Z.zloc D c d ξ S)))
      ((LinearMap.rTensor_comp_lTensor ℚ_[2]
          (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).trans
        (LinearMap.lTensor_comp_rTensor ℚ_[2]
          (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).symm)
    exact hcomm
  rw [hL, hR]
  exact hT

end System

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
