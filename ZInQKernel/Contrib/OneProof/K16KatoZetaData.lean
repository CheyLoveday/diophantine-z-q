import ZInQKernel.Contrib.OneProof.K16KatoLatNative

/-! # The shared Kato zeta-element node, data only: `KatoZetaData W M`

`KatoZetaData W M` (for `W : KatoNewformRep E'`) holds DATA only. Its fields:
- Kato's lattice `L`, the smoothing integers `c`, `d_s`, and the fixed `ξ`;
- the Shapiro-form towers of zeta classes `z D ∈ 𝐇¹(L(1) ⊗ ℤ₂[(ℤ/D)ˣ])`;
- the further objects of the other consumers (lane (d): de Rham / Betti data; lane (c): characters
  and specializations).

It has no `Prop` fields. The continuity of `L(1)` is proved for every lattice (`katoL1Cont`). The
comparison exponent is the native index `katoLatIdx L`, with `2^{cE} L ⊆ e(1 ⊗ T₂E')` proved
(`katoLatIdx_spec`). Every printed or transcribed property is a separate `Prop` on `Z` owned by its
consumer; lane (b)'s is `KatoNorm812 Z`.

Supersedes `KatoZetaSystem` (`K16KatoZeta`), which carried the `Prop` fields `hcL`, `idx`,
`Sf_rank`, `f₀_ne`, `VB_rank`, `ιB_invol`, and whose `KatoProp812` omitted Kato's
`prime(cd) ∩ S′ = ∅` for the primes of `2N`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

/-- **The odd finite-order characters of `G_∞`**, by their value `χ′(5) = ζ` (a `2`-power root of
unity in `ℚ̄₂`); `χ′(−1) = −1`. The evaluation `ev_χ′ : Λ → ℚ̄₂` on them is defined by its consumer. -/
def katoOddChar : Type := {ζ : AlgebraicClosure ℚ_[2] // ∃ n : ℕ, ζ ^ (2 ^ n) = 1}

section Data

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-- **The shared Kato zeta-element node** (Kato, Astérisque 295, §8.9–8.12 and §13.9, at `k = 2`,
`r = r′ = 1`, `p = 2`, `F = ℚ`). Every field is DATA; all content lies in the consumers' predicates
on `Z : KatoZetaData W M`. -/
structure KatoZetaData (W : KatoNewformRep E') (M : ℕ) [NeZero M] where
  /-- Kato's lattice `V_{O_λ}(f)` of `W.V` (tex (K4) `L_f`). -/
  L : KatoLattice W
  /-- The smoothing integers `c`, `d_s` (tex (K5)). -/
  c : ℕ
  ds : ℕ
  /-- The fixed `SL₂(ℤ)`-combination `ξ` (tex 6923–6929). -/
  ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ →₀ ℤ
  /-- The Shapiro-form `2^∞`-towers `(_{c,d_s}z_{D2ⁿ}(f,1,1,ξ,prime(2DN)))_n` in
  `𝐇¹(L(1) ⊗ ℤ₂[(ℤ/D)ˣ])`. -/
  z : ∀ D : ℕ+, katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D
  /-- `S(f)` with its de Rham generator `f₀` (Kato 6.3, 9.4; tex 7137). -/
  Sf : Type
  [Sf_acg : AddCommGroup Sf]
  [Sf_mod : Module ℚ Sf]
  f₀ : Sf
  /-- Betti `V_ℚ(f)` with complex conjugation `ιB` (Kato 6.3, p. 162). -/
  VB : Type
  [VB_acg : AddCommGroup VB]
  [VB_mod : Module ℚ VB]
  ιB : VB →ₗ[ℚ] VB
  /-- `per_f : S(f) → ℂ ⊗ V_ℚ(f)`. -/
  perf : Sf →ₗ[ℚ] TensorProduct ℚ ℂ VB
  /-- `δ(f, 1, ξ) ∈ V_ℚ(f)` (Kato 6.4, p. 162). -/
  δ : Matrix.SpecialLinearGroup (Fin 2) ℤ → VB
  /-- `L_S(f, χ, 1)`. -/
  LS : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ
  /-- De Rham zeta elements `_{c,d}z_m(f,1,1,ξ,S) ∈ S(f) ⊗ ℚ(ζ_m)` (Kato 5.2). -/
  zdR : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ →
    TensorProduct ℚ Sf (CyclotomicField m ℚ)
  /-- `H¹(ℚ(ζ_m) ⊗ ℚ₂, V(f)(1))`. -/
  H1loc : ℕ → Type
  [H1loc_acg : ∀ m, AddCommGroup (H1loc m)]
  [H1loc_mod : ∀ m, Module ℚ_[2] (H1loc m)]
  /-- The localization at `2` of `_{c,d}z_m^{(2)}(f,1,1,ξ,S)`. -/
  zloc : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ → H1loc m
  /-- `exp*_f` (Kato 9.4, p. 188). -/
  expStarF : (m : ℕ) → H1loc m →ₗ[ℚ_[2]] TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Sf (CyclotomicField m ℚ))
  /-- The rational basis `e_B^±` of `V_ℚ(f)^±` and the periods `Ω^±` (tex 7128–7142). -/
  eB : Bool → VB
  Ωper : Bool → ℂ
  /-- Kato's specialization (13.7.1) on the untwisted level-`D` module, at the odd finite-order
  character `χ′` of `G_∞` given by `χ′(5) = ζ`. -/
  sp : ∀ D : ℕ+, katoOddChar → katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D →+
    AlgebraicClosure ℚ_[2]
  /-- Kato's specialization (13.7.1) on `𝐇¹(T(χ))` (twisted, through the `χχ′`-sum). -/
  spTw : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))), katoOddChar →
      katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]

attribute [instance] KatoZetaData.Sf_acg KatoZetaData.Sf_mod KatoZetaData.VB_acg
  KatoZetaData.VB_mod KatoZetaData.H1loc_acg KatoZetaData.H1loc_mod

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- The comparison exponent `cE` of `Z` (the native index of `L` in `e(1 ⊗ T₂E')`). -/
abbrev KatoZetaData.cE (Z : KatoZetaData W M) : ℕ := katoLatIdx Z.L

/-- **`2^{cE} L ⊆ e(1 ⊗ T₂E')`** (tex 6920–6921), proved. -/
theorem KatoZetaData.idx (Z : KatoZetaData W M) :
    ∀ v ∈ Z.L.L, (2 : ℤ_[2]) ^ Z.cE • v ∈ katoTateLat W :=
  katoLatIdx_spec Z.L

/-- **Kato, Prop. 8.12 / (13.1.1), with its full hypotheses; Shapiro transcription.**

Kato, Astérisque 295, Prop. 8.12, p. 186 (verbatim): "Let the notation be as in (8.1.3). Let
m′ ⩾ 1, m | m′, let S′ be a finite set of prime numbers such that S ∪ prime(m′) ⊂ S′ and
prime(cd) ∩ S′ = ∅. Then the norm map H¹(ℤ[ζ_{m′}, 1/p], V_{O_λ}(f)) → H¹(ℤ[ζ_m, 1/p], V_{O_λ}(f))
sends _{c,d}z_{m′}^{(p)}(f, r, r′, ξ, S′) to (∏_{ℓ∈S′−S} (1 − ā_ℓσ_ℓ^{−1}·ℓ^{−r} +
ε̄(ℓ)σ_ℓ^{−2}·ℓ^{k−1−2r})) · _{c,d}z_m^{(p)}(f, r, r′, ξ, S). This follows from 8.10."

(13.1.1), p. 225 (verbatim): "For m, m′ ∈ Ξ such that m | m′, the norm map
H¹(ℤ[ζ_{m′}, 1/p], T) → H¹(ℤ[ζ_m, 1/p], T) sends z_{m′} to (∏_ℓ P_ℓ(ℓ^{−1}σ_ℓ^{−1})) · z_m, where ℓ
ranges over all prime numbers which divide m′ but do not divide m, σ_ℓ is the arithmetic Frobenius
of ℓ in Gal(ℚ(ζ_m)/ℚ), and we regard P_ℓ(ℓ^{−1}σ_ℓ^{−1}) as an element of the group ring
O_L[Gal(ℚ(ζ_m)/ℚ)] which acts naturally on H¹(ℤ[ζ_m, 1/p], T)."

Example 13.3, p. 225 (verbatim): "det_{O_L}(1 − Fr_ℓ^{−1}·t; V_{F_λ}(f)) = 1 − a_ℓt + ε(ℓ)ℓ^{k−1}t²
… Hence P_ℓ(t) = det_{O_L}(1 − Fr_ℓ·t; T) = 1 − ā_ℓℓ^{1−r}t + ε̄(ℓ)ℓ^{k+1−2r}t²,
P_ℓ(ℓ^{−1}σ_ℓ^{−1}) = 1 − ā_ℓℓ^{−r}σ_ℓ^{−1} + ε̄(ℓ)ℓ^{k−1−2r}σ_ℓ^{−2}." At `k = 2`, `r = 1`, `ε = 1`,
`F = ℚ`: `P_ℓ(t) = 1 − a_ℓ t + ℓ t²`, `P_ℓ(ℓ⁻¹σ_ℓ⁻¹) = 1 − a_ℓℓ⁻¹σ_ℓ⁻¹ + ℓ⁻¹σ_ℓ⁻²`
(`katoEulerOp … (a ℓ) ℓ`).

Hypotheses: `m = D·2ⁿ` (`D ∣ D′` odd, not necessarily squarefree; 8.12 has no such condition),
`S = prime(2DN)`, `S′ = prime(2D′N)`, so `prime(cd) ∩ S′ = ∅` is `cd ⊥ 2N` (the premise) and
`D′ ⊥ cd`.

Transcription (ours):
- the norm map is the coefficient projection `T_{D′} → T_D` on the Shapiro form (`katoShapProjH`);
- the natural action of `σ_ℓ⁻¹` is `katoFrobInvOp`: the natural action of `[ℓ]⁻¹` on the `2`-power
  tower, and multiplication by `[ℓ mod D]⁻¹` on the coefficient (Kato p. 228: `σ ⊗ σ_n⁻¹`);
- the inverse limit over `n` is built into `𝐇¹`.

Kato prints 8.12 for `V_{O_λ}(f)`, without the `(k − r)` twist of (8.1.3); placing `z` in
`𝐇¹(L(1))` (`L(1) = V_{O_λ}(f)(k − r)` at `k = 2`, `r = 1`) is our step. -/
def KatoNorm812 (Z : KatoZetaData W M) : Prop :=
  Nat.Coprime (Z.c * Z.ds) (2 * W.N) →
    ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), Odd (D' : ℕ) → Nat.Coprime D' (Z.c * Z.ds) →
        katoShapProjH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M h (Z.z D') =
          katoEulerProd Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D W.a (katoNewPrimes W D D')
            (Z.z D)

end Data

end ZInQ.Manuscript.RC.KatoSupport
