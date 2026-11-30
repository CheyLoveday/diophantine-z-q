module

public import ZInQKernel.Contrib.OneProof.IwasawaLimitExact
public import ZInQKernel.Contrib.OneProof.IwasawaLimitFlat

/-!
# Lane L3c: the K16 finite-level data and the Iwasawa-level exact sequences

This file states what the K16 finite-level data must supply and derives the Iwasawa-level
sequences that the App E receiver consumes.

## Finite levels

Fix the tower `K = K₀ ⊂ K₁ ⊂ ⋯` and the coefficients `T/2^b`. At each level the K16 instance
gives the long exact sequence of the triangle `j_*F[0] → Rj_*F → cofiber` on `Y = Spec 𝓞[1/2]`,
`U = Spec 𝓞[1/(2M)]`, `F = T/2^b`:

  `H¹(Y, j_*F) →f₁ H¹(U, F) →π₁ H¹(Y, cof) →δ H²(Y, j_*F) →f₂ H²(U, F) →c₂ H²(Y, cof)`,

with `H^q(Y, cof) ≅ ⨁_v (local cone terms)`. `K16LES` records these six modules over a
coefficient ring `O` (for example the Iwasawa algebra `Λ`, acting through its finite quotients)
and the five maps. `K16LESHom` is a map of such sequences: six maps and five commuting squares.

## The tower

We use the diagonal levels `k ↦ (K_k, T/2^k)`. `K16Tower` records

* `E k`: the sequence at `(K_k, T/2^k)`;
* `E' k`: the sequence at `(K_{k+1}, T/2^k)`;
* `red k : E (k+1) → E' k`: naturality of the sequence under coefficient reduction
  `T/2^{k+1} → T/2^k` (supplied by the coefficient-reduction lane);
* `cor k : E' k → E k`: naturality under corestriction along `K_{k+1}/K_k` (supplied by the
  corestriction lane).

The transition maps of each of the six systems are `cor ∘ red`. The Iwasawa-level modules are
the inverse limits of these diagonal systems. (That the diagonal limit agrees with the double
limit `lim_n lim_b` is cofinality; it is not formalized here.)

## Hypotheses used, and where they come from

* `hinj`: `f₁` is injective at every level. Source: `H⁰(Y, cof) = 0`, since the cofiber has no
  cohomology sheaves in degrees `≤ 0` (first conjunct of `etaleLocalizationCofiber_homology` in
  the integration packet), together with exactness of the long exact sequence at `H¹(Y, j_*F)`.
  The passage from sheaf-level vanishing to `H⁰(Y, cof) = 0` is not formalized here.
* `hex₁`, `hexδ`, `hex₂`: exactness of the finite-level long exact sequence at `H¹(U, F)`,
  `H²(Y, j_*F)`, `H²(U, F)` (the K16 long exact sequence).
* `hfin`: every `H¹(Y_k, cof)` is finite. This is a finiteness statement for the local cone
  terms at the finitely many places of `M`. Alternative form (`k16_iwasawa_exact_of_finite_H2`):
  every `H²(Y_k, j_*F)` is finite. Finiteness of étale cohomology of `Spec 𝓞_{K,S}` with finite
  coefficients is classical; the locators given in this lane's brief are Milne, *Arithmetic
  Duality Theorems* II.2.13, Neukirch–Schmidt–Wingberg 8.3.20, and Kato (12.2.1)–(12.2.3) for
  the Iwasawa version. This lane has not read these sources and quotes no statement from them.
  The hypothesis is kept local; it is to be replaced by the shared finiteness statement
  `FinitenessLiterature` (lane L1) once that file is available.

Finiteness of `H^i(U_k, T/2^k)` alone is not what the argument consumes: exactness at
`H²_Iw(U)` needs the Mittag-Leffler condition on `ker f₂ = image δ`, which follows from
finiteness of `H¹(cof)` or of `H²(Y, j_*F)`.

## Results

* `k16_iwasawa_exact`: over `O`, `lim f₁` is injective, `lim H¹(Y, j_*F) → lim H¹(U, F) →
  lim H¹(cof)` is exact, and `lim H²(Y, j_*F) → lim H²(U, F) → lim H²(cof)` is exact.
* `k16_iwasawa_exact_of_finite_H2`: the same with `H²(Y_k, j_*F)` finite instead.
* `k16_appE_inputs`: after base change to a flat `O`-algebra `R` (e.g. `R = A_𝔭`), transported
  along identifications with the receiver's modules, the three exactness inputs of
  `appE_K2_of_cone`: `Function.Injective f₁`, `Function.Exact f₁ π₁`, `Function.Exact f₂ c₂`.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v

variable {O : Type u} [CommRing O]

variable (O) in
/-- The K16 long exact sequence at one finite level, from `H¹(Y, j_*F)` to `H²(Y, cof)`. -/
structure K16LES where
  /-- `H¹(Y, j_*F)`. -/
  Hj1 : ModuleCat.{v} O
  /-- `H¹(U, F)`. -/
  Hf1 : ModuleCat.{v} O
  /-- `H¹(Y, cof) ≅ ⨁_v (local cone terms)`. -/
  Hc1 : ModuleCat.{v} O
  /-- `H²(Y, j_*F)`. -/
  Hj2 : ModuleCat.{v} O
  /-- `H²(U, F)`. -/
  Hf2 : ModuleCat.{v} O
  /-- `H²(Y, cof)`. -/
  Hc2 : ModuleCat.{v} O
  f₁ : Hj1 ⟶ Hf1
  π₁ : Hf1 ⟶ Hc1
  δ : Hc1 ⟶ Hj2
  f₂ : Hj2 ⟶ Hf2
  c₂ : Hf2 ⟶ Hc2

/-- A map of K16 long exact sequences: six maps and five commuting squares. -/
structure K16LESHom (E E' : K16LES.{u, v} O) where
  hj1 : E.Hj1 ⟶ E'.Hj1
  hf1 : E.Hf1 ⟶ E'.Hf1
  hc1 : E.Hc1 ⟶ E'.Hc1
  hj2 : E.Hj2 ⟶ E'.Hj2
  hf2 : E.Hf2 ⟶ E'.Hf2
  hc2 : E.Hc2 ⟶ E'.Hc2
  comm_f₁ : E.f₁ ≫ hf1 = hj1 ≫ E'.f₁
  comm_π₁ : E.π₁ ≫ hc1 = hf1 ≫ E'.π₁
  comm_δ : E.δ ≫ hj2 = hc1 ≫ E'.δ
  comm_f₂ : E.f₂ ≫ hf2 = hj2 ≫ E'.f₂
  comm_c₂ : E.c₂ ≫ hc2 = hf2 ≫ E'.c₂

variable (O) in
/-- The diagonal tower of K16 sequences with coefficient reduction and corestriction. -/
structure K16Tower where
  /-- The sequence at `(K_k, T/2^k)`. -/
  E : ℕ → K16LES.{u, v} O
  /-- The sequence at `(K_{k+1}, T/2^k)`. -/
  E' : ℕ → K16LES.{u, v} O
  /-- Coefficient reduction `T/2^{k+1} → T/2^k` over `K_{k+1}`. -/
  red : ∀ k, K16LESHom (E (k + 1)) (E' k)
  /-- Corestriction along `K_{k+1}/K_k`, coefficients `T/2^k`. -/
  cor : ∀ k, K16LESHom (E' k) (E k)

/-- A square of systems built from reduction and corestriction squares commutes with the
composite transition maps. -/
theorem isSeqHom_of_squares {A B A' B' : ℕ → ModuleCat.{v} O}
    (f : ∀ k, A k ⟶ B k) (f' : ∀ k, A' k ⟶ B' k)
    (rA : ∀ k, A (k + 1) ⟶ A' k) (rB : ∀ k, B (k + 1) ⟶ B' k)
    (cA : ∀ k, A' k ⟶ A k) (cB : ∀ k, B' k ⟶ B k)
    (hr : ∀ k, f (k + 1) ≫ rB k = rA k ≫ f' k) (hc : ∀ k, f' k ≫ cB k = cA k ≫ f k) :
    IsSeqHom (fun k => (rA k ≫ cA k).hom) (fun k => (rB k ≫ cB k).hom)
      (fun k => (f k).hom) := by
  intro k x
  have h1 := congrArg (fun φ => φ.hom x) (hr k)
  have h2 := congrArg (fun φ => φ.hom (rA k |>.hom x)) (hc k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2 ⊢
  rw [← h2, ← h1]

namespace K16Tower

variable (T : K16Tower.{u, v} O)

/-- Transition maps of the six systems: corestriction after reduction. -/
def pHj1 (k : ℕ) : (T.E (k + 1)).Hj1 →ₗ[O] (T.E k).Hj1 := ((T.red k).hj1 ≫ (T.cor k).hj1).hom
/-- Transition maps of `H¹(U, F)`. -/
def pHf1 (k : ℕ) : (T.E (k + 1)).Hf1 →ₗ[O] (T.E k).Hf1 := ((T.red k).hf1 ≫ (T.cor k).hf1).hom
/-- Transition maps of `H¹(Y, cof)`. -/
def pHc1 (k : ℕ) : (T.E (k + 1)).Hc1 →ₗ[O] (T.E k).Hc1 := ((T.red k).hc1 ≫ (T.cor k).hc1).hom
/-- Transition maps of `H²(Y, j_*F)`. -/
def pHj2 (k : ℕ) : (T.E (k + 1)).Hj2 →ₗ[O] (T.E k).Hj2 := ((T.red k).hj2 ≫ (T.cor k).hj2).hom
/-- Transition maps of `H²(U, F)`. -/
def pHf2 (k : ℕ) : (T.E (k + 1)).Hf2 →ₗ[O] (T.E k).Hf2 := ((T.red k).hf2 ≫ (T.cor k).hf2).hom
/-- Transition maps of `H²(Y, cof)`. -/
def pHc2 (k : ℕ) : (T.E (k + 1)).Hc2 →ₗ[O] (T.E k).Hc2 := ((T.red k).hc2 ≫ (T.cor k).hc2).hom

theorem isSeqHom_f₁ : IsSeqHom T.pHj1 T.pHf1 fun k => (T.E k).f₁.hom :=
  isSeqHom_of_squares _ (fun k => (T.E' k).f₁) _ _ _ _ (fun k => (T.red k).comm_f₁)
    (fun k => (T.cor k).comm_f₁)

theorem isSeqHom_π₁ : IsSeqHom T.pHf1 T.pHc1 fun k => (T.E k).π₁.hom :=
  isSeqHom_of_squares _ (fun k => (T.E' k).π₁) _ _ _ _ (fun k => (T.red k).comm_π₁)
    (fun k => (T.cor k).comm_π₁)

theorem isSeqHom_δ : IsSeqHom T.pHc1 T.pHj2 fun k => (T.E k).δ.hom :=
  isSeqHom_of_squares _ (fun k => (T.E' k).δ) _ _ _ _ (fun k => (T.red k).comm_δ)
    (fun k => (T.cor k).comm_δ)

theorem isSeqHom_f₂ : IsSeqHom T.pHj2 T.pHf2 fun k => (T.E k).f₂.hom :=
  isSeqHom_of_squares _ (fun k => (T.E' k).f₂) _ _ _ _ (fun k => (T.red k).comm_f₂)
    (fun k => (T.cor k).comm_f₂)

theorem isSeqHom_c₂ : IsSeqHom T.pHf2 T.pHc2 fun k => (T.E k).c₂.hom :=
  isSeqHom_of_squares _ (fun k => (T.E' k).c₂) _ _ _ _ (fun k => (T.red k).comm_c₂)
    (fun k => (T.cor k).comm_c₂)

/-- `H¹_Iw(Y, j_*F)`: the inverse limit of the diagonal system. -/
abbrev limHj1 : Submodule O (∀ k, (T.E k).Hj1) := seqLim T.pHj1
/-- `H¹_Iw(U, F)`. -/
abbrev limHf1 : Submodule O (∀ k, (T.E k).Hf1) := seqLim T.pHf1
/-- `H¹_Iw(Y, cof)`. -/
abbrev limHc1 : Submodule O (∀ k, (T.E k).Hc1) := seqLim T.pHc1
/-- `H²_Iw(Y, j_*F)`. -/
abbrev limHj2 : Submodule O (∀ k, (T.E k).Hj2) := seqLim T.pHj2
/-- `H²_Iw(U, F)`. -/
abbrev limHf2 : Submodule O (∀ k, (T.E k).Hf2) := seqLim T.pHf2
/-- `H²_Iw(Y, cof)`. -/
abbrev limHc2 : Submodule O (∀ k, (T.E k).Hc2) := seqLim T.pHc2

/-- The limit of `f₁`. -/
def limF₁ : T.limHj1 →ₗ[O] T.limHf1 := seqLimMap _ _ _ T.isSeqHom_f₁
/-- The limit of `π₁`. -/
def limPi₁ : T.limHf1 →ₗ[O] T.limHc1 := seqLimMap _ _ _ T.isSeqHom_π₁
/-- The limit of `f₂`. -/
def limF₂ : T.limHj2 →ₗ[O] T.limHf2 := seqLimMap _ _ _ T.isSeqHom_f₂
/-- The limit of `c₂`. -/
def limC₂ : T.limHf2 →ₗ[O] T.limHc2 := seqLimMap _ _ _ T.isSeqHom_c₂

end K16Tower

open K16Tower

/-- **The Iwasawa-level K16 sequences are exact** (finiteness of `H¹(Y_k, cof)`). -/
theorem k16_iwasawa_exact (T : K16Tower.{u, v} O)
    (hinj : ∀ k, Function.Injective (T.E k).f₁.hom)
    (hex₁ : ∀ k, Function.Exact (T.E k).f₁.hom (T.E k).π₁.hom)
    (hexδ : ∀ k, Function.Exact (T.E k).δ.hom (T.E k).f₂.hom)
    (hex₂ : ∀ k, Function.Exact (T.E k).f₂.hom (T.E k).c₂.hom)
    (hfin : ∀ k, Finite (T.E k).Hc1) :
    Function.Injective T.limF₁ ∧ Function.Exact T.limF₁ T.limPi₁ ∧
      Function.Exact T.limF₂ T.limC₂ := by
  refine ⟨seqLimMap_injective _ _ _ T.isSeqHom_f₁ hinj, ?_, ?_⟩
  · refine seqLim_exact _ _ _ _ _ T.isSeqHom_f₁ T.isSeqHom_π₁ hex₁ ?_
    have hker : (fun k => LinearMap.ker (T.E k).f₁.hom) = fun k => ⊥ := by
      funext k
      exact LinearMap.ker_eq_bot.mpr (hinj k)
    rw [hker]
    intro n
    refine ⟨n, le_rfl, fun k hk => ?_⟩
    rw [Submodule.map_bot]
    exact bot_le
  · have hML : SeqSubML T.pHc1 fun k => (⊤ : Submodule O (T.E k).Hc1) :=
      seqSubML_of_finite (A := fun k => (T.E k).Hc1) T.pHc1 hfin
        (isSeqSub_top (A := fun k => (T.E k).Hc1) T.pHc1)
    exact seqLim_exact_window (A := fun k => (T.E k).Hj2) (B := fun k => (T.E k).Hf2)
      (C := fun k => (T.E k).Hc2) (Z := fun k => (T.E k).Hc1) T.pHj2 T.pHf2 T.pHc2 (fun k => (T.E k).f₂.hom)
      (fun k => (T.E k).c₂.hom) T.isSeqHom_f₂ T.isSeqHom_c₂ T.pHc1
      (fun k => (T.E k).δ.hom) T.isSeqHom_δ hML hexδ hex₂

/-- **The Iwasawa-level K16 sequences are exact** (finiteness of `H²(Y_k, j_*F)`). -/
theorem k16_iwasawa_exact_of_finite_H2 (T : K16Tower.{u, v} O)
    (hinj : ∀ k, Function.Injective (T.E k).f₁.hom)
    (hex₁ : ∀ k, Function.Exact (T.E k).f₁.hom (T.E k).π₁.hom)
    (hex₂ : ∀ k, Function.Exact (T.E k).f₂.hom (T.E k).c₂.hom)
    (hfin : ∀ k, Finite (T.E k).Hj2) :
    Function.Injective T.limF₁ ∧ Function.Exact T.limF₁ T.limPi₁ ∧
      Function.Exact T.limF₂ T.limC₂ := by
  refine ⟨seqLimMap_injective _ _ _ T.isSeqHom_f₁ hinj, ?_, ?_⟩
  · refine seqLim_exact _ _ _ _ _ T.isSeqHom_f₁ T.isSeqHom_π₁ hex₁ ?_
    have hker : (fun k => LinearMap.ker (T.E k).f₁.hom) = fun k => ⊥ := by
      funext k
      exact LinearMap.ker_eq_bot.mpr (hinj k)
    rw [hker]
    intro n
    refine ⟨n, le_rfl, fun k hk => ?_⟩
    rw [Submodule.map_bot]
    exact bot_le
  · have hML : SeqSubML T.pHj2 fun k => LinearMap.ker (T.E k).f₂.hom :=
      seqSubML_of_finite (A := fun k => (T.E k).Hj2) T.pHj2 hfin
        (isSeqSub_ker (A := fun k => (T.E k).Hj2) (B := fun k => (T.E k).Hf2) T.pHj2 T.pHf2 (fun k => (T.E k).f₂.hom) T.isSeqHom_f₂)
    exact seqLim_exact (A := fun k => (T.E k).Hj2) (B := fun k => (T.E k).Hf2)
      (C := fun k => (T.E k).Hc2) T.pHj2 T.pHf2 T.pHc2 (fun k => (T.E k).f₂.hom)
      (fun k => (T.E k).c₂.hom) T.isSeqHom_f₂ T.isSeqHom_c₂ hex₂ hML

/-- **The receiver's three exactness inputs from the K16 tower.**

After base change along a flat `O`-algebra `R` (e.g. `R = A_𝔭` with `A = Λ[1/2]`, see
`flat_atPrime_away`) and identification with the receiver's `R`-modules, the K16 tower gives
`Function.Injective f₁`, `Function.Exact f₁ π₁` and `Function.Exact f₂ c₂`, the three
exactness hypotheses of `appE_K2_of_cone`. -/
theorem k16_appE_inputs (T : K16Tower.{u, v} O)
    (hinj : ∀ k, Function.Injective (T.E k).f₁.hom)
    (hex₁ : ∀ k, Function.Exact (T.E k).f₁.hom (T.E k).π₁.hom)
    (hexδ : ∀ k, Function.Exact (T.E k).δ.hom (T.E k).f₂.hom)
    (hex₂ : ∀ k, Function.Exact (T.E k).f₂.hom (T.E k).c₂.hom)
    (hfin : ∀ k, Finite (T.E k).Hc1)
    {R : Type*} [CommRing R] [Algebra O R] [Module.Flat O R]
    {Mj Mfull P₁ H2j H2full P₂ : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup H2j] [Module R H2j]
    [AddCommGroup H2full] [Module R H2full] [AddCommGroup P₂] [Module R P₂]
    (e₁ : R ⊗[O] T.limHj1 ≃ₗ[R] Mj) (e₂ : R ⊗[O] T.limHf1 ≃ₗ[R] Mfull)
    (e₃ : R ⊗[O] T.limHc1 ≃ₗ[R] P₁) (e₄ : R ⊗[O] T.limHj2 ≃ₗ[R] H2j)
    (e₅ : R ⊗[O] T.limHf2 ≃ₗ[R] H2full) (e₆ : R ⊗[O] T.limHc2 ≃ₗ[R] P₂)
    (f₁ : Mj →ₗ[R] Mfull) (π₁ : Mfull →ₗ[R] P₁) (f₂ : H2j →ₗ[R] H2full)
    (c₂ : H2full →ₗ[R] P₂)
    (hf₁ : ∀ x, f₁ (e₁ x) = e₂ (T.limF₁.baseChange R x))
    (hπ₁ : ∀ x, π₁ (e₂ x) = e₃ (T.limPi₁.baseChange R x))
    (hf₂ : ∀ x, f₂ (e₄ x) = e₅ (T.limF₂.baseChange R x))
    (hc₂ : ∀ x, c₂ (e₅ x) = e₆ (T.limC₂.baseChange R x)) :
    Function.Injective f₁ ∧ Function.Exact f₁ π₁ ∧ Function.Exact f₂ c₂ := by
  obtain ⟨h₁, h₂, h₃⟩ := k16_iwasawa_exact T hinj hex₁ hexδ hex₂ hfin
  exact appE_cone_inputs_of_flat T.limF₁ T.limPi₁ T.limF₂ T.limC₂ h₁ h₂ h₃ e₁ e₂ e₃ e₄ e₅ e₆
    f₁ π₁ f₂ c₂ hf₁ hπ₁ hf₂ hc₂

end ZInQ.Manuscript.RC.IwasawaLimit
