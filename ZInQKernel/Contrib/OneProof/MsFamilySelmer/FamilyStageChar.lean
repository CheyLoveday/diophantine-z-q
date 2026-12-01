import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilySpecIso
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.UnivChar
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.GroupRingInjective

/-!
# The family stage complex with the universal quadratic character

Manuscript `diophantine_zq.tex`: tex 2728–2729 ("For a fixed binary group `G`, use `A_i[G]` and
the universal quadratic character"), tex 2768–2772 (`α_i = χ₀ ε Ψ_i` over `R_i = A_i[G]`) and
tex 3433–3440 (`ε` is trivial on the decomposition groups above `2N`, so the `A_i[G]` Kummer
condition is the scalar extension of the fixed local data).

The family stage complex `famCxG P s αG` of `FamilyStage.lean` and its specialisation `famSpec`
take the family character `αG` as a parameter with the hypotheses `SpecHyp` (the specialisation at
the address is the address character), `Loc2NHyp` (triviality of `ε` above `2N`) and `IsOpenKer`.
Here `αG` is the universal family character `famChar` of `UnivChar.lean`:

* `famCharStage P s sq …` (definition): `ε · (1 + t)^{ξ_s}` over `A_s[G]`;
* **`specHyp_famCharStage`** (PROVED): `SpecHyp` (from `signEval_famChar_staged`);
* **`quadChar_eq_one_of_fix`**, **`loc2NHyp_famCharStage`** (PROVED): `Loc2NHyp` from the common
  local squareclass property of the family at `2N` (tex 2753–2755, 3433–3437), stated as
  `SquaresFixedAbove2N`: the decomposition groups above `2N` fix every `√q*`;
* **`isOpenKer_univQuad`**, **`isOpenKer_famCharStage`** (PROVED): open kernels;
* `famCxU`, `famSpecU` (definitions) and **`famSpecU_surjective`**, **`famSpecU_eq_zero_iff`**
  (PROVED): the family stage complex of the universal family character and its sign
  specialisation onto the address complex `stagedCx P s T`, degreewise surjective with kernel
  `ker(signEval) · famCx`, i.e. `famCx ⊗_{x} A_s ≅ stagedCx P s T` degreewise.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFamilySelmer

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap Places)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar signEval)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing FamRingA SpecHyp Loc2NHyp famCxG famSpec
  famSpec_surjective famSpec_eq_zero_iff sgnEv GSHom)

variable {ℓ : ℕ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)
  (s : ℕ) (sq : F.Q → KS C.K (P.S₀ s))
  (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ q : F.Q, sq q ≠ 0)

/-- **The universal family character at the stage `s`**: `ε · (1 + t)^{ξ_s}` over `A_s[G]`
(tex 2768–2772). Kind: definition. -/
def famCharStage : GKS C.K (P.S₀ s) →* (FamRingA s F.b)ˣ :=
  famChar F sq hsq hsq0 (HeegnerAlgebra.Acoef s) ((P.ψf s s).comp (P.ξ s))

/-- **The specialisation hypothesis holds for the universal family character** (PROVED). -/
theorem specHyp_famCharStage : SpecHyp P s (famCharStage P s sq hsq hsq0) :=
  fun σ => signEval_famChar_staged F P s sq hsq hsq0 σ

/-- **The common local squareclasses at `2N`** (tex 2753–2755, 3433–3437): the decomposition
groups at the places above `2N` fix every `√q*`. Kind: definition (the family's property). -/
def SquaresFixedAbove2N : Prop :=
  ∀ v : Places C.K (P.S₀ s), v.1 ∈ P.Pk → ∀ g : Gloc C.K v.1, ∀ q : F.Q,
    galS C.K (P.S₀ s) (locMap C.K (P.S₀ s) v.1 g) (sq q) = sq q

/-- Where every `√q*` is fixed, the quadratic character of a square root of `h_x` is trivial.
PROVED (`quadChar_eq_prod`). -/
theorem quadChar_eq_one_of_fix {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (sq : F.Q → KS K S)
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap K (KS K S) ((qstar (q : ℕ) : ℤ) : K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (y : Fin F.b → ZMod 2) (sh : KS K S)
    (hsh : sh ^ 2 = algebraMap K (KS K S) ((F.h y : ℤ) : K)) (hsh0 : sh ≠ 0) {σ : GKS K S}
    (hfix : ∀ q : F.Q, galS K S σ (sq q) = sq q) : quadChar sh hsh hsh0 σ = 1 := by
  rw [quadChar_eq_prod F sq hsq hsq0 y sh hsh hsh0]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [quadChar_apply]
  simp [quadSign, hfix q]

/-- **`Loc2NHyp` for the universal family character** from the common local squareclasses at
`2N` (tex 3433–3440). PROVED. -/
theorem loc2NHyp_famCharStage (hfix : SquaresFixedAbove2N P s sq) :
    Loc2NHyp P s (famCharStage P s sq hsq hsq0) := by
  intro v hv g
  have hf := fun q => hfix v hv g q
  rw [famCharStage, famChar_eq_scalar F sq hsq hsq0 _ _ hf]
  congr 1
  change ((P.ψf s s).comp (P.ξ s)) _ =
    charMul ((intUnitsTo _).comp (quadChar (P.sh s) (P.hs s) (P.hs0 s))) ((P.ψf s s).comp (P.ξ s)) _
  simp only [charMul, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
    quadChar_eq_one_of_fix sq hsq hsq0 x (P.sh s) (P.hs s) (P.hs0 s) hf, map_one, one_mul]

/-- **The universal quadratic character has open kernel.** PROVED: its kernel contains the finite
intersection of the open kernels of the `χ_{q*}`. -/
theorem isOpen_ker_univQuad {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (sq : F.Q → KS K S)
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap K (KS K S) ((qstar (q : ℕ) : ℤ) : K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) :
    IsOpen ((univQuad F sq hsq hsq0).ker : Set (GKS K S)) := by
  let H : Subgroup (GKS K S) := ⨅ q : F.Q, (quadChar (sq q) (hsq q) (hsq0 q)).ker
  have hH : IsOpen (H : Set (GKS K S)) := by
    have h : ∀ q : F.Q, IsOpen ((quadChar (sq q) (hsq q) (hsq0 q)).ker : Set (GKS K S)) := by
      intro q
      have := (isOpenKer_map (quadChar (sq q) (hsq q) (hsq0 q)) (intUnitsTo ℤ)).isOpen_ker
      have e : ((intUnitsTo ℤ).comp (quadChar (sq q) (hsq q) (hsq0 q))).ker =
          (quadChar (sq q) (hsq q) (hsq0 q)).ker := by
        ext σ
        simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply]
        constructor
        · intro h1
          have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) h1
          simp only [intUnitsTo, Units.coe_map, Units.val_one] at h2
          exact Units.ext h2
        · intro h1; rw [h1, map_one]
      rw [← e]; exact this
    simp only [H, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite h
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) hH
  rw [MonoidHom.mem_ker, univQuad, MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun q _ => ?_
  have h1 : quadChar (sq q) (hsq q) (hsq0 q) σ = 1 :=
    (Subgroup.mem_iInf.1 hσ) q
  simp only [primeHom, MonoidHom.coe_mk, OneHom.coe_mk, h1, map_one, toAdd_one, zero_smul,
    ofAdd_zero]

/-- **The universal family character has open kernel** (PROVED). -/
instance isOpenKer_famCharStage : IsOpenKer (famCharStage P s sq hsq hsq0) := by
  have h1 : IsOpenKer ((MonoidAlgebra.of (HeegnerAlgebra.Acoef s) (SignGroup F.b)).toHomUnits.comp
      (univQuad F sq hsq hsq0)) := by
    refine ⟨Subgroup.isOpen_mono (fun σ hσ => ?_) (isOpen_ker_univQuad sq hsq hsq0)⟩
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]
  have h2 : IsOpenKer ((Units.map (algebraMap (HeegnerAlgebra.Acoef s)
      (MonoidAlgebra (HeegnerAlgebra.Acoef s) (SignGroup F.b))).toMonoidHom).comp
        ((P.ψf s s).comp (P.ξ s))) := by
    have := isOpenKer_comp_of_isOpen (P.ξ s) (P.hπ s) (P.ψf s s)
    exact isOpenKer_map _ _
  unfold famCharStage famChar
  exact @isOpenKer_charMul _ _ _ _ _ _ _ _ h1 h2

variable [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The family stage complex of the universal family character** (tex 2728–2729, 3433–3440,
3470–3498). Kind: definition. -/
abbrev famCxU (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) :=
  famCxG P s (famCharStage P s sq hsq hsq0)
    (loc2NHyp_famCharStage P s sq hsq hsq0 hfix) T

/-- **Its sign specialisation onto the address complex** `stagedCx P s T`. Kind: definition. -/
def famSpecU (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) :
    GSHom (sgnEv x s).toRingHom (famCxU P s sq hsq hsq0 hfix T) (stagedCx P s T) :=
  famSpec P s (famCharStage P s sq hsq hsq0) (specHyp_famCharStage P s sq hsq hsq0)
    (loc2NHyp_famCharStage P s sq hsq hsq0 hfix) T

/-- **The specialisation is surjective in every degree** (PROVED). -/
theorem famSpecU_surjective (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ) :
    Function.Surjective ((famSpecU P s sq hsq hsq0 hfix T).f n) :=
  famSpec_surjective P s _ _ _ T n

/-- **Its kernel in every degree is `ker(signEval) · famCx`** (PROVED): `famCx ⊗_x A_s ≅
stagedCx P s T` degreewise. -/
theorem famSpecU_eq_zero_iff (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ)
    (c : (famCxU P s sq hsq hsq0 hfix T).X n) :
    (famSpecU P s sq hsq hsq0 hfix T).f n c = 0 ↔
      c ∈ RingHom.ker (sgnEv x s).toRingHom •
        (⊤ : Submodule (FamRing s F.b) ((famCxU P s sq hsq hsq0 hfix T).X n)) :=
  famSpec_eq_zero_iff P s _ _ _ T n c

end ZInQ.Contrib.OneProof.MsFamilySelmer
