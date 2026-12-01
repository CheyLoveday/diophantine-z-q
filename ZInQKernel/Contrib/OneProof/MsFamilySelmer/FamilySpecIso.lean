import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyBaseChange

/-!
# The family complexes specialise to the address complexes by base change

Manuscript `diophantine_zq.tex`, tex 2789–2794 (`R_i = A_i[G]`), tex 3430–3440 (the `A_i[G]`
conditions are derived scalar extensions of the fixed local data), Lemma `ex:limits-inner-limit`
(tex 4391–4451).

For the specialisation chain map `famSpec P s αG hspec hloc T : famCxG T → stagedCx P s T` along the
sign evaluation `φ = signEval (sgnChar x) : (StageRing s)[G] → StageRing s`:

* **`famSpec_surjective`**: every component is surjective;
* **`famSpec_eq_zero_iff`**: the kernel of every component is `ker φ · famCxG^n`.

So `famCxG^n / (ker φ) famCxG^n ≅ stagedCx^n` through `famSpec`, i.e.
`famCxG T ⊗_{R[G], φ} R ≅ stagedCx P s T` degreewise, as complexes (`famSpec` is a chain map).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsFamilySelmer

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- The stage rings are finite. Kind: PROVED. -/
instance stageRing_finite (s : ℕ) : Finite (StageRing s) :=
  Finite.of_equiv (Acoef s) (Limits.stageEquiv s).symm.toEquiv

/-- The family stage rings are finite. Kind: PROVED. -/
instance famRing_finite (s b : ℕ) : Finite (FamRing s b) := by
  have : Module.Finite (StageRing s) (FamRing s b) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (SignGroup b) (StageRing s))
  exact Module.finite_of_finite (StageRing s)

theorem good_dite {p : Prop} [Decidable p] {α : Sort*} (Q : α → Prop) (t : p → α) (e : ¬p → α)
    (ht : ∀ h, Q (t h)) (he : ∀ h, Q (e h)) : Q (dite p t e) := by
  by_cases h : p
  · rw [dif_pos h]; exact ht h
  · rw [dif_neg h]; exact he h

section Family

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ)

/-- The kernel of the sign evaluation, as an index type of its own generators. Kind: definition. -/
abbrev KerIdx : Type := RingHom.ker (sgnEv x s).toRingHom

instance kerIdx_fintype : Fintype (KerIdx (x := x) s) := Fintype.ofFinite _

/-- The generators: the elements of the kernel themselves. Kind: definition. -/
abbrev kerGen : KerIdx (x := x) s → FamRing s Fam.b := Subtype.val

theorem kerGen_span :
    Ideal.span (Set.range (kerGen (x := x) s)) = RingHom.ker (sgnEv x s).toRingHom := by
  rw [Subtype.range_coe]
  exact Ideal.span_eq _

/-- **The rank-two basis of the family module of the presentation** over `(StageRing s)[G]`
(tex 2722–2727, 2789, 2836–2838): `famBasis` from the scalar basis `scalarBasisA P s`.
Kind: definition. -/
def famMGBasis : Module.Basis (Fin 2) (FamRing s Fam.b) (famMG P s αG) :=
  famBasis αG (scalarBasisA P s)

theorem specM_kerGen : KerGen (kerGen (x := x) s) (specM P s αG) := fun y hy =>
  exists_sum_of_mem_smul_top _ (kerGen_span s) ((specM_eq_zero_iff P s αG y).mp hy)

theorem specRes_kerGen {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (P.S s)) :
    KerGen (kerGen (x := x) s) (specRes P s αG ψ) := fun y hy =>
  specM_kerGen P s αG y hy

theorem specRes_surjective {H : Type} [Group H] [TopologicalSpace H]
    (ψ : H →ₜ* GKS C.K (P.S s)) : Function.Surjective (specRes P s αG ψ) :=
  specM_surjective P s αG

theorem specX_kerGen (j : P.ι × Bool) : KerGen (kerGen (x := x) s) (specX P s αG j) :=
  fun y hy => specM_kerGen P s αG y hy

theorem specX_surjective (j : P.ι × Bool) : Function.Surjective (specX P s αG j) :=
  specM_surjective P s αG

variable [IsOpenKer αG]

theorem goodSpec_specLoc (hspec : SpecHyp P s αG) (w : Places C.K (P.S s)) :
    GoodSpec (kerGen (x := x) s) (specLoc P s αG hspec w) :=
  goodSpec_natSHom (B := FamRing s Fam.b) (A := StageRing s) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (P.S s) w.1) (famMG P s αG))
    (N := ResMod (locMap C.K (P.S s) w.1) (famM P s s)) (kerGen (x := x) s)
    (specRes P s αG (locMap C.K (P.S s) w.1)) (specRes_surjective P s αG _)
    (specRes_kerGen P s αG _) (specRes_smul P s αG hspec (locMap C.K (P.S s) w.1))

theorem goodSpec_transportSpec (hspec : SpecHyp P s αG) (w : Places C.K (P.S s))
    (c c' : CondAt C.K (P.S s) (FamRing s Fam.b) (famMG P s αG) w) (h : c = c')
    (U' : GCx (StageRing s)) (i' : GHom U' (locAt C.K (P.S s) (StageRing s) (famM P s s) w))
    (F : Σ' F : GSHom (sgnEv x s).toRingHom c'.U U',
      ∀ n x, (specLoc P s αG hspec w).f n (c'.i.f n n rfl x) = i'.f n n rfl (F.f n x))
    (hF : GoodSpec (kerGen (x := x) s) F.1) :
    GoodSpec (kerGen (x := x) s) (transportSpec P s αG hspec w c c' h U' i' F).1 := by
  subst h
  exact hF

theorem goodSpec_fullSpec (hspec : SpecHyp P s αG) (w : Places C.K (P.S s))
    (c : CondAt C.K (P.S s) (StageRing s) (famM P s s) w)
    (hc : c = fullAt C.K (P.S s) (StageRing s) (famM P s s) w) :
    GoodSpec (kerGen (x := x) s) (fullSpec P s αG hspec w c hc).1 := by
  subst hc
  exact goodSpec_specLoc P s αG hspec w

theorem goodSpec_bcSpecPack (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG)
    (v : Places C.K (P.S₀ s)) (hv : v.1 ∈ P.Pk) :
    GoodSpec (kerGen (x := x) s) (bcSpecPack P s αG hspec hloc v hv).1 := by
  have e : (bcSpecPack P s αG hspec hloc v hv).1 = @bcSpec (StageRing s) (FamRing s Fam.b) _
      MonoidAlgebra.commRing MonoidAlgebra.algebra (sgnEv x s) ((famConds P s s).U v) := rfl
  rw [e]
  exact @goodSpec_bcSpec (StageRing s) (FamRing s Fam.b) _ MonoidAlgebra.commRing
    MonoidAlgebra.algebra (sgnEv x s) _ _ (kerGen (x := x) s) (kerGen_span s) ((famConds P s s).U v)

theorem goodSpec_oldSpecPos (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG)
    (v : Places C.K (P.S₀ s)) (hv : v.1 ∈ P.Pk) :
    GoodSpec (kerGen (x := x) s) (oldSpecPos P s αG hspec hloc v hv).1 := by
  unfold oldSpecPos
  exact goodSpec_transportSpec P s αG hspec ⟨v.1, P.hS s v.2⟩ _ _ (dif_pos hv) _ _
    (bcSpecPack P s αG hspec hloc v hv) (goodSpec_bcSpecPack P s αG hspec hloc v hv)

theorem goodSpec_oldSpecNeg (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG)
    (v : Places C.K (P.S₀ s)) (hv : v.1 ∉ P.Pk) :
    GoodSpec (kerGen (x := x) s) (oldSpecNeg P s αG hspec hloc v hv).1 := by
  unfold oldSpecNeg
  exact goodSpec_transportSpec P s αG hspec ⟨v.1, P.hS s v.2⟩ _ _ (dif_neg hv) _ _ _
    (goodSpec_fullSpec P s αG hspec ⟨v.1, P.hS s v.2⟩
      ⟨(famConds P s s).U v, (famConds P s s).i v⟩ (famConds_full P s v hv))

open scoped Classical in
theorem goodSpec_oldSpec (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG)
    (v : Places C.K (P.S₀ s)) : GoodSpec (kerGen (x := x) s) (oldSpec P s αG hspec hloc v).1 := by
  unfold oldSpec
  exact good_dite (fun F : (Σ' F : GSHom (sgnEv x s).toRingHom (famCondAt P s αG hloc v).U
      ((famConds P s s).U v), ∀ n x, (specLoc P s αG hspec ⟨v.1, P.hS s v.2⟩).f n
        ((famCondAt P s αG hloc v).i.f n n rfl x) = ((famConds P s s).i v).f n n rfl (F.f n x)) =>
      GoodSpec (kerGen (x := x) s) F.1)
    (oldSpecPos P s αG hspec hloc v) (oldSpecNeg P s αG hspec hloc v)
    (goodSpec_oldSpecPos P s αG hspec hloc v) (goodSpec_oldSpecNeg P s αG hspec hloc v)

variable [∀ s, DecidableEq (Places C.K (P.S₀ s))]

theorem goodSpec_newSpec [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)]
    (hspec : SpecHyp P s αG) (j : P.ι × Bool) (c : Bool) :
    GoodSpec (kerGen (x := x) s) (newSpec P s αG hspec j c).1 := by
  cases c
  · exact goodSpec_urSHom (eUr C.K (P.place s j).1) (kerGen (x := x) s) (famXG P s αG j)
      (famX P s s j) (specX P s αG j) (specX_smul P s αG hspec j) (specX_surjective P s αG j)
      (specX_kerGen P s αG j)
  · exact goodSpec_specLoc P s αG hspec _

/-- **The specialisation is good**: surjective with kernel generated by `ker φ`, in every
degree. Kind: PROVED. -/
theorem goodSpec_famSpec [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)]
    (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (T : Finset P.ι) :
    GoodSpec (kerGen (x := x) s) (famSpec P s αG hspec hloc T) :=
  goodSpec_sel _ _ _ _ _ _
    (goodSpec_natSHom (B := FamRing s Fam.b) (A := StageRing s) (G := GKS C.K (P.S s))
      (M := famMG P s αG) (N := famM P s s) (kerGen (x := x) s) (specM P s αG)
      (specM_surjective P s αG) (specM_kerGen P s αG) (specM_smul_galois P s αG hspec))
    (goodSpec_pi _ _ fun v => match v with
      | .inl v₀ => goodSpec_oldSpec P s αG hspec hloc v₀
      | .inr j => goodSpec_newSpec P s αG hspec j _)
    (goodSpec_pi _ _ fun v => goodSpec_natSHom (B := FamRing s Fam.b) (A := StageRing s)
      (G := presGv C.K (P.S₀ s) (P.S s) (P.place s) v)
      (M := ResMod (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v) (famMG P s αG))
      (N := ResMod (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v) (famM P s s)) (kerGen (x := x) s)
      (specRes P s αG (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v)) (specRes_surjective P s αG _)
      (specRes_kerGen P s αG _)
      (specRes_smul P s αG hspec (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v)))

/-- **The specialisation is surjective in every degree** (tex 3430–3440). Kind: PROVED. -/
theorem famSpec_surjective [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)]
    (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (T : Finset P.ι) (n : ℤ) :
    Function.Surjective ((famSpec P s αG hspec hloc T).f n) :=
  (goodSpec_famSpec P s αG hspec hloc T).surj n

/-- **The kernel of the specialisation is `ker (signEval (sgnChar x))` times the family complex**
in every degree (tex 3430–3440): with `famSpec_surjective`,
`famCxG^n / (ker φ) famCxG^n ≅ stagedCx P s T ^n`, the base change along the sign evaluation.
Kind: PROVED. -/
theorem famSpec_eq_zero_iff [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)]
    (hspec : SpecHyp P s αG) (hloc : Loc2NHyp P s αG) (T : Finset P.ι) (n : ℤ)
    (c : (famCxG P s αG hloc T).X n) :
    (famSpec P s αG hspec hloc T).f n c = 0 ↔
      c ∈ (RingHom.ker (sgnEv x s).toRingHom) •
        (⊤ : Submodule (FamRing s Fam.b) ((famCxG P s αG hloc T).X n)) := by
  constructor
  · intro hc
    obtain ⟨m, rfl⟩ := (goodSpec_famSpec P s αG hspec hloc T).ker n c hc
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul k.2 Submodule.mem_top
  · intro hc
    refine Submodule.smul_induction_on hc (fun r hr y _ => ?_) (fun a a' ha ha' => ?_)
    · rw [LinearMap.map_smulₛₗ]
      have : (sgnEv x s).toRingHom r = 0 := hr
      rw [this]
      exact zero_smul (StageRing s) ((famSpec P s αG hspec hloc T).f n y)
    · rw [map_add, ha, ha', add_zero]

end Family

end ZInQ.Manuscript.RC.MsFamilySelmer
