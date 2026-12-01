module

public import ZInQKernel.Contrib.OneProof.ProcyclicDiscreteCohomology
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-! # Torsion injective resolutions on which `F - 1` is surjective

Let `G` be a topological group and `F : G` with `HasDivisibleCyclicQuotients F`
(the abstract procyclic hypothesis of `ProcyclicDiscreteCohomology`). For a discrete
torsion `G`-module `N` we build an injective resolution `N → J⁰ → J¹ → ⋯` in
`DiscMod G` all of whose terms are torsion and on which `F - 1` is surjective.
Each term is a smooth coinduced module `Map_sm(G, A)` with `A` a divisible torsion
group (`coindDisc`), the resolution being obtained by iterating the embedding of a
torsion module into such a module on successive cokernels (which stay torsion).

These resolutions are the input to the two-term description of the cohomology of a
procyclic group (Serre, *Galois Cohomology*, II.3 and I.2.6 for `Ẑ`; Neukirch–Schmidt–
Wingberg, *Cohomology of Number Fields*, I.1.7 for cyclic groups and I.2), see
`ProcyclicTwoTerm`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

namespace ZInQ.Contrib.ProcyclicCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `F - 1` is surjective on the discrete module `J`. -/
def IsFrobSurj (F : G) (J : DiscMod G) : Prop :=
  ∀ y : J.obj.V, ∃ x, (J.obj.ρ F).asHom.hom x - x = y

lemma isTorsionDisc_of_epi {X Y : DiscMod G} (f : X ⟶ Y) [Epi f] (hX : IsTorsionDisc X) :
    IsTorsionDisc Y := fun c => by
  obtain ⟨j, rfl⟩ := discMod_surjective_of_epi f c
  exact f.hom.hom.hom.isOfFinAddOrder (hX j)

/-- The smooth coinduced module on the torsion hull of the underlying group. -/
abbrev torsHullObj (X : DiscMod G) : DiscMod G :=
  coindDisc (AddCommGrpCat.of (torsionHull X.obj.V))

/-- The embedding of a torsion discrete module into `torsHullObj`. -/
def torsHullEmb (X : DiscMod G) (hX : IsTorsionDisc X) : X ⟶ torsHullObj X :=
  coindEmb X (AddCommGrpCat.ofHom (torsionHullEmb X.obj.V hX))

instance torsHullEmb_mono (X : DiscMod G) (hX : IsTorsionDisc X) : Mono (torsHullEmb X hX) :=
  coindEmb_mono X _ (torsionHullEmb_injective _ hX)

instance torsHullObj_injective (X : DiscMod G) : Injective (torsHullObj X) := by
  have hAinj : Injective (AddCommGrpCat.of (torsionHull X.obj.V)) :=
    AddCommGrpCat.injective_of_divisible _
  exact coindDisc_injective _

lemma torsHullObj_torsion {F : G} (hF : HasDivisibleCyclicQuotients F) (X : DiscMod G) :
    IsTorsionDisc (torsHullObj X) :=
  coindDisc_torsion hF _ (torsionHull_isOfFinAddOrder _)

lemma torsHullObj_frobSurj {F : G} (hF : HasDivisibleCyclicQuotients F) (X : DiscMod G) :
    IsFrobSurj F (torsHullObj X) :=
  coindDisc_frob_surj hF _ (torsionHull_isOfFinAddOrder _)

variable (G) in
/-- One step of the resolution: a map `d : A ⟶ B` with `B` injective, torsion, and
`F - 1` surjective on `B`. -/
structure TorsStep (F : G) where
  /-- source -/
  A : DiscMod G
  /-- target -/
  B : DiscMod G
  /-- the map -/
  d : A ⟶ B
  injB : Injective B
  torsB : IsTorsionDisc B
  surjB : IsFrobSurj F B

variable {F : G} (hF : HasDivisibleCyclicQuotients F)

/-- The next step: `B ⟶ torsHullObj (coker d)`. -/
def TorsStep.next (s : TorsStep G F) : TorsStep G F where
  A := s.B
  B := torsHullObj (cokernel s.d)
  d := cokernel.π s.d ≫ torsHullEmb (cokernel s.d) (isTorsionDisc_of_epi (cokernel.π s.d) s.torsB)
  injB := torsHullObj_injective _
  torsB := torsHullObj_torsion hF _
  surjB := torsHullObj_frobSurj hF _

lemma TorsStep.next_A (s : TorsStep G F) : (s.next hF).A = s.B := rfl

lemma TorsStep.d_comp_next_d (s : TorsStep G F) : s.d ≫ (s.next hF).d = 0 := by
  simp only [TorsStep.next]
  rw [cokernel.condition_assoc, zero_comp]
  rfl

lemma TorsStep.exact_next (s : TorsStep G F) :
    (ShortComplex.mk s.d (s.next hF).d (s.d_comp_next_d hF)).Exact := by
  let α : ShortComplex.mk s.d (cokernel.π s.d) (by simp) ⟶
      ShortComplex.mk s.d (s.next hF).d (s.d_comp_next_d hF) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := torsHullEmb (cokernel s.d) (isTorsionDisc_of_epi (cokernel.π s.d) s.torsB)
      comm₂₃ := by simp [TorsStep.next] }
  have hτ₃mono : Mono α.τ₃ := torsHullEmb_mono _ _
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

/-- The initial step `N ⟶ torsHullObj N`. -/
def TorsStep.init (N : DiscMod G) (hN : IsTorsionDisc N) : TorsStep G F where
  A := N
  B := torsHullObj N
  d := torsHullEmb N hN
  injB := torsHullObj_injective _
  torsB := torsHullObj_torsion hF _
  surjB := torsHullObj_frobSurj hF _

/-- The sequence of steps. -/
def torsSeq (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) : TorsStep G F :=
  Nat.rec (TorsStep.init hF N hN) (fun _ s => s.next hF) n

lemma torsSeq_zero (N : DiscMod G) (hN : IsTorsionDisc N) :
    torsSeq hF N hN 0 = TorsStep.init hF N hN := rfl

lemma torsSeq_succ (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    torsSeq hF N hN (n + 1) = (torsSeq hF N hN n).next hF := rfl

/-- The resolving cochain complex `J⁰ → J¹ → ⋯`. -/
def torsCocomplex (N : DiscMod G) (hN : IsTorsionDisc N) : CochainComplex (DiscMod G) ℕ :=
  CochainComplex.of (fun n => (torsSeq hF N hN n).B) (fun n => ((torsSeq hF N hN n).next hF).d)
    (fun n => TorsStep.d_comp_next_d hF (torsSeq hF N hN (n + 1)))

lemma torsCocomplex_X (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    (torsCocomplex hF N hN).X n = (torsSeq hF N hN n).B := rfl

lemma torsCocomplex_d (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    (torsCocomplex hF N hN).d n (n + 1) = ((torsSeq hF N hN n).next hF).d :=
  CochainComplex.of_d (fun n => (torsSeq hF N hN n).B) (fun n => ((torsSeq hF N hN n).next hF).d) n

lemma torsCocomplex_exactAt_succ (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    (torsCocomplex hF N hN).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  have h := TorsStep.exact_next hF (torsSeq hF N hN (n + 1))
  refine ShortComplex.exact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · dsimp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    exact torsCocomplex_d hF N hN n
  · dsimp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    exact torsCocomplex_d hF N hN (n + 1)

/-- **A torsion injective resolution** of a torsion discrete module `N`, all of whose
terms are torsion with `F - 1` surjective. -/
def torsResolution (N : DiscMod G) (hN : IsTorsionDisc N) : InjectiveResolution N where
  cocomplex := torsCocomplex hF N hN
  injective n := (torsSeq hF N hN n).injB
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(torsSeq hF N hN 0).d, by
    rw [torsCocomplex_d]
    exact TorsStep.d_comp_next_d hF _⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨TorsStep.exact_next hF (torsSeq hF N hN 0), by
            change Mono (torsHullEmb N hN); infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by erw [Category.id_comp])
          (by simp only [Iso.refl_hom]; erw [Category.id_comp])
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt]
      · apply torsCocomplex_exactAt_succ
      · apply CochainComplex.exactAt_succ_single_obj⟩

lemma torsResolution_torsion (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    IsTorsionDisc ((torsResolution hF N hN).cocomplex.X n) := (torsSeq hF N hN n).torsB

lemma torsResolution_frobSurj (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℕ) :
    IsFrobSurj F ((torsResolution hF N hN).cocomplex.X n) := (torsSeq hF N hN n).surjB

/-- The same terms, in the `ℤ`-indexed extension. -/
lemma torsResolution_cochainComplex_frobSurj (N : DiscMod G) (hN : IsTorsionDisc N) (n : ℤ) :
    IsFrobSurj F ((torsResolution hF N hN).cochainComplex.X n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    intro y
    let e := (torsResolution hF N hN).cochainComplexXIso (k : ℤ) k rfl
    obtain ⟨x, hx⟩ := torsResolution_frobSurj hF N hN k (e.hom.hom.hom.hom y)
    refine ⟨e.inv.hom.hom.hom x, ?_⟩
    have h1 : e.inv.hom.hom.hom (e.hom.hom.hom.hom y) = y := by
      change (e.hom ≫ e.inv).hom.hom.hom y = y
      rw [e.hom_inv_id]
      rfl
    rw [← h1, ← hx, map_sub, ← hom_ρ_apply e.inv.hom]
  · intro y
    have hz := CochainComplex.isZero_of_isStrictlyGE (torsResolution hF N hN).cochainComplex 0 n
      (by lia)
    have : y = 0 := by
      have h := hz.eq_of_src (𝟙 _) 0
      exact congrArg (fun f => f.hom.hom.hom y) h
    exact ⟨0, by rw [this, map_zero, sub_zero]⟩

end ZInQ.Contrib.ProcyclicCohomology
