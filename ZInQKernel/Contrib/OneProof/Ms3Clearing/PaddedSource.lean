import ZInQKernel.Contrib.OneProof.Ms3Clearing.PaddedRetract
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamFinal

/-!
# The family model padded by unit disks, and the retained family source without the budget

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4440: bounded finite
free models with actual inclusion, projection and contraction homotopy) and Lemma
`ex:limits-fixed-field-budget` (tex 5394–5430: "Add to `C′` the same unit disks `E_R` and lift
the resulting graded isomorphism `C′₀ ⊕ E ≃ D` to `R`").

The retained family source of `Ms2Retained` reindexes a minimal retained model of residual ranks
`r` into the full-condition shape, which needs the budget `r₀ + 1 + |N| ≤ r₁`
(`Ms3Gap_familyBudget`, not in the manuscript). The manuscript instead adds unit disks. Here:

* `padFree`, `padRetained`, `padFin` (definitions): a retained model padded by `k` unit
  disks in degrees `1 → 2`, from a disk supply (`DiskSupply`, `PaddedRetract.lean`), with ranks
  `(r₀, r₁ + k, r₂ + k, r₃)`;
* **`adaptOfPadded`** (definition) and **`shapeM1_padRanks`** (PROVED): the padded model in the
  full-condition shape for ANY `N`, with `k = r₀ + 1 + |N|`, using only the Euler characteristic
  `r₁ + r₃ = r₀ + r₂`; then `m₁ = r₁`;
* **`retainedModel_card_le_finrank`**, **`diskSupply_card_add_le_finrank`** and
  **`not_nonempty_adaptedModel_of_finrank_lt`** (PROVED): the obstruction. A retained model is a STRICT retract (`GRetract.p_i : p i = 1`), so
  its degree-one rank is at most the rank of `X¹`; a full-condition model with
  `rank X¹ < m₀ + 1 + m₁ + |N|` does not exist. Padding the model while keeping the complex `X`
  therefore needs disks inside `X` itself: this is the field that blocks an unconditional padding;
* `Ms3Gap_diskSupply` (definition, a proposition, NOT PROVED and not in the manuscript): disk
  supplies of size `r₀ + 1 + |N|` for the retained models of the family stage complexes on a
  `U`-large set of stages. The manuscript's padded model `C′ ⊕ E` is homotopy equivalent to the
  family complex, not a strict retract of it, so it does not supply this;
* **`exists_famCxU_source_padded`**, **`exists_famCxU_source_padded_empty`** (PROVED from the
  prints, the Euler characteristic and `Ms3Gap_diskSupply`): the conclusion of
  `exists_famCxU_source_empty'` without the budget.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU SquaresFixedAbove2N)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### Padding a retained model -/

section Pad

variable {A : Type} [CommRing A] {X Y : GCx A}

/-- The basis of the padded complex in degree `n`. Kind: definition. -/
def padE {B : Type} (k : ℕ) (n : ℤ) (e : Y.X n ≃ₗ[A] (B → A)) :
    (padCx Y k).X n ≃ₗ[A] (B ⊕ DiskIx k n → A) :=
  (e.prodCongr (LinearEquiv.refl A (DiskIx k n → A))).trans
    (LinearEquiv.sumArrowLequivProdArrow B (DiskIx k n) A A).symm

/-- **The bases of the padded complex** (tex 5394–5420): the bases of `Y` and the disk
generators. Kind: definition. -/
def padFree {B0 B1 B2 B3 : Type} (k : ℕ) (b : FourFree Y B0 B1 B2 B3) :
    FourFree (padCx Y k) B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3 :=
  ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex
    { e0 := padE k 0 b.e0
      e1 := padE k 1 b.e1
      e2 := padE k 2 b.e2
      e3 := padE k 3 b.e3
      lo := fun y => Prod.ext (b.lo y.1) (funext fun l =>
        absurd l.2 (by omega))
      hi := fun y => Prod.ext (b.hi y.1) (funext fun l =>
        absurd l.2 (by omega)) }
    (Equiv.sumEmpty B0 (DiskIx k 0)) ((Equiv.refl B1).sumCongr (DiskIx.equiv1 k))
    ((Equiv.refl B2).sumCongr (DiskIx.equiv2 k)) (Equiv.sumEmpty B3 (DiskIx k 3))

/-- **A retained model padded by `k` unit disks** in degrees `1 → 2` (tex 4391–4440,
5394–5420): the same complex `X`, the model `Y ⊕ E`, the padded retract and bases.
Kind: definition. -/
def padRetained {B0 B1 B2 B3 : Type} {k : ℕ} (RM : RetainedModel X B0 B1 B2 B3)
    (S : DiskSupply RM.R k) : RetainedModel X B0 (B1 ⊕ Fin k) (B2 ⊕ Fin k) B3 where
  Y := padCx RM.Y k
  R := S.padRetract
  b := padFree k RM.b

/-- The padded model keeps the complex and pads the model. Kind: PROVED. -/
theorem padRetained_Y {B0 B1 B2 B3 : Type} {k : ℕ} (RM : RetainedModel X B0 B1 B2 B3)
    (S : DiskSupply RM.R k) : (padRetained RM S).Y = padCx RM.Y k := rfl

/-- The padded model with `Fin` indices. Kind: definition. -/
def padFin (r : Fin 4 → ℕ) {k : ℕ}
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (S : DiskSupply RM.R k) :
    RetainedModel X (Fin (r 0)) (Fin (r 1 + k)) (Fin (r 2 + k)) (Fin (r 3)) where
  Y := (padRetained RM S).Y
  R := (padRetained RM S).R
  b := ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex (padRetained RM S).b (Equiv.refl _) finSumFinEquiv
    finSumFinEquiv (Equiv.refl _)

/-- The ranks of the padded model. Kind: definition. -/
def padRanks (r : Fin 4 → ℕ) (k : ℕ) : Fin 4 → ℕ := ![r 0, r 1 + k, r 2 + k, r 3]

/-- With `k = r₀ + 1 + n` disks the full-condition `m₁` of the padded ranks is `r₁`.
Kind: PROVED. -/
theorem shapeM1_padRanks (r : Fin 4 → ℕ) (n : ℕ) :
    shapeM1 (padRanks r (r 0 + 1 + n)) n = r 1 := by
  simp only [shapeM1, padRanks, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- **The padded retained model in the full-condition shape** (tex 4391–4451, 5394–5430): for
any `N`, with `k = r₀ + 1 + |N|` disks; only the Euler characteristic `r₁ + r₃ = r₀ + r₂` is
used (no budget). Kind: definition. -/
def adaptOfPadded (r : Fin 4 → ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (S : DiskSupply RM.R (r 0 + 1 + Fintype.card N)) (he : r 1 + r 3 = r 0 + r 2) :
    AdaptedModel X (r 0) (shapeM1 (padRanks r (r 0 + 1 + Fintype.card N)) (Fintype.card N))
      (r 3) N :=
  adaptOfRetained (padRanks r (r 0 + 1 + Fintype.card N)) N
    (by simp only [padRanks, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    (by
      simp only [padRanks, Matrix.cons_val_zero, Matrix.cons_val_one]
      change r 1 + (r 0 + 1 + Fintype.card N) + r 3 = r 0 + (r 2 + (r 0 + 1 + Fintype.card N))
      omega)
    (padFin r RM S)

/-- The padded full-condition model has the complex `X` and the padded model. Kind: PROVED. -/
theorem adaptOfPadded_Y (r : Fin 4 → ℕ) (N : Type) [Fintype N] [DecidableEq N]
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (S : DiskSupply RM.R (r 0 + 1 + Fintype.card N)) (he : r 1 + r 3 = r 0 + r 2) :
    (adaptOfPadded r N RM S he).Y = padCx RM.Y (r 0 + 1 + Fintype.card N) := rfl

/-! ### The obstruction: a retained model is a strict retract -/

/-- **The degree-one rank of a retained model is at most the rank of `X¹`**: by `p i = 1`
(`GRetract.p_i`) the inclusion is a split injection. Kind: PROVED. -/
theorem retainedModel_card_le_finrank {B0 B1 B2 B3 : Type} [Fintype B1] [Nontrivial A]
    [Module.Finite A (X.X 1)] (RM : RetainedModel X B0 B1 B2 B3) :
    Fintype.card B1 ≤ Module.finrank A (X.X 1) := by
  have hinj : Function.Injective (RM.R.i.f 1 1 rfl ∘ₗ RM.b.e1.symm.toLinearMap) := by
    intro v v' h
    have h' := congrArg (fun x => RM.b.e1 (RM.R.p.f 1 1 rfl x)) h
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, RM.R.p_i,
      LinearEquiv.apply_symm_apply] using h'
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- **A disk supply needs room in `X¹`**: `|B₁| + k ≤ rank X¹` (the padded model is again a
strict retract of `X`). Kind: PROVED. -/
theorem diskSupply_card_add_le_finrank {B0 B1 B2 B3 : Type} [Fintype B1] [Nontrivial A]
    [Module.Finite A (X.X 1)] {k : ℕ} (RM : RetainedModel X B0 B1 B2 B3)
    (S : DiskSupply RM.R k) : Fintype.card B1 + k ≤ Module.finrank A (X.X 1) := by
  have := retainedModel_card_le_finrank (padRetained RM S)
  rwa [Fintype.card_sum, Fintype.card_fin] at this

/-- **No full-condition model exceeds the rank of `X¹`**: if
`rank X¹ < m₀ + 1 + m₁ + |N|` there is no retained model of `X` in the full-condition shape.
In particular no padding of a retained model by more disks than `X¹` carries keeps the
complex `X`. Kind: PROVED. -/
theorem not_nonempty_adaptedModel_of_finrank_lt [Nontrivial A] [Module.Finite A (X.X 1)]
    (m0 m1 m2 : ℕ) (N : Type) [Fintype N]
    (h : Module.finrank A (X.X 1) < m0 + 1 + m1 + Fintype.card N) :
    ¬ Nonempty (AdaptedModel X m0 m1 m2 N) := by
  rintro ⟨RM⟩
  have := retainedModel_card_le_finrank RM
  simp only [Ix1, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
  omega

end Pad

/-! ### The retained family source without the budget -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)
  (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
  (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0) (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
  (T : Finset P.ι) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The budget of the full-condition shape at the support `∅`** (the hypothesis `hbud` of
`exists_famCxU_source_empty'`): `h⁰ + 1 + |N| ≤ h¹` for the residual ranks of the address
complexes on a `U`-large set. This is NOT a statement of the manuscript: the manuscript adds
unit disks to the family model (tex 5394–5420) instead of asking the residual `h¹` of the
old-support complex to grow with the number of new places. Kind: definition (a proposition),
NOT PROVED. -/
def Ms3Gap_familyBudget (U : Ultrafilter ℕ) (N : Type) [Fintype N] : Prop :=
  ∀ᶠ s in (U : Filter ℕ), resRk (fun s => stagedCx P s ∅) s 0 + 1 + Fintype.card N ≤
    resRk (fun s => stagedCx P s ∅) s 1

/-- **Disk supplies for the retained models of the family stage complexes** (the isolated
gap): on a `U`-large set of stages, every retained model of `famCxU P s … T` of the residual
ranks `r` admits a supply of `r₀ + 1 + |N|` unit disks in degrees `1 → 2` (`DiskSupply`).
The manuscript pads the family model by unit disks `E_R` (tex 5394–5420) and compares it with
the support-change model only up to homotopy equivalence; it does not assert that the family
complex itself carries these disks, which a retained model (a STRICT retract,
`GRetract.p_i`) needs (`not_nonempty_adaptedModel_of_finrank_lt`). Kind: definition
(a proposition), NOT PROVED. -/
def Ms3Gap_diskSupply (U : Ultrafilter ℕ) (N : Type) [Fintype N] : Prop :=
  ∀ᶠ s in (U : Filter ℕ), ∀ r : Fin 4 → ℕ,
    (∀ j : Fin 4, resRk (fun s => stagedCx P s T) s ((j : ℕ) : ℤ) = r j) →
    ∀ RM : RetainedModel (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T)
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)),
    Nonempty (DiskSupply RM.R (r 0 + 1 + Fintype.card N))

/-- **A retained family source from the family stage complexes, padded by unit disks**
(tex 4391–4451, 5394–5430): from the prints, the Euler characteristic `heul` of the address
complexes and the disk supplies `Ms3Gap_diskSupply`, WITHOUT the budget, for any cycles and
closed functionals of the family stage complexes. The stage models are the retained models of
`exists_famCxU_retained'` padded by `r₀ + 1 + |N|` unit disks (`adaptOfPadded`).
Kind: PROVED from the prints, `heul` and `Ms3Gap_diskSupply`. -/
theorem exists_famCxU_source_padded (pr : RIPrints) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (heul : ∀ s, resRk (fun s => stagedCx P s T) s 0 + resRk (fun s => stagedCx P s T) s 2 =
      resRk (fun s => stagedCx P s T) s 1 + resRk (fun s => stagedCx P s T) s 3)
    (hdisk : Ms3Gap_diskSupply P sq hsq hsq0 hfix T U N)
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T).d 1 2 rfl = 0) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) := by
  obtain ⟨r, G', hpos, hG', hrk, ⟨RM⟩⟩ :=
    exists_famCxU_retained' P sq hsq hsq0 hfix T pr hpl hk0 hpin U hU
  let H : Set ℕ := {s | ∀ r : Fin 4 → ℕ,
    (∀ j : Fin 4, resRk (fun s => stagedCx P s T) s ((j : ℕ) : ℤ) = r j) →
    ∀ RM : RetainedModel (famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T)
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)),
    Nonempty (DiskSupply RM.R (r 0 + 1 + Fintype.card N))}
  have hGH : ∀ᶠ s in (U : Filter ℕ), s ∈ G' ∩ H := hG'.and hdisk
  obtain ⟨s, hsG⟩ := hG'.exists
  have h0 := hrk s hsG 0
  have h1 := hrk s hsG 1
  have h2 := hrk s hsG 2
  have h3 := hrk s hsG 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 h3
  have h3' : resRk (fun s => stagedCx P s T) s 3 = r 3 := h3
  have he := heul s
  have hE : r 1 + r 3 = r 0 + r 2 := by omega
  refine ⟨{ X := fun i => famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T
            G := G' ∩ H
            m0 := r 0
            m1 := shapeM1 (padRanks r (r 0 + 1 + Fintype.card N)) (Fintype.card N)
            m2 := r 3
            RM := fun i hi => adaptOfPadded r N (RM i hi.1)
              (hi.2 r (hrk i hi.1) (RM i hi.1)).some hE
            x := z
            hx := hz
            lam := lam
            hlam := hlam }, ⟨x, Ψ, P, sq, hsq, hsq0, hfix, T, fun _ => rfl⟩, hGH,
    fun s hs => hpos s hs.1⟩

/-- **The padded source at the support `∅`** (tex 4391–4451, 4519–4575, 5394–5430): the
conclusion of `exists_famCxU_source_empty'` without the budget `hbud`; the Euler characteristic
is `StartShape.staged_heul`, and the remaining input is the disk supply `Ms3Gap_diskSupply`.
Kind: PROVED from the prints and `Ms3Gap_diskSupply`. -/
theorem exists_famCxU_source_padded_empty (pr : RIPrints) [Finite P.ι]
    (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (N : Type) [Fintype N] [DecidableEq N]
    (hdisk : Ms3Gap_diskSupply P sq hsq hsq0 hfix ∅ U N)
    (z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 1 : Type))
    (hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 (by norm_num) (z i) = 0)
    (lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 2 →ₗ[FamRing i F.b]
      FamRing i F.b)
    (hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 rfl = 0) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := C) (D := D) src ∧
      (∀ᶠ s in (U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  exists_famCxU_source_padded P sq hsq hsq0 hfix ∅ pr hpl hk0 hpin U hU N
    (fun s => StartShape.staged_heul P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc pr.hglob hpl
      hk0 hpin (MattuckCount.stagedKummerResidualCount_of_silverman pr.hS P) s)
    hdisk z hz lam hlam

end ZInQ.Contrib.OneProof.Ms3Clearing
