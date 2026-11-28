import ZInQKernel.Contrib.OneProof.SZThm35.Thm35
import ZInQKernel.Contrib.OneProof.NeronDVR.RelativeSquare
import ZInQKernel.Contrib.OneProof.FaltingsDVR.FaltingsDVRReduction

/-!
# Grothendieck's semistable reduction theorem (SGA 7 I, Exp. IX, Th. 3.6), with the Néron model given

The row `silverbergZarhinThm34` (`SZRaynaud.SilverbergZarhinThm34`) states Grothendieck's semistable reduction theorem
through `SZRaynaud.HasSemistableReductionSZ`, which is existential: it asserts that a Néron model exists over each
prolongation of the valuation, and that it has semistable reduction. The theorem is proved in SGA 7 I, Exp. IX, where
Théorème 3.6 (p. 351) states it for the Néron model of `A_{K'}` over the normalization `S'` (Déf. 3.4, p. 349, through
Prop. 3.2(i), p. 347); the Néron model's existence is taken from §3.2.1 (p. 348). Silverberg–Zarhin, Ann. Inst. Fourier
45 (1995), Theorem 3.4, restate the theorem and cite SGA 7 for its proof. The human readings of 2026-11-26
(CheyLoveday, of SGA 7 I Exp. IX Th. 3.6, Déf. 3.4, Prop. 3.2(i), §3.2.1 and §3.4.0, and of Silverberg–Zarhin Thm 3.4)
rated the row a consequence because it asserts the Néron model's existence, and noted that a restatement taking the
Néron model as given would be a direct instance.

* `SilverbergZarhinThm34Printed`: that restatement. Every Néron model over every prolongation has semistable reduction,
  the reading of "the Néron model" used by `SZRaynaud.SilverbergZarhinThm35` (Néron models are unique up to unique
  isomorphism: `SZRaynaud.isIso_neronModelComparison_of_neron`).
* `silverbergZarhinThm34Printed_of_row`: the row implies the leaf (semistability passes between Néron models,
  `SZRaynaud.isSemistableResT_of_hasSemistableReductionSZ`), so the leaf is not stronger than the row.
* `silverbergZarhinThm34_of_printed`: the leaf implies the row, with Néron-model existence over each prolongation, which
  is a discrete valuation ring (`SZRaynaud.isDiscreteValuationRing_of_finite_separable`): BLR §1.4 Thm 3, proved in the
  tree (`NeronDVR.neronSchemeExtensionDedekind_proof`, specialized by
  `ZInQ.FaltingsRestate.neronSchemeModelExistsDVR_of_dedekind`).
* `silverbergZarhinThm34_iff_printed`: the two are equivalent.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace ZInQ.OneProof.SZ34Printed

/-- **Grothendieck, SGA 7 I (LNM 288, 1972), Exposé IX, Théorème 3.6, p. 351 (théorème de réduction semi-stable)**,
with the Néron model given; restated with a citation of SGA 7 for the proof as Silverberg–Zarhin, *Semistable
reduction and torsion subgroups of abelian varieties*, Ann. Inst. Fourier 45 (1995), 403–420, Theorem 3.4,
pp. 405–406.

* Théorème 3.6, p. 351: "Soient S un schéma noethérien régulier connexe de dimension 1, K le corps des fonctions
  rationnelles de S, A_K un schéma abélien sur K. Alors il existe une extension finie galoisienne K' de K, telle que
  le schéma abélien A_K' = A_K ⊗_K K' ait réduction semi-stable (3.4) sur le normalisé S' de S dans K'."
* Définition 3.4, p. 349: "… on dit que le schéma abélien A_K sur K a réduction semi-stable sur S si les conditions
  équivalentes (i) et (ii) de 3.2 sont vérifiées."
* Proposition 3.2, p. 347, for A the Néron model of A_K over S: "(i) Pour tout s ∈ S, A_s^0 est de rang unipotent
  nul, i.e. (2.1.5) est une extension d'un schéma abélien par un tore."
* §3.2.1, p. 348: the Néron model exists and is separated of finite type over S, and for every closed point s ∈ S,
  "S' = Spec(O_{S,s}) est un trait, et A ×_S S' n'est autre que le modèle de Néron de A_K sur S'"; §3.4.0, p. 349:
  semistability "se ramène immédiatement par localisation au cas où S est un trait".
* Silverberg–Zarhin, Theorem 3.4, pp. 405–406: "Then there is a finite Galois extension L of F such that X has
  semistable reduction at the extensions of v to L" (Def. 3.1(ii), p. 405: "X_v^0 is an extension of an abelian
  variety by an affine torus"; the Néron model is presupposed, §3, pp. 404–405).

Lean form: `S = Spec O` for the discrete valuation ring `O` of `K`; `K' = E`, a finite Galois extension of `K` inside
the fixed algebraic closure; the closed points of the normalization `S'` of `S` in `E` correspond to the valuation
subrings `V` of `E` lying over `O` (each the local ring of `S'` at its point, a discrete valuation ring,
`SZRaynaud.isDiscreteValuationRing_of_finite_separable`); by §3.2.1 and §3.4.0 the condition of Prop. 3.2(i) at that
point is read on the Néron model of `A_E` over the trait `Spec V`: every Néron model (`ReductSplit.GroupModelO` with
`IsNeronModel`: smooth, separated, quasi-compact, with the Néron mapping property for smooth schemes) has special
fibre whose identity component is an extension of an abelian variety by a torus over the residue field
(`DictModels.RaynaudOr.IsSemistableResT`). Reading steps: `S` is specialized to the trait `Spec O` (Silverberg–Zarhin's
setting); the embedding of `K'` into a fixed algebraic closure is a choice; "the Néron model" is read as "every Néron
model" (unique up to unique isomorphism); the generic point of `S'` imposes nothing. Silverberg–Zarhin cite the theorem
as "Proposition 3.6 of [7]" (p. 406); SGA 7 I prints it as Théorème 3.6. -/
def SilverbergZarhinThm34Printed : Prop :=
  ∀ (K : Type) [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
    (A : PkgI3.AbVar K),
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ V : ValuationSubring E, V.comap (algebraMap K E) = O →
        ∀ 𝒩 : ReductSplit.GroupModelO (A.baseChange E) V, 𝒩.IsNeronModel →
          DictModels.RaynaudOr.IsSemistableResT 𝒩

/-- The row implies the printed leaf: semistability over the residue field passes to every Néron model. So the leaf is
not stronger than the row. -/
theorem silverbergZarhinThm34Printed_of_row (h : SZRaynaud.SilverbergZarhinThm34) :
    SilverbergZarhinThm34Printed := by
  intro K _ O _ A
  obtain ⟨E, hfin, hgal, hs⟩ := h K O A
  exact ⟨E, hfin, hgal, fun V hV 𝒩 h𝒩 =>
    SZRaynaud.isSemistableResT_of_hasSemistableReductionSZ 𝒩 h𝒩 (hs V hV)⟩

/-- Néron models exist over every discrete valuation ring, for every abelian variety over its fraction field. -/
def NeronGroupModelsExist : Prop :=
  ∀ (K : Type) [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O] (A : PkgI3.AbVar K),
    ∃ 𝒩 : ReductSplit.GroupModelO A O, 𝒩.IsNeronModel

/-- The printed leaf implies the row, given Néron models over the prolongations (each a discrete valuation ring). -/
theorem silverbergZarhinThm34_of_printed_of_exists (h : SilverbergZarhinThm34Printed)
    (hN : NeronGroupModelsExist) : SZRaynaud.SilverbergZarhinThm34 := by
  intro K _ O _ A
  obtain ⟨E, hfin, hgal, hs⟩ := h K O A
  refine ⟨E, hfin, hgal, fun V hV => ?_⟩
  have : IsDiscreteValuationRing V := SZRaynaud.isDiscreteValuationRing_of_finite_separable O V hV
  obtain ⟨𝒩, h𝒩⟩ := hN E V (A.baseChange E)
  exact ⟨𝒩, h𝒩, hs V hV 𝒩 h𝒩⟩

/-- **Néron models exist over every discrete valuation ring** (BLR §1.4 Thm 3 over an affine Dedekind scheme,
proved as `NeronDVR.neronSchemeExtensionDedekind_proof`, specialized to a discrete valuation ring by
`ZInQ.FaltingsRestate.neronSchemeModelExistsDVR_of_dedekind`, with its group structure from
`ReductSplit.exists_neron_groupModel`). -/
theorem neronGroupModelsExist : NeronGroupModelsExist := fun _ _ O _ A =>
  ReductSplit.exists_neron_groupModel
    (ZInQ.FaltingsRestate.neronSchemeModelExistsDVR_of_dedekind NeronDVR.neronSchemeExtensionDedekind_proof) O A

/-- **The printed leaf implies the row**: Néron models exist over the prolongations. -/
theorem silverbergZarhinThm34_of_printed (h : SilverbergZarhinThm34Printed) : SZRaynaud.SilverbergZarhinThm34 :=
  silverbergZarhinThm34_of_printed_of_exists h neronGroupModelsExist

/-- **The row is equivalent to the printed leaf.** -/
theorem silverbergZarhinThm34_iff_printed :
    SZRaynaud.SilverbergZarhinThm34 ↔ SilverbergZarhinThm34Printed :=
  ⟨silverbergZarhinThm34Printed_of_row, silverbergZarhinThm34_of_printed⟩

end ZInQ.OneProof.SZ34Printed
