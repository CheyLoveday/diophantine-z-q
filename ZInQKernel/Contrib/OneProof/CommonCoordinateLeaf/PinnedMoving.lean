import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.RankBound
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitFamilyPinGenuine

/-!
# Which moving characters admit a pinned staged support

Manuscript `diophantine_zq.tex`, tex 2729–2741 (the moving character `Ψ_i`, ramified at the moving
prime `r_i`), tex 3500–3702 (its construction from ring-class data; "a good prime not used as a
moving prime stays unramified"), tex 4470–4472 (`S₀` the places above `2N`, the moving prime and
the derivative primes).

`StagedSupportPinned P S₁` asks `S₀ s ⊆ S₁ ∪ {places above r_s}` with `S₁` finite. Since a staged
presentation has `Ψ.Sr s ⊆ S₀ s`, this is possible only when the family's moving supports are
themselves pinned:

* `sr_pinned_of_stagedSupportPinned` (PROVED): pinned staged support forces
  `Ψ.Sr s ⊆ S₁ ∪ {places above r_s}` for every `s`. `FamilyMovingCharacter` alone does not give
  this (`Sr s` is any finite set containing the places above `r s`).
* `stagedSupportPinned_of_subset` (PROVED): conversely, if the moving supports are pinned by a
  finite `S₁` and `S₀ s ⊆ S₁ ∪ Ψ.Sr s`, the staged support is pinned.
* `genuine_sr_eq` (PROVED): for the genuine moving character, `Sr i` is the moving support
  `C.Sr (r i)` of its ring-class setup.
* **`stagedSupportPinned_of_genuine_exactSr`** (PROVED): for a genuine moving character whose
  setup has exact moving supports `C.Sr (r i) = {places above r i}` (the conclusion
  `∀ i, G.C.Sr (G.r i) = placesOf _ (G.r i)` of the tree's
  `exists_genuineFamilyMovingCharacter_exactSr`), every staged presentation with
  `S₀ s ⊆ S₁ ∪ Ψ.Sr s`, `S₁` finite, has pinned support. In particular `S₀ s = S₁ ∪ Ψ.Sr s`
  (the text's choice, with `S₁` the places above `2N`, `h_x`, the graph primes and `D.S`) is
  pinned.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b}

omit [(Ecurve ℓ).IsElliptic] in
/-- **Pinned staged support pins the moving supports** (tex 2729–2731). Kind: PROVED. -/
theorem sr_pinned_of_stagedSupportPinned {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x Ψ) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (h : StagedSupportPinned P S₁) (s : ℕ) :
    Ψ.Sr s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ) :=
  (P.hSr s).trans (h.2 s)

omit [(Ecurve ℓ).IsElliptic] in
/-- **Pinned moving supports give a pinned staged support** for `S₀ s ⊆ S₁ ∪ Ψ.Sr s`.
Kind: PROVED. -/
theorem stagedSupportPinned_of_subset {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x Ψ) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ Ψ.Sr s)
    (hSr : ∀ s, Ψ.Sr s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ)) : StagedSupportPinned P S₁ := by
  refine ⟨hS₁, fun s => (hsub s).trans ?_⟩
  rintro v (hv | hv)
  · exact Or.inl hv
  · exact hSr s hv

omit [(Ecurve ℓ).IsElliptic] in
/-- The genuine moving character's moving support at the stage `i` is the setup's moving support
at `r i`, and its moving prime is `r i` (`GenuineFamilyMovingCharacter.toFamily`). Kind: PROVED. -/
theorem genuine_sr_eq (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q) (i : ℕ) :
    G.toFamily.Sr i = G.C.Sr (G.r i) ∧ G.toFamily.r i = G.r i :=
  ⟨rfl, rfl⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **The genuine moving character with exact moving supports admits pinned staged supports**
(tex 2729–2741, 3500–3702, 4470–4472). Kind: PROVED. -/
theorem stagedSupportPinned_of_genuine_exactSr (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s) :
    StagedSupportPinned P S₁ :=
  stagedSupportPinned_of_subset P hS₁ hsub fun s => by
    rw [(genuine_sr_eq G s).1, hex s]
    exact Set.subset_union_right

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
