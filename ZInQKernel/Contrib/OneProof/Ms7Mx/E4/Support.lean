import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Adapter

/-!
# Supports for the genuine stage maps: monotonicity of full torsion, and the union support

Manuscript `diophantine_zq.tex`, the support of the Kummer complex (tex 4005–4018) and Lemma 8.8
(tex 3904–3986).

* `fullTorsion_mono`: full `N`-torsion over `K_S` passes to `K_{S'}` for `S ⊆ S'`.
  - `K_S ⊆ K_{S'}` gives an injection `E(K_S)[N] → E(K_{S'})[N]`.
  - `E(K_{S'})[N]` injects into `E(K̄)[N]`, which has `N²` points.
* `fullTorsion_union`: full `2`-power torsion over the union support `P_K ∪ (places of the chain)`,
  from full `2`-power torsion over any smaller support.
* `smOfAddressUnion`: the adapter of `Adapter.lean` at the union support.
  - Its inputs are `P_K ⊆ S₀ s` at the retained stages, a smaller support with full `2`-power
    torsion, and the local statement (c2) outside `P_K`.
  - The retained stages are non-empty: they are eventually in the family's ultrafilter.

`P_K ⊆ S₀ s` is not a field of `StagedPresentation`, nor of the address package, and it is not
derivable from them. It is the named supplier condition `PkInStageSupport`, to be discharged where
the stage supports are built.

Kinds: definitions and PROVED; one supplier condition (`PkInStageSupport`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside unramifiedOutside_mono)
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### Monotonicity of full torsion in the support -/

section Mono

variable {K : Type} [Field K] {S S' : Set (HeightOneSpectrum (𝓞 K))}

/-- The point map `E(K_S) → E(K_{S'})` along `K_S ⊆ K_{S'}`. Definition. -/
def ptIncl (h : S ⊆ S') (W : WeierstrassCurve K) :
    (W.baseChange (KS K S)).toAffine.Point →+ (W.baseChange (KS K S')).toAffine.Point :=
  Affine.Point.map (W' := W) (IntermediateField.inclusion (unramifiedOutside_mono K h))

theorem ptIncl_injective (h : S ⊆ S') (W : WeierstrassCurve K) :
    Function.Injective (ptIncl h W) :=
  Affine.Point.map_injective (IntermediateField.inclusion (unramifiedOutside_mono K h))

/-- The torsion map `E(K_S)[N] → E(K_{S'})[N]`. Definition. -/
def torsIncl (h : S ⊆ S') (W : WeierstrassCurve K) (N : ℕ) : TorsS K S W N →+ TorsS K S' W N where
  toFun P := ⟨ptIncl h W (P : (W.baseChange (KS K S)).toAffine.Point), by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 P.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add (ptIncl h W) _ _)

theorem torsIncl_injective (h : S ⊆ S') (W : WeierstrassCurve K) (N : ℕ) :
    Function.Injective (torsIncl h W N) := fun _ _ e =>
  Subtype.ext (ptIncl_injective h W (congrArg Subtype.val e))

variable [NumberField K]

/-- **Full `N`-torsion passes to larger supports.** PROVED. -/
theorem fullTorsion_mono (h : S ⊆ S') (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N]
    (hW : FullTorsion K S W N) : FullTorsion K S' W N := by
  have hfin : Finite (TorsAlg K W N) := Nat.finite_of_card_ne_zero (by
    rw [natCard_torsAlg_global W N]
    exact pow_ne_zero 2 (NeZero.ne N))
  have hfin' : Finite (TorsS K S' W N) := Finite.of_injective _ (gTors_injective (S := S') W N)
  have hle : Nat.card (TorsS K S' W N) ≤ N ^ 2 := by
    rw [← natCard_torsAlg_global W N]
    exact Nat.card_le_card_of_injective _ (gTors_injective (S := S') W N)
  have hge : N ^ 2 ≤ Nat.card (TorsS K S' W N) := by
    rw [← hW]
    exact Nat.card_le_card_of_injective _ (torsIncl_injective h W N)
  exact le_antisymm hle hge

/-- **Full `2`-power torsion passes to larger supports.** PROVED. -/
theorem fullTorsion_mono_pow (h : S ⊆ S') (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (n : ℕ) : FullTorsion K S' W (2 ^ n) :=
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  fullTorsion_mono h W (2 ^ n) (hW n)

end Mono

/-! ### The union support -/

section Union

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- Supplier condition, for the construction of the stage supports `S₀` (tex 2729–2731,
4005–4018: the support contains the places above `2N`): **the places above `2N` lie in the
support of every retained stage.**

It is not derivable from the consumed data:
* `StagedPresentation` has only `S₀ s ⊇ Sr s` (`hSr`), full `2`-power torsion over `S₀ s` and
  `hw`; the address package has only an upper bound (`hsub`).
* Deriving it from the full torsion needs a ramification-at-`2` statement for `K(μ_{2^∞})`.
* The converse of Néron–Ogg–Shafarevich gives only the bad places of `E/K`. These need not cover
  every place above `N`: at a potentially good additive prime, `E` can acquire good reduction
  over `K_v`.

So it is stated here as a named condition, to be discharged where `S₀` is built. -/
def PkInStageSupport (G : Set ℕ) : Prop :=
  ∀ s ∈ G, P.Pk ⊆ P.S₀ s

/-- **Full `2`-power torsion over the union support** `P_K ∪ (places of the chain)`, from full
`2`-power torsion over a smaller support. PROVED. -/
theorem fullTorsion_union {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ P.Pk ∪ Set.range P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n)) (n : ℕ) :
    FullTorsion C.K (P.Pk ∪ Set.range P.pl) (curveOver ℓ C.K) (2 ^ n) :=
  fullTorsion_mono_pow hS' (curveOver ℓ C.K) hFull' n

end Union

section AdapterUnion

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The adapter at the union support** `S = P_K ∪ (places of the chain)` (tex 4005–4018,
5315–5335). The inputs are:
* `P_K ⊆ S₀ s` at the retained stages;
* full `2`-power torsion over a support `S' ⊆ S`;
* the local statement (c2) at the places outside `P_K`.

Its type is the type of the field `sm` of `Ms7E9.BaseZeroInputs4L` at `S` and
`fullTorsion_union`. Definition. -/
def smOfAddressUnion (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedOffPk A.P (fullTorsion_union A.P hS' hFull')) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull') :=
  smOfAddress A _ _ (stageKummerSupport_union A.P A.Gs hPk0)
    (chainKummerUnramified_of A.P _ (hPk0 _ A.Q.hG.exists.choose_spec) hleaf)

/-- **The adapter at the union support is induced by genuine maps of Selmer data.** PROVED. -/
theorem smOfAddressUnion_fromSelData (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedOffPk A.P (fullTorsion_union A.P hS' hFull')) :
    StageMapsFromSelDataMx (smOfAddressUnion A hPk0 hS' hFull' hleaf) :=
  smOfAddress_fromSelData A _ _ _ _

end AdapterUnion

end ZInQ.Contrib.OneProof.Ms7Mx.E4
