import ZInQKernel.Contrib.OneProof.K16KatoDeRhamLC

/-!
# The node's `exp*_f` as a definition: `KatoZetaDataLocPre`, `withExpStar`, `katoExpStarFNative`

* `KatoZetaDataLocPre W M Pd`: the node without `expStarF` (fields `L`, `c`, `ds`, `z`, `sp`, `spTw`);
  `KatoZetaDataLocPre.withExpStar Z₀ F : KatoZetaDataLoc W M Pd` (the node type is unchanged).
* **`katoExpStarFNative Pd Z₀ m`** (a definition): under the headline's literature-leaf binders `TateSenH1` (Fontaine,
  Astérisque 295, Thm 1.2 i) p. 12 / Prop. 2.15 p. 43) and `V2DeRhamLeaf E′` (Scholze), the positive branch is Kato
  9.3's `exp*` on the native induced representation, through the bridge
  `cod ∘ exp*_{V_m} ∘ dom` (`katoExpStarBridgeOfCod` with `katoCod` and P1's `hK`). The else-branch value (`0`) is a
  classical-`dite` default that is never observed on the headline path, where both leaves are binders.
  Decidability is local (`Classical.propDecidable` via `open Classical in`).
* **`katoExpStarEquivariant_native`** (PROVED): `TateSenH1 → V2DeRhamLeaf E′ →
  KatoExpStarEquivariant (Z₀.withExpStar (katoExpStarFNative Pd Z₀))` (O1, no posit).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The node without `exp*_f`.** -/
structure KatoZetaDataLocPre (W : KatoNewformRep E') (M : ℕ) [NeZero M] (Pd : KatoPeriodDatum W) where
  /-- Kato's lattice `V_{O_λ}(f)`. -/
  L : KatoLattice W
  /-- The smoothing integers `c`, `d_s`. -/
  c : ℕ
  ds : ℕ
  /-- The Shapiro-form `2^∞`-towers. -/
  z : ∀ D : ℕ+, katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D
  /-- Kato's specialization (13.7.1), untwisted. -/
  sp : ∀ D : ℕ+, katoOddChar → katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D →+
    AlgebraicClosure ℚ_[2]
  /-- Kato's specialization (13.7.1) on `𝐇¹(T(χ))`. -/
  spTw : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))), katoOddChar →
      katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]

/-- **The node with a given `exp*_f`.** -/
def KatoZetaDataLocPre.withExpStar {Pd : KatoPeriodDatum W} (Z₀ : KatoZetaDataLocPre W M Pd)
    (F : (m : ℕ) → katoH1locNatL Z₀.L (Nat.toPNat' m) →ₗ[ℚ_[2]]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ))) : KatoZetaDataLoc W M Pd where
  L := Z₀.L
  c := Z₀.c
  ds := Z₀.ds
  z := Z₀.z
  expStarF := F
  sp := Z₀.sp
  spTw := Z₀.spTw

open Classical in
/-- **Kato's `exp*_f` on the native induced representation** (module docstring for the `dite` pattern). -/
def katoExpStarFNative (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum) (m : ℕ) :
    katoH1locNatL Z₀.L (Nat.toPNat' m) →ₗ[ℚ_[2]]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) :=
  if h : TateSenH1 ∧ V2DeRhamLeaf E' then
    (katoExpStarBridgeOfCod (Z₀.withExpStar fun _ => 0) (logChi 2 ⊥)
      (fun m => katoH1locNatV_katoFormulaInput h.1 Z₀.L m (katoVf1_isDeRham_of_leaf Z₀.L h.2))
      (fun m => katoCod Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m))
      (fun m _ g y => katoCod_act Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m) g y)).expStarF m
  else 0

/-- **O1 for the native node** (PROVED from the two literature leaves; no posit). -/
theorem katoExpStarEquivariant_native (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') :
    KatoExpStarEquivariant (Z₀.withExpStar (katoExpStarFNative Pd Z₀)) :=
  katoExpStarEquivariant_of_tateSen Pd _ hTS (katoVf1_isDeRham_of_leaf Z₀.L hLC) fun m => by
    change katoExpStarFNative Pd Z₀ m = _
    unfold katoExpStarFNative
    exact (dite_eq_left_of_eq_true (eq_true (⟨hTS, hLC⟩ : TateSenH1 ∧ V2DeRhamLeaf E'))).trans rfl

end ZInQ.Manuscript.RC.KatoSupport
