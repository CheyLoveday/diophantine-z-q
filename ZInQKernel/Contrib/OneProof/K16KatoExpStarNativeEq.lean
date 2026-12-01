import ZInQKernel.Contrib.OneProof.K16KatoExpStarNative

/-!
# `katoExpStarFNative` is Kato's `exp*` under the leaves

* **`katoExpStarFNative_eq_bridge`** (PROVED): under `TateSenH1` and `V2DeRhamLeaf E′`, `katoExpStarFNative Pd Z₀ m`
  is the bridge's `exp*_f`, i.e. Kato 9.3's `exp*` on the native induced representation, `cod ∘ exp*_{V_m} ∘ dom`.
* With `KatoExpStarBridge.expStarF_apply` (rfl) its value is `katoCod (exp*_{V_m} (dom z))`.

O1 (`katoExpStarEquivariant_native`) holds in both branches of the `dite` (the else-value `0` is trivially
equivariant), so O1 alone carries no content about `exp*`. The content is these two lemmas, which every consumer
reading the node's `expStarF` as Kato's `exp*` uses, under the headline's leaf binders.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **Under the leaves, `katoExpStarFNative` is the bridge's `exp*_f`** (PROVED). -/
theorem katoExpStarFNative_eq_bridge (Pd : KatoPeriodDatumDR W) (Z₀ : KatoZetaDataLocPre W M Pd.toKatoPeriodDatum)
    (hTS : TateSenH1) (hLC : V2DeRhamLeaf E') (m : ℕ) :
    katoExpStarFNative Pd Z₀ m =
      (katoExpStarBridgeOfCod (Z₀.withExpStar fun _ => 0) (logChi 2 ⊥)
        (fun m => katoH1locNatV_katoFormulaInput hTS Z₀.L m (katoVf1_isDeRham_of_leaf Z₀.L hLC))
        (fun m => katoCod Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m))
        (fun m _ g y => katoCod_act Pd (Z₀.withExpStar fun _ => 0) m (katoArtinBasisDatum m) g y)).expStarF m := by
  unfold katoExpStarFNative
  exact (dite_eq_left_of_eq_true (eq_true (⟨hTS, hLC⟩ : TateSenH1 ∧ V2DeRhamLeaf E'))).trans rfl

end ZInQ.Manuscript.RC.KatoSupport
