import ZInQKernel.Contrib.OneProof.K16KatoTwistH
import ZInQKernel.Contrib.OneProof.K16KatoTwistTransport
import ZInQKernel.Contrib.OneProof.AppEE9MjFree

/-!
# The cyclotomic twist on Kato's `𝐇¹`: a semilinear bijection, and Kato (12.4.2) for `T(1)`

For `ρ₁ = κ · ρ₀` on `T` (`κ` the `2`-adic cyclotomic character):

* `katoTwThetaD_surjective` (PROVED): the diagonal-limit map `katoTwThetaD` of `K16KatoTwistH` is
  surjective (levelwise inverse `katoTwThetaInv`), hence bijective;
* `katoTwG`: the additive bijection `𝐇^q(T, ρ₁) ≃ 𝐇^q(T, ρ₀)`, semilinear for the ring automorphism
  `katoTwAlpha = φ⁻¹ ∘ ι ∘ Tw ∘ ι ∘ φ` of `KatoLam` (`katoTwG_smul`);
* **`kato1242_of_twist`** (PROVED): `Kato1242` for `𝐇^•(T, ρ₀)` gives `Kato1242` for `𝐇^•(T, ρ₁)`;
* **`katoNAProp1242_of_twist`** (PROVED): the leaf `KatoNAProp1242` at `ρ₀` gives it at `ρ₁`, given
  that Kato's hypotheses `KatoGlobalTHyp` pass from `ρ₁` to `ρ₀`.

This is the twist step `𝐇¹(T(1)) ≅ 𝐇¹(T)(1)` (Tw-semilinear) in the world's model.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

variable (M : ℕ) [NeZero M] (q : ℕ)
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

theorem katoTwTheta_inv' (n m : ℕ) (h : m ≤ n + 2)
    (y : katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m) :
    (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom
      ((katoTwThetaInv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom y) = y := by
  have e := (katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).inv_hom_id
  have e2 : katoTwThetaInv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h ≫ katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h
      = 𝟙 _ := by
    rw [katoTwTheta, katoTwThetaInv, ← Functor.map_comp, ← Functor.map_comp]
    change (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).inv ≫
        (katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom)) = _
    rw [e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun f => f.hom y) e2

/-- **`katoTwThetaD` is surjective** (PROVED): the levelwise inverses `katoTwThetaInv` form a
compatible family. -/
theorem katoTwThetaD_surjective :
    Function.Surjective (katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁) := by
  intro y
  let x : ∀ k, katoKOOursLevel M q (katoNATA T ρ₁ hc₁) k k := fun k =>
    (katoTwThetaInv M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom (y.1 k)
  let xs : katoTwDiag M q T ρ₁ hc₁ := ⟨x, (mem_seqLim _).mpr fun k => by
    have hy := (katoKODbl_diagStep _ _ k _).symm.trans ((mem_seqLim _).mp y.2 k)
    refine (katoKODbl_diagStep _ _ k _).trans ?_
    apply katoTwTheta_injective M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)
    rw [katoTwTheta_tn, katoTwTheta_tm M q T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) k (by omega)]
    simp only [x]
    exact (congrArg (katoKOOursTn M q (katoNATA T ρ₀ hc₀) k k) (congrArg
      (katoKOOursTm M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀) (k + 1) k)
        (katoTwTheta_inv' M q T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) (k + 1) _ (y.1 (k + 1))))).trans
      (hy.trans (katoTwTheta_inv' M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k _ (y.1 k)).symm)⟩
  refine ⟨xs, Subtype.ext (funext fun k => ?_)⟩
  exact katoTwTheta_inv' M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k _ (y.1 k)

/-- The ring automorphism `φ⁻¹ ∘ ι ∘ Tw ∘ ι ∘ φ` of `KatoLam`. -/
def katoTwAlpha : KatoLam ≃+* KatoLam :=
  katoFullEquiv.trans (katoNAInvEquiv.trans (katoTwEquiv.trans
    (katoNAInvEquiv.trans katoFullEquiv.symm)))

/-- The map `𝐇^q(T, ρ₁) → 𝐇^q(T, ρ₀)`. -/
def katoTwGFun (x : katoNATH M T ρ₁ hc₁ q) : katoNATH M T ρ₀ hc₀ q :=
  katoTwEInv M q T ρ₀ hc₀ (katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₁ hc₁ x))

include hρ in
theorem katoTwGFun_smul (r : KatoLam) (x : katoNATH M T ρ₁ hc₁ q) :
    katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁ (r • x) =
      katoTwAlpha r • katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁ x := by
  apply katoTwE_injective M q T ρ₀ hc₀
  simp only [katoTwGFun]
  rw [katoTwE_inv, katoTwE_smul, katoTwThetaD_smul, katoTwE_smul, katoTwE_inv]
  congr 1
  simp only [katoTwAlpha, RingEquiv.trans_apply, katoNAInvEquiv_apply, RingEquiv.apply_symm_apply,
    katoNAInv_invol]

theorem katoTwGFun_add (x x' : katoNATH M T ρ₁ hc₁ q) :
    katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁ (x + x') =
      katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁ x + katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁ x' := by
  apply katoTwE_injective M q T ρ₀ hc₀
  simp only [katoTwGFun]
  rw [katoTwE_inv]
  have hE : ∀ (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
      (a b : katoNATH M T ρ hc q), katoTwE M q T ρ hc (a + b) =
        katoTwE M q T ρ hc a + katoTwE M q T ρ hc b := fun ρ hc a b => by
    simp only [katoTwE, katoTwToKO, map_add]
  rw [hE, hE, katoTwE_inv, katoTwE_inv]
  apply Subtype.ext
  funext k
  exact map_add _ _ _

theorem katoTwGFun_bijective : Function.Bijective (katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁) := by
  constructor
  · intro x x' h
    have h' := congrArg (katoTwE M q T ρ₀ hc₀) h
    simp only [katoTwGFun] at h'
    rw [katoTwE_inv, katoTwE_inv] at h'
    exact katoTwE_injective M q T ρ₁ hc₁ (katoTwThetaD_injective M q T ρ₀ ρ₁ hρ hc₀ hc₁ h')
  · intro z
    obtain ⟨w, hw⟩ := katoTwThetaD_surjective M q T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₀ hc₀ z)
    refine ⟨katoTwEInv M q T ρ₁ hc₁ w, ?_⟩
    simp only [katoTwGFun]
    rw [katoTwE_inv, hw, katoTwEInv_E]

/-- **The twist bijection** `𝐇^q(T, ρ₁) ≃ 𝐇^q(T, ρ₀)`, semilinear for `katoTwAlpha`. -/
def katoTwG : katoNATH M T ρ₁ hc₁ q ≃+ katoNATH M T ρ₀ hc₀ q :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (katoTwGFun M q T ρ₀ ρ₁ hρ hc₀ hc₁)
    (katoTwGFun_add M q T ρ₀ ρ₁ hρ hc₀ hc₁)) (katoTwGFun_bijective M q T ρ₀ ρ₁ hρ hc₀ hc₁)

include hρ in
theorem katoTwG_smul (r : KatoLam) (x : katoNATH M T ρ₁ hc₁ q) :
    katoTwG M q T ρ₀ ρ₁ hρ hc₀ hc₁ (r • x) = katoTwAlpha r • katoTwG M q T ρ₀ ρ₁ hρ hc₀ hc₁ x :=
  katoTwGFun_smul M q T ρ₀ ρ₁ hρ hc₀ hc₁ r x

include hρ in
/-- **Kato (12.4.2) for `T(1)` from `T`** (PROVED). -/
theorem kato1242_of_twist (h : Kato1242 (katoNATH M T ρ₀ hc₀)) :
    Kato1242 (katoNATH M T ρ₁ hc₁) := by
  have := h.torsionFree
  refine ⟨isTorsionFree_of_semilinear katoTwAlpha (katoTwG M 1 T ρ₀ ρ₁ hρ hc₀ hc₁)
    (katoTwG_smul M 1 T ρ₀ ρ₁ hρ hc₀ hc₁), ?_⟩
  obtain ⟨e⟩ := h.rationalFree
  exact rationalFree_of_semilinear 2 katoTwAlpha (map_ofNat _ 2) (katoTwG M 1 T ρ₀ ρ₁ hρ hc₀ hc₁)
    (katoTwG_smul M 1 T ρ₀ ρ₁ hρ hc₀ hc₁) e

include hρ in
/-- **The leaf `KatoNAProp1242` at `ρ₁ = κ · ρ₀` from the leaf at `ρ₀`** (PROVED), given that
Kato's hypotheses on `T` pass from `ρ₁` to `ρ₀`. -/
theorem katoNAProp1242_of_twist (h0 : KatoNAProp1242 M T ρ₀)
    (hT : KatoGlobalTHyp katoGTOmega T ρ₁ → KatoGlobalTHyp katoGTOmega T ρ₀) :
    KatoNAProp1242 M T ρ₁ := fun hT₁ =>
  kato1242_of_twist M T ρ₀ ρ₁ hρ (hT hT₁).cont hT₁.cont (h0 (hT hT₁))

end ZInQ.Contrib.K16KatoTwist
