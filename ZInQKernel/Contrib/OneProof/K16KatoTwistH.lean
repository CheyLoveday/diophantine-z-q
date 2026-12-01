import ZInQKernel.Contrib.OneProof.K16KatoTwistLevel

/-! # The cyclotomic twist on Kato's global objects: `𝐇^q(T(1))` torsion from `𝐇^q(T)` torsion

For `ρ₁ = κ · ρ₀` on `T` (`κ` the `2`-adic cyclotomic character), Kato's objects
`𝐇^q(T, ρ_i) = katoNATH M T ρ_i _ q` (natural action) are compared through C2's coefficient form
`lim_k H^q(Y, j_* galoisSheaf(A_i(k) ⊗ ℤ[G_k]))` on the diagonal (`katoKOHIso`,
`katoKODDiagEquiv`) and the coefficient isomorphisms `katoTwPhiIso` of the diagonal levels
(`k ≤ k + 2`):

* `katoTwTheta n m h`: `H^q(Y, j_* galoisSheaf Φ)` on our levels, with `katoTwTheta_act`
  (translation, up to `χ(γ)`), `katoTwTheta_levelAct` (the `ℤ/2^m[G_n]`-actions, through
  `katoTwistBy (katoTwNu n m h)`), `katoTwTheta_tn`, `katoTwTheta_tm` (both transitions);
* `katoTwThetaD`: the induced injective map of diagonal limits, `katoTwThetaD_smul`: semilinear for
  `katoTwEquiv`;
* **`katoTw_isTorsion`** (PROVED): if `𝐇^q(T, ρ₀)` is a torsion `KatoLam`-module, so is
  `𝐇^q(T, κ · ρ₀)`; **`katoTw_h2Torsion`**: the `KatoH2Torsion` form.

Local instances: `katoTwSheaf_additive` (`galoisSheaf` is additive) and `katoTwHqY_additive`
(`H^q(Y, j_* -)` is additive), as in `KatoEtaleKatoObjects`.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory Opposite
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoTwSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoTwHqY_additive : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-! ## Our levels -/

/-- **`Θ = H^q(Y, j_* galoisSheaf Φ)`** on our level `(n, m)`, `m ≤ n + 2`. -/
def katoTwTheta (n m : ℕ) (h : m ≤ n + 2) :
    katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m ⟶ katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m :=
  (katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h))

/-- Its inverse. -/
def katoTwThetaInv (n m : ℕ) (h : m ≤ n + 2) :
    katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m ⟶ katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m :=
  (katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoTwPhiInv T ρ₀ ρ₁ hρ hc₀ hc₁ n m h))

theorem katoTwTheta_inv (n m : ℕ) (h : m ≤ n + 2)
    (y : katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m) :
    (katoTwThetaInv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom
      ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom y) = y := by
  have e := (katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom_inv_id
  have e2 : katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h ≫ katoTwThetaInv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h
      = 𝟙 _ := by
    rw [katoTwTheta, katoTwThetaInv, ← Functor.map_comp, ← Functor.map_comp]
    change (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom ≫ (katoTwPhiIso T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).inv)) = _
    rw [e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun f => f.hom y) e2

theorem katoTwTheta_injective (n m : ℕ) (h : m ≤ n + 2) :
    Function.Injective (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom := fun y y' hy => by
  rw [← katoTwTheta_inv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h y,
    ← katoTwTheta_inv M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h y', hy]

/-- **Translation**: `g₀(γ) ∘ Θ = χ(γ) · Θ ∘ g₁(γ)`. -/
theorem katoTwTheta_act (n m : ℕ) (h : m ≤ n + 2) (γ : FullGroup n)
    (y : katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m) :
    katoKOOursG M q (katoNATA T ρ₀ hc₀) n m γ ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom y) =
      katoTwC n ((deltaCChi n).symm γ) •
        (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom
          (katoKOOursG M q (katoNATA T ρ₁ hc₁) n m γ y) := by
  rw [katoKOOursG, katoKOOursG, katoKOGroupHom_apply, katoKOGroupHom_apply, katoTwTheta,
    ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, katoTwPhi_translate, Functor.map_nsmul,
    Functor.map_nsmul]
  rfl

/-- **The `ℤ/2^m[G_n]`-actions**: `Θ ∘ a = twist(a) ∘ Θ`. -/
theorem katoTwTheta_levelAct (n m : ℕ) (h : m ≤ n + 2)
    (a : MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n))
    (y : katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m) :
    (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom
        (katoKOLevelAct m (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) n m)
          (katoKOOursG M q (katoNATA T ρ₁ hc₁) n m) a y) =
      katoKOLevelAct m (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) n m)
        (katoKOOursG M q (katoNATA T ρ₀ hc₀) n m) (katoTwistBy (katoTwNu n m h) a)
        ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero _
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    change (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom (_ + _) = _ + _
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  | single γ r =>
    rw [katoTwistBy_single, katoKOLevelAct_single, katoKOLevelAct_single, map_nsmul,
      katoTwTheta_act, smul_smul]
    refine (katoTw_nsmul_congr (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) n m) ?_ _).symm
    rw [Nat.cast_mul, katoTwC_cast n m h, MulEquiv.apply_symm_apply, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, katoTwNu_apply, mul_assoc, ← map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, map_one, mul_one]

/-- **Tower transitions**. -/
theorem katoTwTheta_tn (n m : ℕ) (h : m ≤ n + 2)
    (y : katoKOOursLevel M q (katoNATA T ρ₁ hc₁) (n + 1) m) :
    (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m h).hom (katoKOOursTn M q (katoNATA T ρ₁ hc₁) n m y) =
      katoKOOursTn M q (katoNATA T ρ₀ hc₀) n m
        ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (h.trans (Nat.le_succ _))).hom y) := by
  rw [katoKOOursTn, katoKOOursTn, katoTwTheta, katoTwTheta]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app _)) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h))).hom y =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      (katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (h.trans (Nat.le_succ _)))) ≫
        (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app _))).hom y
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    katoTwPhi_proj]

/-- **Coefficient transitions**. -/
theorem katoTwTheta_tm (n m : ℕ) (h : m + 1 ≤ n + 2)
    (y : katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n (m + 1)) :
    (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n m ((Nat.le_succ m).trans h)).hom
        (katoKOOursTm M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁) n m y) =
      katoKOOursTm M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀) n m
        ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) h).hom y) := by
  rw [katoKOOursTm, katoKOOursTm, katoTwTheta, katoTwTheta]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₁ hc₁ m))) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        (katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m ((Nat.le_succ m).trans h)))).hom y =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) h)) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₀ hc₀ m)))).hom y
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    katoTwPhi_red]

/-! ## The diagonal limits -/

/-- The diagonal limit of our coefficient form for `ρ`. -/
abbrev katoTwDiag (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) :=
  dblDiag (katoKODblFunctor (katoKOOurs_compat M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc))
    (katoKOD_ours_comm M q (katoNATτ T ρ hc)))

/-- **The induced map of diagonal limits.** -/
def katoTwThetaD (y : katoTwDiag M q T ρ₁ hc₁) : katoTwDiag M q T ρ₀ hc₀ :=
  ⟨fun k => (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom (y.1 k),
    (mem_seqLim _).mpr fun k => by
      have hy := (katoKODbl_diagStep _ _ k _).symm.trans ((mem_seqLim _).mp y.2 k)
      refine (katoKODbl_diagStep _ _ k _).trans ?_
      change katoKOOursTn M q (katoNATA T ρ₀ hc₀) k k (katoKOOursTm M q (katoNATA T ρ₀ hc₀)
          (katoNATτ T ρ₀ hc₀) (k + 1) k ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) (k + 1)
            (Nat.le_add_right (k + 1) 2)).hom (y.1 (k + 1)))) =
        (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom (y.1 k)
      exact ((congrArg (katoKOOursTn M q (katoNATA T ρ₀ hc₀) k k)
        (katoTwTheta_tm M q T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) k (by omega) (y.1 (k + 1))).symm).trans
          (katoTwTheta_tn M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2) _).symm).trans
        (congrArg _ hy)⟩

theorem katoTwThetaD_injective :
    Function.Injective (katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁) := fun _ _ hy =>
  Subtype.ext (funext fun k => katoTwTheta_injective M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k _
    (congrArg (fun z : katoTwDiag M q T ρ₀ hc₀ => z.1 k) hy))

theorem katoTwThetaD_smul (l : fullIwasawaRing) (y : katoTwDiag M q T ρ₁ hc₁) :
    katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁ (l • y) =
      katoTwEquiv l • katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁ y := by
  apply Subtype.ext
  funext k
  change (katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom
      (katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) k k)
        (katoKOOursG M q (katoNATA T ρ₁ hc₁) k k) (katoKOTheta k k l) (y.1 k)) =
    katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) k k)
      (katoKOOursG M q (katoNATA T ρ₀ hc₀) k k) (katoKOTheta k k (katoTwEquiv l))
      ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom (y.1 k))
  refine (katoTwTheta_levelAct M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k _ _ _).trans ?_
  exact congrArg (fun a => katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) k k)
      (katoKOOursG M q (katoNATA T ρ₀ hc₀) k k) a
        ((katoTwTheta M q T ρ₀ ρ₁ hρ hc₀ hc₁ k k (Nat.le_add_right k 2)).hom (y.1 k)))
    (katoTwEquiv_theta k l).symm

/-! ## Kato's objects in the diagonal coefficient form -/

/-- The identity of underlying groups `𝐇^q(T) = katoNAHMod → katoKOHMod`. -/
def katoTwToKO (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (x : katoNATH M T ρ hc q) :
    katoKOHMod M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) :=
  (katoNAHModAddEquiv M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).symm x

/-- Under it, `r ∈ KatoLam` acts as `ι(φ r)` (`φ = katoFullEquiv`, `ι = katoNAInv`). -/
theorem katoTwToKO_smul (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (r : KatoLam) (x : katoNATH M T ρ hc q) :
    katoTwToKO M q T ρ hc (r • x) = katoNAInv (katoFullEquiv r) • katoTwToKO M q T ρ hc x := by
  apply (katoNAHModAddEquiv M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).injective
  rw [katoTwToKO, katoTwToKO, AddEquiv.apply_symm_apply, katoNAHModAddEquiv_smul,
    AddEquiv.apply_symm_apply, katoNAInv_invol]
  rfl

/-- `𝐇^q(T)` in the diagonal coefficient form. -/
def katoTwE (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
    (x : katoNATH M T ρ hc q) : katoTwDiag M q T ρ hc :=
  ((katoKOHIso M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).toLinearEquiv.trans
    (katoKODDiagEquiv _ _)) (katoTwToKO M q T ρ hc x)

/-- Its inverse. -/
def katoTwEInv (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (z : katoTwDiag M q T ρ hc) : katoNATH M T ρ hc q :=
  katoNAHModAddEquiv M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)
    (((katoKOHIso M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).toLinearEquiv.trans
      (katoKODDiagEquiv _ _)).symm z)

theorem katoTwE_inv (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (z : katoTwDiag M q T ρ hc) :
    katoTwE M q T ρ hc (katoTwEInv M q T ρ hc z) = z := by
  rw [katoTwE, katoTwEInv, katoTwToKO, AddEquiv.symm_apply_apply]
  exact LinearEquiv.apply_symm_apply _ z

theorem katoTwEInv_E (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (x : katoNATH M T ρ hc q) :
    katoTwEInv M q T ρ hc (katoTwE M q T ρ hc x) = x := by
  rw [katoTwE, katoTwEInv, LinearEquiv.symm_apply_apply, katoTwToKO, AddEquiv.apply_symm_apply]

theorem katoTwE_injective (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) : Function.Injective (katoTwE M q T ρ hc) := fun x x' h => by
  rw [← katoTwEInv_E M q T ρ hc x, ← katoTwEInv_E M q T ρ hc x', h]

theorem katoTwE_smul (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (r : KatoLam) (x : katoNATH M T ρ hc q) :
    katoTwE M q T ρ hc (r • x) = katoNAInv (katoFullEquiv r) • katoTwE M q T ρ hc x := by
  rw [katoTwE, katoTwToKO_smul, LinearEquiv.map_smul]
  rfl

/-! ## The twist theorem -/

include hρ in
/-- **`𝐇^q(T, κ · ρ₀)` is `KatoLam`-torsion when `𝐇^q(T, ρ₀)` is.** The map
`𝐇^q(T, ρ₁) → 𝐇^q(T, ρ₀)` read through the diagonal coefficient forms and `Θ` is injective and
semilinear for the ring automorphism `φ⁻¹ ∘ ι ∘ tw ∘ ι ∘ φ` of `KatoLam`. -/
theorem katoTw_isTorsion (h0 : Module.IsTorsion KatoLam (katoNATH M T ρ₀ hc₀ q)) :
    Module.IsTorsion KatoLam (katoNATH M T ρ₁ hc₁ q) := by
  let α : KatoLam ≃+* KatoLam := katoFullEquiv.trans (katoNAInvEquiv.trans
    (katoTwEquiv.trans (katoNAInvEquiv.trans katoFullEquiv.symm)))
  let G : katoNATH M T ρ₁ hc₁ q → katoNATH M T ρ₀ hc₀ q := fun x =>
    katoTwEInv M q T ρ₀ hc₀ (katoTwThetaD M q T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₁ hc₁ x))
  have hsm : ∀ (r : KatoLam) (x : katoNATH M T ρ₁ hc₁ q), G (r • x) = α r • G x := by
    intro r x
    apply katoTwE_injective M q T ρ₀ hc₀
    simp only [G]
    rw [katoTwE_inv, katoTwE_smul, katoTwThetaD_smul, katoTwE_smul, katoTwE_inv]
    congr 1
    simp only [α, RingEquiv.trans_apply, katoNAInvEquiv_apply, RingEquiv.apply_symm_apply,
      katoNAInv_invol]
  have hinj : Function.Injective G := fun x x' h => by
    have h' := congrArg (katoTwE M q T ρ₀ hc₀) h
    simp only [G] at h'
    rw [katoTwE_inv, katoTwE_inv] at h'
    exact katoTwE_injective M q T ρ₁ hc₁ (katoTwThetaD_injective M q T ρ₀ ρ₁ hρ hc₀ hc₁ h')
  have hz : G 0 = 0 := by
    have := hsm 0 0
    rw [smul_zero, map_zero, zero_smul] at this
    exact this
  exact katoTw_isTorsion_of_semilinear α G hinj hz hsm h0

include hρ in
/-- **`KatoH2Torsion` for `T(1)` from `KatoH2Torsion` for `T`.** -/
theorem katoTw_h2Torsion (h0 : KatoH2Torsion (katoNATH M T ρ₀ hc₀)) :
    KatoH2Torsion (katoNATH M T ρ₁ hc₁) :=
  katoTw_isTorsion M 2 T ρ₀ ρ₁ hρ hc₀ hc₁ h0

end ZInQ.Contrib.K16KatoTwist
