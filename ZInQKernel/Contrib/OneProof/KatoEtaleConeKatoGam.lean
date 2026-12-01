import ZInQKernel.Contrib.OneProof.KatoEtaleGlueBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsPlus
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsDiag
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoAlg

/-! # The `Γ`-coefficient double limit is the glue's diagonal limit

For the glue's coefficient system `A_k = concA E χ hχ k` (`T/2ᵏ(χ)`), transitions `concτA`:

* `katoCKGam_comm`: the two transitions of the `Γ`-levels `H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))`
  commute; `katoCKGam_diag`: the diagonal step `(k+1, k+1) → (k, k)` is the glue's transition
  `lamTrans` for our sheaves `katoGLX` (the coefficient transitions agree: `τA` on values, then the
  fibre sum along `Γ_{k+1} → Γ_k`).
* `katoCKGamPsi_eq`: on the diagonal level `(k, k)`, `l ∈ Λ` acts as the glue's action of
  `ι (fullProj l)`, where `ι` is `[γ] ↦ [γ⁻¹]` (`katoCKInv`): the glue's `ℤ/2ᵏ[Γ_k]` acts by the
  inverse deck action (`[γ]` is translation by `γ⁻¹`, `katoGLAct_single`), while Kato's `Λ` acts by the
  Galois action (`γ` is translation by `γ`).
* **(F2)** `katoCKGamEquiv q`: `katoKOGamMod ≃ lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`,
  `x ↦ (x_{k,k})_k`, semilinear along `katoCKTwist = ι ∘ fullProj` (`katoCKGamEquiv_smul`);
  `katoCKGamEquivLam q`: the same as a `Λ`-linear equivalence, `Λ` acting on the glue's limit through
  `katoCKTwist` (`katoCKLimModule`). `katoCKGamEquivOne`, `katoCKGamEquivTwo`: the targets
  `(katoGLOurTower M E χ hχ).limHj1`, `.limHj2`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoDCTop katoDCDiscrete

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoCKHqY_additive (M q : ℕ) : (katoK16HqY ℚ M q).Additive :=
  katoK16HqY_additive ℚ M q

section EndHom

variable {C : Type*} [Category C] [Preadditive C] (H : C ⥤ AddCommGrpCat.{0}) [H.Additive] (X : C)

/-- An additive functor as a ring map `End X → End(H X)`. -/
def katoCKEndHom : End X →+* AddMonoid.End (H.obj X) where
  toFun f := (H.map f.asHom).hom
  map_one' := by
    rw [End.one_asHom, CategoryTheory.Functor.map_id]
    rfl
  map_mul' f g := by
    rw [End.mul_asHom, Functor.map_comp]
    rfl
  map_zero' := by
    rw [End.zero_asHom, Functor.map_zero]
    rfl
  map_add' f g := by
    rw [End.add_asHom, Functor.map_add]
    rfl

theorem katoCKEndHom_apply (f : End X) (y : H.obj X) :
    katoCKEndHom H X f y = (H.map f.asHom).hom y :=
  rfl

end EndHom

section Comm

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m)

/-- **The transitions of the `Γ`-levels commute** (naturality of the coefficient projection). -/
theorem katoCKGam_comm (n m : ℕ) (x : katoKOGamLevel M q A (n + 1) (m + 1)) :
    katoKOGamTn M q A n m (katoKOGamTm M q A t (n + 1) m x) =
      katoKOGamTm M q A t n m (katoKOGamTn M q A n (m + 1) x) := by
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam n).app (A m)))).hom
      (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoKOQGam (n + 1)) (katoKOQGam_continuous (n + 1))).map (t m)))).hom x) =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map (t m)))).hom
      (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam n).app (A (m + 1))))).hom x)
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, (katoKOProjGam n).naturality]

end Comm

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)

/-- The `Γ`-levels `H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))` of `A = concA`, as a family of types. -/
abbrev katoCKGamH (n m : ℕ) : Type := katoKOGamLevel M q (concA E χ hχ) n m

/-- The compatible families of `Γ`-levels (the carrier of `katoKOGamMod`). -/
abbrev katoCKGamDbl : AddSubgroup (∀ n m, katoCKGamH M E χ hχ q n m) :=
  katoKODbl (katoKOGamTn M q (concA E χ hχ)) (katoKOGamTm M q (concA E χ hχ) (concτA E χ hχ))

/-- The glue's limit `lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))` for our sheaves `katoGLX`
(`katoGLOurTower`'s `limHj1`, `limHj2` for `q = 1, 2`). -/
abbrev katoCKLim : Submodule cycIwasawaRing
    (∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
      (k16TermJ (katoFullOpen ℚ M) (q : ℤ)) k) :=
  seqLim (lamTrans (k16TermJ (katoFullOpen ℚ M) (q : ℤ)) (katoGL_hc M E χ hχ))

/-- **The diagonal step is the glue's transition**: coefficient map then coefficient projection is
`katoGLTrans` (`τA` on values, then the fibre sum along `Γ_{k+1} → Γ_k`). -/
theorem katoCKGam_diag (k : ℕ) (x : katoKOGamLevel M q (concA E χ hχ) (k + 1) (k + 1)) :
    katoKOGamTn M q (concA E χ hχ) k k (katoKOGamTm M q (concA E χ hχ) (concτA E χ hχ) (k + 1) k x) =
      lamTrans (k16TermJ (katoFullOpen ℚ M) (q : ℤ)) (katoGL_hc M E χ hχ) k x := by
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam k).app (concA E χ hχ k)))).hom
      (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoKOQGam (k + 1)) (katoKOQGam_continuous (k + 1))).map
          (concτA E χ hχ k)))).hom x) =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      (katoGLTrans (concA E χ hχ) (concτA E χ hχ) k))).hom x
  have h : (galCoindTensor (katoKOQGam (k + 1)) (katoKOQGam_continuous (k + 1))).map
      (concτA E χ hχ k) ≫ (katoKOProjGam k).app (concA E χ hχ k) =
        katoGLTrans (concA E χ hχ) (concτA E χ hχ) k := by
    ext f
    funext y
    rfl
  rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, h]

/-- **The `Λ`-action on the diagonal level** `(k, k)` is the glue's action of
`ι (fullProj l)` at level `k`. -/
theorem katoCKGamPsi_eq (k : ℕ) (l : fullIwasawaRing) :
    katoKOGamPsi M q (katoGL_concA_tors E χ hχ) k k l =
      katoCKEndHom (katoK16HqY ℚ M q) (katoGLX M E χ hχ k)
        (katoGLAct M E χ hχ k (katoCKInvLevel k (fullProjLevel k ((l : ∀ n, fullLevel n) k)))) := by
  change (katoKOLevelAct k (katoKOGam_torsion M q (katoGL_concA_tors E χ hχ) k k)
      (katoKOGamG M q (concA E χ hχ) k k)) (katoKOTheta k k l) = _
  rw [katoKOTheta_eq k k k le_rfl le_rfl]
  change ((katoKOLevelAct k (katoKOGam_torsion M q (katoGL_concA_tors E χ hχ) k k)
      (katoKOGamG M q (concA E χ hχ) k k)).comp (katoKORed k k k le_rfl le_rfl))
        ((l : ∀ n, fullLevel n) k) =
    ((katoCKEndHom (katoK16HqY ℚ M q) (katoGLX M E χ hχ k)).comp ((katoGLAct M E χ hχ k).comp
      ((katoCKInvLevel k).comp (fullProjLevel k)))) ((l : ∀ n, fullLevel n) k)
  congr 1
  apply MonoidAlgebra.ringHom_ext
  · intro r
    exact congrArg (fun f => f r) (RingHom.ext_zmod
      (((katoKOLevelAct k (katoKOGam_torsion M q (katoGL_concA_tors E χ hχ) k k)
        (katoKOGamG M q (concA E χ hχ) k k)).comp (katoKORed k k k le_rfl le_rfl)).comp
          MonoidAlgebra.singleOneRingHom)
      (((katoCKEndHom (katoK16HqY ℚ M q) (katoGLX M E χ hχ k)).comp ((katoGLAct M E χ hχ k).comp
        ((katoCKInvLevel k).comp (fullProjLevel k)))).comp MonoidAlgebra.singleOneRingHom))
  · intro u
    have hu : katoKOGroupRed (le_refl k) u = u := by
      apply Units.ext
      change ZMod.castHom _ (ZMod (2 ^ (k + 2))) (u : ZMod (2 ^ (k + 2))) = (u : ZMod (2 ^ (k + 2)))
      rw [ZMod.castHom_apply, ZMod.cast_id]
    refine DFunLike.ext _ _ fun y => ?_
    rw [RingHom.comp_apply, katoKORed_single, map_one, hu, katoKOLevelAct_of, RingHom.comp_apply,
      RingHom.comp_apply, RingHom.comp_apply, fullProjLevel_single, katoCKInvLevel_single,
      katoCKEndHom_apply, katoGLAct_single, inv_inv]
    rfl

/-- `x ↦ (x_{k,k})_k`, from the diagonal limit of the `Γ`-levels to the glue's limit. -/
def katoCKGamDiagToLim :
    dblDiag (katoKODblFunctor (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
      (katoCKGam_comm M q (concτA E χ hχ))) ≃+ katoCKLim M E χ hχ q where
  toFun y := ⟨fun k => y.1 k, (mem_seqLim _).mpr fun k =>
    (katoCKGam_diag M E χ hχ q k (y.1 (k + 1))).symm.trans
      ((katoKODbl_diagStep (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
        (katoCKGam_comm M q (concτA E χ hχ)) k (y.1 (k + 1))).symm.trans
          ((mem_seqLim _).mp y.2 k))⟩
  invFun z := ⟨fun k => z.1 k, (mem_seqLim _).mpr fun k =>
    (katoKODbl_diagStep (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
      (katoCKGam_comm M q (concτA E χ hχ)) k
        (show katoCKGamH M E χ hχ q (k + 1) (k + 1) from z.1 (k + 1))).trans
      ((katoCKGam_diag M E χ hχ q k (z.1 (k + 1))).trans ((mem_seqLim _).mp z.2 k))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **(F2)** `katoKOGamMod ≃ lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`, `x ↦ (x_{k,k})_k`
(additively; semilinear along `katoCKTwist`, `katoCKGamEquiv_smul`). -/
def katoCKGamEquiv :
    katoKOGamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃+ katoCKLim M E χ hχ q :=
  (katoKODDiagEquiv (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
    (katoCKGam_comm M q (concτA E χ hχ))).toAddEquiv.trans (katoCKGamDiagToLim M E χ hχ q)

theorem katoCKGamEquiv_apply (x : katoKOGamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
    (k : ℕ) : (katoCKGamEquiv M E χ hχ q x).1 k =
      (x : katoCKGamDbl M E χ hχ q).1 k k :=
  rfl

/-- On the diagonal limit, `l ∈ Λ` acts as `katoCKTwist l` on the glue's side. -/
theorem katoCKGamDiagToLim_smul (l : fullIwasawaRing)
    (y : dblDiag (katoKODblFunctor (katoKOGam_compat M q (concτA E χ hχ)
      (katoGL_concA_tors E χ hχ)) (katoCKGam_comm M q (concτA E χ hχ)))) :
    katoCKGamDiagToLim M E χ hχ q (l • y) = katoCKTwist l • katoCKGamDiagToLim M E χ hχ q y :=
  Subtype.ext (funext fun k => DFunLike.congr_fun (katoCKGamPsi_eq M E χ hχ q k l) (y.1 k))

/-- **Semilinearity**: `l ∈ Λ` acts as `katoCKTwist l = ι (fullProj l)` on the glue's limit. -/
theorem katoCKGamEquiv_smul (l : fullIwasawaRing)
    (x : katoKOGamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)) :
    katoCKGamEquiv M E χ hχ q (l • x) = katoCKTwist l • katoCKGamEquiv M E χ hχ q x := by
  exact (congrArg (katoCKGamDiagToLim M E χ hχ q)
    ((katoKODDiagEquiv (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
      (katoCKGam_comm M q (concτA E χ hχ))).map_smul l x)).trans
    (katoCKGamDiagToLim_smul M E χ hχ q l
      (katoKODDiagEquiv (katoKOGam_compat M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
        (katoCKGam_comm M q (concτA E χ hχ)) x))

/-- `Λ` acting on the glue's limit through `katoCKTwist = ι ∘ fullProj`. -/
abbrev katoCKLimModule : Module fullIwasawaRing (katoCKLim M E χ hχ q) :=
  Module.compHom (katoCKLim M E χ hχ q) katoCKTwist

attribute [local instance] katoCKLimModule

/-- **(F2), `Λ`-linear form**: `katoKOGamMod ≃ₗ[Λ] lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`,
`Λ` acting on the right through `ι ∘ fullProj`. -/
def katoCKGamEquivLam :
    katoKOGamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃ₗ[fullIwasawaRing]
      katoCKLim M E χ hχ q where
  toAddEquiv := katoCKGamEquiv M E χ hχ q
  map_smul' := katoCKGamEquiv_smul M E χ hχ q

theorem katoCKGamEquivLam_apply
    (x : katoKOGamMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)) :
    katoCKGamEquivLam M E χ hχ q x = katoCKGamEquiv M E χ hχ q x :=
  rfl

/-- **(F2), `q = 1`**: `katoKOGamMod 1 ≃ (katoGLOurTower M E χ hχ).limHj1` (semilinear along
`katoCKTwist`). -/
def katoCKGamEquivOne :
    katoKOGamMod M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃+
      (katoGLOurTower M E χ hχ).limHj1 :=
  katoCKGamEquiv M E χ hχ 1

/-- **(F2), `q = 2`**: `katoKOGamMod 2 ≃ (katoGLOurTower M E χ hχ).limHj2` (semilinear along
`katoCKTwist`). -/
def katoCKGamEquivTwo :
    katoKOGamMod M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃+
      (katoGLOurTower M E χ hχ).limHj2 :=
  katoCKGamEquiv M E χ hχ 2

end ZInQ.Manuscript.RC.KatoSupport
