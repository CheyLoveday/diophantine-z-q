import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCofinal

/-! # Kato's global objects as diagonal limits

* `katoKODblFunctor h hc`: for levels `H(n, m)` with transitions `tn`, `tm` commuting with each
  other (`hc`) and with a `Λ`-action (`h : KatoKOCompat tn tm ψ`), the inverse system
  `(ℕ × ℕ)ᵒᵖ ⥤ ModuleCat Λ`, `(n, m) ↦ H(n, m)`; its one-step maps are `tn` and `tm`
  (`katoKODbl_fstStep`, `katoKODbl_innerStep`, `katoKODbl_diagStep`).
* `katoKODOuterEquiv`: the flat double limit `katoKODblMod h` is the nested limit
  `dblOuter = lim_n lim_m`; `katoKODDiagEquiv`: it is the diagonal limit `lim_k H(k, k)`,
  `x ↦ (x_{k,k})_k` (`katoKODDiagEquiv_apply`).
* `katoKOD_ours_comm`, `katoKOD_kato_comm`: the two transitions commute, on our levels and on
  Kato's levels.
* `katoKODHDiag`: Kato's object `katoKOHMod` is `lim_k H^q(Y, j_* galoisSheaf(A_k ⊗ ℤ[G_k]))`;
  `katoKODHDiagKato`: it is `lim_k H^q(Y_k, j_{k*} π_k^{-1} F̃_k)`; `katoKODHDiagLim`: the same
  as a categorical limit.
* `katoKODSeqLimIso`: `seqLim p` is the categorical limit of `seqFunctor p`.
* `katoKODKatoIdxLimitIso`: re-indexing a tower by Kato's numbering (our `K_n = ℚ(ζ_{2^{n+2}})`
  is Kato's `n + 2`) does not change its limit; `katoKODHKatoIdx`: Kato's object is the limit
  over Kato's tower indices `k` of `lim_m H^q(Y, j_* galoisSheaf(A_m ⊗ ℤ[G_{k-2}]))`. -/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

section Generic

variable {H : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H n m)]
  {tn : ∀ n m, H (n + 1) m →+ H n m} {tm : ∀ n m, H n (m + 1) →+ H n m}
  {Λ : Type v} [Ring Λ] {ψ : ∀ n m, Λ →+* AddMonoid.End (H n m)}

variable (ψ) in
/-- The level `H(n, m)` as a `Λ`-module, through `ψ`. -/
abbrev katoKODLevelModule (n m : ℕ) : Module Λ (H n m) where
  smul l x := ψ n m l x
  one_smul x := by
    change ψ n m 1 x = x
    rw [map_one]
    rfl
  mul_smul l l' x := by
    change ψ n m (l * l') x = ψ n m l (ψ n m l' x)
    rw [map_mul]
    rfl
  smul_zero l := map_zero (ψ n m l)
  smul_add l x y := map_add (ψ n m l) x y
  add_smul l l' x := by
    change ψ n m (l + l') x = ψ n m l x + ψ n m l' x
    rw [map_add]
    rfl
  zero_smul x := by
    change ψ n m 0 x = 0
    rw [map_zero]
    rfl

variable (ψ) in
/-- The level `H(n, m)` as an object of `ModuleCat Λ`. -/
def katoKODLevel (n m : ℕ) : ModuleCat.{u} Λ :=
  @ModuleCat.of Λ _ (H n m) _ (katoKODLevelModule ψ n m)

/-- The tower transition as a `Λ`-linear map. -/
def katoKODTnLin (h : KatoKOCompat tn tm ψ) (n m : ℕ) :
    katoKODLevel ψ (n + 1) m →ₗ[Λ] katoKODLevel ψ n m where
  toFun x := tn n m x
  map_add' x y := map_add (tn n m) x y
  map_smul' l x := h.1 n m l x

/-- The coefficient transition as a `Λ`-linear map. -/
def katoKODTmLin (h : KatoKOCompat tn tm ψ) (n m : ℕ) :
    katoKODLevel ψ n (m + 1) →ₗ[Λ] katoKODLevel ψ n m where
  toFun x := tm n m x
  map_add' x y := map_add (tm n m) x y
  map_smul' l x := h.2 n m l x

theorem katoKODTnLin_apply (h : KatoKOCompat tn tm ψ) (n m : ℕ)
    (x : katoKODLevel ψ (n + 1) m) : katoKODTnLin h n m x = tn n m x :=
  rfl

theorem katoKODTmLin_apply (h : KatoKOCompat tn tm ψ) (n m : ℕ)
    (x : katoKODLevel ψ n (m + 1)) : katoKODTmLin h n m x = tm n m x :=
  rfl

/-- The tower transition as a morphism of `ModuleCat Λ`. -/
def katoKODTnHom (h : KatoKOCompat tn tm ψ) (n m : ℕ) :
    katoKODLevel ψ (n + 1) m ⟶ katoKODLevel ψ n m :=
  ModuleCat.ofHom (X := katoKODLevel ψ (n + 1) m) (Y := katoKODLevel ψ n m) (katoKODTnLin h n m)

/-- The coefficient transition as a morphism of `ModuleCat Λ`. -/
def katoKODTmHom (h : KatoKOCompat tn tm ψ) (n m : ℕ) :
    katoKODLevel ψ n (m + 1) ⟶ katoKODLevel ψ n m :=
  ModuleCat.ofHom (X := katoKODLevel ψ n (m + 1)) (Y := katoKODLevel ψ n m) (katoKODTmLin h n m)

/-- The inner system `m ↦ H(n, m)`. -/
def katoKODInner (h : KatoKOCompat tn tm ψ) (n : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{u} Λ :=
  Functor.ofOpSequence (X := fun m => katoKODLevel ψ n m)
    fun m => katoKODTmHom h n m

theorem katoKODInner_map_succ (h : KatoKOCompat tn tm ψ) (n m : ℕ) :
    (katoKODInner h n).map (homOfLE (Nat.le_add_right m 1)).op = katoKODTmHom h n m :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- The tower transitions as a morphism of inner systems (uses the commutation `hc`). -/
def katoKODStep (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (n : ℕ) :
    katoKODInner h (n + 1) ⟶ katoKODInner h n :=
  NatTrans.ofOpSequence (F := katoKODInner h (n + 1)) (G := katoKODInner h n)
    (fun m => katoKODTnHom h n m) (fun m => by
      rw [katoKODInner_map_succ, katoKODInner_map_succ]
      ext x
      exact hc n m x)

/-- The system `n ↦ (m ↦ H(n, m))`. -/
def katoKODOuterSys (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) :
    ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ ModuleCat.{u} Λ :=
  Functor.ofOpSequence (X := katoKODInner h) (katoKODStep h hc)

theorem katoKODOuterSys_map_succ (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (n : ℕ) :
    (katoKODOuterSys h hc).map (homOfLE (Nat.le_add_right n 1)).op = katoKODStep h hc n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- **The double inverse system** `(ℕ × ℕ)ᵒᵖ ⥤ ModuleCat Λ`, `(n, m) ↦ H(n, m)`, with the
composites of the transitions. -/
def katoKODblFunctor (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) :
    (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{u} Λ :=
  (prodOpEquiv (C := ℕ) (D := ℕ)).functor ⋙ Functor.uncurry.obj (katoKODOuterSys h hc)

theorem katoKODblFunctor_obj (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (n m : ℕ) :
    (katoKODblFunctor h hc).obj (op (n, m)) = katoKODLevel ψ n m :=
  rfl

/-- The coefficient step of the double system is `tm`. -/
theorem katoKODbl_innerStep (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (n b : ℕ)
    (x : katoKODLevel ψ n (b + 1)) :
    dblInnerStep (katoKODblFunctor h hc) n b x = tm n b x := by
  have e : (homOfLE (Prod.le_def.mp (dbl_le_succ_snd n b)).1).op = 𝟙 (op n) :=
    Subsingleton.elim _ _
  change ((((katoKODOuterSys h hc).map (homOfLE (Prod.le_def.mp (dbl_le_succ_snd n b)).1).op).app
      (op (b + 1)) ≫ (katoKODInner h n).map
        (homOfLE (Nat.le_add_right b 1)).op).hom x) = tm n b x
  rw [e, CategoryTheory.Functor.map_id, NatTrans.id_app, katoKODInner_map_succ]
  rfl

/-- The tower step of the double system is `tn`. -/
theorem katoKODbl_fstStep (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (n b : ℕ)
    (x : katoKODLevel ψ (n + 1) b) :
    dblFstStep (katoKODblFunctor h hc) n b x = tn n b x := by
  have e : (homOfLE (Prod.le_def.mp (dbl_le_succ_fst n b)).2).op = 𝟙 (op b) :=
    Subsingleton.elim _ _
  change ((((katoKODOuterSys h hc).map (homOfLE (Nat.le_add_right n 1)).op).app (op b) ≫
      (katoKODInner h n).map (homOfLE (Prod.le_def.mp (dbl_le_succ_fst n b)).2).op).hom x) =
    tn n b x
  rw [e, CategoryTheory.Functor.map_id, katoKODOuterSys_map_succ]
  rfl

/-- The diagonal step of the double system is `tm` followed by `tn`. -/
theorem katoKODbl_diagStep (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (k : ℕ)
    (x : katoKODLevel ψ (k + 1) (k + 1)) :
    dblDiagStep (katoKODblFunctor h hc) k x = tn k k (tm (k + 1) k x) :=
  (dblDiagStep_eq _ k x).trans ((katoKODbl_fstStep h hc k k _).trans
    (congrArg (tn k k) (katoKODbl_innerStep h hc (k + 1) k x)))

/-- A flat compatible family, read as an element of `lim_n lim_m`. -/
def katoKODToOuter (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (x : katoKODbl tn tm) :
    dblOuter (katoKODblFunctor h hc) :=
  ⟨fun n => ⟨fun b => x.1 n b, (mem_seqLim _).mpr fun b =>
      (katoKODbl_innerStep h hc n b (x.1 n (b + 1))).trans ((mem_katoKODbl tn tm).mp x.2 n b).2⟩,
    (mem_seqLim _).mpr fun n => Subtype.ext (funext fun b =>
      (katoKODbl_fstStep h hc n b (x.1 (n + 1) b)).trans ((mem_katoKODbl tn tm).mp x.2 n b).1)⟩

/-- An element of `lim_n lim_m`, read as a flat compatible family. -/
def katoKODOfOuter (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x))
    (y : dblOuter (katoKODblFunctor h hc)) : katoKODbl tn tm :=
  ⟨fun n b => (y.1 n).1 b, (mem_katoKODbl tn tm).mpr fun n b =>
    ⟨(katoKODbl_fstStep h hc n b ((y.1 (n + 1)).1 b)).symm.trans
        (congrArg (fun z : dblInner (katoKODblFunctor h hc) n => z.1 b) ((mem_seqLim _).mp y.2 n)),
      (katoKODbl_innerStep h hc n b ((y.1 n).1 (b + 1))).symm.trans
        ((mem_seqLim _).mp (y.1 n).2 b)⟩⟩

/-- **Flat compatible families = nested limit**: `katoKODblMod h ≃ lim_n lim_m H(n, m)`. -/
def katoKODOuterEquiv (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) :
    katoKODblMod h ≃ₗ[Λ] dblOuter (katoKODblFunctor h hc) where
  toFun x := katoKODToOuter h hc x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := katoKODOfOuter h hc y
  left_inv _ := rfl
  right_inv _ := rfl

theorem katoKODOuterEquiv_apply (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (x : katoKODblMod h)
    (n b : ℕ) :
    ((katoKODOuterEquiv h hc x).1 n).1 b = (x : katoKODbl tn tm).1 n b :=
  rfl

/-- **Flat compatible families = diagonal limit**: `katoKODblMod h ≃ lim_k H(k, k)`,
`x ↦ (x_{k,k})_k`. -/
def katoKODDiagEquiv (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) :
    katoKODblMod h ≃ₗ[Λ] dblDiag (katoKODblFunctor h hc) :=
  (katoKODOuterEquiv h hc).trans (dblOuterEquivDiag (katoKODblFunctor h hc))

theorem katoKODDiagEquiv_apply (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x)) (x : katoKODblMod h)
    (k : ℕ) : (katoKODDiagEquiv h hc x).1 k = (x : katoKODbl tn tm).1 k k :=
  rfl

theorem katoKODDiagEquiv_symm_apply (h : KatoKOCompat tn tm ψ)
    (hc : ∀ n m x, tn n m (tm (n + 1) m x) = tm n m (tn n (m + 1) x))
    (y : dblDiag (katoKODblFunctor h hc)) (n b : ℕ) :
    ((katoKODDiagEquiv h hc).symm y : katoKODbl tn tm).1 n b =
      dblMap (katoKODblFunctor h hc) (dbl_le_diag n b) (y.1 (n + b)) :=
  rfl

end Generic

section Objects

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m)

/-- **Our transitions commute** (naturality of the coefficient projection `katoKOBProj`). -/
theorem katoKOD_ours_comm (n m : ℕ) (x : katoKOOursLevel M q A (n + 1) (m + 1)) :
    katoKOOursTn M q A n m (katoKOOursTm M q A t (n + 1) m x) =
      katoKOOursTm M q A t n m (katoKOOursTn M q A n (m + 1) x) := by
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app (A m)))).hom
      (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))).map (t m)))).hom x) =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (t m)))).hom
      (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app (A (m + 1))))).hom x)
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, (katoKOBProj n).naturality]

variable (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

include hA in
/-- **Kato's transitions commute** (transport through the level isomorphisms `katoKOE`). -/
theorem katoKOD_kato_comm (n m : ℕ) (x : katoKOLevel M q A (n + 1) (m + 1)) :
    katoKOTn M q A n m (katoKOTm M q A t (n + 1) m x) =
      katoKOTm M q A t n m (katoKOTn M q A n (m + 1) x) := by
  have he := katoKOE_isHom M q t hA
  have h1 : ∀ n m y, katoKOE M q A n m (katoKOTn M q A n m y) =
      katoKOOursTn M q A n m (katoKOE M q A (n + 1) m y) := fun n m y => (he.fst n m y).symm
  have h2 : ∀ n m y, katoKOE M q A n m (katoKOTm M q A t n m y) =
      katoKOOursTm M q A t n m (katoKOE M q A n (m + 1) y) := fun n m y => (he.snd n m y).symm
  apply (katoKOE M q A n m).injective
  rw [h1, h2, h2, h1, katoKOD_ours_comm]

/-- Our double system `(n, m) ↦ H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))` over `Λ`. -/
abbrev katoKODOursFunctor : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{0} fullIwasawaRing :=
  katoKODblFunctor (katoKOOurs_compat M q t hA) (katoKOD_ours_comm M q t)

/-- Kato's double system `(n, m) ↦ H^q(Y_n, j_{n*} π_n^{-1} F̃_m)` over `Λ`. -/
abbrev katoKODKatoFunctor : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{0} fullIwasawaRing :=
  katoKODblFunctor (katoKOKato_compat M q t hA) (katoKOD_kato_comm M q t hA)

/-- **Kato's object is a diagonal limit of our levels**:
`katoKOHMod ≃ lim_k H^q(Y, j_* galoisSheaf (A_k ⊗ ℤ[G_k]))`, as `Λ`-modules. -/
def katoKODHDiag :
    katoKOHMod M q t hA ≃ₗ[fullIwasawaRing] dblDiag (katoKODOursFunctor M q t hA) :=
  (katoKOHIso M q t hA).toLinearEquiv.trans (katoKODDiagEquiv _ _)

theorem katoKODHDiag_apply (x : katoKOHMod M q t hA) (k : ℕ) :
    (katoKODHDiag M q t hA x).1 k =
      (katoKOPsiIso M q k (A k)).hom ((x : katoKOH M q A t).1 k k) :=
  rfl

/-- **Kato's object is a diagonal limit of Kato's levels**:
`katoKOHMod ≃ lim_k H^q(Y_k, j_{k*} π_k^{-1} F̃_k)`, as `Λ`-modules. -/
def katoKODHDiagKato :
    katoKOHMod M q t hA ≃ₗ[fullIwasawaRing] dblDiag (katoKODKatoFunctor M q t hA) :=
  katoKODDiagEquiv _ _

theorem katoKODHDiagKato_apply (x : katoKOHMod M q t hA) (k : ℕ) :
    (katoKODHDiagKato M q t hA x).1 k = (x : katoKOH M q A t).1 k k :=
  rfl

/-- Our coefficient form is a diagonal limit of our levels. -/
def katoKODOursDiag :
    katoKOOursMod M q t hA ≃ₗ[fullIwasawaRing] dblDiag (katoKODOursFunctor M q t hA) :=
  katoKODDiagEquiv _ _

theorem katoKODOursDiag_apply (x : katoKOOursMod M q t hA) (k : ℕ) :
    (katoKODOursDiag M q t hA x).1 k = (x : katoKOOurs M q A t).1 k k :=
  rfl

end Objects

section SeqLimit

variable {R : Type u} [Ring R] {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  (p : ∀ n, B (n + 1) →ₗ[R] B n)

theorem katoKOD_seqTr_of_mem {x : ∀ n, B n} (hx : x ∈ seqLim p) {n m : ℕ} (h : n ≤ m) :
    seqTr p h (x m) = x n := by
  induction m, h using Nat.le_induction with
  | base => exact seqTr_self p _ _
  | succ m hnm ih =>
    rw [← seqTr_comp p hnm (Nat.le_succ m), seqTr_succ, (mem_seqLim p).mp hx m, ih]

/-- The cone of `seqFunctor p` with vertex `seqLim p` (the projections). -/
def katoKODSeqCone : Cone (seqFunctor p) where
  pt := ModuleCat.of R (seqLim p)
  π :=
    { app := fun n => ModuleCat.ofHom (X := seqLim p) (Y := B n.unop)
        ((LinearMap.proj n.unop).comp (seqLim p).subtype)
      naturality := fun n m f => by
        ext x
        change x.1 m.unop = seqTr p (leOfHom f.unop) (x.1 n.unop)
        exact (katoKOD_seqTr_of_mem p x.2 _).symm }

/-- **`seqLim p` is the limit of `seqFunctor p`.** -/
def katoKODSeqConeIsLimit : IsLimit (katoKODSeqCone p) where
  lift s := ModuleCat.ofHom (X := s.pt) (Y := seqLim p)
    { toFun := fun y => ⟨fun n => (s.π.app (op n)).hom y, (mem_seqLim p).mpr fun n => by
        have hw := congrArg (fun f => f.hom y) (s.w (homOfLE (Nat.le_add_right n 1)).op)
        exact (seqTr_succ p (Nat.le_add_right n 1) _).symm.trans hw⟩
      map_add' := fun y z => Subtype.ext (funext fun n => map_add (s.π.app (op n)).hom y z)
      map_smul' := fun r y => Subtype.ext (funext fun n => map_smul (s.π.app (op n)).hom r y) }
  fac s j := by
    ext y
    rfl
  uniq s g hg := by
    ext y
    apply Subtype.ext
    funext n
    exact congrArg (fun f => f.hom y) (hg (op n))

/-- `lim (seqFunctor p) ≅ seqLim p`. -/
def katoKODSeqLimIso [HasLimit (seqFunctor p)] :
    limit (seqFunctor p) ≅ ModuleCat.of R (seqLim p) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (katoKODSeqConeIsLimit p)

end SeqLimit

section Shift

variable {C : Type w} [Category.{v} C]

theorem katoKODTrunc_monotone : Monotone (fun k : ℕ => k - 2) :=
  fun _ _ h => Nat.sub_le_sub_right h 2

/-- **Kato's indexing** of a tower `G` in our indexing: Kato's level `k` is our level `k - 2`
(`K_n = ℚ(ζ_{2^{n+2}})` is Kato's `n + 2`; the levels `k < 2` are truncated to our level `0`). -/
def katoKODKatoIdx (G : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C :=
  katoKODTrunc_monotone.functor.op ⋙ G

theorem katoKODKatoIdx_obj (G : ℕᵒᵖ ⥤ C) (k : ℕ) :
    (katoKODKatoIdx G).obj (op k) = G.obj (op (k - 2)) :=
  rfl

/-- Shifting Kato's indexing by `2` gives back our indexing. -/
theorem katoKODKatoIdx_shift (G : ℕᵒᵖ ⥤ C) :
    (katoKFShift_monotone 2).functor.op ⋙ katoKODKatoIdx G = G :=
  rfl

/-- **Re-indexing by Kato's numbering does not change the limit**: the limit over Kato's
indices `k ↦ G (k - 2)` is the limit over ours (via `katoKFShiftLimitIso`). -/
def katoKODKatoIdxLimitIso (G : ℕᵒᵖ ⥤ C) [HasLimit G] [HasLimit (katoKODKatoIdx G)] :
    limit G ≅ limit (katoKODKatoIdx G) :=
  katoKFShiftLimitIso (katoKODKatoIdx G) 2

/-- The outer system `n ↦ lim_m 𝒜(n, m)` of a double system. -/
def katoKODOuterFunctor {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R) :
    ℕᵒᵖ ⥤ ModuleCat.{v} R :=
  seqFunctor (A := fun n => dblInner 𝒜 n) (dblOuterStep 𝒜)

/-- **Kato's indexing for the outer system** `n ↦ lim_m 𝒜(n, m)`: the limit over Kato's indices
is the limit over ours. -/
def katoKODOuterKatoIdxIso {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R) :
    limit (katoKODOuterFunctor 𝒜) ≅ limit (katoKODKatoIdx (katoKODOuterFunctor 𝒜)) :=
  katoKODKatoIdxLimitIso (katoKODOuterFunctor 𝒜)

/-- `lim_n lim_m 𝒜(n, m)` is the limit of the outer system over Kato's indices. -/
def katoKODOuterLimKatoIdx {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R) :
    ModuleCat.of R (dblOuter 𝒜) ≅ limit (katoKODKatoIdx (katoKODOuterFunctor 𝒜)) :=
  (katoKODSeqLimIso (B := fun n => dblInner 𝒜 n) (dblOuterStep 𝒜)).symm ≪≫
    katoKODOuterKatoIdxIso 𝒜

/-- The diagonal system `k ↦ 𝒜(k, k)` of a double system. -/
def katoKODDiagFunctor {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R) :
    ℕᵒᵖ ⥤ ModuleCat.{v} R :=
  seqFunctor (A := fun k => 𝒜.obj (op (k, k))) (dblDiagStep 𝒜)

/-- `lim_k 𝒜(k, k)` is the limit of the diagonal system. -/
def katoKODDiagLimIso {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R) :
    ModuleCat.of R (dblDiag 𝒜) ≅ limit (katoKODDiagFunctor 𝒜) :=
  (katoKODSeqLimIso (B := fun k => 𝒜.obj (op (k, k))) (dblDiagStep 𝒜)).symm

end Shift

section KatoIdx

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- Kato's object as the nested limit `lim_n lim_m` of our levels. -/
def katoKODHOuter :
    katoKOHMod M q t hA ≃ₗ[fullIwasawaRing] dblOuter (katoKODOursFunctor M q t hA) :=
  (katoKOHIso M q t hA).toLinearEquiv.trans
    (katoKODOuterEquiv (katoKOOurs_compat M q t hA) (katoKOD_ours_comm M q t))

theorem katoKODHOuter_apply (x : katoKOHMod M q t hA) (n m : ℕ) :
    ((katoKODHOuter M q t hA x).1 n).1 m =
      (katoKOPsiIso M q n (A m)).hom ((x : katoKOH M q A t).1 n m) :=
  rfl

/-- **Kato's object as a limit**: `katoKOHMod ≅ lim_k H^q(Y, j_* galoisSheaf (A_k ⊗ ℤ[G_k]))`,
the categorical limit of the diagonal system. -/
def katoKODHDiagLim :
    katoKOHMod M q t hA ≅ limit (katoKODDiagFunctor (katoKODOursFunctor M q t hA)) :=
  (katoKODHDiag M q t hA).toModuleIso ≪≫ katoKODDiagLimIso (katoKODOursFunctor M q t hA)

/-- **Kato's object in Kato's numbering**: `katoKOHMod` is the limit over Kato's tower indices
`k` of `lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_{k-2}]))`. -/
def katoKODHKatoIdx :
    katoKOHMod M q t hA ≅
      limit (katoKODKatoIdx (katoKODOuterFunctor (katoKODOursFunctor M q t hA))) :=
  (katoKODHOuter M q t hA).toModuleIso ≪≫ katoKODOuterLimKatoIdx (katoKODOursFunctor M q t hA)

end KatoIdx

end ZInQ.Manuscript.RC.KatoSupport
