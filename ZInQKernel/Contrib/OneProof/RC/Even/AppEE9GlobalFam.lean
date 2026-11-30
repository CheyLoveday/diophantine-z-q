import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalEngine
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Induced
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohDelta

/-! # E9 global chain, part 4: transport of compatible classes (the family level, KC4a)

A compatible sequence of classes `y k ∈ H¹(Y, j_* katoKOSheaf A_k)` (Y form, `k16TermJ`) is carried to a
compatible sequence in `Ext¹_{G_S}(ℤ, B_k)`:

  `y k ↦ (e9Cmp (f₁ (y k))) ∘ c_k`,

where `f₁ = k16FNat (katoFullOpen ℚ M) 1` (`H¹(Y, j_* F) → H¹(U, F)`), `e9Cmp` is the engine at descents
`D_k` of `A_k`, and `c_k : D_k.N ⟶ B_k` are coefficient maps. Compatibility needs the transitions of `A`
to lift to morphisms of descents (`tD`) and the coefficient maps to commute with the transitions (`hc`).

* `e9Transport`: the levelwise map;
* `e9Transport_natural`: compatibility with morphisms of descents and coefficient squares;
* `e9TransportSeq`: the induced map on compatible sequences;
* `e9ContSeq`, `e9ExtContSeq`: the same sequences in continuous cohomology
  `H¹_cts(G_S, B_k)` of `discModToTopRep`, through the δ-compatible comparison `extContCohEquiv`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness

variable {M : ℕ} [NeZero M]
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)

/-- `f₁ : H¹(Y, j_* F) → H¹(U, F)` at `F = katoKOSheaf A`, landing in the engine's domain. -/
def e9F₁ (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj A) →+ (katoK16HqU ℚ M 1).obj ((katoKOSheaf M).obj A) :=
  ((k16FNat (katoFullOpen ℚ M) 1).app ((katoKOSheaf M).obj A)).hom

theorem e9F₁_natural {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (fA : A ⟶ A')
    (y : (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj A)) :
    e9F₁ A' (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map fA)).hom y) =
      ((katoK16HqU ℚ M 1).map ((katoKOSheaf M).map fA)).hom (e9F₁ A y) := by
  have h := congrArg (fun φ => φ.hom y) ((k16FNat (katoFullOpen ℚ M) 1).naturality
    ((katoKOSheaf M).map fA))
  change (AddCommGrpCat.Hom.hom ((k16TermJ (katoFullOpen ℚ M) 1).map ((katoKOSheaf M).map fA) ≫
      (k16FNat (katoFullOpen ℚ M) 1).app ((katoKOSheaf M).obj A'))) y =
    (AddCommGrpCat.Hom.hom ((k16FNat (katoFullOpen ℚ M) 1).app ((katoKOSheaf M).obj A) ≫
      (k16TermF 1).map ((katoKOSheaf M).map fA))) y
  exact h

/-- **The levelwise transport** `y ↦ e9Cmp (f₁ y) ∘ c`. -/
def e9Transport {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    {B : DiscreteModCat (GS (k16S M))} (c : D.N ⟶ B) :
    (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj A) →+ Ext (trivialZS (GS (k16S M))) B 1 where
  toFun y := (e9Cmp hB D (e9F₁ A y)).comp (Ext.mk₀ c) (add_zero 1)
  map_zero' := by rw [map_zero, map_zero, Ext.zero_comp]
  map_add' y y' := by rw [map_add, map_add, Ext.add_comp]

theorem e9Transport_apply {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    {B : DiscreteModCat (GS (k16S M))} (c : D.N ⟶ B) (y : (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj A)) :
    e9Transport hB D c y = (e9Cmp hB D (e9F₁ A y)).comp (Ext.mk₀ c) (add_zero 1) := rfl

/-- **Naturality of the transport**: along a morphism of descents over `fA` and a square of
coefficient maps. -/
theorem e9Transport_natural {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {D : E9Desc M A}
    {D' : E9Desc M A'} {fA : A ⟶ A'} (f : E9DescHom D D' fA) {B B' : DiscreteModCat (GS (k16S M))}
    (c : D.N ⟶ B) (c' : D'.N ⟶ B') (g : B ⟶ B') (hc : f.fN ≫ c' = c ≫ g)
    (y : (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj A)) :
    e9Transport hB D' c' (((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map fA)).hom y) =
      (e9Transport hB D c y).comp (Ext.mk₀ g) (add_zero 1) := by
  rw [e9Transport_apply, e9Transport_apply, e9F₁_natural, e9Cmp_natural,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hc, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero]

section Seq

variable {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (tA : ∀ k, A (k + 1) ⟶ A k)
  (D : ∀ k, E9Desc M (A k)) (tD : ∀ k, E9DescHom (D (k + 1)) (D k) (tA k))
  {B : ℕ → DiscreteModCat (GS (k16S M))} (tB : ∀ k, B (k + 1) ⟶ B k)
  (c : ∀ k, (D k).N ⟶ B k) (hc : ∀ k, (tD k).fN ≫ c k = c (k + 1) ≫ tB k)

variable (M) in
/-- The compatible sequences of `Y`-classes (transitions induced by `tA`). -/
def e9YSeq : AddSubgroup (∀ k, (katoK16HqY ℚ M 1).obj ((katoKOSheaf M).obj (A k))) where
  carrier := {y | ∀ k, ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map (tA k))).hom (y (k + 1)) = y k}
  zero_mem' k := map_zero _
  add_mem' {a b} ha hb k := by
    change ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map (tA k))).hom (a (k + 1) + b (k + 1)) = _
    rw [map_add, ha k, hb k]
    rfl
  neg_mem' {a} ha k := by
    change ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map (tA k))).hom (-a (k + 1)) = _
    rw [map_neg, ha k]
    rfl

/-- The compatible sequences of `Ext¹_{G_S}(ℤ, B_k)` (transitions `∘ tB`). -/
def e9ExtSeq : AddSubgroup (∀ k, Ext (trivialZS (GS (k16S M))) (B k) 1) where
  carrier := {z | ∀ k, (z (k + 1)).comp (Ext.mk₀ (tB k)) (add_zero 1) = z k}
  zero_mem' k := Ext.zero_comp _ _ _ _ _
  add_mem' {a b} ha hb k := by
    change (a (k + 1) + b (k + 1)).comp (Ext.mk₀ (tB k)) (add_zero 1) = _
    rw [Ext.add_comp, ha k, hb k]
    rfl
  neg_mem' {a} ha k := by
    change (-a (k + 1)).comp (Ext.mk₀ (tB k)) (add_zero 1) = _
    rw [Ext.neg_comp, ha k]
    rfl

/-- **The transport on compatible sequences.** -/
def e9TransportSeq : e9YSeq M tA →+ e9ExtSeq tB where
  toFun y := ⟨fun k => e9Transport hB (D k) (c k) (y.1 k), fun k => by
    rw [← e9Transport_natural hB (tD k) (c (k + 1)) (c k) (tB k) (hc k), y.2 k]⟩
  map_zero' := by
    apply Subtype.ext
    funext k
    exact map_zero _
  map_add' y y' := by
    apply Subtype.ext
    funext k
    exact map_add _ _ _

theorem e9TransportSeq_apply (y : e9YSeq M tA) (k : ℕ) :
    (e9TransportSeq hB tA D tD tB c hc y).1 k = e9Transport hB (D k) (c k) (y.1 k) := rfl

/-- The δ-compatible comparison `extContCohEquiv` in degree `1`, for a discrete `G_S`-module. -/
def e9ExtCont (N : DiscreteModCat (GS (k16S M))) :
    Ext (trivialZS (GS (k16S M))) N 1 ≃+ continuousCohomology 1 ((discModToTopRep (GS (k16S M))).obj N) :=
  letI : HasExt.{1} (DiscMod (GS (k16S M))) := DiscreteModCat.instHasExt (GS (k16S M))
  extContCohEquiv.{1} N 1

omit [NeZero M] in
theorem e9ExtCont_naturality {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N')
    (ξ : Ext (trivialZS (GS (k16S M))) N 1) :
    e9ExtCont N' (ξ.comp (Ext.mk₀ f) (add_zero 1)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M))) ((discModToTopRep (GS (k16S M))).map f) 1
        (e9ExtCont N ξ) :=
  letI : HasExt.{1} (DiscMod (GS (k16S M))) := DiscreteModCat.instHasExt (GS (k16S M))
  extContCohEquiv_naturality.{1} f 1 ξ

/-- Compatible sequences in continuous cohomology `H¹_cts(G_S, B_k)`. -/
def e9ContSeq : AddSubgroup (∀ k, continuousCohomology 1 ((discModToTopRep (GS (k16S M))).obj (B k))) where
  carrier := {z | ∀ k, ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
    ((discModToTopRep (GS (k16S M))).map (tB k)) 1 (z (k + 1)) = z k}
  zero_mem' k := map_zero _
  add_mem' {a b} ha hb k := by
    change ContinuousCohomology.map _ _ 1 (a (k + 1) + b (k + 1)) = _
    rw [map_add, ha k, hb k]
    rfl
  neg_mem' {a} ha k := by
    change ContinuousCohomology.map _ _ 1 (-a (k + 1)) = _
    rw [map_neg, ha k]
    rfl

/-- **Compatible `Ext¹`-sequences are compatible continuous-cohomology sequences**
(`extContCohEquiv`, levelwise). -/
def e9ExtContSeq : e9ExtSeq tB ≃+ e9ContSeq tB where
  toFun z := ⟨fun k => e9ExtCont (B k) (z.1 k), fun k => by
    change ContinuousCohomology.map _ _ 1 (e9ExtCont (B (k + 1)) (z.1 (k + 1))) = e9ExtCont (B k) (z.1 k)
    rw [← e9ExtCont_naturality, z.2 k]⟩
  invFun z := ⟨fun k => (e9ExtCont (B k)).symm (z.1 k), fun k => by
    apply (e9ExtCont (B k)).injective
    change e9ExtCont (B k) (((e9ExtCont (B (k + 1))).symm (z.1 (k + 1))).comp (Ext.mk₀ (tB k)) (add_zero 1)) =
      e9ExtCont (B k) ((e9ExtCont (B k)).symm (z.1 k))
    rw [e9ExtCont_naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, z.2 k]⟩
  left_inv z := by
    apply Subtype.ext
    funext k
    exact (e9ExtCont (B k)).symm_apply_apply _
  right_inv z := by
    apply Subtype.ext
    funext k
    exact (e9ExtCont (B k)).apply_symm_apply _
  map_add' z z' := by
    apply Subtype.ext
    funext k
    exact map_add (e9ExtCont (B k)) _ _

omit [NeZero M] in
theorem e9ExtContSeq_apply (z : e9ExtSeq tB) (k : ℕ) :
    (e9ExtContSeq tB z).1 k = e9ExtCont (B k) (z.1 k) := rfl

end Seq

end ZInQ.Manuscript.RC.Even.AppE
