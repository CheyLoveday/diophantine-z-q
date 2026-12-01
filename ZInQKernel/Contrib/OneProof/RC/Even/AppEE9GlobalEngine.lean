import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalCoeff

/-! # E9 global chain, part 2: the engine

For a descent `D : E9Desc M A` (a discrete `G_S`-module `N` of `2`-power order with `res^* N ≅ A`),
the canonical étale–Galois map `etaleGaloisCq` (bijective in degree `q` by `hB`: C2's
`etaleGaloisCqBij_one` / `etaleGaloisCqBij_two`), the sheaf identification `D.sheafIso` and the
identification `katoK16HqU_equiv_sheafH` of the K16 sequence's `H^q(U, ·)` with sheaf cohomology give

  `e9Cmp hB D : H^q(U, katoKOSheaf A) ≃+ Ext^q_{G_S}(ℤ, N)`,

natural in morphisms of descents (`e9Cmp_natural`). `e9Cmp₁ hFin hP1` and `e9Cmp₂ hFin hP1 hP2` are
the instances in degrees `1` and `2`, from ADT II 2.13(a) and the printed instances of ADT II 2.9.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed

variable {M : ℕ} [NeZero M] {q : ℕ}

section SheafH

variable {X : AlgebraicGeometry.Scheme.{0}}

/-- Sheaf cohomology of an isomorphism of sheaves, as an additive equivalence. -/
def e9SheafHEquiv {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}} (i : F ≅ G) (q : ℕ) :
    Sheaf.H F q ≃+ Sheaf.H G q where
  toFun := Sheaf.H.map i.hom q
  invFun := Sheaf.H.map i.inv q
  left_inv x := by
    rw [← Sheaf.H.map_comp_apply, i.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by
    rw [← Sheaf.H.map_comp_apply, i.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' x y := map_add _ x y

theorem e9SheafHEquiv_apply {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}} (i : F ≅ G)
    (q : ℕ) (x : Sheaf.H F q) : e9SheafHEquiv i q x = Sheaf.H.map i.hom q x := rfl

end SheafH

variable (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N q)

/-- The canonical map `Ext^q(ℤ, N) → H^q(U, F_N)` of a descent, as an additive equivalence. -/
def e9CqEquiv {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A) :
    Ext (trivialZS (GS (k16S M))) D.N q ≃+ Sheaf.H ((k16SModuleSheaf M).obj D.N) q :=
  AddEquiv.ofBijective (etaleGaloisCq M (etaleGaloisExactE M) D.N q) (hB D.N D.fin)

theorem e9CqEquiv_apply {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    (e : Ext (trivialZS (GS (k16S M))) D.N q) :
    e9CqEquiv hB D e = etaleGaloisCq M (etaleGaloisExactE M) D.N q e := rfl

/-- **The engine**: `H^q(U, katoKOSheaf A) ≃+ Ext^q_{G_S}(ℤ, N)` for a descent `D` of `A`. -/
def e9Cmp {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A) :
    (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj A) ≃+ Ext (trivialZS (GS (k16S M))) D.N q :=
  (katoK16HqU_equiv_sheafH M q _).trans ((e9SheafHEquiv D.sheafIso.symm q).trans
    (e9CqEquiv hB D).symm)

theorem e9CqEquiv_e9Cmp {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    (x : (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj A)) :
    e9CqEquiv hB D (e9Cmp hB D x) =
      Sheaf.H.map D.sheafIso.inv q (katoK16HqU_equiv_sheafH M q _ x) := by
  change e9CqEquiv hB D ((e9CqEquiv hB D).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- **Naturality of the engine** in morphisms of descents. -/
theorem e9Cmp_natural {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {D : E9Desc M A}
    {D' : E9Desc M A'} {fA : A ⟶ A'} (f : E9DescHom D D' fA)
    (x : (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj A)) :
    e9Cmp hB D' (((katoK16HqU ℚ M q).map ((katoKOSheaf M).map fA)).hom x) =
      (e9Cmp hB D x).comp (Ext.mk₀ f.fN) (add_zero q) := by
  apply (e9CqEquiv hB D').injective
  rw [e9CqEquiv_e9Cmp, e9CqEquiv_apply, etaleGaloisCq_natural, ← e9CqEquiv_apply hB D,
    e9CqEquiv_e9Cmp, katoK16HqU_equiv_sheafH_natural, ← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_comp_apply, f.sheafIso_inv_naturality]

/-- `e9Cmp` along the identity morphism of a descent. -/
theorem e9Cmp_id {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    (x : (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj A)) :
    (e9Cmp hB D x).comp (Ext.mk₀ (𝟙 D.N)) (add_zero q) = e9Cmp hB D x := by
  rw [Ext.comp_mk₀_id]

end ZInQ.Manuscript.RC.Even.AppE
