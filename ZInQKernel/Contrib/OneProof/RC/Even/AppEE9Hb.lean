import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Ha
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Delta
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ExtendDelta
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohDelta

/-! # The comparison with lane (a)'s `extContEquiv`, and the `π` square (`coneB` is the projection)

* `extContNatA G`: lane (a)'s explicit natural comparison `extContCohEquiv` as an `ExtContNat`, and
  `extContNatA_degZero` (its degree-zero part is the invariants identification), so `levQ_coneA_zero`
  applies to it;
* **`coneB_eq_fiberToSource`**: under `extContNatA` and `cochainsZHomologyIso` (on both sides) and
  `posCoindIso`, the six-term connecting map
  `coneB : Ext^q(ℤ, Q(A)) → Ext^{q+1}(ℤ, A)` is the projection `H^{q+1}(C⁺(A)) → H^{q+1}(C(G, A))` of
  the positive complex (no sign). Ingredients: lane (a)'s `extContEquiv_δ`, `extend_δ_comm` and
  `posCoindIso_hom_fiberToSource`.
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

section A

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [HasExt.{0} (DiscMod G)]

/-- Lane (a)'s explicit comparison, as an `ExtContNat`. -/
def extContNatA : ExtContNat G :=
  ⟨fun N r => extContCohEquiv.{0} N r, fun f r ξ => extContCohEquiv_naturality.{0} f r ξ⟩

omit [TotallyDisconnectedSpace G] in
theorem extContNatA_e (N : DiscMod G) (r : ℕ) (ξ : Abelian.Ext.{0} (trivialZDisc G) N r) :
    (extContNatA G).e N r ξ =
      (contHomologyIso ((discModToTopRep G).obj N) r).hom (extContEquiv.{0} r N ξ) := rfl

omit [TotallyDisconnectedSpace G] in
/-- In degree zero, lane (a)'s comparison is the invariants identification. -/
theorem extContNatA_degZero : (extContNatA G).DegZero := by
  intro N ξ
  have h := contH0Val_extContH0AddEquiv.{0} N ξ
  rw [← h]
  rfl

end A

section Square

variable {D : GSData} (T : GSTower D) [CompactSpace D.G] [TotallyDisconnectedSpace D.G]
  [T2Space D.G]

/-- **The `π` square for one module**: `coneB` is the projection of the positive complex. -/
theorem coneB_eq_fiberToSource (A : DiscMod D.G) (q : ℕ) (x : D.H q (D.quotR A)) :
    (cochainsZHomologyIso ((discModToTopRep D.G).obj A) (q + 1)).inv
        ((extContNatA D.G).e A (q + 1) (D.coneB A q (q + 1) rfl x)) =
      fiberToSource (resMapD D.Hreal A) ((q : ℤ) + 1)
        ((posCoindIso D.Hreal A q).hom
          ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) q).inv
            ((extContNatA D.G).e (D.quotR A) q x))) := by
  rw [GSData.coneB_apply, extContNatA_e, extContNatA_e,
    extContEquiv_δ.{0} (D.sesR_shortExact A) q (q + 1) rfl x]
  set y := extContEquiv.{0} q (D.quotR A) x
  have hF := ConcreteCategory.congr_hom (posCoindIso_hom_fiberToSource D.Hreal A (q : ℤ))
    ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) q).inv
      ((contHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) q).hom y))
  simp only [ConcreteCategory.comp_apply] at hF
  rw [hF]
  have kQ : (cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) q).inv
      ((contHomologyIso ((discModToTopRep D.G).obj (D.quotR A)) q).hom y) =
      (HomologicalComplex.extendHomologyIso (contSC (coindSESObj D.Hreal A)).X₃ eN (j := q)
        (j' := (q : ℤ)) rfl).inv y := by
    simp only [cochainsZHomologyIso, Iso.trans_inv, ConcreteCategory.comp_apply]
    erw [Iso.hom_inv_id_apply]
    rfl
  have kA : ∀ w, (cochainsZHomologyIso ((discModToTopRep D.G).obj A) (q + 1)).inv
      ((contHomologyIso ((discModToTopRep D.G).obj A) (q + 1)).hom w) =
      (HomologicalComplex.extendHomologyIso (contSC (coindSESObj D.Hreal A)).X₁ eN (j := q + 1)
        (j' := ((q + 1 : ℕ) : ℤ)) rfl).inv w := by
    intro w
    simp only [cochainsZHomologyIso, Iso.trans_inv, ConcreteCategory.comp_apply]
    erw [Iso.hom_inv_id_apply]
    rfl
  have hE' := ConcreteCategory.congr_hom
    (extend_δ_comm (contSC_shortExact (coindSESObj_shortExact D.Hreal A)) q)
    ((HomologicalComplex.extendHomologyIso (contSC (coindSESObj D.Hreal A)).X₃ eN (j := q)
      (j' := (q : ℤ)) rfl).inv y)
  simp only [ConcreteCategory.comp_apply] at hE'
  erw [Iso.inv_hom_id_apply] at hE'
  erw [kQ, kA, ← hE', Iso.hom_inv_id_apply]
  rfl

/-- `Ext^r(ℤ, T.A n) ≃+ H^r` of the `ℤ`-indexed cochains (lane (a)'s comparison). -/
def levH (r n : ℕ) :
    D.H r (T.A n) ≃+ (cochainsZ ((discModToTopRep D.G).obj (T.A n))).homology (r : ℤ) :=
  ((extContNatA D.G).e (T.A n) r).trans
    (cochainsZHomologyIso ((discModToTopRep D.G).obj (T.A n)) r).symm.toLinearEquiv.toAddEquiv

/-- **The `π` square, levelwise**: `levH (coneB x) = fiberToSource (levQ x)`. -/
theorem levQ_coneB (q n : ℕ) (x : D.H q (D.quotR (T.A n))) :
    levH T (q + 1) n (D.coneB (T.A n) q (q + 1) rfl x) =
      fiberToSource (resMapD D.Hreal (T.A n)) ((q : ℤ) + 1) (levQ T (extContNatA D.G) q n x) :=
  coneB_eq_fiberToSource (T.A n) q x

end Square

end ZInQ.Manuscript.RC.Even.AppE
