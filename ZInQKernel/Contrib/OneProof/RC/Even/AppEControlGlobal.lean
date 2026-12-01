import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSixBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff
import ZInQKernel.Contrib.OneProof.KatoEtaleAugSpecialize

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): step 4, the coefficient transport of the specialized classes

The specialization `katoSpecialize` of Kato's natural Iwasawa module lands in
`katoSpLim M (concτA E_ℓ χ_h) = lim_m H¹(U, F̃_m)`, `F̃_m = galoisSheaf (concA E_ℓ χ_h m)` on `U = Spec ℤ[1/(2M)]`.
Sub-lane B's coefficient isomorphism `coeffInflIsoInfl : concA E_ℓ χ_h m ≅ inflation (towerA (k16S M) E^h m)`
(Kato's twisted coefficients are the inflated six-term torsion `E^h[2ᵐ](K_S)`) transports these to the
sheaves `(k16SModuleSheaf M).obj (towerCq (k16S M) E^h m)` of the étale–Galois comparison:

* `coeffHqU` (a definition): the levelwise isomorphism on `H¹(U, ·)`;
* `coeffHqU_trans` (PROVED): compatibility with the transitions;
* `katoSpLimToHqU` (a definition): `katoSpLim M (concτA E_ℓ χ_h) ≃+ lim_m H¹(U, (k16SModuleSheaf M).obj
  (towerCq (k16S M) E^h m))`.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

section Coeff

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)

/-- The limit of `H¹(U, ·)` along a tower of étale sheaves on `U` (a definition). -/
abbrev hqULimGen {F : ℕ → Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}}
    (t : ∀ m, F (m + 1) ⟶ F m) : AddSubgroup (∀ m, (katoK16HqU ℚ M 1).obj (F m)) :=
  invLimSubgroup (fun m => ((katoK16HqU ℚ M 1).map (t m)).hom)

/-- The transitions of `lim_m H¹(U, (k16SModuleSheaf M).obj (towerCq (k16S M) E^h m))` (a definition). -/
def hqUTowerTrans (m : ℕ) :
    (katoK16HqU ℚ M 1).obj ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) (m + 1))) →+
      (katoK16HqU ℚ M 1).obj ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m)) :=
  ((katoK16HqU ℚ M 1).map ((k16SModuleSheaf M).map (towerUCq (k16S M) (ellE ℓ h) m))).hom

/-- The target of the coefficient transport (a definition). -/
abbrev hqUTowerLim : AddSubgroup (∀ m,
    (katoK16HqU ℚ M 1).obj ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m))) :=
  hqULimGen M (F := fun m => (k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m))
    (fun m => (k16SModuleSheaf M).map (towerUCq (k16S M) (ellE ℓ h) m))

/-- **The coefficient transport on `H¹(U, ·)` at level `m`** (a definition). -/
def coeffHqU (m : ℕ) :
    katoSpT M (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) m ≃+
      (katoK16HqU ℚ M 1).obj ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m)) :=
  ((katoK16HqU ℚ M 1).mapIso ((katoKOSheaf M).mapIso
    (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m))).addCommGroupIsoToAddEquiv

/-- **The coefficient transport commutes with the transitions** (PROVED, from sub-lane B's
`coeffInflIsoInfl_trans`). -/
theorem coeffHqU_trans (m : ℕ)
    (y : katoSpT M (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) (m + 1)) :
    coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m
        (katoSpTm M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) m y) =
      hqUTowerTrans ℓ h M m (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 (m + 1) y) := by
  have hsq := coeffInflIsoInfl_trans ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m
  have e1 : (katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
        (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m)) ≫
      (katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
        (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m).hom) =
      (katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
        (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 (m + 1)).hom) ≫
      (katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
        ((k16Infl M).map (towerUCq (k16S M) (ellE ℓ h) m))) :=
    ((katoK16HqU ℚ M 1).map_comp _ _).symm.trans
      ((congrArg (katoK16HqU ℚ M 1).map
        (((katoKOSheaf M).map_comp _ _).symm.trans
          ((congrArg (katoKOSheaf M).map hsq).trans ((katoKOSheaf M).map_comp _ _)))).trans
        ((katoK16HqU ℚ M 1).map_comp _ _))
  exact congrArg (fun f => f.hom y) e1

/-- **The specialized module, transported to the sheaves of the étale–Galois comparison** (a
definition): `katoSpLim M (concτA E_ℓ χ_h) ≃+ lim_m H¹(U, (k16SModuleSheaf M).obj (towerCq (k16S M) E^h m))`. -/
def katoSpLimToHqU :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) ≃+
      ↥(hqUTowerLim ℓ h M) where
  toFun y := ⟨fun m => coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m (y.1 m), fun m =>
    (coeffHqU_trans ℓ h M hM W hW h2 hgood s hs hs0 m (y.1 (m + 1))).symm.trans
      (congrArg (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m) (y.2 m))⟩
  invFun z := ⟨fun m => (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).symm (z.1 m), fun m =>
    (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).injective
      ((coeffHqU_trans ℓ h M hM W hW h2 hgood s hs hs0 m
        ((coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 (m + 1)).symm (z.1 (m + 1)))).trans
        (((congrArg (hqUTowerTrans ℓ h M m)
          ((coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 (m + 1)).apply_symm_apply (z.1 (m + 1)))).trans
          (z.2 m)).trans
          ((coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).apply_symm_apply (z.1 m)).symm))⟩
  left_inv y := Subtype.ext (funext fun m =>
    (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).symm_apply_apply (y.1 m))
  right_inv z := Subtype.ext (funext fun m =>
    (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).apply_symm_apply (z.1 m))
  map_add' y y' := Subtype.ext (funext fun m =>
    (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m).map_add (y.1 m) (y'.1 m))

/-- The levels of `katoSpLimToHqU` (by definition). -/
theorem katoSpLimToHqU_apply
    (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))))
    (m : ℕ) : (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0 y).1 m =
      coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m (y.1 m) :=
  rfl

/-! ## From `H¹(U, ·)` to sheaf `Ext` and to the six-term global module -/

variable (bridge : ∀ F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0},
    (katoK16HqU ℚ M 1).obj F ≃+ Sheaf.H F 1)
  (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
    (x : (katoK16HqU ℚ M 1).obj F), bridge F' (((katoK16HqU ℚ M 1).map f).hom x) =
      Sheaf.H.map f 1 (bridge F x))

/-- The target of `etaleGaloisCqLim` for a tower (a definition). -/
abbrev sheafHLimGen {N : ℕ → DiscreteModCat (GS (k16S M))} (t : ∀ n, N (n + 1) ⟶ N n) :
    AddSubgroup (∀ n, ((k16SModuleSheaf M).obj (N n)).H 1) :=
  invLimSubgroup (sheafHTransition M t 1)

/-- **`lim_m H¹(U, F_m) ≃ lim_m Sheaf.H(F_m) 1`** for the six-term sheaves, from a natural identification of
the derived-functor `H¹` with sheaf `Ext` (a definition). -/
def hqUToSheafH : ↥(hqUTowerLim ℓ h M) ≃+
    ↥(sheafHLimGen M (N := towerCq (k16S M) (ellE ℓ h)) (towerUCq (k16S M) (ellE ℓ h))) where
  toFun z := ⟨fun m => bridge _ (z.1 m), fun m =>
    (hnat ((k16SModuleSheaf M).map (towerUCq (k16S M) (ellE ℓ h) m)) (z.1 (m + 1))).symm.trans
      (congrArg (bridge _) (z.2 m))⟩
  invFun w := ⟨fun m => (bridge _).symm (w.1 m), fun m =>
    (bridge _).injective
      ((hnat ((k16SModuleSheaf M).map (towerUCq (k16S M) (ellE ℓ h) m))
        ((bridge _).symm (w.1 (m + 1)))).trans
        (((congrArg (Sheaf.H.map ((k16SModuleSheaf M).map (towerUCq (k16S M) (ellE ℓ h) m)) 1)
          ((bridge _).apply_symm_apply (w.1 (m + 1)))).trans (w.2 m)).trans
          ((bridge _).apply_symm_apply (w.1 m)).symm))⟩
  left_inv z := Subtype.ext (funext fun m => (bridge _).symm_apply_apply (z.1 m))
  right_inv w := Subtype.ext (funext fun m => (bridge _).apply_symm_apply (w.1 m))
  map_add' z z' := Subtype.ext (funext fun m => (bridge _).map_add (z.1 m) (z'.1 m))

/-- **The global comparison at `S = prime(2M)`** (a definition): the specialized Kato module is the six-term
global module, through the coefficient transport, the identification `H¹(U, ·) = Sheaf.H(·) 1`, the
étale–Galois comparison `etaleGaloisCqLim` (Milne ADT II 2.9 levelwise, `hB`; exactness `hE`), and the
six-term bridge `sixCqLim`. -/
def globalCmpAt (hE : EtaleGaloisExactE M)
    (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
    (invv : ∀ v : placesS (k16S M),
      Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
      ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
    (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS) :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) ≃+
      ((gsTowerS (k16S M) (ellE ℓ h) invv invR).sysH 1 h1).L :=
  (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0).trans
    ((hqUToSheafH ℓ h M bridge hnat).trans
      ((etaleGaloisCqLim M hE (towerUCq (k16S M) (ellE ℓ h))
        (towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood) hB).symm.trans
        (sixCqLim M (ellE ℓ h) invv invR h1).symm))

end Coeff

end ZInQ.Manuscript.RC.Even.ExpStar
