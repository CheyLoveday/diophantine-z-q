import ZInQKernel.Contrib.OneProof.GaloisCentralEll
import ZInQKernel.Contrib.OneProof.GaloisDualColimit
import ZInQKernel.Contrib.OneProof.SelmerTwoPowerColimit

/-! # From a level comparison of Selmer groups to `len.s = shaLen` and `fin₂`

Let `T` be the tower `E[2ⁿ](K_S)` over `G_S` with local conditions `LC`, and `E` the curve. A
**level comparison** (`SelmerLevelIso`) is a family of isomorphisms `Φₙ : Sel_n(LC) ≃ Sel_{2ⁿ}(E/ℚ)`
onto the genuine `2ⁿ`-Selmer groups, compatible with the transitions (`selMap` on the left,
`selmerAtMap` on the right). Given one:
* `Sel_{2^∞}(E/ℚ)` is the colimit of the `Sel_n(LC)` (through `Φ`, from
  `exists_selmerAtToTwoPower_eq` and `exists_selmerAtMapIter_eq_zero`), so if it is finite the
  limit `lim_n Sel_n(LC)^∨` is finite of length `log₂ #Sel_{2^∞}(E/ℚ)` (`GSTower.sysSd_finite_flen`);
* at corank zero, `Sel_{2^∞}(E/ℚ) ≅ Ш(E/ℚ)[2^∞]` (`natCard_selmerTwoPower_of_z2Corank_zero`), so the
  length is `log₂ #Ш(E/ℚ)[2^∞]`.
For the constituent `E_ℓ^{(h)}` this is `KummerShaBridge` and `fin₂` from `CorankZero (Ecurve ℓ) h`
(`kummerShaBridge_of_corankZero`, `fin₂_of_corankZero`), given the level comparison for every choice
of invariant maps.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.GaloisPT.ShaBridge CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent WeierstrassCurve TauCeti.ContCohomology

section Generic

variable {D : GSData} {T : GSTower D} (LC : T.LocalConds) (E : WeierstrassCurve ℚ)

/-- **A level comparison** of the Selmer groups of the tower with the genuine `2ⁿ`-Selmer
groups of `E`, compatible with the transitions. -/
structure SelmerLevelIso where
  Φ : ∀ n, GSTower.Sel LC n ≃+ selmerAt E n
  comm : ∀ n (x : GSTower.Sel LC n), Φ (n + 1) (GSTower.selMap LC n x) = selmerAtMap E n (Φ n x)

variable {LC E}

/-- The genuine transitions compose: `E[2ⁿ] ⊆ E[2^{n+j}] ⊆ E[2^{n+j+1}]`. -/
theorem selmerAtMap_selmerAtMapIter (n j : ℕ) (x : selmerAt E n) :
    selmerAtMap E (n + j) (selmerAtMapIter E n j x) = selmerAtMapIter E n (j + 1) x := by
  apply Subtype.ext
  rw [selmerAtMap, coe_selmerAtMapIter, coe_selmerAtMapIter, coe_selmerAtMapIter,
    ← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  rfl

/-- The comparison commutes with the iterated transitions (from one step on). -/
theorem SelmerLevelIso.comm_iter (I : SelmerLevelIso LC E) (n : ℕ) :
    ∀ (j : ℕ) (x : GSTower.Sel LC n), I.Φ (n + (j + 1)) (sIter (GSTower.selMap LC) n (j + 1) x) =
      selmerAtMapIter E n (j + 1) (I.Φ n x)
  | 0, x => I.comm n x
  | j + 1, x => (I.comm (n + (j + 1)) _).trans
      ((congrArg (selmerAtMap E (n + (j + 1))) (I.comm_iter n j x)).trans
        (selmerAtMap_selmerAtMapIter n (j + 1) _))

variable [E.IsElliptic] (h1 : D.FiniteCohGS)
  (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})

omit [E.IsElliptic] in
include h1 in
/-- **The limit of the dual Selmer groups from a level comparison**: if `Sel_{2^∞}(E/ℚ)` is finite,
`lim_n Sel_n(LC)^∨` is finite of length `log₂ #Sel_{2^∞}(E/ℚ)`. -/
theorem SelmerLevelIso.sysSd_finite_flen (I : SelmerLevelIso LC E)
    (hfin : Finite (selmerTwoPower E)) :
    Finite (T.sysSd h1 μfin LC).L ∧
      flen (T.sysSd h1 μfin LC).L = Nat.log 2 (Nat.card (selmerTwoPower E)) := by
  refine GSTower.sysSd_finite_flen T h1 μfin LC
    (fun n => (selmerAtToTwoPower E n).comp (I.Φ n).toAddMonoidHom) (fun n x => ?_)
    (fun c => ?_) (fun n x hx => ?_)
  · change selmerAtToTwoPower E (n + 1) (I.Φ (n + 1) (GSTower.selMap LC n x)) =
      selmerAtToTwoPower E n (I.Φ n x)
    rw [I.comm]
    exact selmerAtToTwoPower_selmerAtMap E n _
  · obtain ⟨n, y, hy⟩ := exists_selmerAtToTwoPower_eq E c
    exact ⟨n, (I.Φ n).symm y, by simp [hy]⟩
  · obtain ⟨j, hj⟩ := exists_selmerAtMapIter_eq_zero E (I.Φ n x) hx
    refine ⟨j + 1, (I.Φ (n + (j + 1))).injective ?_⟩
    rw [I.comm_iter n j x, map_zero, ← selmerAtMap_selmerAtMapIter, hj, map_zero]

include h1 in
/-- **At corank zero**: the limit is finite of length `log₂ #Ш(E/ℚ)[2^∞]`. -/
theorem SelmerLevelIso.sysSd_flen_sha (I : SelmerLevelIso LC E)
    (hcz : Z2Corank (selmerTwoPower E) 0) :
    Finite (T.sysSd h1 μfin LC).L ∧ flen (T.sysSd h1 μfin LC).L =
      Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (sha E) 2)) := by
  obtain ⟨hfin, -, hcard⟩ := natCard_selmerTwoPower_of_z2Corank_zero E hcz
  obtain ⟨h, hl⟩ := I.sysSd_finite_flen h1 μfin hfin
  exact ⟨h, hl.trans (by rw [hcard])⟩

end Generic

section Ell

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]
  (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
  (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
  (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)
  (Iso : ∀ invv invR, SelmerLevelIso (kummerCondsEll hℓ hNp hh U hM ep hLvl invv invR) (ellE ℓ h))

include Iso in
/-- **`KummerShaBridge` from corank zero**, given the level comparison for every choice of
invariant maps. -/
theorem kummerShaBridge_of_corankZero (hcz : CorankZero (Ecurve ℓ) h) :
    KummerShaBridge hℓ hNp hh U hM ep hLvl h1 := fun invv invR => by
  have h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS := h1
  have hcz' : Z2Corank (selmerTwoPower (ellE ℓ h)) 0 := hcz
  exact ((Iso invv invR).sysSd_flen_sha h1' (μS_fin _) hcz').2

include Iso in
/-- **`fin₂` from corank zero**, given the level comparison for every choice of invariant
maps. -/
theorem fin₂_of_corankZero (hcz : CorankZero (Ecurve ℓ) h) :
    ∀ invv invR, Finite ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1 (μS_fin _)
      (kummerCondsEll hℓ hNp hh U hM ep hLvl invv invR)).L := fun invv invR => by
  have h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS := h1
  have hcz' : Z2Corank (selmerTwoPower (ellE ℓ h)) 0 := hcz
  exact ((Iso invv invR).sysSd_flen_sha h1' (μS_fin _) hcz').1

end Ell

end ZInQ.Contrib.GaloisPT
