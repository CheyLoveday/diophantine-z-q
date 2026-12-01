import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModel

/-!
# `CentralPosModelExists`: specialization to degrees one and two, and the Smith model

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426), (E.4a)
(tex 7572–7589) and tex 7777. Continuation of `CentralModel.lean`:

* `dCZ_one_succ`, … — the differentials of the central positive complexes over `ℤ/2^{n+1}`
  and over `ℤ` agree in degrees `0 → 1 → 2 → 3` (`posCx_d_zero/one/two`);
* `posH_one_equiv`, `posH_two_equiv` — `PosH 1 ≅ H¹(F)`, `PosH 2 ≅ H²(F)` for the limit model;
* `centralPos_limitModel` — **item (3)**: one finite free `ℤ₂`-complex `F` (ranks in `[0, 3]`)
  with `PosH 1 ≅ H¹(F)` and `PosH 2 ≅ H²(F)`; PROVED from `MilneADT_I_4_10_rat` and
  `HasFullTwoTorsion`;
* `CentralRationalRankTwo` — the named rank input (tex 7777);
* `centralPosModelExists_of_rank` — **`CentralPosModelExists`**; PROVED from the printed leaf,
  the class and `CentralRationalRankTwo`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open CategoryTheory NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths ZInQ.Contrib.MsAppEPerfect
  ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.SelmerDuality

section Final

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

variable [HasFullTwoTorsion ℚ (familyPlaces fam) E]

theorem dCZ_one_succ (n : ℕ) (y : (CZ E fam hN x n).X 1) :
    (CZ E fam hN x n).d 1 (1 + 1) rfl y = ((centralPosTower E fam hN x).X n).d 1 (1 + 1) rfl y := by
  let _ := centralModule E fam hN x n
  let _ := smulComm_CM E fam hN x n
  have h := posCx_d_one (S := familyPlaces fam) (k := ZMod (2 ^ (n + 1)))
    (M := CM E fam hN x (n + 1)) y
  exact h.symm

theorem dCZ_one_pred (n : ℕ) (y : (CZ E fam hN x n).X (1 - 1)) :
    (CZ E fam hN x n).d (1 - 1) 1 (Int.sub_add_cancel 1 1) y =
      ((centralPosTower E fam hN x).X n).d (1 - 1) 1 (Int.sub_add_cancel 1 1) y := by
  let _ := centralModule E fam hN x n
  let _ := smulComm_CM E fam hN x n
  have h := posCx_d_zero (S := familyPlaces fam) (k := ZMod (2 ^ (n + 1)))
    (M := CM E fam hN x (n + 1)) y
  exact h.symm

theorem dCZ_two_succ (n : ℕ) (y : (CZ E fam hN x n).X 2) :
    (CZ E fam hN x n).d 2 (2 + 1) rfl y = ((centralPosTower E fam hN x).X n).d 2 (2 + 1) rfl y := by
  let _ := centralModule E fam hN x n
  let _ := smulComm_CM E fam hN x n
  have h := posCx_d_two (S := familyPlaces fam) (k := ZMod (2 ^ (n + 1)))
    (M := CM E fam hN x (n + 1)) y
  exact h.symm

theorem dCZ_two_pred (n : ℕ) (y : (CZ E fam hN x n).X (2 - 1)) :
    (CZ E fam hN x n).d (2 - 1) 2 (Int.sub_add_cancel 2 1) y =
      ((centralPosTower E fam hN x).X n).d (2 - 1) 2 (Int.sub_add_cancel 2 1) y := by
  let _ := centralModule E fam hN x n
  let _ := smulComm_CM E fam hN x n
  have h := posCx_d_one (S := familyPlaces fam) (k := ZMod (2 ^ (n + 1)))
    (M := CM E fam hN x (n + 1)) y
  exact h.symm

variable {E fam hN x} {r : ℤ → ℕ} {Mo : ∀ n, FixedModel ((centralPosTower E fam hN x).X n) r}

/-- The comparison map in degree one, into the complex over `ℤ`. -/
def phiOne (φ : ∀ n, GHom (Mo n).modelCx ((centralPosTower E fam hN x).X n)) (n : ℕ) :
    (Fin (r 1) → ZMod (2 ^ (n + 1))) →+ (CZ E fam hN x n).X 1 :=
  AddMonoidHom.mk' (fun v => (φ n).f 1 1 rfl v) (fun a b => map_add ((φ n).f 1 1 rfl) a b)

/-- The comparison map in degree two, into the complex over `ℤ`. -/
def phiTwo (φ : ∀ n, GHom (Mo n).modelCx ((centralPosTower E fam hN x).X n)) (n : ℕ) :
    (Fin (r 2) → ZMod (2 ^ (n + 1))) →+ (CZ E fam hN x n).X 2 :=
  AddMonoidHom.mk' (fun v => (φ n).f 2 2 rfl v) (fun a b => map_add ((φ n).f 2 2 rfl) a b)

theorem posH_one_equiv (φ : ∀ n, GHom (Mo n).modelCx ((centralPosTower E fam hN x).X n))
    (hq : ∀ n, IsQIso (φ n))
    (hc : ∀ n a (v : Fin (r a) → (centralPosTower E fam hN x).A (n + 1)),
      ((centralPosTower E fam hN x).trans n).π a ((φ (n + 1)).f a a rfl v) =
        (φ n).f a a rfl (vecRed (ρ := (centralPosTower E fam hN x).ρ n) (r a) v))
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ℤ_[2])
    (hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0)
    (hDred : ∀ n a b (h : a + 1 = b), (D a b h).map (red n) = (Mo n).dC a b h) :
    Nonempty (PosH E fam hN x 1 ≃+ MH (D (1 - 1) 1 (Int.sub_add_cancel 1 1)) (D 1 (1 + 1) rfl)) := by
  refine posH_equiv_MH 1 (hsq _ _ _ _ _)
    (An := fun n => (Mo n).dC (1 - 1) 1 (Int.sub_add_cancel 1 1))
    (Bn := fun n => (Mo n).dC 1 (1 + 1) rfl) (fun n => hDred n _ _ _) (fun n => hDred n _ _ _)
    (phiOne φ) ?_ ?_ ?_ ?_ ?_
  · intro n v hv
    refine (dCZ_one_succ E fam hN x n _).trans ?_
    have h := (φ n).comm 1 (1 + 1) 1 (1 + 1) rfl rfl rfl rfl v
    refine h.symm.trans ?_
    have hv' : (Mo n).modelCx.d 1 (1 + 1) rfl v = 0 := hv
    rw [hv', map_zero]
    rfl
  · intro n w
    refine ⟨(φ n).f (1 - 1) (1 - 1) rfl w, ?_⟩
    exact (dCZ_one_pred E fam hN x n _).trans
      ((φ n).comm (1 - 1) 1 (1 - 1) 1 rfl (Int.sub_add_cancel 1 1) (Int.sub_add_cancel 1 1)
        rfl w).symm
  · intro n v hv y hy
    exact (hq n).inj 1 v hv y (hy.trans (dCZ_one_pred E fam hN x n y))
  · intro n y hy
    obtain ⟨v, hv, z, hz⟩ := (hq n).surj 1 y ((dCZ_one_succ E fam hN x n y).symm.trans hy)
    exact ⟨v, hv, z, hz.trans (congrArg _ (dCZ_one_pred E fam hN x n z).symm)⟩
  · intro n v
    exact hc n 1 v

theorem posH_two_equiv (φ : ∀ n, GHom (Mo n).modelCx ((centralPosTower E fam hN x).X n))
    (hq : ∀ n, IsQIso (φ n))
    (hc : ∀ n a (v : Fin (r a) → (centralPosTower E fam hN x).A (n + 1)),
      ((centralPosTower E fam hN x).trans n).π a ((φ (n + 1)).f a a rfl v) =
        (φ n).f a a rfl (vecRed (ρ := (centralPosTower E fam hN x).ρ n) (r a) v))
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ℤ_[2])
    (hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0)
    (hDred : ∀ n a b (h : a + 1 = b), (D a b h).map (red n) = (Mo n).dC a b h) :
    Nonempty (PosH E fam hN x 2 ≃+ MH (D (2 - 1) 2 (Int.sub_add_cancel 2 1)) (D 2 (2 + 1) rfl)) := by
  refine posH_equiv_MH 2 (hsq _ _ _ _ _)
    (An := fun n => (Mo n).dC (2 - 1) 2 (Int.sub_add_cancel 2 1))
    (Bn := fun n => (Mo n).dC 2 (2 + 1) rfl) (fun n => hDred n _ _ _) (fun n => hDred n _ _ _)
    (phiTwo φ) ?_ ?_ ?_ ?_ ?_
  · intro n v hv
    refine (dCZ_two_succ E fam hN x n _).trans ?_
    have h := (φ n).comm 2 (2 + 1) 2 (2 + 1) rfl rfl rfl rfl v
    refine h.symm.trans ?_
    have hv' : (Mo n).modelCx.d 2 (2 + 1) rfl v = 0 := hv
    rw [hv', map_zero]
    rfl
  · intro n w
    refine ⟨(φ n).f (2 - 1) (2 - 1) rfl w, ?_⟩
    exact (dCZ_two_pred E fam hN x n _).trans
      ((φ n).comm (2 - 1) 2 (2 - 1) 2 rfl (Int.sub_add_cancel 2 1) (Int.sub_add_cancel 2 1)
        rfl w).symm
  · intro n v hv y hy
    exact (hq n).inj 2 v hv y (hy.trans (dCZ_two_pred E fam hN x n y))
  · intro n y hy
    obtain ⟨v, hv, z, hz⟩ := (hq n).surj 2 y ((dCZ_two_succ E fam hN x n y).symm.trans hy)
    exact ⟨v, hv, z, hz.trans (congrArg _ (dCZ_two_pred E fam hN x n z).symm)⟩
  · intro n v
    exact hc n 2 v


variable (E fam hN x)

/-- **Item (3): a finite free `ℤ₂`-complex computing `H¹(C_h⁺)` and `H²(C_h⁺)`** (tex 7411–7426:
"the bounded finite free limit model"): ranks vanishing outside `[0, 3]`, matrices `D` over `ℤ₂`
with `D² = 0`, and additive isomorphisms `PosH 1 ≅ H¹(F)`, `PosH 2 ≅ H²(F)`. PROVED from the
printed leaf `MilneADT_I_4_10_rat` and the class `HasFullTwoTorsion`. -/
theorem centralPos_limitModel [E.IsElliptic] (hT : MilneADT_I_4_10_rat) :
    ∃ (r : ℤ → ℕ) (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ℤ_[2]),
      (∀ a, a < 0 ∨ 3 < a → r a = 0) ∧
      (∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0) ∧
      Nonempty (PosH E fam hN x 1 ≃+ MH (D 0 1 rfl) (D 1 2 rfl)) ∧
      Nonempty (PosH E fam hN x 2 ≃+ MH (D 1 2 rfl) (D 2 3 rfl)) := by
  obtain ⟨r, Mo, φ, hr, -, hD, hq, hc, -, -⟩ := centralPosTower_perfect E fam hN x hT
  obtain ⟨D, hsq, hDred⟩ := exists_lift_matrices (L := ℤ_[2])
    (A := fun n => (centralPosTower E fam hN x).A n) (ρ := (centralPosTower E fam hN x).ρ)
    red eq_zero_of_red exists_of_compat (fun n => (Mo n).dC) hD (fun n => (Mo n).dC_sq)
  exact ⟨r, D, hr, hsq, posH_one_equiv φ hq hc D hsq hDred, posH_two_equiv φ hq hc D hsq hDred⟩

/-- **The named rank input** (tex 7777: "The central rational positive complex has only rank-two
`H¹`"; with (E.4a), tex 7575–7576: degree-one cohomology free modulo torsion, degree-two
cohomology torsion): `H¹(C_h⁺)/tors ≅ ℤ₂²` additively, and every class of `H²(C_h⁺)` is torsion.
The manuscript obtains it from corank-zero duality and finite `Ш` at `L_*(h) ≠ 0`
(tex 7777–7782, Lemma `lem:forward-rank`); it is not proved in the tree. -/
def CentralRationalRankTwo : Prop :=
  Nonempty ((PosH E fam hN x 1 ⧸ Submodule.torsion ℤ (PosH E fam hN x 1)) ≃+ V2) ∧
    ∀ y : PosH E fam hN x 2, y ∈ Submodule.torsion ℤ (PosH E fam hN x 2)

/-- **`CentralPosModelExists`** (the gap of `WedgeGenuine.lean`), PROVED from the printed leaf
`MilneADT_I_4_10_rat`, the tree's class `HasFullTwoTorsion` and the named rank input
`CentralRationalRankTwo`: the limit model of `centralPos_limitModel` and the elementary divisor
theorem over `ℤ₂` give the Smith entries. -/
theorem centralPosModelExists_of_rank [E.IsElliptic] (hT : MilneADT_I_4_10_rat)
    (hR : CentralRationalRankTwo E fam hN x) : CentralPosModelExists E fam hN x := by
  obtain ⟨r, D, -, -, ⟨e1⟩, ⟨e2⟩⟩ := centralPos_limitModel E fam hN x hT
  obtain ⟨n1, ι1, _, d1, hd1, ⟨f1⟩⟩ := exists_free_prod_Zq (MH (D 0 1 rfl) (D 1 2 rfl))
  obtain ⟨n2, ι2, _, d2, hd2, ⟨f2⟩⟩ := exists_free_prod_Zq (MH (D 1 2 rfl) (D 2 3 rfl))
  obtain ⟨g1⟩ := exists_smithH1 _ d1 hd1 (e1.trans f1) hR.1.some
  obtain ⟨g2⟩ := exists_smithH2 _ d2 (e2.trans f2) hR.2
  exact ⟨ι1, ι2, inferInstance, inferInstance,
    ⟨{ e := d1, d := d2, he := hd1, hd := hd2, iso1 := g1, iso2 := g2 }⟩⟩

end Final

end ZInQ.Manuscript.Ms2AppE.CentralModel
