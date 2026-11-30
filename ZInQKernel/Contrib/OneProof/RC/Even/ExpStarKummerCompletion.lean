import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarLocalCompare
import ZInQKernel.Contrib.OneProof.ExtOneContH1

/-! # The Kummer submodule at `2` as the `2`-adic completion of the local points

For an elliptic curve `E` over `ℚ` and `A := Hom_{G₂}(ℤ, E(ℚ̄₂))` (the `G₂`-invariant points), with
`δₙ : A → H¹(G₂, E[2ⁿ](ℚ̄₂))` the Kummer maps (`kummerMap`):
* `ker δₙ = 2ⁿ A` (`kδ_ker`), from the exact sequence of `Ext(ℤ, -)` of the Kummer sequence;
* the levelwise injections `Θₙ : A/2ⁿA ↪ H¹(G₂, E[2ⁿ])` are compatible, and their limit identifies
  `lim_n A/2ⁿA` with the Kummer submodule `KΩ2` of `lim_n H¹(G₂, E[2ⁿ])`
  (`kummerCompletionEquiv`);
* hence `KΩ2` is the image of `A` under `P ↦ (δₙ P)ₙ` as soon as `A → lim_n A/2ⁿA` is surjective
  (`KΩ2_eq_range_kummerFamily`).
Also: the identification `Ext¹ = H¹` (`ext1Equiv`) is natural along the transition maps, giving
`lim_n Ext¹(ℤ, E[2ⁿ]) ≃ lim_n H¹(G₂, E[2ⁿ])` (`sysΩ2H1Equiv`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

section Completion

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- `A = H⁰(G₂, E(ℚ̄₂))`, as `Hom_{G₂}(ℤ, E(ℚ̄₂))`. -/
abbrev ptsH0 : Type := trivialZDisc (Gp 2) ⟶ ptsMod E (MonoidHom.id (Gp 2)) isOpenStab2

/-- The Kummer map `δₙ`. -/
abbrev kδ (n : ℕ) : ptsH0 E →+ (sysΩ2 E hfin).X n := kummerMap E (MonoidHom.id (Gp 2)) isOpenStab2 n

/-- `2ⁿ A`, as the image of composition with multiplication by `2ⁿ`. -/
def pow2Sub (n : ℕ) : AddSubgroup (ptsH0 E) :=
  ((Preadditive.rightComp (trivialZDisc (Gp 2))
    (mulMap E (MonoidHom.id (Gp 2)) isOpenStab2 n)) : ptsH0 E →+ ptsH0 E).range

theorem kδ_ker (n : ℕ) : (kδ E hfin n).ker = pow2Sub E n := by
  apply le_antisymm
  · intro f hf
    have hf' : (Ext.mk₀ f).comp (kummerSC_shortExact E (MonoidHom.id (Gp 2)) isOpenStab2 n).extClass
        (zero_add 1) = 0 := hf
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _
      (kummerSC_shortExact E (MonoidHom.id (Gp 2)) isOpenStab2 n) (Ext.mk₀ f) (zero_add 1) hf'
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    refine ⟨g, ?_⟩
    have h := hx₂
    rw [Ext.mk₀_comp_mk₀] at h
    exact (Ext.mk₀_bijective _ _).1 h
  · rintro _ ⟨g, rfl⟩
    show (Ext.mk₀ (g ≫ mulMap E (MonoidHom.id (Gp 2)) isOpenStab2 n)).comp
      (kummerClass E (MonoidHom.id (Gp 2)) isOpenStab2 n) (zero_add 1) = 0
    have h0 : (Ext.mk₀ (mulMap E (MonoidHom.id (Gp 2)) isOpenStab2 n)).comp
        (kummerClass E (MonoidHom.id (Gp 2)) isOpenStab2 n) (zero_add 1) = 0 :=
      (kummerSC_shortExact E (MonoidHom.id (Gp 2)) isOpenStab2 n).comp_extClass
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h0, Ext.comp_zero]

omit [E.IsElliptic] in
theorem pow2Sub_succ_le (n : ℕ) : pow2Sub E (n + 1) ≤ pow2Sub E n := by
  rintro _ ⟨g, rfl⟩
  refine ⟨g ≫ mulMap E (MonoidHom.id (Gp 2)) isOpenStab2 1, ?_⟩
  show (g ≫ mulMap E _ isOpenStab2 1) ≫ mulMap E _ isOpenStab2 n = g ≫ mulMap E _ isOpenStab2 (n + 1)
  rw [Category.assoc]
  congr 1
  ext (P : ellPoints E (Ωp 2))
  change ((2 ^ n : ℕ) : ℤ) • (((2 ^ 1 : ℕ) : ℤ) • P) = ((2 ^ (n + 1) : ℕ) : ℤ) • P
  rw [smul_smul]
  congr 1

/-- The levels `A/2ⁿA`. -/
abbrev compLevel (n : ℕ) : Type := ptsH0 E ⧸ pow2Sub E n

/-- The transitions `A/2ⁿ⁺¹A → A/2ⁿA`. -/
def compTrans (n : ℕ) : compLevel E (n + 1) →+ compLevel E n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (pow2Sub_succ_le E n)

/-- **The `2`-adic completion** `lim_n A/2ⁿA`. -/
abbrev ptsCompletion : AddSubgroup (∀ n, compLevel E n) := invLim (compLevel E) (compTrans E)

/-- `Θₙ : A/2ⁿA → H¹(G₂, E[2ⁿ])`, induced by `δₙ`. -/
def kΘ (n : ℕ) : compLevel E n →+ (sysΩ2 E hfin).X n :=
  QuotientAddGroup.lift _ (kδ E hfin n) (fun f hf => by rw [← kδ_ker E hfin n] at hf; exact hf)

theorem kΘ_mk (n : ℕ) (f : ptsH0 E) : kΘ E hfin n (QuotientAddGroup.mk f) = kδ E hfin n f := rfl

theorem kΘ_injective (n : ℕ) : Function.Injective (kΘ E hfin n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    rw [kΘ_mk] at hx
    rw [QuotientAddGroup.eq_zero_iff, ← kδ_ker E hfin n]
    exact hx

theorem kΘ_comm (n : ℕ) (x : compLevel E (n + 1)) :
    (sysΩ2 E hfin).t n (kΘ E hfin (n + 1) x) = kΘ E hfin n (compTrans E n x) := by
  induction x using QuotientAddGroup.induction_on with
  | H f => exact kummerMap_torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n f

theorem kΘ_mem_range (n : ℕ) (x : compLevel E n) :
    kΘ E hfin n x ∈ kummerRange E (MonoidHom.id (Gp 2)) isOpenStab2 n := by
  induction x using QuotientAddGroup.induction_on with
  | H f => exact ⟨f, rfl⟩

/-- The limit of the `Θₙ`, `lim_n A/2ⁿA → lim_n H¹(G₂, E[2ⁿ])`. -/
def kΘlim : ptsCompletion E →+ (sysΩ2 E hfin).L where
  toFun x := ⟨fun n => kΘ E hfin n ((x : ∀ n, compLevel E n) n), fun n => by
    rw [kΘ_comm, x.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (kΘ E hfin n))
  map_add' _ _ := Subtype.ext (funext fun n => map_add (kΘ E hfin n) _ _)

theorem kΘlim_apply (x : ptsCompletion E) (n : ℕ) :
    ((kΘlim E hfin x : (sysΩ2 E hfin).L) : ∀ n, (sysΩ2 E hfin).X n) n =
      kΘ E hfin n ((x : ∀ n, compLevel E n) n) := rfl

theorem kΘlim_injective : Function.Injective (kΘlim E hfin) := fun _ _ h =>
  Subtype.ext (funext fun n => kΘ_injective E hfin n (congrArg (fun z : (sysΩ2 E hfin).L =>
    (z : ∀ n, (sysΩ2 E hfin).X n) n) h))

theorem range_kΘlim : ∀ y : (sysΩ2 E hfin).L, y ∈ KΩ2 E hfin ↔ y ∈ (kΘlim E hfin).range := by
  intro y
  constructor
  · intro hy
    choose f hf using fun n => hy n
    refine ⟨⟨fun n => QuotientAddGroup.mk (f n), fun n => ?_⟩, ?_⟩
    · apply kΘ_injective E hfin n
      rw [← kΘ_comm, kΘ_mk, kΘ_mk]
      show (sysΩ2 E hfin).t n (kummerMap E _ isOpenStab2 (n + 1) (f (n + 1))) =
        kummerMap E _ isOpenStab2 n (f n)
      rw [hf, hf]
      exact (y.2 n)
    · exact Subtype.ext (funext fun n => (hf n))
  · rintro ⟨x, rfl⟩ n
    exact kΘ_mem_range E hfin n _

/-- `Θ` with values in `KΩ2`. -/
def kΘK : ptsCompletion E →+ KΩ2 E hfin where
  toFun x := ⟨kΘlim E hfin x, (range_kΘlim E hfin _).2 ⟨x, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (kΘlim E hfin))
  map_add' x y := Subtype.ext (map_add (kΘlim E hfin) x y)

/-- **`KΩ2 ≅ lim_n A/2ⁿA`**: the Kummer submodule is the `2`-adic completion of the local points. -/
def kummerCompletionEquiv : ptsCompletion E ≃+ KΩ2 E hfin :=
  AddEquiv.ofBijective (kΘK E hfin)
    ⟨fun x y h => kΘlim_injective E hfin (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := (range_kΘlim E hfin z).1 z.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem kummerCompletionEquiv_apply (x : ptsCompletion E) :
    ((kummerCompletionEquiv E hfin x : KΩ2 E hfin) : (sysΩ2 E hfin).L) = kΘlim E hfin x := rfl

/-- The canonical map `A → lim_n A/2ⁿA`. -/
def toCompletion : ptsH0 E →+ ptsCompletion E where
  toFun f := ⟨fun _ => QuotientAddGroup.mk f, fun _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The Kummer family `P ↦ (δₙ P)ₙ`, `A → lim_n H¹(G₂, E[2ⁿ])`. -/
def kummerFamily : ptsH0 E →+ (sysΩ2 E hfin).L := (kΘlim E hfin).comp (toCompletion E)

theorem kummerFamily_apply (f : ptsH0 E) (n : ℕ) :
    ((kummerFamily E hfin f : (sysΩ2 E hfin).L) : ∀ n, (sysΩ2 E hfin).X n) n = kδ E hfin n f := rfl

/-- **`KΩ2` is the image of the local points** when `A → lim_n A/2ⁿA` is surjective. -/
theorem KΩ2_eq_range_kummerFamily (hsurj : Function.Surjective (toCompletion E)) :
    ∀ y, y ∈ KΩ2 E hfin ↔ y ∈ (kummerFamily E hfin).range := by
  intro y
  rw [range_kΘlim]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := hsurj x
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, rfl⟩

end Completion

/-! ## `Ext¹ = H¹` along the transition maps -/

section ExtH1

variable (E : WeierstrassCurve ℚ)

/-- **`ext1Equiv` is natural along `torsU`.** -/
theorem ext1Equiv_torsU (n : ℕ)
    (x : Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 (n + 1)) 1) :
    ext1Equiv (Gp 2) _ (extMap (trivialZDisc (Gp 2)) 1 (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n) x) =
      DiscMod.H1Map (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n) (ext1Equiv (Gp 2) _ x) :=
  ext1Equiv_extMap _ x

variable (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- The system `n ↦ H¹(G₂, E[2ⁿ](ℚ̄₂))` of continuous cochain cohomology, transitions `H1Map torsU`. -/
def sysΩ2H1 : FinSys where
  X n := DiscMod.H1 (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n)
  t n := DiscMod.H1Map (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n)
  k n := n
  hk n x := by
    obtain ⟨y, rfl⟩ := (ext1Equiv (Gp 2) _).surjective x
    rw [← map_nsmul, extΩ2_kill E n y, map_zero]
  fin n := Finite.of_equiv _ (ext1Equiv (Gp 2) _).toEquiv

/-- **`lim_n Ext¹(ℤ, E[2ⁿ]) ≃ lim_n H¹(G₂, E[2ⁿ])`** (levelwise `ext1Equiv`). -/
def sysΩ2H1Equiv : (sysΩ2 E hfin).L ≃+ (sysΩ2H1 E hfin).L where
  toFun y := ⟨fun n => ext1Equiv (Gp 2) _ ((y : ∀ n, (sysΩ2 E hfin).X n) n), fun n =>
    (ext1Equiv_torsU E n _).symm.trans (congrArg (ext1Equiv (Gp 2) _) (y.2 n))⟩
  invFun z := ⟨fun n => (ext1Equiv (Gp 2) _).symm ((z : ∀ n, (sysΩ2H1 E hfin).X n) n), fun n =>
    (ext1Equiv (Gp 2) _).injective (by
      have h1 := ext1Equiv_torsU E n ((ext1Equiv (Gp 2) _).symm ((z : ∀ n, (sysΩ2H1 E hfin).X n) (n + 1)))
      exact h1.trans ((congrArg (DiscMod.H1Map (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n))
        ((ext1Equiv (Gp 2) _).apply_symm_apply _)).trans
          ((z.2 n).trans ((ext1Equiv (Gp 2) _).apply_symm_apply _).symm)))⟩
  left_inv y := Subtype.ext (funext fun n => AddEquiv.symm_apply_apply _ _)
  right_inv z := Subtype.ext (funext fun n => AddEquiv.apply_symm_apply _ _)
  map_add' y y' := Subtype.ext (funext fun n => map_add (ext1Equiv (Gp 2) _) _ _)

end ExtH1

end ZInQ.Manuscript.RC.Even.ExpStar
