import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.ProviderClosed
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Tie

/-!
# The genuine `NoChainCore` from the retained models of `C_∅`

Manuscript `diophantine_zq.tex`, tex 4142–4155 (the retained class and functional; the unused-prime
step is absent when `U_x = ∅`: the complex `C_∅` with its
actual class and the retained functional), Lemma `ex:limits-inner-limit` (tex 4391–4451), the
start pairing (tex 3705–3876) and the actual classes (tex 3877–3892, 4153, 4157–4171).

The padless twin of the tree's `StagedStartFinal.exists_staged_st0_genuine`: from the inputs of
the producer, the retained finite free models of the actual complex `C_∅ = Ms7E9.cx0 N s` of the
no-chain presentation `N = noChainPresOf I`, carrying the actual Heegner class `zAct` and the
paired functional of a named start pairing, at `U`-many stages.

* `nc_g_closed`, `nc_inj2`, `nc_u_closed`, **`zAct_closed`** (PROVED): the actual class of `C_∅`
  is a cocycle (lane E2's class is a cocycle by `Ms7Mx.gx_closed`; its local lift is closed since
  the condition maps are injective in degree `2`);
* `StartPin0` (definition, the named input M): a start pairing of `C_∅` at the stage (the tree's
  `Ms7E9.StartPairing0`) whose paired class is a cocycle (tex 3705–3876, 4150);
* `NoChainPrints` (definition): the named prints used;
* `ncZ`, `ncLam`, `cmPatch` (definitions), `ncZ_closed`, `ncLam_closed` (PROVED);
* **`exists_ncShape`** (PROVED from the prints, given the start pins and split moving primes);
* **`noChainCoreOf`** (definition): the `NoChainCore` of the retained models;
* **`noChainGenuineOf`** (definition): its genuine pin `Ms7E9.NoChainGenuine`, every field
  definitional (`rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE cx0 st0Mat
  st0Mat_holds NoChainE2Inputs NoChainGenuine StartPairing0)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (NoChainCore)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

section Closed

variable {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)

/-- **The class of the actual Heegner point at the stage is a cocycle** (tex 4157–4170): lane E2's
push `gx` of the actual point, closed by `Ms7Mx.gx_closed`. Kind: PROVED. -/
theorem nc_g_closed :
    (globalCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).d 1 2 rfl
      I.g = 0 := by
  have h := ZInQ.Contrib.OneProof.Ms7Mx.gx_closed (k := StageRing (t + 1)) (ψ := MonoidHom.id _)
    I.actualPt
  exact h

/-- **The local condition maps of `C_∅` are injective in degree `2`** (tex 3470–3498): the Kummer
conditions are subcomplexes of the local cochains, the full conditions are identities, and there
is no new place. Kind: PROVED. -/
theorem nc_inj2 :
    Function.Injective ((piMap (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
      (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
      (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).i).f 2 2 rfl) := by
  apply ZInQ.Contrib.CloudB3E2.NormCochain.piMap_injective
  rintro (v | j)
  · show Function.Injective (((famConds0 N (t + 1) (t + 1)).i v).f 2 2 rfl)
    simp only [famConds0, ZInQ.Contrib.CloudB3E2.NormCochain.stageCondsK,
      ZInQ.Contrib.CloudB3E2.NormCochain.condK]
    refine ZInQ.Contrib.OneProof.Ms7Mx.dite_inj2 _ _ (fun _ => ?_) (fun _ => ?_)
    · exact fun a b hab => Subtype.ext hab
    · exact fun a b hab => hab
  · exact j.1.elim

/-- **The local lift of the actual class is closed** (tex 4169–4171). Kind: PROVED. -/
theorem nc_u_closed :
    (piCx (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
      (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
      (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).U).d 1 2 rfl I.u = 0 := by
  apply nc_inj2
  have hu := Classical.choose_spec I.hloc
  rw [map_zero, (piMap _).comm 1 2 1 2 rfl rfl rfl rfl]
  change (piCx _).d 1 2 rfl ((piMap _).f 1 1 rfl (Classical.choose I.hloc)) = 0
  rw [hu, ← (resS _ _ _ _ _).comm 1 2 1 2 rfl rfl rfl rfl, nc_g_closed I, map_zero]

/-- **The actual class `z` of `C_∅` is a cocycle** (tex 3877–3892, 4153, 4157–4171): a class
`(g, u, 0)` with `g`, `u` closed and `ι(u) = res(g)`. Kind: PROVED. -/
theorem zAct_closed : (cx0 N (t + 1)).d 1 2 rfl I.zAct = 0 :=
  ZInQ.Contrib.OneProof.Ms7E10.selClass_closed (suppDataS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1))
    (StageRing (t + 1)) (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
    (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅) I.g I.u (nc_g_closed I)
    (nc_u_closed I) (Classical.choose_spec I.hloc)

end Closed

/-- **The start pairing of `C_∅` at a stage** (named input, kind M; tex 3705–3876, 4150): the
tree's `Ms7E9.StartPairing0` whose paired class is a cocycle. Its paired functional is the
retained functional `λ` of the starting state. Kind: definition (data). -/
structure StartPin0 (N : NoChainPres C D F x G.toFamily) (s : ℕ) : Type 1 where
  /-- The start pairing. -/
  R : StartPairing0 N s
  /-- Its paired class is a cocycle. -/
  hzP : (selCx R.DPp).d 1 2 rfl R.zP = 0

/-- **The named prints used by the models**: Milne ADT I.4.10, I.5.1, I.2.8, I.2.3, local
dimension two, local and global finiteness, and the local count of Milne ADT I Lemma 3.3,
p. 41 (with Lutz Thm I/II for odd `p`). Kind: definition. -/
structure NoChainPrints : Prop where
  h410 : MilneADT_I_4_10_totallyComplex
  h51 : MilneADT_I_5_1_totallyComplex
  h28 : MilneADT_I_2_8
  h23 : MilneADT_I_2_3_trivial
  hlcd : MilneLocalDimensionTwo
  hloc : MilneLocalFiniteness
  hglob : MilneGlobalFiniteness
  hS : MilneADT_I_3_3_count

/-- A starting state with its class and functional replaced (the retraction and the matrices
kept). Kind: definition. -/
def cmPatch {A : Type} [CommRing A] {m0 m1 m2 : ℕ} {X : GCx A} (st : CMState m0 m1 m2 X 0)
    (z : X.X 1) (hz : X.d 1 2 rfl z = 0) (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    CMState m0 m1 m2 X 0 :=
  { st with z := z, hz := hz, lam := lam, hlam := hlam }

section Build

variable (I : NoChainInputs (D := D) (x := x) G) (cd : CCLData C) (hcomp : CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (P : ∀ s, StartPin0 (noChainPresOf I) s)

/-- **The actual classes of `C_∅`** (tex 3877–3892, 4153): `zAct` at the positive stages.
Kind: definition. -/
def ncZ : ∀ s, (cx0 (noChainPresOf I) s).X 1
  | 0 => 0
  | t + 1 => (noChainE2InputsOf I cd hcomp hrk t).zAct

/-- The actual classes are cocycles. Kind: PROVED. -/
theorem ncZ_closed : ∀ s, (cx0 (noChainPresOf I) s).d 1 2 rfl (ncZ I cd hcomp hrk s) = 0
  | 0 => map_zero _
  | _ + 1 => zAct_closed _

/-- **The retained functionals**: the paired functionals of the start pins (tex 3705–3876).
Kind: definition. -/
def ncLam (s : ℕ) : (cx0 (noChainPresOf I) s).X 2 →ₗ[StageRing s] StageRing s :=
  pairedFun (P s).R.Q (P s).R.tr (P s).R.zP

/-- The retained functionals are closed. Kind: PROVED. -/
theorem ncLam_closed (s : ℕ) : ncLam I P s ∘ₗ (cx0 (noChainPresOf I) s).d 1 2 rfl = 0 :=
  ZInQ.Contrib.OneProof.Ms7E10.pairedFun_closedS _ _ (P s).R.htr _ (P s).hzP

variable (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite)

omit [(Ecurve ℓ).IsElliptic] in
/-- `N(E_ℓ) ≠ 0`, from the moving primes. Kind: PROVED. -/
theorem nc_level_ne_zero (Φ : FamilyMovingCharacter C.K ℓ F.Q) :
    ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ≠ 0 := by
  intro h
  exact Φ.r_not_twoN 0 (by rw [h, mul_zero]; exact dvd_zero _)

/-- **The support is `S₁ ∪ {v ∣ r_s}`** with `S₁` the places above `2N` and `h` (finite).
Kind: PROVED. -/
theorem nc_support (s : ℕ) :
    (noChainPresOf I).S₀ s ⊆ (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)) ∪
      placesOf C.K ((G.toFamily.r s : ℕ) : ℤ) := by
  have e : (noChainPresOf I).S₀ s =
      (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)) ∪ G.C.Sr (G.r s) := rfl
  rw [e, I.hex s]
  exact Set.Subset.refl _

include I in
/-- The fixed part of the support is finite. Kind: PROVED. -/
theorem nc_fixed_finite : (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).Finite :=
  (Ms7E9.noChainPres_S₀_finite (noChainPresOf I) (nc_level_ne_zero G.toFamily)
    (Family.h_ne_zero I.hF x) 0).subset Set.subset_union_left

include hU in
/-- The positive stages are `U`-many. Kind: PROVED. -/
theorem nc_pos_eventually : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} :=
  hU (Filter.mem_cofinite.2 ((Set.finite_singleton 0).subset fun _ hs =>
    Set.mem_singleton_iff.2 (Nat.eq_zero_of_not_pos hs)))

include cd hcomp hrk P pr hsplit hU in
/-- **Starting states of one shape for `C_∅` at `U`-many positive stages** (tex 4391–4451,
4519–4575). Kind: PROVED from the prints, given the start pins and split moving primes. -/
theorem exists_ncShape : ∃ m : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ),
    0 < s ∧ Nonempty (CMState m.1 m.2.1 m.2.2 (cx0 (noChainPresOf I) s) 0) := by
  obtain ⟨m0, m1, m2, h⟩ := exists_cx0_st0 (noChainPresOf I) pr.h410 pr.h51 pr.h28 pr.h23
    pr.hlcd pr.hloc pr.hglob pr.hS hcomp.1 (nc_fixed_finite I) (nc_support I) hsplit
    {s : ℕ | 0 < s} U (fun _ hs => hs) (nc_pos_eventually U hU) (ncZ I cd hcomp hrk)
    (ncZ_closed I cd hcomp hrk) (ncLam I P) (ncLam_closed I P)
  exact ⟨(m0, m1, m2), h⟩

/-- The shape of the retained models. Kind: definition. -/
def ncShape : ℕ × ℕ × ℕ :=
  Classical.choose (exists_ncShape I cd hcomp hrk P pr hsplit U hU)

/-- **The retained stages**: the positive stages with a starting state of the shape.
Kind: definition. -/
def ncGs : Set ℕ :=
  {s : ℕ | 0 < s ∧ Nonempty (CMState (ncShape I cd hcomp hrk P pr hsplit U hU).1
    (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 (ncShape I cd hcomp hrk P pr hsplit U hU).2.2
    (cx0 (noChainPresOf I) s) 0)}

/-- The retained stages are `U`-many. Kind: PROVED. -/
theorem ncGs_eventually : ∀ᶠ s in (U : Filter ℕ), s ∈ ncGs I cd hcomp hrk P pr hsplit U hU :=
  Classical.choose_spec (exists_ncShape I cd hcomp hrk P pr hsplit U hU)

/-- **The retained starting states**, with the actual class and the retained functional.
Kind: definition. -/
def ncSt (s : ℕ) (h : s ∈ ncGs I cd hcomp hrk P pr hsplit U hU) :
    CMState (ncShape I cd hcomp hrk P pr hsplit U hU).1
      (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 (ncShape I cd hcomp hrk P pr hsplit U hU).2.2
      (cx0 (noChainPresOf I) s) 0 :=
  cmPatch (Classical.choice h.2) (ncZ I cd hcomp hrk s) (ncZ_closed I cd hcomp hrk s)
    (ncLam I P s) (ncLam_closed I P s)

/-- The chain matrices: the lifted starting matrices at the retained stages. Kind: definition. -/
def ncC (s : ℕ) : ChainMat LamI (ncShape I cd hcomp hrk P pr hsplit U hU).1
    (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 :=
  if h : s ∈ ncGs I cd hcomp hrk P pr hsplit U hU then
    stageLift s (st0Mat (ncSt I cd hcomp hrk P pr hsplit U hU s h))
  else ChainMat.zeroMat _ _ _ _

omit [(Ecurve ℓ).IsElliptic] in
include I in
/-- The primes of the family are odd primes. Kind: PROVED. -/
theorem nc_hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2 :=
  fun q hq => ⟨(I.hF q hq).1, (I.hF q hq).2.1⟩

/-- **The `NoChainCore` of the retained models of `C_∅`** (tex 4150, 4391–4451): the shape, the
lifted starting matrices of the retained starting states and the leaf Frobenius data of the empty
chain. Kind: definition. -/
def noChainCoreOf : NoChainCore C F x U hU where
  hU0 := I.hU0
  hprime := nc_hprime I
  hgood := fun _ hq => ZInQ.Contrib.OneProof.Ms4Address.goodAt_of_admissible I.hF I.hS2N I.hN hq
  f := leafFrobΛ C F x []
  hf := leafFrob_leafFrobΛ C F x (nc_hprime I) (by rw [I.hU0]; rfl)
  m0 := (ncShape I cd hcomp hrk P pr hsplit U hU).1
  m1 := (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
  m2 := (ncShape I cd hcomp hrk P pr hsplit U hU).2.2
  c := ncC I cd hcomp hrk P pr hsplit U hU
  hs := by
    filter_upwards [ncGs_eventually I cd hcomp hrk P pr hsplit U hU] with s hs
    unfold ncC
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact stageLift_holds s _ _ 0 (st0Mat_holds _ _)

/-- **The genuine pin of the retained models** (tex 4150, 4153, 4391–4451): the no-chain
presentation, the retained stages, the actual Heegner inputs, the retained starting states with
the actual class and the paired functional of the start pins, and the chain matrices; every field
by definition. Kind: definition. -/
def noChainGenuineOf : NoChainGenuine D G (noChainCoreOf I cd hcomp hrk P pr hsplit U hU) where
  pres := noChainPresOf I
  Gs := ncGs I cd hcomp hrk P pr hsplit U hU
  hG := ncGs_eventually I cd hcomp hrk P pr hsplit U hU
  hpos := fun _ h => h.1
  inp := fun t _ => noChainE2InputsOf I cd hcomp hrk t
  st := ncSt I cd hcomp hrk P pr hsplit U hU
  hz := fun _ _ => rfl
  hlam := fun s _ => ⟨(P s).R, rfl⟩
  hc := fun _ h => dite_eq_left_of_eq_true (eq_true h)

end Build

end ZInQ.Contrib.OneProof.Ms7Mx.E9
