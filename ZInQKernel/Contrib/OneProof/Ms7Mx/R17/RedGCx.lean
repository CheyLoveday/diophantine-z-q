import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedCoch

/-!
# Reductions modulo two of relation-indexed complexes

A reduction `X → Y` of a complex over `ℤ₂` to a complex over `ℤ/2` is a family of semilinear
maps commuting with the differentials, onto in every degree, with kernel `2X`. Continuous
cochains (global and local), products, cones and the canonical truncation `τ_{≥2}` carry
reductions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedCoch

/-- A reduction modulo two of complexes. -/
structure RedHom (X : GCx ℤ_[2]) (Y : GCx (ZMod 2)) where
  f : ∀ n, X.X n →ₛₗ[PadicInt.toZMod (p := 2)] Y.X n
  comm : ∀ (i j : ℤ) (h : i + 1 = j) (x : X.X i), f j (X.d i j h x) = Y.d i j h (f i x)
  surj : ∀ n, Function.Surjective (f n)
  ker : ∀ n (x : X.X n), f n x = 0 → ∃ w, x = (2 : ℤ_[2]) • w

section Global

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction G M] [SMulCommClass G ℤ_[2] M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul G M]
  {A : Type} [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction G A]
  [SMulCommClass G (ZMod 2) A] [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul G A]
  (π : M →+ A) (hπ : IsRed π) (hcont : Continuous π)

/-- `red` as a semilinear map. -/
def redSL (n : ℕ) :
    (contCochains ℤ_[2] G M).X n →ₛₗ[PadicInt.toZMod (p := 2)] (contCochains (ZMod 2) G A).X n where
  toFun := red π hcont n
  map_add' := red_add π hcont n
  map_smul' r f := red_smul π hcont hπ n r f

/-- The degreewise reduction on the extension by zero. -/
def redNat : ∀ n : ℤ, natX (contCochains ℤ_[2] G M) n →ₛₗ[PadicInt.toZMod (p := 2)]
    natX (contCochains (ZMod 2) G A) n
  | Int.ofNat k => redSL π hπ hcont k
  | Int.negSucc _ => 0

/-- **Continuous cochains carry a reduction.** -/
def natRed (hequiv : ∀ (g : G) (m : M), π (g • m) = g • π m)
    (hdiv : ∀ {X : Type} [TopologicalSpace X] (u : X → M), Continuous u →
      (∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) → ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x) :
    RedHom (natCx (contCochains ℤ_[2] G M)) (natCx (contCochains (ZMod 2) G A)) where
  f := redNat π hπ hcont
  comm i j h x := by
    match i, j, h with
    | Int.ofNat k, Int.ofNat l, h =>
      obtain rfl : l = k + 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
      exact red_d π hcont hπ hequiv k x
    | Int.negSucc k, j, h =>
      change redNat π hπ hcont j 0 = 0
      exact map_zero _
    | Int.ofNat k, Int.negSucc l, h => exact absurd h (ofNat_add_one_ne_negSucc k l)
  surj n := by
    match n with
    | Int.ofNat k => exact red_surj π hcont hπ k
    | Int.negSucc k => exact fun y => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
  ker n x hx := by
    match n with
    | Int.ofNat k => exact red_ker π hcont hπ hdiv k x hx
    | Int.negSucc k => exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

end Global

section Pi

variable {ι : Type} {X : ι → GCx ℤ_[2]} {Y : ι → GCx (ZMod 2)}

/-- **Products of reductions.** -/
def piRed (R : ∀ v, RedHom (X v) (Y v)) : RedHom (piCx X) (piCx Y) where
  f n :=
    { toFun := fun x v => (R v).f n (x v)
      map_add' := fun x y => funext fun v => map_add _ _ _
      map_smul' := fun r x => funext fun v => map_smulₛₗ _ _ _ }
  comm i j h x := funext fun v => (R v).comm i j h (x v)
  surj n y := by
    choose x hx using fun v => (R v).surj n (y v)
    exact ⟨x, funext hx⟩
  ker n x hx := by
    choose w hw using fun v => (R v).ker n (x v) (congrFun hx v)
    exact ⟨w, funext hw⟩

end Pi

section Cone

variable {E EL : GCx ℤ_[2]} {E' EL' : GCx (ZMod 2)} (u : GHom E EL) (u' : GHom E' EL')
  (rE : RedHom E E') (rL : RedHom EL EL')
  (hu : ∀ (i j : ℤ) (h : i = j) (x : E.X i), rL.f j (u.f i j h x) = u'.f i j h (rE.f i x))

/-- **Cones of compatible reductions.** -/
def coneRed : RedHom (coneCx u) (coneCx u') where
  f n :=
    { toFun := fun x => ((rE.f n x.1, rL.f (n - 1) x.2) : coneT u' n)
      map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r x => Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _) }
  comm i j h x := by
    obtain ⟨e, z⟩ := x
    refine Prod.ext (rE.comm i j h e) ?_
    change rL.f (j - 1) (u.f i (j - 1) (by omega) e - EL.d (i - 1) (j - 1) (by omega) z) =
      u'.f i (j - 1) (by omega) (rE.f i e) - EL'.d (i - 1) (j - 1) (by omega) (rL.f (i - 1) z)
    rw [map_sub, hu, rL.comm]
  surj n y := by
    obtain ⟨e, he⟩ := rE.surj n y.1
    obtain ⟨z, hz⟩ := rL.surj (n - 1) y.2
    exact ⟨((e, z) : coneT u n), Prod.ext he hz⟩
  ker n x hx := by
    obtain ⟨w₁, hw₁⟩ := rE.ker n x.1 (congrArg Prod.fst hx)
    obtain ⟨w₂, hw₂⟩ := rL.ker (n - 1) x.2 (congrArg Prod.snd hx)
    exact ⟨((w₁, w₂) : coneT u n), Prod.ext hw₁ hw₂⟩

end Cone

section Trunc

variable {X : GCx ℤ_[2]} {Y : GCx (ZMod 2)} (r : RedHom X Y)

theorem truncSub_le (n : ℤ) : truncSub X n ≤ (truncSub Y n).comap (r.f n) := by
  unfold truncSub
  split_ifs with h1 h2
  · exact fun _ _ => trivial
  · rintro _ ⟨y, rfl⟩
    exact ⟨r.f 1 y, (r.comm 1 n _ y).symm⟩
  · exact bot_le

/-- **The canonical truncation of a reduction.** -/
def truncRed : RedHom (truncGe2 X) (truncGe2 Y) where
  f n := (truncSub X n).mapQ (truncSub Y n) (r.f n) (truncSub_le r n)
  comm i j h x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change (truncSub X j).mapQ (truncSub Y j) (r.f j) (truncSub_le r j)
          ((truncGe2 X).d i j h ((truncSub X i).mkQ x)) =
        (truncGe2 Y).d i j h ((truncSub Y i).mkQ (r.f i x))
      rw [truncGe2_d_mk, truncGe2_d_mk, Submodule.mkQ_apply, Submodule.mapQ_apply, r.comm]
      rfl
  surj n y := by
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨x, rfl⟩ := r.surj n y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  ker n x hx := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have h0 : r.f n x ∈ truncSub Y n := (Submodule.Quotient.mk_eq_zero _).mp hx
      unfold truncSub at h0
      split_ifs at h0 with h1 h2
      · refine ⟨0, ?_⟩
        rw [smul_zero]
        show (Submodule.Quotient.mk x : ↑(X.X n) ⧸ truncSub X n) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        unfold truncSub
        split_ifs
        trivial
      · obtain ⟨y, hy⟩ := h0
        obtain ⟨y', rfl⟩ := r.surj 1 y
        rw [← r.comm] at hy
        obtain ⟨w, hw⟩ := r.ker n (x - X.d 1 n (by omega) y') (by rw [map_sub, hy, sub_self])
        refine ⟨Submodule.Quotient.mk w, ?_⟩
        have e : (Submodule.Quotient.mk x : ↑(X.X n) ⧸ truncSub X n) =
            Submodule.Quotient.mk ((2 : ℤ_[2]) • w) := by
          rw [← hw, Submodule.Quotient.eq]
          rw [show x - (x - X.d 1 n (by omega) y') = X.d 1 n (by omega) y' by abel]
          unfold truncSub
          split_ifs
          exact ⟨y', rfl⟩
        exact e
      · rw [Submodule.mem_bot] at h0
        obtain ⟨w, rfl⟩ := r.ker n x h0
        exact ⟨Submodule.Quotient.mk w, rfl⟩

end Trunc

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx
