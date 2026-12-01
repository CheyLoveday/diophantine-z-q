import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.SelH0

/-!
# Invariants of `(A_i ⊗ T)(χ)` for a quadratic coefficient character

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4008; the coefficient
conventions of tex 2720–2760).

For an abelian group `T` killed by `2^i` with an action of a group `Γ`, and a coefficient
character `α : Γ → A_i^×` with values the integers `χ(g) = ±1` (`A_i = (ℤ/2^i)[t]/t^i`), the
power basis of `A_i` gives an additive isomorphism `A_i ⊗_ℤ T ≅ T^i` (`coefEquiv`) carrying the
action of `g` to `χ(g) · g` coordinatewise (`coefEquiv_smul`). Hence, for the action through any
map `φ : Γ' → Γ`,
`|(A_i ⊗ T)^{Γ'}| = |{t ∈ T : φ(g) t = χ(φ g) t ∀ g}|^i` (`card_coef_invariants`).

Applied to the genuine coefficient module `M_i = (E[2^i] ⊗ A_i)(χ_h)` (`invariantsCount_of_twist`):
`InvariantsCount G` follows from `TwistInvariantsCount G`, the order of the `χ_h`-eigenpoints of
`E[2^i](K_S)`. PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open Polynomial TensorProduct
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.CoefModules

section Generic

variable (i : ℕ) {T : Type} [AddCommGroup T]

/-- The power basis of `A_i` over `ℤ/2^i`. -/
abbrev acoefBasis : Module.Basis (Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim)
    (ZMod (2 ^ i)) (Acoef i) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).basis

theorem acoefBasis_dim : (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim = i := by
  rw [AdjoinRoot.powerBasis'_dim]
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp
  · have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow h.ne'⟩
    exact natDegree_X_pow i

/-- Integer multiplication as an additive map `ℤ → End(T)`. -/
def zhom : ℤ →+ (T →+ T) :=
  AddMonoidHom.mk' (fun k => (zsmulAddGroupHom k : T →+ T)) (fun a b => by
    ext t; simp [add_zsmul])

theorem zhom_apply (k : ℤ) (t : T) : zhom (T := T) k t = k • t := rfl

variable {i}

/-- On a group killed by `2^i`, `ℤ/2^i` acts: `c ↦ (t ↦ c · t)`. -/
def zsm (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) : ZMod (2 ^ i) →+ (T →+ T) :=
  ZMod.lift (2 ^ i) ⟨zhom, by ext t; simpa [zhom_apply] using hT t⟩

theorem zsm_intCast (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (k : ℤ) (t : T) :
    zsm hT (k : ZMod (2 ^ i)) t = k • t := by
  rw [zsm, ZMod.lift_coe]; rfl

theorem zsm_eq (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (c : ZMod (2 ^ i)) (t : T) :
    zsm hT c t = ((c.val : ℕ) : ℤ) • t := by
  have : c = (((c.val : ℕ) : ℤ) : ZMod (2 ^ i)) := by simp
  conv_lhs => rw [this]
  exact zsm_intCast hT _ t

/-- The coordinates `A_i ⊗_ℤ T → T^d` (`d = i`). -/
def coefE (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) :
    Acoef i ⊗[ℤ] T →ₗ[ℤ] (Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim → T) :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun a t => fun j => zsm hT ((acoefBasis i).repr a j) t)
    (fun a a' t => by
      funext j
      show zsm hT ((acoefBasis i).repr (a + a') j) t =
        zsm hT ((acoefBasis i).repr a j) t + zsm hT ((acoefBasis i).repr a' j) t
      rw [map_add, Finsupp.add_apply, map_add, AddMonoidHom.add_apply])
    (fun k a t => by
      funext j
      show zsm hT ((acoefBasis i).repr (k • a) j) t = k • zsm hT ((acoefBasis i).repr a j) t
      rw [map_zsmul, Finsupp.smul_apply, map_zsmul, AddMonoidHom.smul_apply])
    (fun a t t' => by
      funext j
      show zsm hT ((acoefBasis i).repr a j) (t + t') =
        zsm hT ((acoefBasis i).repr a j) t + zsm hT ((acoefBasis i).repr a j) t'
      rw [map_add])
    (fun k a t => by
      funext j
      show zsm hT ((acoefBasis i).repr a j) (k • t) = k • zsm hT ((acoefBasis i).repr a j) t
      rw [map_zsmul]))

theorem coefE_tmul (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (a : Acoef i) (t : T) :
    coefE hT (a ⊗ₜ t) = fun j => zsm hT ((acoefBasis i).repr a j) t := rfl

/-- The inverse `x ↦ Σ_j b_j ⊗ x_j`. -/
def coefF (x : Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim → T) :
    Acoef i ⊗[ℤ] T :=
  ∑ j, acoefBasis i j ⊗ₜ x j

theorem coefE_coefF (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (x) : coefE hT (coefF x) = x := by
  rw [coefF, map_sum]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · rw [coefE_tmul]
    dsimp only
    rw [Module.Basis.repr_self, Finsupp.single_eq_same,
      show (1 : ZMod (2 ^ i)) = ((1 : ℤ) : ZMod (2 ^ i)) by simp, zsm_intCast, one_zsmul]
  · intro j _ hj
    rw [coefE_tmul]
    dsimp only
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hj.symm, map_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ k) h

theorem coefF_coefE (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (m : Acoef i ⊗[ℤ] T) :
    coefF (coefE hT m) = m := by
  induction m using TensorProduct.inductionOn with
  | tmul a t =>
    rw [coefE_tmul, coefF]
    simp_rw [zsm_eq, ← TensorProduct.smul_tmul, ← Int.cast_smul_eq_zsmul (ZMod (2 ^ i))]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← TensorProduct.sum_tmul, (acoefBasis i).sum_repr]
  | add x y hx hy =>
    have : coefF (coefE hT (x + y)) = coefF (coefE hT x) + coefF (coefE hT y) := by
      rw [map_add, coefF, coefF, coefF, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply, TensorProduct.tmul_add]
    rw [this, hx, hy]

/-- **`A_i ⊗_ℤ T ≅ T^d`** for `T` killed by `2^i`. PROVED. -/
def coefEquiv (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) :
    Acoef i ⊗[ℤ] T ≃ (Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := ZMod (2 ^ i)) i)).dim → T) where
  toFun := coefE hT
  invFun := coefF
  left_inv := coefF_coefE hT
  right_inv := coefE_coefF hT

variable {Γ : Type} [Group Γ] [DistribMulAction Γ T]

theorem zsm_smul (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (c : ZMod (2 ^ i)) (g : Γ) (t : T) :
    zsm hT c (g • t) = g • zsm hT c t := by
  rw [zsm_eq, zsm_eq]
  exact (smul_comm g (((c.val : ℕ) : ℤ)) t).symm

/-- **The coordinates carry the action of `g` to `χ(g) · g`.** PROVED. -/
theorem coefEquiv_smul (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (α : Γ →* (Acoef i)ˣ)
    (χ : Γ →* ℤˣ) (hα : ∀ g, ((α g : (Acoef i)ˣ) : Acoef i) = (((χ g : ℤˣ) : ℤ) : Acoef i))
    (g : Γ) (m : CoefMod (Acoef i) α T) :
    coefE hT (g • m : CoefMod (Acoef i) α T) =
      fun j => ((χ g : ℤˣ) : ℤ) • (g • coefE hT m j) := by
  induction m using TensorProduct.inductionOn with
  | tmul a t =>
    have h1 := CoefMod.smul_tmul (Acoef i) α T g a t
    change coefE hT (g • ((CoefMod.equiv (Acoef i) α T) (a ⊗ₜ t))) = _
    rw [h1]
    change coefE hT ((((α g : (Acoef i)ˣ) : Acoef i) * a) ⊗ₜ (g • t)) = _
    rw [coefE_tmul, hα, ← zsmul_eq_mul]
    funext j
    rw [map_zsmul, Finsupp.smul_apply, map_zsmul, AddMonoidHom.smul_apply, zsm_smul]
    rfl
  | add x y hx hy =>
    have hx' : coefE hT (CoefMod.act (Acoef i) α T g x) =
        fun j => ((χ g : ℤˣ) : ℤ) • (g • coefE hT x j) := hx
    have hy' : coefE hT (CoefMod.act (Acoef i) α T g y) =
        fun j => ((χ g : ℤˣ) : ℤ) • (g • coefE hT y j) := hy
    change coefE hT (CoefMod.act (Acoef i) α T g (x + y)) = _
    have e : CoefMod.act (Acoef i) α T g (x + y) =
        CoefMod.act (Acoef i) α T g x + CoefMod.act (Acoef i) α T g y :=
      map_add (CoefMod.act (Acoef i) α T g) x y
    rw [e]
    erw [map_add (coefE hT)]
    rw [hx', hy']
    funext j
    simp only [map_add, Pi.add_apply, smul_add]

/-- **The invariants of `(A_i ⊗ T)(α)` under the action through `φ`**:
`|{m : φ(g) m = m ∀ g}| = |{t : φ(g) t = χ(φ g) t ∀ g}|^i`. PROVED. -/
theorem card_coef_invariants (hT : ∀ t : T, ((2 : ℤ) ^ i) • t = 0) (α : Γ →* (Acoef i)ˣ)
    (χ : Γ →* ℤˣ) (hα : ∀ g, ((α g : (Acoef i)ˣ) : Acoef i) = (((χ g : ℤˣ) : ℤ) : Acoef i))
    {Γ' : Type} (φ : Γ' → Γ) :
    Nat.card {m : CoefMod (Acoef i) α T // ∀ g, φ g • m = m} =
      Nat.card {t : T // ∀ g, φ g • t = ((χ (φ g) : ℤˣ) : ℤ) • t} ^ i := by
  have key : ∀ m : CoefMod (Acoef i) α T, (∀ g, φ g • m = m) ↔
      ∀ j, ∀ g, φ g • coefE hT m j = ((χ (φ g) : ℤˣ) : ℤ) • coefE hT m j := by
    intro m
    constructor
    · intro h j g
      have hh : ((χ (φ g) : ℤˣ) : ℤ) • (φ g • coefE hT m j) = coefE hT m j :=
        congrFun ((coefEquiv_smul hT α χ hα (φ g) m).symm.trans
          (congrArg (coefE hT) (h g))) j
      calc φ g • coefE hT m j = ((χ (φ g) : ℤˣ) : ℤ) • ((χ (φ g) : ℤˣ) : ℤ) •
            (φ g • coefE hT m j) := by rw [smul_smul, Int.units_coe_mul_self, one_smul]
        _ = ((χ (φ g) : ℤˣ) : ℤ) • coefE hT m j := by rw [hh]
    · intro h g
      apply (coefEquiv hT).injective
      change coefE hT (φ g • m : CoefMod (Acoef i) α T) = coefE hT m
      rw [coefEquiv_smul hT α χ hα]
      funext j
      rw [h j g, smul_smul, Int.units_coe_mul_self, one_smul]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight key).trans
    (Equiv.subtypeEquiv (q := fun x => ∀ j, ∀ g, φ g • x j = ((χ (φ g) : ℤˣ) : ℤ) • x j)
      (coefEquiv hT) (fun m => Iff.rfl)))]
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun _ => T)
    (p := fun _ t => ∀ g, φ g • t = ((χ (φ g) : ℤˣ) : ℤ) • t)), Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, acoefBasis_dim]

end Generic

section Application

open NumberField ZInQ.Contrib.RC53Assist.Calibration ZInQ.Manuscript.RC.SelmerComplex

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- **GLUE: the `χ_h`-eigenpoints of `E[2^i](K_S)` are the rational `2^i`-torsion of the twist**:
`|{P ∈ E[2^i](K_S) : σ P = χ_h(σ) P ∀ σ ∈ G_{K,S}}| = |E^{(h)}(K)[2^i]|` (the action through the
restriction `G_{K,S} → G_{K,S}` of the identity inclusion `S ⊆ S`). Content: the twist
identification `E^{(h)}[2^i] ≅ E[2^i]` over `K_S` (`twistTors`, with `σ(φ P) = χ_h(σ) φ(σ P)`) and
descent of `G_{K,S}`-fixed `K_S`-points to `K`-points. -/
def TwistInvariantsCount (G : GenuineKummerData K E₀ hZ) : Prop :=
  ∀ i : ℕ, Nat.card {t : TorsS K G.S G.W ((2 ^ i : ℕ) : ℤ) //
    ∀ g : GKS K G.S, inflMap K (subset_refl G.S) g • t =
      ((quadChar G.s G.hs G.hs0 (inflMap K (subset_refl G.S) g) : ℤˣ) : ℤ) • t} =
    Nat.card (tors2 G i)

/-- The central character is the quadratic character, as integers in `A_i`. PROVED. -/
theorem centralChar_val {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} (i : ℕ)
    (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0) (g : GKS K S) :
    ((centralChar i s hs hs0 g : (Acoef i)ˣ) : Acoef i) =
      (((quadChar s hs hs0 g : ℤˣ) : ℤ) : Acoef i) := by
  simp [centralChar, alphaChar, charMul_apply, movingCharS,
    ZInQ.Manuscript.RC.HeegnerAlgebra.movingChar, intUnitsTo]

/-- **`InvariantsCount` from the twist eigenpoint count.** PROVED. -/
theorem invariantsCount_of_twist (G : GenuineKummerData K E₀ hZ) (h : TwistInvariantsCount G) :
    InvariantsCount G := by
  intro i
  have hT : ∀ t : TorsS K G.S G.W ((2 ^ i : ℕ) : ℤ), ((2 : ℤ) ^ i) • t = 0 := by
    intro t
    apply Subtype.ext
    have := (mem_torsionBy' _ _).1 t.2
    simp at this ⊢
  rw [← h i]
  exact card_coef_invariants hT (centralChar i G.s G.hs G.hs0) (quadChar G.s G.hs G.hs0)
    (fun g => centralChar_val i G.s G.hs G.hs0 g) (inflMap K (subset_refl G.S))

end Application

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
