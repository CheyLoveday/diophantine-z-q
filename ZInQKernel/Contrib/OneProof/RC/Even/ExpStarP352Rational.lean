import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarLocalTwoV2
import ZInQKernel.Contrib.OneProof.GaloisKummerQuotients
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaHTwist

/-!
# The integral Bloch–Kato equality at `2` from its rational form

Bloch–Kato (*L-functions and Tamagawa numbers of motives*, Grothendieck Festschrift I, 1990) state on p. 352,
right after (3.2), without proof, that for the Tate module `T` of an abelian variety `A` over a `p`-adic field
`K` the subgroups `H¹_e(K, T) = H¹_f(K, T) = H¹_g(K, T)` of `H¹(K, T)` coincide and equal the image of `A(K)`;
here `H¹_*(K, T) := ι⁻¹(H¹_*(K, V))` by (3.7.3), p. 354. What they prove, on p. 361, is

* (3.11.1): `∂ : A(K) ⊗ ℚ ≅ H¹_e(K, V)` (rational; a sketch), and
* (3.11.2): `H¹_e(K, T) = H¹_f(K, T) = H¹_g(K, T)`.

This file states the consequence of these two at `K = ℚ₂`, `A = E`, `T = T₂E` that is used,
`BlochKatoP352Rational`: `H¹_g(ℚ₂, V₂E)` is the `ℚ₂`-span of the image of the Kummer submodule `KΩ2`; and
derives from it the integral statement in the form consumed by the local data at `2`
(`p352_of_rational_one`, `p352_of_rational`):

  `y ∈ KΩ2 ↔ rat (β y) ∈ H¹_g(ℚ₂, V₂E)`.

The derivation uses three steps, all proved here or already proved:

* the Kummer submodule `KΩ2` of `lim_n H¹(ℚ₂, E[2ⁿ])` is the image of `lim_n A/2ⁿA` (`kummerCompletionEquiv`);
* `KΩ2` is saturated (`KΩ2_saturated`): if `2ᵐ y ∈ KΩ2` then `y ∈ KΩ2`, from the exactness of
  `H¹(ℚ₂, E[2ⁿ]) → H¹(ℚ₂, E(ℚ̄₂))` at the Kummer image (`mem_kummerRange_iff`) and the compatibility of the
  inclusions with multiplication by `2` (`extMap_torsIncl_torsU`); in particular the torsion lies in `KΩ2`;
* the kernel of `rat ∘ β` is torsion (`rat_ker_torsion`, `β` an isomorphism), and every element of the
  `ℚ₂`-span of a `ℤ₂`-stable subgroup has a `2`-power multiple in it (`exists_two_pow_smul_mem_of_mem_span`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.CloudB3RC53

attribute [local instance] hasExt_gp2 FinSys.md

/-! ## The Kummer sequence on `H¹` -/

section Kummer

variable (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
  [IsAlgClosed Ω] [E.IsElliptic] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [HasExt (DiscMod H)] (ρ : H →* Gal(Ω/F))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer Gal(Ω/F) z : Set Gal(Ω/F))))

/-- **The Kummer image is the kernel of `H¹(H, E[2ⁿ](Ω)) → H¹(H, E(Ω))`** (PROVED: exactness of the long exact
sequence of the Kummer sequence at `H¹(H, E[2ⁿ](Ω))`). -/
theorem mem_kummerRange_iff (n : ℕ) (y : Ext (trivialZDisc H) (torsMod E ρ hρ n) 1) :
    y ∈ kummerRange E ρ hρ n ↔ extMap (trivialZDisc H) 1 (torsIncl E ρ hρ n) y = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    have h0 : (kummerClass E ρ hρ n).comp (Ext.mk₀ (torsIncl E ρ hρ n)) (add_zero 1) = 0 :=
      (kummerSC_shortExact E ρ hρ n).extClass_comp
    rw [extMap_apply, kummerMap_apply, Ext.comp_assoc_of_third_deg_zero, h0, Ext.comp_zero]
  · intro hy
    rw [extMap_apply] at hy
    obtain ⟨x₃, hx₃⟩ : ∃ x₃ : Ext (trivialZDisc H) (ptsMod E ρ hρ) 0,
        x₃.comp (kummerClass E ρ hρ n) (zero_add 1) = y :=
      Ext.covariant_sequence_exact₁ (X := trivialZDisc H) (kummerSC_shortExact E ρ hρ n) y hy
        (zero_add 1)
    refine ⟨Ext.homEquiv₀ x₃, ?_⟩
    rw [kummerMap_apply, Ext.mk₀_homEquiv₀_apply]
    exact hx₃

omit [IsAlgClosed Ω] [E.IsElliptic] in
/-- **The inclusions and multiplication by `2`** (PROVED): `incl_n ∘ u_* = 2 · incl_{n+1}` on
`H¹(H, E[2ⁿ⁺¹](Ω))`. -/
theorem extMap_torsIncl_torsU (n : ℕ) (x : Ext (trivialZDisc H) (torsMod E ρ hρ (n + 1)) 1) :
    extMap (trivialZDisc H) 1 (torsIncl E ρ hρ n) (extMap (trivialZDisc H) 1 (torsU E ρ hρ n) x) =
      2 • extMap (trivialZDisc H) 1 (torsIncl E ρ hρ (n + 1)) x := by
  rw [← extMap_comp, torsU_torsIncl, extMap_comp, extMap_add, extMap_id, two_nsmul]

/-- **Saturation of the Kummer images along a compatible family** (PROVED): if `(Yₙ)` is compatible under
multiplication by `2` and `2ᵐ Yₙ` is a Kummer class for every `n`, then every `Yₙ` is a Kummer class. -/
theorem kummerRange_saturated (Y : ∀ n : ℕ, Ext (trivialZDisc H) (torsMod E ρ hρ n) 1)
    (hY : ∀ n : ℕ, extMap (trivialZDisc H) 1 (torsU E ρ hρ n) (Y (n + 1)) = Y n) (m : ℕ)
    (hm : ∀ n : ℕ, (2 ^ m) • Y n ∈ kummerRange E ρ hρ n) (n : ℕ) : Y n ∈ kummerRange E ρ hρ n := by
  have key : ∀ k : ℕ, extMap (trivialZDisc H) 1 (torsIncl E ρ hρ n) (Y n) =
      (2 ^ k) • extMap (trivialZDisc H) 1 (torsIncl E ρ hρ (n + k)) (Y (n + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, ← hY (n + k), extMap_torsIncl_torsU, smul_smul, ← pow_succ]
      rfl
  refine (mem_kummerRange_iff E ρ hρ n (Y n)).mpr ?_
  have h := (mem_kummerRange_iff E ρ hρ (n + m) _).mp (hm (n + m))
  rw [map_nsmul] at h
  rw [key m]
  exact h

end Kummer

/-! ## Saturation of the Kummer submodule -/

section Saturation

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hfin : ∀ n : ℕ, Finite (Ext (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

omit [E.IsElliptic] in
/-- The levels of `2ᵐ y` (PROVED, by definition). -/
theorem sysΩ2_nsmul_apply (y : (sysΩ2 E hfin).L) (m n : ℕ) :
    ((m • y : (sysΩ2 E hfin).L) : ∀ k, (sysΩ2 E hfin).X k) n = m • (y : ∀ k, (sysΩ2 E hfin).X k) n :=
  rfl

omit [E.IsElliptic] in
/-- The levels of a compatible family (PROVED, by definition of the limit). -/
theorem sysΩ2_level (y : (sysΩ2 E hfin).L) (n : ℕ) :
    extMap (trivialZDisc (Gp 2)) 1 (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n)
        ((y : ∀ k, (sysΩ2 E hfin).X k) (n + 1)) = (y : ∀ k, (sysΩ2 E hfin).X k) n :=
  y.2 n

/-- **`KΩ2` is saturated** (PROVED): if `2ᵐ y` lies in the Kummer submodule, so does `y`. -/
theorem KΩ2_saturated (y : (sysΩ2 E hfin).L) (m : ℕ) (hy : (2 ^ m) • y ∈ KΩ2 E hfin) :
    y ∈ KΩ2 E hfin :=
  fun n => kummerRange_saturated E (MonoidHom.id (Gp 2)) isOpenStab2
    (fun k => (y : ∀ k, (sysΩ2 E hfin).X k) k) (fun k => sysΩ2_level E hfin y k) m (fun k => hy k) n

/-- **The torsion of `lim_n H¹(ℚ₂, E[2ⁿ])` lies in `KΩ2`** (PROVED, from saturation). -/
theorem KΩ2_of_two_pow_smul_eq_zero (y : (sysΩ2 E hfin).L) (m : ℕ) (hy : (2 ^ m) • y = 0) :
    y ∈ KΩ2 E hfin :=
  KΩ2_saturated E hfin y m (hy ▸ (KΩ2 E hfin).zero_mem)

/-- Saturation with the scalar `2ᵐ ∈ ℤ₂` (PROVED). -/
theorem KΩ2_saturated_padicInt (y : (sysΩ2 E hfin).L) (m : ℕ) (hy : ((2 : ℤ_[2]) ^ m) • y ∈ KΩ2 E hfin) :
    y ∈ KΩ2 E hfin := by
  refine KΩ2_saturated E hfin y m ?_
  have h : ((2 : ℤ_[2]) ^ m) • y = (2 ^ m : ℕ) • y := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2]]
    push_cast
    rfl
  rw [← h]
  exact hy

end Saturation

/-! ## `ℚ₂`-spans of `ℤ₂`-stable subgroups -/

/-- Every element of `ℚ₂` has a `2`-power multiple in `ℤ₂` (PROVED). -/
theorem exists_two_pow_mul_padicInt (q : ℚ_[2]) : ∃ (j : ℕ) (c : ℤ_[2]), (c : ℚ_[2]) = 2 ^ j * q := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖q‖ (by norm_num : (1 : ℝ) < 2)
  have hle : ‖(2 : ℚ_[2]) ^ j * q‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
      have := Padic.norm_p (p := 2)
      exact_mod_cast this
    rw [h2, inv_pow]
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hj.le
  exact ⟨j, ⟨(2 : ℚ_[2]) ^ j * q, hle⟩, rfl⟩

/-- **A `2`-power multiple of every element of the `ℚ₂`-span of a `ℤ₂`-stable subgroup lies in it** (PROVED). -/
theorem exists_two_pow_smul_mem_of_mem_span {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (X : AddSubgroup V) (hX : ∀ (c : ℤ_[2]) (v : V), v ∈ X → ((c : ℚ_[2]) • v) ∈ X)
    {v : V} (hv : v ∈ Submodule.span ℚ_[2] (X : Set V)) : ∃ k : ℕ, ((2 : ℚ_[2]) ^ k) • v ∈ X := by
  have hX2 : ∀ (k : ℕ) (w : V), w ∈ X → ((2 : ℚ_[2]) ^ k) • w ∈ X := fun k w hw => by
    have := hX ((2 : ℤ_[2]) ^ k) w hw
    push_cast at this
    exact this
  induction hv using Submodule.span_induction with
  | mem w hw => exact ⟨0, by simpa using hw⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨k₁, hk₁⟩ := ha
    obtain ⟨k₂, hk₂⟩ := hb
    refine ⟨k₁ + k₂, ?_⟩
    rw [smul_add]
    refine X.add_mem ?_ ?_
    · have := hX2 k₂ _ hk₁
      rwa [smul_smul, ← pow_add, add_comm k₂ k₁] at this
    · have := hX2 k₁ _ hk₂
      rwa [smul_smul, ← pow_add] at this
  | smul q a _ ha =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨j, c, hc⟩ := exists_two_pow_mul_padicInt q
    refine ⟨j + k, ?_⟩
    have := hX c _ hk
    rw [hc, smul_smul] at this
    rw [smul_smul]
    convert this using 2
    ring

/-! ## The integral statement from the rational one -/

section Rational

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {hfin : ∀ n : ℕ, Finite (Ext (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)}

/-- **Bloch–Kato (3.11.1) and (3.11.2) at `ℚ₂` for `E`** (LEAF): `H¹_g(ℚ₂, V₂E)` is the `ℚ₂`-span of the image of
the Kummer submodule `KΩ2 ⊆ lim_n H¹(ℚ₂, E[2ⁿ])` under `rat ∘ β`.

Source, at `K = ℚ₂`, `A = E`, `T = T₂E` (Bloch–Kato, *L-functions and Tamagawa numbers of motives*):
* (3.11.1), p. 361, `∂ : A(K) ⊗ ℚ ≅ H¹_e(K, V)`, the image part only (C-sketch);
* (3.11.2), p. 361, `H¹_e(K, T) = H¹_g(K, T)`, with `H¹_*(K, T) := ι⁻¹(H¹_*(K, V))` ((3.7.3), p. 354) (C).

Reading steps:
* (3.11.2) gives `H¹_e(K, V) = H¹_g(K, V)`, because every class of `H¹(K, V)` has a `2`-power multiple in the
  image of `H¹(K, T)` (`rat_span`) (our step);
* `KΩ2` is the image `∂(A(ℚ₂)^∧)` of `A(ℚ₂)^∧ = lim_n A(ℚ₂)/2ⁿ` (`kummerCompletionEquiv`) (PROVED);
* the `ℚ₂`-spans of `∂(A(ℚ₂))` and `∂(A(ℚ₂)^∧)` agree because `A(ℚ₂) → A(ℚ₂)^∧` is onto: `A(ℚ₂)` has a subgroup of
  finite index isomorphic to `ℤ₂` (Milne, *Arithmetic Duality Theorems*, I Lemma 3.3) (C; our step). -/
def BlochKatoP352Rational (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hfin : ∀ n : ℕ, Finite (Ext (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (β : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z (T2E E)) : Prop :=
  ZInQ.Contrib.PAdicHodge.H1g (V2E E) =
    Submodule.span ℚ_[2] (ratV2 E '' (β '' (KΩ2 E hfin : Set (sysΩ2 E hfin).L)))

/-- **The integral statement from the rational one** (PROVED), abstractly: for a `ℤ₂`-isomorphism `β`, a semilinear
map `r` into a `ℚ₂`-space whose kernel is `2`-power torsion, and a saturated submodule `K`, `r (β y)` lies in the
`ℚ₂`-span of `r (β K)` exactly when `y ∈ K`. -/
theorem mem_iff_of_span_saturated {M HT HV : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [AddCommGroup HT] [Module ℤ_[2] HT] [AddCommGroup HV] [Module ℚ_[2] HV]
    (β : M ≃ₗ[ℤ_[2]] HT) (r : HT →+ HV) (hr : ∀ (c : ℤ_[2]) (x : HT), r (c • x) = (c : ℚ_[2]) • r x)
    (hker : ∀ x : HT, r x = 0 → ∃ j : ℕ, ((2 : ℤ_[2]) ^ j) • x = 0)
    (K : Submodule ℤ_[2] M) (hsat : ∀ (y : M) (m : ℕ), ((2 : ℤ_[2]) ^ m) • y ∈ K → y ∈ K) (y : M) :
    r (β y) ∈ Submodule.span ℚ_[2] (r '' (β '' (K : Set M))) ↔ y ∈ K := by
  constructor
  · intro hy
    let f : K →+ HV := r.comp (β.toLinearMap.toAddMonoidHom.comp K.subtype.toAddMonoidHom)
    have hf : ∀ z : K, f z = r (β (z : M)) := fun _ => rfl
    have hXset : (f.range : Set HV) = r '' (β '' (K : Set M)) := by
      ext v
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨β (z : M), ⟨z, z.2, rfl⟩, (hf z).symm⟩
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨z, hz⟩, hf ⟨z, hz⟩⟩
    have hX : ∀ (c : ℤ_[2]) (v : HV), v ∈ f.range → ((c : ℚ_[2]) • v) ∈ f.range := by
      rintro c v ⟨z, rfl⟩
      refine ⟨c • z, ?_⟩
      rw [hf, hf, Submodule.coe_smul, map_smul, hr]
    rw [← hXset] at hy
    obtain ⟨k, z, hzw⟩ := exists_two_pow_smul_mem_of_mem_span f.range hX hy
    rw [hf] at hzw
    have hc : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ k := by
      push_cast
      rfl
    have hdiff : r (β (((2 : ℤ_[2]) ^ k) • y - (z : M))) = 0 := by
      rw [map_sub, map_sub, map_smul, hr, hc, hzw, sub_self]
    obtain ⟨j, hj⟩ := hker _ hdiff
    rw [← map_smul, ← map_zero β] at hj
    have hj' := β.injective hj
    refine hsat y (j + k) ?_
    have hsum : ((2 : ℤ_[2]) ^ (j + k)) • y = ((2 : ℤ_[2]) ^ j) • (z : M) := by
      rw [smul_sub, sub_eq_zero] at hj'
      rw [pow_add, mul_smul]
      exact hj'
    rw [hsum]
    exact K.smul_mem _ z.2
  · intro hy
    exact Submodule.subset_span ⟨β y, ⟨y, hy, rfl⟩, rfl⟩

/-- **The integral statement from the rational one, for one curve** (PROVED). -/
theorem p352_of_rational_one (β : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z (T2E E))
    (hr : BlochKatoP352Rational E hfin β) (y : (sysΩ2 E hfin).L) :
    y ∈ KΩ2 E hfin ↔ ratV2 E (β y) ∈ ZInQ.Contrib.PAdicHodge.H1g (V2E E) := by
  have hrs : ∀ (c : ℤ_[2]) (x : ZInQ.Contrib.PAdicHodge.H1Z (T2E E)),
      ratV2 E (c • x) = (c : ℚ_[2]) • ratV2 E x := fun c x =>
    ZInQ.Contrib.PAdicHodge.rat_smul (T := T2E E) (V := V2E E) (iotaE E) (iotaE_smul E)
      (continuous_iotaE E) (iotaE_equivariant E) c x
  have hker : ∀ x : ZInQ.Contrib.PAdicHodge.H1Z (T2E E), ratV2 E x = 0 →
      ∃ j : ℕ, ((2 : ℤ_[2]) ^ j) • x = 0 := fun x hx => by
    obtain ⟨j, hj⟩ := ZInQ.Contrib.PAdicHodge.rat_ker_torsion (T := T2E E) (V := V2E E) (iotaE E)
      (iotaE_smul E) (continuous_iotaE E) (iotaE_equivariant E) (iotaE_injective E) (iotaE_span E) x hx
    exact ⟨j, by exact_mod_cast hj⟩
  have h := mem_iff_of_span_saturated β (ratV2 E) hrs hker (KΩ2 E hfin)
    (KΩ2_saturated_padicInt E hfin) y
  rw [BlochKatoP352Rational] at hr
  rw [hr]
  exact h.symm

end Rational

/-- **The integral Bloch–Kato statement for the family of odd twists from the rational leaf** (PROVED): the form of
the argument of the local data at `2` (`loc2V2Fam`), with `β = katoBetaHFam`. -/
theorem p352_of_rational {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
    (hfin : ∀ (h : ℤ), Odd h → ∀ n : ℕ, Finite (Ext (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hr : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (hE h hh) (hfin h hh) (katoBetaHFam hE hfin h hh)) :
    ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (hE h hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (hE h hh) (katoBetaHFam hE hfin h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)) :=
  fun h hh y => @p352_of_rational_one (ellE ℓ h) (hE h hh) (hfin h hh) (katoBetaHFam hE hfin h hh) (hr h hh) y

end ZInQ.Manuscript.RC.Even.ExpStar
