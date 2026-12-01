import ZInQKernel.Contrib.OneProof.RC.Even.KatoFullIwasawa
import ZInQKernel.Contrib.OneProof.KatoDeltaComponent

/-! # Kato's global objects: the algebra of double limits

* `katoKODbl tn tm`: for abelian groups `H(n, m)` with transitions `tn : H(n+1, m) → H(n, m)` and
  `tm : H(n, m+1) → H(n, m)`, the compatible families, i.e. `lim_n lim_m H(n, m)`.
* `katoKODblMod`: if a ring `Λ` acts on every level, compatibly with both transitions, the double
  limit is a `Λ`-module; `katoKODblHom`, `katoKODblIso` for levelwise maps and isomorphisms.
* `katoKORed`, `katoKOTheta n m : fullIwasawaRing →+* ℤ/2^m[G_n]`: the projections of
  `lim_k ℤ/2^k[(ℤ/2^{k+2})^×]` to the levels `(n, m)`, compatible with the reductions of the
  group and of the coefficients (`katoKOTheta_group`, `katoKOTheta_coeff`).
* `katoKOLevelAct`: a `ℤ/2^m[G]`-action on an abelian group killed by `2^m` from a group action
  by additive maps, and its compatibility with transitions (`katoKOLevelAct_compat`). -/

open CategoryTheory

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

universe u v

section Dbl

variable {H : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H n m)]
  (tn : ∀ n m, H (n + 1) m →+ H n m) (tm : ∀ n m, H n (m + 1) →+ H n m)

/-- **`lim_n lim_m H(n, m)`**: the families compatible with both transitions. -/
def katoKODbl : AddSubgroup (∀ n m, H n m) where
  carrier := {x | ∀ n m, tn n m (x (n + 1) m) = x n m ∧ tm n m (x n (m + 1)) = x n m}
  add_mem' {a b} ha hb n m := by
    refine ⟨?_, ?_⟩
    · change tn n m (a (n + 1) m + b (n + 1) m) = a n m + b n m
      rw [map_add, (ha n m).1, (hb n m).1]
    · change tm n m (a n (m + 1) + b n (m + 1)) = a n m + b n m
      rw [map_add, (ha n m).2, (hb n m).2]
  zero_mem' n m := ⟨map_zero (tn n m), map_zero (tm n m)⟩
  neg_mem' {a} ha n m := by
    refine ⟨?_, ?_⟩
    · change tn n m (-a (n + 1) m) = -a n m
      rw [map_neg, (ha n m).1]
    · change tm n m (-a n (m + 1)) = -a n m
      rw [map_neg, (ha n m).2]

theorem mem_katoKODbl {x : ∀ n m, H n m} :
    x ∈ katoKODbl tn tm ↔ ∀ n m, tn n m (x (n + 1) m) = x n m ∧ tm n m (x n (m + 1)) = x n m :=
  Iff.rfl

variable {Λ : Type v} [Ring Λ] (ψ : ∀ n m, Λ →+* AddMonoid.End (H n m))

/-- The actions commute with both transitions. -/
def KatoKOCompat : Prop :=
  (∀ n m (l : Λ) (x : H (n + 1) m), tn n m (ψ (n + 1) m l x) = ψ n m l (tn n m x)) ∧
    (∀ n m (l : Λ) (x : H n (m + 1)), tm n m (ψ n (m + 1) l x) = ψ n m l (tm n m x))

variable {tn tm ψ}

/-- The levelwise action on compatible families. -/
def katoKODblSMul (h : KatoKOCompat tn tm ψ) (l : Λ) (x : katoKODbl tn tm) : katoKODbl tn tm :=
  ⟨fun n m => ψ n m l (x.1 n m), fun n m =>
    ⟨by rw [h.1, ((mem_katoKODbl tn tm).mp x.2 n m).1],
      by rw [h.2, ((mem_katoKODbl tn tm).mp x.2 n m).2]⟩⟩

theorem katoKODblSMul_coe (h : KatoKOCompat tn tm ψ) (l : Λ) (x : katoKODbl tn tm) (n m : ℕ) :
    (katoKODblSMul h l x).1 n m = ψ n m l (x.1 n m) :=
  rfl

/-- **The double limit is a `Λ`-module** (levelwise action). -/
abbrev katoKODblModule (h : KatoKOCompat tn tm ψ) : Module Λ (katoKODbl tn tm) where
  smul := katoKODblSMul h
  one_smul x := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m 1 (x.1 n m) = x.1 n m
    rw [map_one]
    rfl)
  mul_smul l l' x := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m (l * l') (x.1 n m) = ψ n m l (ψ n m l' (x.1 n m))
    rw [map_mul]
    rfl)
  smul_zero l := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m l 0 = 0
    exact map_zero _)
  smul_add l x y := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m l (x.1 n m + y.1 n m) = ψ n m l (x.1 n m) + ψ n m l (y.1 n m)
    exact map_add _ _ _)
  add_smul l l' x := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m (l + l') (x.1 n m) = ψ n m l (x.1 n m) + ψ n m l' (x.1 n m)
    rw [map_add]
    rfl)
  zero_smul x := Subtype.ext (funext fun n => funext fun m => by
    change ψ n m 0 (x.1 n m) = 0
    rw [map_zero]
    rfl)

/-- The double limit as an object of `ModuleCat Λ`. -/
def katoKODblMod (h : KatoKOCompat tn tm ψ) : ModuleCat.{u} Λ :=
  @ModuleCat.of Λ _ (katoKODbl tn tm) _ (katoKODblModule h)

theorem katoKODblMod_smul_coe (h : KatoKOCompat tn tm ψ) (l : Λ) (x : katoKODblMod h)
    (n m : ℕ) : ((l • x : katoKODblMod h) : katoKODbl tn tm).1 n m =
      ψ n m l ((x : katoKODbl tn tm).1 n m) :=
  rfl

variable {H' : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H' n m)]
  {tn' : ∀ n m, H' (n + 1) m →+ H' n m} {tm' : ∀ n m, H' n (m + 1) →+ H' n m}
  {ψ' : ∀ n m, Λ →+* AddMonoid.End (H' n m)}

/-- Levelwise maps commuting with the transitions and the actions. -/
structure KatoKOIsHom (f : ∀ n m, H n m →+ H' n m) : Prop where
  fst : ∀ n m x, tn' n m (f (n + 1) m x) = f n m (tn n m x)
  snd : ∀ n m x, tm' n m (f n (m + 1) x) = f n m (tm n m x)
  act : ∀ n m (l : Λ) x, f n m (ψ n m l x) = ψ' n m l (f n m x)

variable (tn tm tn' tm' ψ ψ') in
/-- `KatoKOIsHom` with all data explicit. -/
abbrev KatoKOIsHom' (f : ∀ n m, H n m →+ H' n m) : Prop :=
  @KatoKOIsHom H _ tn tm Λ _ ψ H' _ tn' tm' ψ' f

/-- The map of double limits induced by levelwise maps. -/
def katoKODblFun (f : ∀ n m, H n m →+ H' n m) (hf : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ)
    (tn' := tn') (tm' := tm') (ψ' := ψ') f) : katoKODbl tn tm →+ katoKODbl tn' tm' where
  toFun x := ⟨fun n m => f n m (x.1 n m), fun n m =>
    ⟨by rw [hf.fst, ((mem_katoKODbl tn tm).mp x.2 n m).1],
      by rw [hf.snd, ((mem_katoKODbl tn tm).mp x.2 n m).2]⟩⟩
  map_zero' := Subtype.ext (funext fun n => funext fun m => map_zero (f n m))
  map_add' x y := Subtype.ext (funext fun n => funext fun m => map_add (f n m) _ _)

/-- The induced map as a `Λ`-linear map. -/
def katoKODblLin (h : KatoKOCompat tn tm ψ) (h' : KatoKOCompat tn' tm' ψ')
    (f : ∀ n m, H n m →+ H' n m) (hf : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ)
      (tn' := tn') (tm' := tm') (ψ' := ψ') f) :
    katoKODblMod h →ₗ[Λ] katoKODblMod h' where
  toFun := katoKODblFun f hf
  map_add' := map_add _
  map_smul' l _ := Subtype.ext (funext fun n => funext fun m => hf.act n m l _)

/-- **The `Λ`-linear map of double limits** induced by levelwise maps. -/
def katoKODblHom (h : KatoKOCompat tn tm ψ) (h' : KatoKOCompat tn' tm' ψ')
    (f : ∀ n m, H n m →+ H' n m) (hf : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ)
      (tn' := tn') (tm' := tm') (ψ' := ψ') f) :
    katoKODblMod h ⟶ katoKODblMod h' :=
  ModuleCat.ofHom (X := katoKODblMod h) (Y := katoKODblMod h') (katoKODblLin h h' f hf)

theorem katoKODblHom_apply (h : KatoKOCompat tn tm ψ) (h' : KatoKOCompat tn' tm' ψ')
    (f : ∀ n m, H n m →+ H' n m) (hf : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ)
      (tn' := tn') (tm' := tm') (ψ' := ψ') f) (x : katoKODblMod h) (n m : ℕ) :
    ((katoKODblHom h h' f hf).hom x : katoKODbl tn' tm').1 n m =
      f n m ((x : katoKODbl tn tm).1 n m) :=
  rfl

/-- **Levelwise isomorphisms give an isomorphism of double limits.** -/
def katoKODblIso (h : KatoKOCompat tn tm ψ) (h' : KatoKOCompat tn' tm' ψ')
    (e : ∀ n m, H n m ≃+ H' n m) (he : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ)
      (tn' := tn') (tm' := tm') (ψ' := ψ') fun n m => (e n m).toAddMonoidHom) :
    katoKODblMod h ≅ katoKODblMod h' where
  hom := katoKODblHom h h' _ he
  inv := katoKODblHom h' h (fun n m => (e n m).symm.toAddMonoidHom)
    { fst := fun n m x => (e n m).injective (by
        have h1 := he.fst n m ((e (n + 1) m).symm x)
        change tn' n m (e (n + 1) m ((e (n + 1) m).symm x)) =
          e n m (tn n m ((e (n + 1) m).symm x)) at h1
        rw [AddEquiv.apply_symm_apply] at h1
        change e n m (tn n m ((e (n + 1) m).symm x)) = e n m ((e n m).symm (tn' n m x))
        rw [AddEquiv.apply_symm_apply, ← h1])
      snd := fun n m x => (e n m).injective (by
        have h1 := he.snd n m ((e n (m + 1)).symm x)
        change tm' n m (e n (m + 1) ((e n (m + 1)).symm x)) =
          e n m (tm n m ((e n (m + 1)).symm x)) at h1
        rw [AddEquiv.apply_symm_apply] at h1
        change e n m (tm n m ((e n (m + 1)).symm x)) = e n m ((e n m).symm (tm' n m x))
        rw [AddEquiv.apply_symm_apply, ← h1])
      act := fun n m l x => (e n m).injective (by
        have h1 := he.act n m l ((e n m).symm x)
        change e n m (ψ n m l ((e n m).symm x)) = ψ' n m l (e n m ((e n m).symm x)) at h1
        rw [AddEquiv.apply_symm_apply] at h1
        change e n m ((e n m).symm (ψ' n m l x)) = e n m (ψ n m l ((e n m).symm x))
        rw [AddEquiv.apply_symm_apply, h1]) }
  hom_inv_id := by
    ext x
    exact Subtype.ext (funext fun n => funext fun m => (e n m).symm_apply_apply _)
  inv_hom_id := by
    ext x
    exact Subtype.ext (funext fun n => funext fun m => (e n m).apply_symm_apply _)

variable (tn tm ψ) in
/-- Compatibility of the actions transports along levelwise isomorphisms. -/
theorem katoKOCompat_of_equiv (e : ∀ n m, H n m ≃+ H' n m)
    (he : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ) (tn' := tn') (tm' := tm') (ψ' := ψ')
      fun n m => (e n m).toAddMonoidHom) (h' : KatoKOCompat tn' tm' ψ') :
    KatoKOCompat tn tm ψ := by
  have hf : ∀ n m x, tn' n m (e (n + 1) m x) = e n m (tn n m x) := he.fst
  have hs : ∀ n m x, tm' n m (e n (m + 1) x) = e n m (tm n m x) := he.snd
  have ha : ∀ n m l x, e n m (ψ n m l x) = ψ' n m l (e n m x) := he.act
  refine ⟨fun n m l x => (e n m).injective ?_, fun n m l x => (e n m).injective ?_⟩
  · rw [← hf, ha, h'.1, hf, ha]
  · rw [← hs, ha, h'.2, hs, ha]

end Dbl

section Reduce

theorem katoKO_dvd_group {n k : ℕ} (h : n ≤ k) : 2 ^ (n + 2) ∣ 2 ^ (k + 2) :=
  pow_dvd_pow 2 (by omega)

theorem katoKO_dvd_coeff {m k : ℕ} (h : m ≤ k) : 2 ^ m ∣ 2 ^ k :=
  pow_dvd_pow 2 h

/-- The reduction `G_k = (ℤ/2^{k+2})^× → G_n` for `n ≤ k`. -/
def katoKOGroupRed {n k : ℕ} (h : n ≤ k) : FullGroup k →* FullGroup n :=
  Units.map (ZMod.castHom (katoKO_dvd_group h) (ZMod (2 ^ (n + 2)))).toMonoidHom

theorem katoKOGroupRed_comp {n k l : ℕ} (h₁ : n ≤ k) (h₂ : k ≤ l) (u : FullGroup l) :
    katoKOGroupRed h₁ (katoKOGroupRed h₂ u) = katoKOGroupRed (h₁.trans h₂) u := by
  apply Units.ext
  change ZMod.castHom (katoKO_dvd_group h₁) (ZMod (2 ^ (n + 2)))
      (ZMod.castHom (katoKO_dvd_group h₂) (ZMod (2 ^ (k + 2))) (u : ZMod (2 ^ (l + 2)))) =
    ZMod.castHom (katoKO_dvd_group (h₁.trans h₂)) (ZMod (2 ^ (n + 2))) (u : ZMod (2 ^ (l + 2)))
  rw [← RingHom.comp_apply]
  exact congrArg (fun φ : ZMod (2 ^ (l + 2)) →+* ZMod (2 ^ (n + 2)) => φ _) (Subsingleton.elim _ _)

theorem katoKOGroupRed_succ (n : ℕ) (u : FullGroup (n + 1)) :
    katoKOGroupRed (Nat.le_succ n) u = fullGroupReduction n u := by
  apply Units.ext
  change ZMod.castHom (katoKO_dvd_group (Nat.le_succ n)) (ZMod (2 ^ (n + 2)))
      (u : ZMod (2 ^ (n + 1 + 2))) = ZMod.castHom (full_dvd n) (ZMod (2 ^ (n + 2)))
      (u : ZMod (2 ^ (n + 1 + 2)))
  rfl

/-- Any two ring maps between `ZMod`s agree. -/
theorem katoKO_zmod_cast_cast {a b c : ℕ} (h₁ : a ∣ b) (h₂ : b ∣ c) (h₃ : a ∣ c) (x : ZMod c) :
    ZMod.castHom h₁ (ZMod a) (ZMod.castHom h₂ (ZMod b) x) = ZMod.castHom h₃ (ZMod a) x := by
  rw [← RingHom.comp_apply]
  exact congrArg (fun φ : ZMod c →+* ZMod a => φ x) (Subsingleton.elim _ _)

/-- The reduction `ℤ/2^k[G_k] → ℤ/2^m[G_n]` for `n, m ≤ k`. -/
def katoKORed (k n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) :
    fullLevel k →+* MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) :=
  (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ m)) (katoKOGroupRed hn)).comp
    (MonoidAlgebra.mapRingHom (FullGroup k) (ZMod.castHom (katoKO_dvd_coeff hm) (ZMod (2 ^ m))))

theorem katoKORed_single (k n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) (u : FullGroup k)
    (r : ZMod (2 ^ k)) :
    katoKORed k n m hn hm (MonoidAlgebra.single u r) =
      MonoidAlgebra.single (katoKOGroupRed hn u) (ZMod.castHom (katoKO_dvd_coeff hm) _ r) := by
  simp [katoKORed]

/-- Two ring maps out of `ℤ/2^k[G]` agreeing on all `single u r` agree. -/
theorem katoKO_ringHom_ext {k : ℕ} {G : Type} [Monoid G] {S : Type*} [Semiring S]
    {f g : MonoidAlgebra (ZMod (2 ^ k)) G →+* S}
    (h : ∀ u r, f (MonoidAlgebra.single u r) = g (MonoidAlgebra.single u r)) : f = g :=
  MonoidAlgebra.ringHom_ext (fun r => h 1 r) (fun u => h u 1)

theorem katoKORed_comp_transition (k n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) :
    (katoKORed k n m hn hm).comp (fullTransition k) =
      katoKORed (k + 1) n m (hn.trans (Nat.le_succ k)) (hm.trans (Nat.le_succ k)) := by
  apply katoKO_ringHom_ext
  intro u r
  rw [RingHom.comp_apply, fullTransition_single, katoKORed_single, katoKORed_single,
    ← katoKOGroupRed_succ, katoKOGroupRed_comp]
  congr 1
  exact katoKO_zmod_cast_cast _ _ _ r

/-- The group reduction `ℤ/2^m[G_{n+1}] → ℤ/2^m[G_n]`. -/
def katoKOLevelGroup (n m : ℕ) :
    MonoidAlgebra (ZMod (2 ^ m)) (FullGroup (n + 1)) →+* MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ m)) (katoKOGroupRed (Nat.le_succ n))

/-- The coefficient reduction `ℤ/2^{m+1}[G_n] → ℤ/2^m[G_n]`. -/
def katoKOLevelCoeff (n m : ℕ) :
    MonoidAlgebra (ZMod (2 ^ (m + 1))) (FullGroup n) →+* MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) :=
  MonoidAlgebra.mapRingHom (FullGroup n) (ZMod.castHom (katoKO_dvd_coeff (Nat.le_succ m)) _)

theorem katoKOLevelGroup_comp_red (k n m : ℕ) (hn : n + 1 ≤ k) (hm : m ≤ k) :
    (katoKOLevelGroup n m).comp (katoKORed k (n + 1) m hn hm) =
      katoKORed k n m ((Nat.le_succ n).trans hn) hm := by
  apply katoKO_ringHom_ext
  intro u r
  rw [RingHom.comp_apply, katoKORed_single, katoKORed_single, katoKOLevelGroup,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, katoKOGroupRed_comp]

theorem katoKOLevelCoeff_comp_red (k n m : ℕ) (hn : n ≤ k) (hm : m + 1 ≤ k) :
    (katoKOLevelCoeff n m).comp (katoKORed k n (m + 1) hn hm) =
      katoKORed k n m hn ((Nat.le_succ m).trans hm) := by
  apply katoKO_ringHom_ext
  intro u r
  rw [RingHom.comp_apply, katoKORed_single, katoKORed_single, katoKOLevelCoeff,
    MonoidAlgebra.mapRingHom_single]
  congr 1
  exact katoKO_zmod_cast_cast _ _ _ r

theorem katoKORed_proj_succ (n m k : ℕ) (hn : n ≤ k) (hm : m ≤ k) (l : fullIwasawaRing) :
    katoKORed (k + 1) n m (hn.trans (Nat.le_succ k)) (hm.trans (Nat.le_succ k))
        (seqRingLimProj fullTransition (k + 1) l) =
      katoKORed k n m hn hm (seqRingLimProj fullTransition k l) := by
  rw [← seqRingLimProj_compat fullTransition k l, ← RingHom.comp_apply (katoKORed k n m hn hm),
    katoKORed_comp_transition]

/-- The image of `l ∈ lim_k ℤ/2^k[G_k]` in `ℤ/2^m[G_n]` does not depend on the level `k`. -/
theorem katoKORed_proj_eq (n m : ℕ) (l : fullIwasawaRing) :
    ∀ k (hn : n ≤ k) (hm : m ≤ k),
      katoKORed k n m hn hm (seqRingLimProj fullTransition k l) =
        katoKORed (max n m) n m (le_max_left n m) (le_max_right n m)
          (seqRingLimProj fullTransition (max n m) l) := by
  intro k hn hm
  induction k, (max_le hn hm : max n m ≤ k) using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [katoKORed_proj_succ n m k (le_trans (le_max_left n m) hk)
      (le_trans (le_max_right n m) hk)]
    exact ih _ _

/-- **The projection `Λ = lim_k ℤ/2^k[G_k] → ℤ/2^m[G_n]`.** -/
def katoKOTheta (n m : ℕ) : fullIwasawaRing →+* MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) :=
  (katoKORed (max n m) n m (le_max_left n m) (le_max_right n m)).comp
    (seqRingLimProj fullTransition (max n m))

theorem katoKOTheta_eq (n m k : ℕ) (hn : n ≤ k) (hm : m ≤ k) (l : fullIwasawaRing) :
    katoKOTheta n m l = katoKORed k n m hn hm (seqRingLimProj fullTransition k l) :=
  (katoKORed_proj_eq n m l k hn hm).symm

theorem katoKOTheta_group (n m : ℕ) (l : fullIwasawaRing) :
    katoKOLevelGroup n m (katoKOTheta (n + 1) m l) = katoKOTheta n m l := by
  rw [katoKOTheta, RingHom.comp_apply, ← RingHom.comp_apply, katoKOLevelGroup_comp_red,
    katoKOTheta_eq]

theorem katoKOTheta_coeff (n m : ℕ) (l : fullIwasawaRing) :
    katoKOLevelCoeff n m (katoKOTheta n (m + 1) l) = katoKOTheta n m l := by
  rw [katoKOTheta, RingHom.comp_apply, ← RingHom.comp_apply, katoKOLevelCoeff_comp_red,
    katoKOTheta_eq]

end Reduce

section LevelAct

variable {G : Type} [Group G] {X : Type u} [AddCommGroup X] (m : ℕ)

/-- `ℤ/2^m → End(X)` for `X` killed by `2^m`. -/
def katoKOScalar (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) : ZMod (2 ^ m) →+* AddMonoid.End X :=
  (Ideal.Quotient.lift (Ideal.span {((2 ^ m : ℕ) : ℤ)}) (Int.castRingHom (AddMonoid.End X))
    (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine DFunLike.ext _ _ fun x => ?_
      change (((b * ((2 ^ m : ℕ) : ℤ) : ℤ) : AddMonoid.End X) x) = 0
      rw [Int.cast_mul, Int.cast_natCast]
      change ((b : AddMonoid.End X) (((2 ^ m : ℕ) : AddMonoid.End X) x)) = 0
      rw [AddMonoid.End.natCast_apply, hX x, map_zero])).comp
    (Int.quotientSpanNatEquivZMod (2 ^ m)).symm.toRingHom

theorem katoKOScalar_eq (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (r : ZMod (2 ^ m)) :
    katoKOScalar m hX r = (r.val : AddMonoid.End X) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  exact map_natCast _ _

theorem katoKOScalar_apply (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (r : ZMod (2 ^ m)) (x : X) :
    katoKOScalar m hX r x = r.val • x := by
  rw [katoKOScalar_eq, AddMonoid.End.natCast_apply]

/-- **The `ℤ/2^m[G]`-action** on a group killed by `2^m`, from a group action by additive
maps. -/
def katoKOLevelAct (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (g : G →* AddMonoid.End X) :
    MonoidAlgebra (ZMod (2 ^ m)) G →+* AddMonoid.End X :=
  MonoidAlgebra.liftNCRingHom (katoKOScalar m hX) g fun r γ => by
    rw [katoKOScalar_eq]
    exact Nat.cast_commute _ _

theorem katoKOLevelAct_single (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (g : G →* AddMonoid.End X)
    (γ : G) (r : ZMod (2 ^ m)) (x : X) :
    katoKOLevelAct m hX g (MonoidAlgebra.single γ r) x = r.val • g γ x := by
  rw [katoKOLevelAct, MonoidAlgebra.liftNCRingHom_single]
  change katoKOScalar m hX r (g γ x) = _
  rw [katoKOScalar_apply]

theorem katoKOLevelAct_of (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (g : G →* AddMonoid.End X)
    (γ : G) (x : X) :
    katoKOLevelAct m hX g (MonoidAlgebra.single γ 1) x = g γ x := by
  rw [katoKOLevelAct_single]
  by_cases h : (2 ^ m : ℕ) = 1
  · have hx : x = 0 := by simpa [h] using hX x
    rw [hx, map_zero, smul_zero]
  · have : Fact (1 < 2 ^ m) := ⟨by
      have := Nat.one_le_two_pow (n := m)
      omega⟩
    rw [ZMod.val_one, one_smul]

/-- `y ↦ a • y` depends only on `a` modulo `N` on a group killed by `N`. -/
theorem katoKO_nsmul_mod {Y : Type*} [AddCommGroup Y] {N : ℕ} (hY : ∀ y : Y, N • y = 0)
    (a : ℕ) (y : Y) : (a % N) • y = a • y := by
  conv_rhs => rw [← Nat.mod_add_div a N]
  rw [add_smul, mul_comm, mul_smul, hY, smul_zero, add_zero]

variable {G' : Type} [Group G'] {X' : Type u} [AddCommGroup X'] {m' : ℕ}

/-- **Compatibility of the level actions with transitions**: if `t : X → X'` intertwines the
group actions along `ρ : G → G'`, it intertwines the `ℤ/2^m[G]`- and `ℤ/2^{m'}[G']`-actions along
any ring map sending `single γ r` to `single (ρ γ) (r mod 2^{m'})`. -/
theorem katoKOLevelAct_compat (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0)
    (hX' : ∀ x : X', (2 ^ m' : ℕ) • x = 0) (g : G →* AddMonoid.End X)
    (g' : G' →* AddMonoid.End X') (t : X →+ X') (ρ : G →* G') (d : 2 ^ m' ∣ 2 ^ m)
    (φ : MonoidAlgebra (ZMod (2 ^ m)) G →+* MonoidAlgebra (ZMod (2 ^ m')) G')
    (hφ : ∀ γ r, φ (MonoidAlgebra.single γ r) =
      MonoidAlgebra.single (ρ γ) (ZMod.castHom d (ZMod (2 ^ m')) r))
    (ht : ∀ γ x, t (g γ x) = g' (ρ γ) (t x)) (a : MonoidAlgebra (ZMod (2 ^ m)) G) (x : X) :
    t (katoKOLevelAct m hX g a x) = katoKOLevelAct m' hX' g' (φ a) (t x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    change t 0 = 0
    exact map_zero t
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    change t (katoKOLevelAct m hX g a x + katoKOLevelAct m hX g b x) =
      katoKOLevelAct m' hX' g' (φ a) (t x) + katoKOLevelAct m' hX' g' (φ b) (t x)
    rw [map_add, ha, hb]
  | single γ r =>
    rw [katoKOLevelAct_single, hφ, katoKOLevelAct_single, map_nsmul, ht, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.val_natCast, katoKO_nsmul_mod hX']

end LevelAct

section System

variable {H : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H n m)]
  (tn : ∀ n m, H (n + 1) m →+ H n m) (tm : ∀ n m, H n (m + 1) →+ H n m)
  (hX : ∀ n m (x : H n m), (2 ^ m : ℕ) • x = 0) (g : ∀ n m, FullGroup n →* AddMonoid.End (H n m))

/-- **The action of `Λ = lim_k ℤ/2^k[G_k]` on the level `(n, m)`**, through `ℤ/2^m[G_n]`. -/
def katoKOPsi (n m : ℕ) : fullIwasawaRing →+* AddMonoid.End (H n m) :=
  (katoKOLevelAct m (hX n m) (g n m)).comp (katoKOTheta n m)

/-- The `Λ`-actions are compatible with the transitions when the group actions are. -/
theorem katoKOPsi_compat
    (hgn : ∀ n m γ x, tn n m (g (n + 1) m γ x) = g n m (katoKOGroupRed (Nat.le_succ n) γ) (tn n m x))
    (hgm : ∀ n m γ x, tm n m (g n (m + 1) γ x) = g n m γ (tm n m x)) :
    KatoKOCompat tn tm (katoKOPsi hX g) := by
  refine ⟨fun n m l x => ?_, fun n m l x => ?_⟩
  · rw [katoKOPsi, katoKOPsi, RingHom.comp_apply, RingHom.comp_apply, ← katoKOTheta_group n m l]
    refine katoKOLevelAct_compat m (hX (n + 1) m) (hX n m) (g (n + 1) m) (g n m) (tn n m)
      (katoKOGroupRed (Nat.le_succ n)) dvd_rfl (katoKOLevelGroup n m) (fun γ r => ?_)
      (hgn n m) _ x
    rw [katoKOLevelGroup, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    congr 1
    exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
      (Subsingleton.elim (RingHom.id _) _)
  · rw [katoKOPsi, katoKOPsi, RingHom.comp_apply, RingHom.comp_apply, ← katoKOTheta_coeff n m l]
    refine katoKOLevelAct_compat (m + 1) (hX n (m + 1)) (hX n m) (g n (m + 1)) (g n m) (tm n m)
      (MonoidHom.id _) (katoKO_dvd_coeff (Nat.le_succ m)) (katoKOLevelCoeff n m)
      (fun γ r => ?_) (hgm n m) _ x
    rw [katoKOLevelCoeff, MonoidAlgebra.mapRingHom_single]
    rfl

end System


end ZInQ.Manuscript.RC.KatoSupport
