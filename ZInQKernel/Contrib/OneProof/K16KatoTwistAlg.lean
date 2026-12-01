import ZInQKernel.Contrib.OneProof.K16KatoModular
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects

/-! # The cyclotomic twist on `Λ = lim_k ℤ/2^k[G_k]`, algebraic part

* `katoTw_chi_kappa` (PROVED): for `σ ∈ Gal(Ω/ℚ)`, the cyclotomic character of `G_n = Gal(K_n/ℚ)`
  (`deltaCChi`, for the fixed root `ζ_{2^{n+2}} ∈ K_n`) at the restriction `q_n σ` is the
  `2`-adic cyclotomic character `κ(σ)` modulo `2^{n+2}`.
* `katoTwistBy ν`: for a monoid map `ν : G → R`, the ring endomorphism of `R[G]` with
  `single γ r ↦ single γ (r · ν γ)`; `katoTwistBy_comp`: `twist_ν ∘ twist_ν' = twist_{ν ν'}`.
* `katoTwNu n m h`: `γ ↦ γ⁻¹ mod 2^m` on `G_n = (ℤ/2^{n+2})ˣ` (`m ≤ n + 2`), `katoTwNuInv`:
  `γ ↦ γ mod 2^m`.
* `katoTwEquiv` (PROVED): the ring automorphism of `fullIwasawaRing = lim_k ℤ/2^k[G_k]` which is
  `katoTwistBy (katoTwNu k k _)` on every level, with inverse built from `katoTwNuInv`;
  `katoTwEquiv_theta`: on the diagonal levels, `katoKOTheta k k ∘ tw = twist ∘ katoKOTheta k k`.
* `katoTw_isTorsion_of_semilinear` (PROVED): torsion transfers back along an injective map that is
  semilinear for a ring automorphism.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular

/-! ## The two cyclotomic characters -/

/-- **`deltaCChi n (q_n σ) = κ(σ) mod 2^{n+2}`.** Both are read off the action of `σ` on the
primitive `2^{n+2}`-th root of unity `ζ ∈ K_n ⊂ Ω`. -/
theorem katoTw_chi_kappa (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ((deltaCChi n (katoGBQ n σ) : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) =
      PadicInt.toZModPow (n + 2) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) := by
  set ζ := IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)
  have hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)) := IsCyclotomicExtension.zeta_spec _ _ _
  set t : katoGTOmega := algebraMap (Kn n) katoGTOmega ζ
  have ht : IsPrimitiveRoot t (2 ^ (n + 2)) :=
    hζ.map_of_injective (algebraMap (Kn n) katoGTOmega).injective
  have h1 : σ t = t ^ ((deltaCChi n (katoGBQ n σ) : ZMod (2 ^ (n + 2)))).val := by
    rw [← AlgEquiv.restrictNormal_commutes σ (Kn n) ζ]
    change algebraMap (Kn n) katoGTOmega ((katoGBQ n σ) ζ) = _
    rw [deltaCChi_spec, map_pow]
  have h2 : σ t = t ^ (PadicInt.toZModPow (n + 2) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])).val :=
    cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut _ katoGTOmega σ) t ht.pow_eq_one
  exact ZMod.val_injective _ (ht.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h1.symm.trans h2))

/-! ## Twisting a group ring by a character -/

section TwistBy

variable {R : Type*} [CommRing R] {G : Type*} [CommGroup G]

/-- `γ ↦ single γ (ν γ)`. -/
def katoTwistMu (ν : G →* R) : G →* MonoidAlgebra R G where
  toFun γ := MonoidAlgebra.single γ (ν γ)
  map_one' := by rw [map_one, MonoidAlgebra.one_def]
  map_mul' γ δ := by rw [MonoidAlgebra.single_mul_single, map_mul]

/-- **Twist by `ν`**: `single γ r ↦ single γ (r · ν γ)`. -/
def katoTwistBy (ν : G →* R) : MonoidAlgebra R G →+* MonoidAlgebra R G :=
  (MonoidAlgebra.lift R (MonoidAlgebra R G) G (katoTwistMu ν)).toRingHom

theorem katoTwistBy_single (ν : G →* R) (γ : G) (r : R) :
    katoTwistBy ν (MonoidAlgebra.single γ r) = MonoidAlgebra.single γ (r * ν γ) := by
  change MonoidAlgebra.lift R (MonoidAlgebra R G) G (katoTwistMu ν) (MonoidAlgebra.single γ r) = _
  rw [MonoidAlgebra.lift_single]
  change r • MonoidAlgebra.single γ (ν γ) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

theorem katoTwistBy_comp (ν ν' : G →* R) (x : MonoidAlgebra R G) :
    katoTwistBy ν (katoTwistBy ν' x) = katoTwistBy (ν' * ν) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single γ r =>
    rw [katoTwistBy_single, katoTwistBy_single, katoTwistBy_single, MonoidHom.mul_apply, mul_assoc]

theorem katoTwistBy_one (x : MonoidAlgebra R G) : katoTwistBy (1 : G →* R) x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single γ r => rw [katoTwistBy_single, MonoidHom.one_apply, mul_one]

end TwistBy

/-! ## The characters on `G_n = (ℤ/2^{n+2})ˣ` -/

/-- `γ ↦ γ⁻¹ mod 2^m` (`m ≤ n + 2`). -/
def katoTwNu (n m : ℕ) (h : m ≤ n + 2) : FullGroup n →* ZMod (2 ^ m) :=
  ((ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))).toMonoidHom.comp (Units.coeHom _)).comp
    invMonoidHom

/-- `γ ↦ γ mod 2^m` (`m ≤ n + 2`). -/
def katoTwNuInv (n m : ℕ) (h : m ≤ n + 2) : FullGroup n →* ZMod (2 ^ m) :=
  (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))).toMonoidHom.comp (Units.coeHom _)

theorem katoTwNu_apply (n m : ℕ) (h : m ≤ n + 2) (γ : FullGroup n) :
    katoTwNu n m h γ = ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) ((γ⁻¹ : FullGroup n) : ZMod _) :=
  rfl

theorem katoTwNuInv_apply (n m : ℕ) (h : m ≤ n + 2) (γ : FullGroup n) :
    katoTwNuInv n m h γ = ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (γ : ZMod _) :=
  rfl

theorem katoTwNuInv_mul_nu (n m : ℕ) (h : m ≤ n + 2) : katoTwNuInv n m h * katoTwNu n m h = 1 := by
  ext γ
  rw [MonoidHom.mul_apply, katoTwNuInv_apply, katoTwNu_apply, ← map_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, map_one, MonoidHom.one_apply]

theorem katoTwNu_mul_nuInv (n m : ℕ) (h : m ≤ n + 2) : katoTwNu n m h * katoTwNuInv n m h = 1 := by
  rw [mul_comm, katoTwNuInv_mul_nu]

/-- Any two ring maps `ZMod a → ZMod b` agree. -/
theorem katoTw_zmod_hom_eq {a b : ℕ} (f g : ZMod a →+* ZMod b) (x : ZMod a) : f x = g x :=
  congrArg (fun φ : ZMod a →+* ZMod b => φ x) (Subsingleton.elim f g)

/-! ## The twist on `Λ` -/

/-- The level characters `γ ↦ γ⁻¹ mod 2^k` of `G_k`. -/
abbrev katoTwNuK (k : ℕ) : FullGroup k →* ZMod (2 ^ k) := katoTwNu k k (Nat.le_add_right k 2)

/-- Their inverses `γ ↦ γ mod 2^k`. -/
abbrev katoTwNuInvK (k : ℕ) : FullGroup k →* ZMod (2 ^ k) := katoTwNuInv k k (Nat.le_add_right k 2)

theorem katoTwNuK_compat (k : ℕ) (u : FullGroup (k + 1)) :
    cycCoeffReduction k (katoTwNuK (k + 1) u) = katoTwNuK k (fullGroupReduction k u) := by
  rw [katoTwNu_apply, katoTwNu_apply, ← map_inv]
  simp only [cycCoeffReduction, fullGroupReduction, Units.coe_map]
  exact (katoKO_zmod_cast_cast _ _ (pow_dvd_pow 2 (by omega : k ≤ k + 1 + 2)) _).trans
    (katoKO_zmod_cast_cast _ _ _ _).symm

theorem katoTwNuInvK_compat (k : ℕ) (u : FullGroup (k + 1)) :
    cycCoeffReduction k (katoTwNuInvK (k + 1) u) = katoTwNuInvK k (fullGroupReduction k u) := by
  rw [katoTwNuInv_apply, katoTwNuInv_apply]
  simp only [cycCoeffReduction, fullGroupReduction, Units.coe_map]
  exact (katoKO_zmod_cast_cast _ _ (pow_dvd_pow 2 (by omega : k ≤ k + 1 + 2)) _).trans
    (katoKO_zmod_cast_cast _ _ _ _).symm

/-- A compatible family of level characters twists every level compatibly. -/
theorem katoTw_transition (ν : ∀ k, FullGroup k →* ZMod (2 ^ k))
    (hν : ∀ k u, cycCoeffReduction k (ν (k + 1) u) = ν k (fullGroupReduction k u)) (k : ℕ)
    (x : fullLevel (k + 1)) :
    fullTransition k (katoTwistBy (ν (k + 1)) x) = katoTwistBy (ν k) (fullTransition k x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single u r =>
    rw [katoTwistBy_single, fullTransition_single, fullTransition_single, katoTwistBy_single,
      map_mul, hν]

/-- The level-wise twist as a ring endomorphism of `Λ = lim_k ℤ/2^k[G_k]`. -/
def katoTwLim (ν : ∀ k, FullGroup k →* ZMod (2 ^ k))
    (hν : ∀ k u, cycCoeffReduction k (ν (k + 1) u) = ν k (fullGroupReduction k u)) :
    fullIwasawaRing →+* fullIwasawaRing :=
  (RingHom.pi fun k => (katoTwistBy (ν k)).comp (seqRingLimProj fullTransition k)).codRestrict
    (seqRingLim fullTransition) fun l k => by
      change fullTransition k (katoTwistBy (ν (k + 1)) (seqRingLimProj fullTransition (k + 1) l)) =
        katoTwistBy (ν k) (seqRingLimProj fullTransition k l)
      rw [katoTw_transition ν hν, seqRingLimProj_compat]

theorem katoTwLim_proj (ν : ∀ k, FullGroup k →* ZMod (2 ^ k))
    (hν : ∀ k u, cycCoeffReduction k (ν (k + 1) u) = ν k (fullGroupReduction k u)) (k : ℕ)
    (l : fullIwasawaRing) :
    seqRingLimProj fullTransition k (katoTwLim ν hν l) =
      katoTwistBy (ν k) (seqRingLimProj fullTransition k l) :=
  rfl

/-- **The twist automorphism of `Λ`**: `[γ] ↦ γ⁻¹ · [γ]` on `ℤ/2^k[G_k]` (`γ` read in
`(ℤ/2^{k+2})ˣ`, reduced modulo `2^k`), for every `k`. -/
def katoTwEquiv : fullIwasawaRing ≃+* fullIwasawaRing :=
  RingEquiv.ofRingHom (katoTwLim katoTwNuK katoTwNuK_compat)
    (katoTwLim katoTwNuInvK katoTwNuInvK_compat)
    (RingHom.ext fun l => Subtype.ext (funext fun k => by
      change katoTwistBy (katoTwNuK k) (katoTwistBy (katoTwNuInvK k)
        (seqRingLimProj fullTransition k l)) = seqRingLimProj fullTransition k l
      rw [katoTwistBy_comp, katoTwNuInv_mul_nu, katoTwistBy_one]))
    (RingHom.ext fun l => Subtype.ext (funext fun k => by
      change katoTwistBy (katoTwNuInvK k) (katoTwistBy (katoTwNuK k)
        (seqRingLimProj fullTransition k l)) = seqRingLimProj fullTransition k l
      rw [katoTwistBy_comp, katoTwNu_mul_nuInv, katoTwistBy_one]))

theorem katoTwEquiv_proj (k : ℕ) (l : fullIwasawaRing) :
    seqRingLimProj fullTransition k (katoTwEquiv l) =
      katoTwistBy (katoTwNuK k) (seqRingLimProj fullTransition k l) :=
  rfl

/-- **On the diagonal level `(k, k)`**, `katoKOTheta k k (tw l)` is the twist of
`katoKOTheta k k l`. -/
theorem katoTwEquiv_theta (k : ℕ) (l : fullIwasawaRing) :
    katoKOTheta k k (katoTwEquiv l) = katoTwistBy (katoTwNuK k) (katoKOTheta k k l) := by
  rw [katoKOTheta_eq k k k le_rfl le_rfl, katoKOTheta_eq k k k le_rfl le_rfl, katoTwEquiv_proj]
  generalize seqRingLimProj fullTransition k l = x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single u r =>
    rw [katoTwistBy_single, katoKORed_single, katoKORed_single, katoTwistBy_single, map_mul]
    congr 2
    rw [katoTwNu_apply, katoTwNu_apply, ← map_inv]
    simp only [katoKOGroupRed, Units.coe_map]
    exact (katoKO_zmod_cast_cast _ _ (pow_dvd_pow 2 (by omega : k ≤ k + 2)) _).trans
      (katoKO_zmod_cast_cast _ _ _ _).symm

/-! ## Torsion along semilinear injections -/

/-- **Torsion transfers back along a semilinear injection.** If `G : X → Y` is injective, additive
at `0` and `G (r • x) = α r • G x` for a ring automorphism `α`, then `Y` torsion implies `X`
torsion. -/
theorem katoTw_isTorsion_of_semilinear {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (α : R ≃+* R) (G : X → Y)
    (hG : Function.Injective G) (h0 : G 0 = 0) (hsm : ∀ (r : R) (x : X), G (r • x) = α r • G x)
    (hY : Module.IsTorsion R Y) : Module.IsTorsion R X := by
  intro x
  obtain ⟨⟨s, hs⟩, hsx⟩ := hY (x := G x)
  have hs' : α.symm s ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have := congrArg α hz
      rw [map_mul, RingEquiv.apply_symm_apply, map_zero] at this
      exact α.injective ((mem_nonZeroDivisors_iff.mp hs).1 _ this |>.trans (map_zero α).symm)
    · have := congrArg α hz
      rw [map_mul, RingEquiv.apply_symm_apply, map_zero] at this
      exact α.injective ((mem_nonZeroDivisors_iff.mp hs).2 _ this |>.trans (map_zero α).symm)
  refine ⟨⟨α.symm s, hs'⟩, hG ?_⟩
  change G (α.symm s • x) = G 0
  rw [hsm, RingEquiv.apply_symm_apply, h0]
  exact hsx

end ZInQ.Contrib.K16KatoTwist
