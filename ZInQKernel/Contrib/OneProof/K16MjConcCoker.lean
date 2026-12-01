import ZInQKernel.Contrib.OneProof.K16MjConcQuot
import ZInQKernel.Contrib.OneProof.K16EtaPushEpi
import ZInQKernel.Contrib.OneProof.K16MjEtaleH0
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoTateHyp

/-! # Cokernels of `a ∈ Λ` on the concrete coefficient sheaves (inputs `hCfin` and `φ` of `hC`)

For the concrete system `M_n = E[2ⁿ](χ) ⊗ ℤ/2ⁿ[Γ_n]` (`concS`), `F = η_* ∘ inflation` and
`a ∈ Λ`, write `f_n = a_n : M_n → M_n`, `I_n = a_n M_n` and `Q_n = M_n / a_n M_n`.

**(S1) Unramifiedness.**
* `inertia_fix_twoPowRoot`: an inertia element at a prime `P` over an odd prime fixes every
  `2`-power root of unity (if `w = σζ/ζ ≠ 1`, a power of `w` is `-1` and `≡ 1 mod P`, so `2 ∈ P`).
* `conc_mod_unram`: for `χ = quadChar s`, `s² = h`, every `M_n` is unramified outside `2M`
  (`EtaUnramOutside`), using Milne's criterion for `E[2ⁿ]` and `p ∤ 2h` for `χ`.
* `EtaUnramOutside.of_surjective`, `.of_injective`; hence `I_n`, `Q_n` and `cokernel f_n` are
  unramified (`conc_img_unram`, `conc_quot_unram`, `conc_coker_unram`).

**(S2) The cokernel sheaves.** `concImgMod`, `concQuotMod` are `I_n`, `Q_n` as discrete modules,
with `M_n ↠ I_n ↪ M_n` and `M_n ↠ Q_n`; `I_n` is the kernel of `M_n → Q_n`
(`concImgIsKernel`), and `Q_n` the cokernel of `f_n` (`concQuotIsCokernel`).
Under `EtaPushEpiOfUnram`, `F(M_n ↠ I_n)` and `F(M_n ↠ Q_n)` are epimorphisms, and `F` is left
exact, so `F(Q_n)` is the cokernel of `F(f_n)`:
* `concCokerSheafIso : cokernel (F f_n) ≅ F(Q_n)` and
  **`concCokerIsoF : cokernel (actMor a n) ≅ F(cokernel f_n)`**, compatible with the transitions
  (`concCokerSheafIso_trans`, `concCokerIsoF_trans`).

**(S3) Degree zero.** `k16H0Equiv : H⁰(U, F N) ≃+ N^G` is natural; hence
* `concE n : H⁰(U, cokernel (a_n)) →+ M_n / a_n M_n`, injective, compatible with the transitions,
  with image fixed by the Galois action;
* **`conc_hCfin`**, **`concφ`**, **`concφ_injective`**, **`concφ_fix`**.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.MjTorsionFree ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section UnramGeneric

variable {M : ℕ}

/-- Unramifiedness passes to quotients. -/
theorem EtaUnramOutside.of_surjective {N N' : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)}
    (f : N ⟶ N') (hf : Function.Surjective f.hom.hom.hom) (hN : EtaUnramOutside M N) :
    EtaUnramOutside M N' := by
  intro p hp hpM P hP hcomap σ hσ
  have h1 := hN p hp hpM P hP hcomap σ hσ
  apply End.ext
  ext y
  obtain ⟨x, rfl⟩ := hf y
  change ((ObjectProperty.FullSubcategory.obj N').ρ σ).asHom.hom (f.hom.hom.hom x) =
    f.hom.hom.hom x
  rw [← hom_rho_apply f.hom σ x, h1]
  rfl

/-- Unramifiedness passes to submodules. -/
theorem EtaUnramOutside.of_injective {N N' : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)}
    (f : N ⟶ N') (hf : Function.Injective f.hom.hom.hom) (hN' : EtaUnramOutside M N') :
    EtaUnramOutside M N := by
  intro p hp hpM P hP hcomap σ hσ
  have h1 := hN' p hp hpM P hP hcomap σ hσ
  apply End.ext
  ext x
  apply hf
  change f.hom.hom.hom (((ObjectProperty.FullSubcategory.obj N).ρ σ).asHom.hom x) =
    f.hom.hom.hom x
  rw [hom_rho_apply f.hom σ x, h1]
  rfl

theorem surjective_of_iso {N N' : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)} (e : N ≅ N') :
    Function.Surjective e.hom.hom.hom :=
  fun y => ⟨e.inv.hom.hom.hom y, congrArg (fun g => g.hom.hom.hom y) e.inv_hom_id⟩

end UnramGeneric

section Roots

/-- If `p` is odd and `P ∩ ℤ = (p)`, then `2 ∉ P`. -/
theorem two_not_mem_of_comap {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Ideal (integralClosure ℤ Qb))
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ Qb)) = Ideal.span {(p : ℤ)}) :
    (2 : integralClosure ℤ Qb) ∉ P := by
  intro h2
  have hm : (2 : ℤ) ∈ P.comap (algebraMap ℤ (integralClosure ℤ Qb)) := by
    rw [Ideal.mem_comap, map_ofNat]
    exact h2
  rw [hcomap, Ideal.mem_span_singleton] at hm
  have hdvd : p ∣ 2 := by exact_mod_cast hm
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)

/-- In a domain, if `2 ∉ P`, `w^{2^k} = 1` and `w ≡ 1 mod P`, then `w = 1`. -/
theorem eq_one_of_sub_one_mem {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A)
    (h2 : (2 : A) ∉ P) : ∀ (k : ℕ) (w : A), w ^ (2 ^ k) = 1 → w - 1 ∈ P → w = 1
  | 0, w, h, _ => by simpa using h
  | k + 1, w, h, hw => by
    have hsq : w ^ 2 = 1 := eq_one_of_sub_one_mem P h2 k (w ^ 2)
      (by rw [← pow_mul, ← pow_succ']; exact h)
      (by
        have e : w ^ 2 - 1 = (w + 1) * (w - 1) := by ring
        rw [e]
        exact P.mul_mem_left _ hw)
    rw [sq] at hsq
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · exfalso
      apply h2
      have e : (2 : A) = -(w - 1) := by rw [h1]; ring
      rw [e]
      exact P.neg_mem_iff.mpr hw

/-- **Inertia at a prime over an odd prime fixes the `2`-power roots of unity.** -/
theorem inertia_fix_twoPowRoot (σ : Gal(Qb/ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Ideal (integralClosure ℤ Qb))
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ Qb)) = Ideal.span {(p : ℤ)})
    (hσ : ∀ x : integralClosure ℤ Qb, ∃ y : integralClosure ℤ Qb,
      (y : Qb) = σ (x : Qb) ∧ y - x ∈ P)
    (k : ℕ) {ζ : Qb} (hζ : ζ ^ (2 ^ k) = 1) : σ ζ = ζ := by
  have hint : IsIntegral ℤ ζ :=
    IsIntegral.of_pow (pow_pos two_pos k) (by rw [hζ]; exact isIntegral_one)
  let z : integralClosure ℤ Qb := ⟨ζ, hint⟩
  obtain ⟨y, hy, hyP⟩ := hσ z
  have hz : z ^ (2 ^ k) = 1 := Subtype.ext (by
    change ζ ^ (2 ^ k) = 1
    exact hζ)
  have hyk : y ^ (2 ^ k) = 1 := Subtype.ext (by
    change (y : Qb) ^ (2 ^ k) = 1
    rw [hy, ← map_pow]
    change σ (ζ ^ (2 ^ k)) = 1
    rw [hζ, map_one])
  have hzz : z * z ^ (2 ^ k - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, hz]
  have hw1 : (y * z ^ (2 ^ k - 1)) ^ (2 ^ k) = 1 := by
    rw [mul_pow, hyk, one_mul, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hwP : y * z ^ (2 ^ k - 1) - 1 ∈ P := by
    have e : y * z ^ (2 ^ k - 1) - 1 = (y - z) * z ^ (2 ^ k - 1) := by
      rw [sub_mul, hzz]
    rw [e]
    exact P.mul_mem_right _ hyP
  have hw := eq_one_of_sub_one_mem P (two_not_mem_of_comap hp hp2 P hcomap) k _ hw1 hwP
  have hyz : y = z := by
    calc y = y * (z ^ (2 ^ k - 1) * z) := by rw [mul_comm (z ^ _) z, hzz, mul_one]
      _ = (y * z ^ (2 ^ k - 1)) * z := by rw [mul_assoc]
      _ = z := by rw [hw, one_mul]
  rw [← hy, hyz]

/-- **`κ_n(σ) = 1`** for `σ` in an inertia group at a prime over an odd prime. -/
theorem cycCharLevel_eq_one_of_inertia (σ : Gal(Qb/ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Ideal (integralClosure ℤ Qb))
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ Qb)) = Ideal.span {(p : ℤ)})
    (hσ : ∀ x : integralClosure ℤ Qb, ∃ y : integralClosure ℤ Qb,
      (y : Qb) = σ (x : Qb) ∧ y - x ∈ P) (n : ℕ) : cycCharLevel Qb n σ = 1 := by
  have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
  exact cycCharLevel_eq_one_of_fix n σ hζ
    (inertia_fix_twoPowRoot σ hp hp2 P hcomap hσ (n + 2) hζ.pow_eq_one)

end Roots

section ModUnram

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ}

/-- Inertia fixes `E[2ⁿ]` when it fixes `T₂E`. -/
theorem ellTorsion_fix_of_tate (σ : Gal(Qb/ℚ))
    (hρ : ∀ t, ellTateRep E Qb σ t = t) (n : ℕ) (P : ellTorsion E Qb n) : σ • P = P := by
  obtain ⟨t, rfl⟩ := ellTateProj_surjective E Qb n P
  apply Subtype.ext
  rw [coe_smul_ellTorsion, coe_ellTateProj, ← coe_proj_ellTateRep, hρ t]

/-- **(S1) `M_n` is unramified outside `2M`** for `χ = quadChar s`. -/
theorem conc_mod_unram (h : ℤ) (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hMilne : MilneEC2Prop81C E S)
    (hSM : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → p ∉ S ∧ ¬ (p : ℤ) ∣ h) (n : ℕ) :
    EtaUnramOutside M ((concS E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)).mod n) := by
  intro p hp hpM P hP hcomap σ hσ
  obtain ⟨hpS, hph⟩ := hSM p hp hpM
  have hp2 : p ≠ 2 := fun he => hpM (he ▸ dvd_mul_right 2 M)
  have hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ P := by
    have hm := hcomap.ge (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    rw [Ideal.mem_comap, eq_intCast] at hm
    exact hm
  have hρ := ellTateRep_eq_one_of_inertia E σ p hp P hP hpP hσ
    (fun k => hMilne W hW h2 hΔ k p hp hpS)
  have hχ := quadChar_eq_one_of_inertia h s hs hs0 σ p hp hp2 hph P hcomap hσ
  have hκ := cycCharLevel_eq_one_of_inertia σ hp hp2 P hcomap hσ n
  have hA : ∀ a : ellTorsionTwist E Qb n (quadChar s hs hs0), σ • a = a := fun a => by
    apply ellTorsionTwist.ext
    rw [coe_smul_ellTorsionTwist, hχ, Units.val_one, one_smul, ← coe_smul_ellTorsion,
      ellTorsion_fix_of_tate E σ hρ n]
  have hB : ∀ b : cycLevelDeck Qb n, σ • b = b := fun b => by
    apply cycLevelDeck.ext
    rw [smul_cycLevelDeck, hκ, inv_one, ← MonoidAlgebra.one_def, one_mul]
  apply End.ext
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    exact (congrArg₂ (fun (u : ellTorsionTwist E Qb n (quadChar s hs hs0))
      (v : cycLevelDeck Qb n) => u ⊗ₜ[ℤ] v) (hA a) (hB b) : _)
  | add x y hx hy =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

end ModUnram

section Objects

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing) {n : ℕ}

/-- `f_n = a_n : M_n → M_n` in discrete modules. -/
abbrev concF (n : ℕ) : (concS E χ hχ).mod n ⟶ (concS E χ hχ).mod n :=
  ((concS E χ hχ).act n (seqRingLimProj cycTransition n a)).asHom

omit [E.IsElliptic] in
theorem concGAct_one (n : ℕ) (x : concMk E χ n) : concGAct E χ hχ n 1 x = x := by
  change (((ObjectProperty.FullSubcategory.obj ((concS E χ hχ).mod n)).ρ 1).asHom.hom x) = x
  rw [map_one]
  rfl

omit [E.IsElliptic] in
theorem concGAct_mul (n : ℕ) (g g' : Gal(Qb/ℚ)) (x : concMk E χ n) :
    concGAct E χ hχ n (g * g') x = concGAct E χ hχ n g (concGAct E χ hχ n g' x) := by
  change (((ObjectProperty.FullSubcategory.obj ((concS E χ hχ).mod n)).ρ (g * g')).asHom.hom x) = _
  rw [map_mul]
  rfl

omit [E.IsElliptic] in
theorem concGAct_mem_img (n : ℕ) (g : Gal(Qb/ℚ)) (y : concMk E χ n)
    (hy : y ∈ concImg E χ hχ a n) : concGAct E χ hχ n g y ∈ concImg E χ hχ a n := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨concGAct E χ hχ n g x, (concGAct_act E χ hχ n g _ x).symm⟩

/-- The Galois action on `I_n = a_n M_n`. -/
def concImgG (n : ℕ) (g : Gal(Qb/ℚ)) : concImg E χ hχ a n →+ concImg E χ hχ a n :=
  ((concGAct E χ hχ n g).comp (concImg E χ hχ a n).subtype).codRestrict _
    (fun y => concGAct_mem_img E χ hχ a n g y y.2)

/-- `I_n` as a `Gal(Qb/ℚ)`-module. -/
def concImgAction (n : ℕ) : Action AddCommGrpCat Gal(Qb/ℚ) where
  V := AddCommGrpCat.of (concImg E χ hχ a n)
  ρ :=
    { toFun g := End.of (AddCommGrpCat.ofHom (concImgG E χ hχ a n g))
      map_one' := by
        apply End.ext
        ext y
        exact concGAct_one E χ hχ n y.1
      map_mul' g g' := by
        apply End.ext
        ext y
        exact concGAct_mul E χ hχ n g g' y.1 }

/-- **`I_n = a_n M_n`** as a discrete module. -/
def concImgMod (n : ℕ) : DiscreteModCat Gal(Qb/ℚ) :=
  DiscMod.mk (concImgAction E χ hχ a n) (fun y => by
    have h := ObjectProperty.FullSubcategory.property ((concS E χ hχ).mod n) y.1
    convert h using 1
    ext g
    exact Subtype.ext_iff)

/-- The Galois action on `Q_n`, as a `Gal(Qb/ℚ)`-module. -/
def concQuotAction (n : ℕ) : Action AddCommGrpCat Gal(Qb/ℚ) where
  V := AddCommGrpCat.of (concQuot E χ hχ a n)
  ρ :=
    { toFun g := End.of (AddCommGrpCat.ofHom (concQuotG E χ hχ a n g))
      map_one' := by
        apply End.ext
        ext x
        change ((concGAct E χ hχ n 1 x : concMk E χ n) : concQuot E χ hχ a n) = x
        rw [concGAct_one]
      map_mul' g g' := by
        apply End.ext
        ext x
        change ((concGAct E χ hχ n (g * g') x : concMk E χ n) : concQuot E χ hχ a n) =
          ((concGAct E χ hχ n g (concGAct E χ hχ n g' x) : concMk E χ n) : concQuot E χ hχ a n)
        rw [concGAct_mul] }

/-- **`Q_n = M_n / a_n M_n`** as a discrete module. -/
def concQuotMod (n : ℕ) : DiscreteModCat Gal(Qb/ℚ) :=
  DiscMod.mk (concQuotAction E χ hχ a n) (fun y => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    show IsOpen ((stabSubgroup (concQuotAction E χ hχ a n) (x : concQuot E χ hχ a n) :
      Subgroup Gal(Qb/ℚ)) : Set Gal(Qb/ℚ))
    refine Subgroup.isOpen_mono (H₁ := stabSubgroup
      (ObjectProperty.FullSubcategory.obj ((concS E χ hχ).mod n)) x) ?_
      (ObjectProperty.FullSubcategory.property ((concS E χ hχ).mod n) x)
    intro g hg
    change ((concGAct E χ hχ n g x : concMk E χ n) : concQuot E χ hχ a n) = x
    rw [show concGAct E χ hχ n g x = x from hg])

/-- `M_n ↠ I_n`. -/
def concImgπ (n : ℕ) : (concS E χ hχ).mod n ⟶ concImgMod E χ hχ a n :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (concActFun E χ hχ n (seqRingLimProj cycTransition n a)).rangeRestrict
      comm := fun g => by
        ext x
        exact Subtype.ext (concGAct_act E χ hχ n g _ x).symm }

/-- `I_n ↪ M_n`. -/
def concImgι (n : ℕ) : concImgMod E χ hχ a n ⟶ (concS E χ hχ).mod n :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (concImg E χ hχ a n).subtype
      comm := fun g => by
        ext x
        rfl }

/-- `M_n ↠ Q_n`. -/
def concQuotπ (n : ℕ) : (concS E χ hχ).mod n ⟶ concQuotMod E χ hχ a n :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (concImg E χ hχ a n))
      comm := fun g => by
        ext x
        rfl }

omit [E.IsElliptic] in
theorem concImgπ_surjective (n : ℕ) : Function.Surjective (concImgπ E χ hχ a n).hom.hom.hom :=
  AddMonoidHom.rangeRestrict_surjective _

omit [E.IsElliptic] in
theorem concImgι_injective (n : ℕ) : Function.Injective (concImgι E χ hχ a n).hom.hom.hom :=
  Subtype.val_injective

omit [E.IsElliptic] in
theorem concQuotπ_surjective (n : ℕ) : Function.Surjective (concQuotπ E χ hχ a n).hom.hom.hom :=
  QuotientAddGroup.mk_surjective

omit [E.IsElliptic] in
theorem concF_fac (n : ℕ) : concImgπ E χ hχ a n ≫ concImgι E χ hχ a n = concF E χ hχ a n := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext x
  rfl

omit [E.IsElliptic] in
theorem concImgι_π (n : ℕ) : concImgι E χ hχ a n ≫ concQuotπ E χ hχ a n = 0 := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext y
  exact (QuotientAddGroup.eq_zero_iff _).2 y.2

omit [E.IsElliptic] in
theorem concF_π (n : ℕ) : concF E χ hχ a n ≫ concQuotπ E χ hχ a n = 0 := by
  rw [← concF_fac, Category.assoc, concImgι_π, comp_zero]

omit [E.IsElliptic] in
theorem concQuotπ_apply_eq_zero {T : DiscreteModCat Gal(Qb/ℚ)} (g : T ⟶ (concS E χ hχ).mod n)
    (hg : g ≫ concQuotπ E χ hχ a n = 0) (x : (ObjectProperty.FullSubcategory.obj T).V) :
    g.hom.hom.hom x ∈ concImg E χ hχ a n := by
  have h : (QuotientAddGroup.mk (s := concImg E χ hχ a n) (g.hom.hom.hom x) :
      concQuot E χ hχ a n) = 0 :=
    congrArg (fun φ => φ.hom.hom.hom x) hg
  have key : ∀ y : concMk E χ n, (QuotientAddGroup.mk (s := concImg E χ hχ a n) y :
      concQuot E χ hχ a n) = 0 → y ∈ concImg E χ hχ a n :=
    fun y hy => (QuotientAddGroup.eq_zero_iff y).1 hy
  exact key _ h

/-- **`I_n` is the kernel of `M_n ↠ Q_n`.** -/
def concImgIsKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (concImgι E χ hχ a n) (concImgι_π E χ hχ a n)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {T} g hg => ObjectProperty.homMk
      { hom := AddCommGrpCat.ofHom (g.hom.hom.hom.codRestrict _
          (concQuotπ_apply_eq_zero E χ hχ a g hg))
        comm := fun σ => by
          ext x
          apply Subtype.ext
          exact hom_rho_apply g.hom σ x })
    (fun g hg => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      ext x
      rfl)
    (fun g hg m hm => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      ext x
      apply Subtype.ext
      exact congrArg (fun φ => φ.hom.hom.hom x) hm)

omit [E.IsElliptic] in
theorem concF_apply_eq_zero {T : DiscreteModCat Gal(Qb/ℚ)} (g : (concS E χ hχ).mod n ⟶ T)
    (hg : concF E χ hχ a n ≫ g = 0) (y : concMk E χ n) (hy : y ∈ concImg E χ hχ a n) :
    g.hom.hom.hom y = 0 := by
  obtain ⟨x, rfl⟩ := hy
  exact congrArg (fun φ => φ.hom.hom.hom x) hg

/-- **`Q_n` is the cokernel of `f_n`** in discrete modules. -/
def concQuotIsCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (concQuotπ E χ hχ a n) (concF_π E χ hχ a n)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {T} g hg => ObjectProperty.homMk
      { hom := AddCommGrpCat.ofHom (QuotientAddGroup.lift _ g.hom.hom.hom
          (concF_apply_eq_zero E χ hχ a g hg))
        comm := fun σ => by
          ext x
          change concQuot E χ hχ a n at x
          induction x using QuotientAddGroup.induction_on with
          | H y => exact hom_rho_apply g.hom σ y })
    (fun g hg => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      ext x
      rfl)
    (fun g hg m hm => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      ext x
      change concQuot E χ hχ a n at x
      induction x using QuotientAddGroup.induction_on with
      | H y => exact congrArg (fun φ => φ.hom.hom.hom y) hm)

/-- **`cokernel f_n ≅ Q_n`** in discrete modules. -/
def concCokerIso (n : ℕ) : cokernel (concF E χ hχ a n) ≅ concQuotMod E χ hχ a n :=
  (colimit.isColimit _).coconePointUniqueUpToIso (concQuotIsCokernel E χ hχ a n)

omit [E.IsElliptic] in
theorem concCokerIso_π (n : ℕ) :
    cokernel.π (concF E χ hχ a n) ≫ (concCokerIso E χ hχ a n).hom = concQuotπ E χ hχ a n :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (concQuotIsCokernel E χ hχ a n)
    WalkingParallelPair.one

/-- The transitions `Q_{n+1} → Q_n` as morphisms of discrete modules. -/
def concQuotTransMod (n : ℕ) : concQuotMod E χ hχ a (n + 1) ⟶ concQuotMod E χ hχ a n :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (concQuotTrans E χ hχ a n)
      comm := fun g => by
        ext x
        exact (concQuotG_trans E χ hχ a n g x).symm }

omit [E.IsElliptic] in
theorem concQuotπ_trans (n : ℕ) :
    concQuotπ E χ hχ a (n + 1) ≫ concQuotTransMod E χ hχ a n =
      (concS E χ hχ).trans n ≫ concQuotπ E χ hχ a n := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext x
  rfl

end Objects

section Sheaf

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing) {M : ℕ} [NeZero M]

/-- `F = η_* ∘ inflation`. -/
abbrev concFun (M : ℕ) [NeZero M] : DiscreteModCat Gal(Qb/ℚ) ⥤ EtaleAb (k16U ℚ M) :=
  coeffFunctor (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id

variable {χ} (hU : ∀ n, EtaUnramOutside M ((concS E χ hχ).mod n))
include hU

omit [E.IsElliptic] [NeZero M] in
/-- **(S1)** `I_n = a_n M_n` is unramified outside `2M`. -/
theorem conc_img_unram (n : ℕ) : EtaUnramOutside M (concImgMod E χ hχ a n) :=
  EtaUnramOutside.of_injective _ (concImgι_injective E χ hχ a n) (hU n)

omit [E.IsElliptic] [NeZero M] in
/-- **(S1)** `Q_n = M_n / a_n M_n` is unramified outside `2M`. -/
theorem conc_quot_unram (n : ℕ) : EtaUnramOutside M (concQuotMod E χ hχ a n) :=
  EtaUnramOutside.of_surjective _ (concQuotπ_surjective E χ hχ a n) (hU n)

omit [E.IsElliptic] [NeZero M] in
/-- **(S1)** `cokernel f_n` is unramified outside `2M`. -/
theorem conc_coker_unram (n : ℕ) : EtaUnramOutside M (cokernel (concF E χ hχ a n)) :=
  EtaUnramOutside.of_surjective _ (surjective_of_iso (concCokerIso E χ hχ a n).symm)
    (conc_quot_unram E hχ a hU n)

variable (hEta : EtaPushEpiOfUnram M)
include hEta

omit [E.IsElliptic] in
theorem conc_epi_imgπ (n : ℕ) : Epi ((concFun M).map (concImgπ E χ hχ a n)) :=
  hEta _ (concImgπ_surjective E χ hχ a n) (hU n) (conc_img_unram E hχ a hU n)

omit [E.IsElliptic] in
theorem conc_epi_quotπ (n : ℕ) : Epi ((concFun M).map (concQuotπ E χ hχ a n)) :=
  hEta _ (concQuotπ_surjective E χ hχ a n) (hU n) (conc_quot_unram E hχ a hU n)

omit [E.IsElliptic] hU hEta in
theorem concF_π_map (n : ℕ) :
    (concFun M).map (concF E χ hχ a n) ≫ (concFun M).map (concQuotπ E χ hχ a n) = 0 := by
  rw [← Functor.map_comp, concF_π, Functor.map_zero]

/-- **`F(Q_n)` is the cokernel of `F(f_n)`.** -/
def concFQuotIsCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((concFun M).map (concQuotπ E χ hχ a n))
      (concF_π_map E hχ a n)) := by
  have := conc_epi_imgπ E hχ a hU hEta n
  have := conc_epi_quotπ E hχ a hU hEta n
  have hk := KernelFork.mapIsLimit _ (concImgIsKernel E χ hχ a n) (concFun M)
  have hc := Abelian.epiIsCokernelOfKernel _ hk
  exact isCokernelEpiComp hc ((concFun M).map (concImgπ E χ hχ a n))
    (by rw [← concF_fac, Functor.map_comp]; rfl)

/-- **(S2)** `cokernel (F f_n) ≅ F(Q_n)`. -/
def concCokerSheafIso (n : ℕ) :
    cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n) ≅ (concFun M).obj (concQuotMod E χ hχ a n) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (concFQuotIsCokernel E hχ a hU hEta n)

omit [E.IsElliptic] in
theorem concCokerSheafIso_π (n : ℕ) :
    cokernel.π (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n) ≫ (concCokerSheafIso E hχ a hU hEta n).hom =
      (concFun M).map (concQuotπ E χ hχ a n) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (concFQuotIsCokernel E hχ a hU hEta n)
    WalkingParallelPair.one

/-- **(S2)** `cokernel (actMor a n) ≅ F(cokernel f_n)` in étale sheaves on `U`. -/
def concCokerIsoF (n : ℕ) :
    cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
      (concS E χ hχ)) a n) ≅ (concFun M).obj (cokernel (concF E χ hχ a n)) :=
  concCokerSheafIso E hχ a hU hEta n ≪≫ (concFun M).mapIso (concCokerIso E χ hχ a n).symm

omit [E.IsElliptic] hU hEta in
theorem concCoker_trans_aux (n : ℕ)
    (ψ : cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n) ⟶ (concFun M).obj (concQuotMod E χ hχ a n))
    (ψ' : cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a (n + 1)) ⟶
      (concFun M).obj (concQuotMod E χ hχ a (n + 1)))
    (hψ : cokernel.π _ ≫ ψ = (concFun M).map (concQuotπ E χ hχ a n))
    (hψ' : cokernel.π _ ≫ ψ' = (concFun M).map (concQuotπ E χ hχ a (n + 1))) :
    cokernel.map _ _ (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (actMor_comm (conc_hc (M := M) E χ hχ) a n) ≫ ψ =
      ψ' ≫ (concFun M).map (concQuotTransMod E χ hχ a n) := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [← Category.assoc, cokernel.π_desc, Category.assoc, hψ, ← Category.assoc, hψ',
    ← Functor.map_comp, ← Functor.map_comp, concQuotπ_trans]

omit [E.IsElliptic] in
/-- **(S2) Compatibility with the transitions**, in the form `cokernel (F f_n) ≅ F(Q_n)`. -/
theorem concCokerSheafIso_trans (n : ℕ) :
    cokernel.map _ _ (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (actMor_comm (conc_hc (M := M) E χ hχ) a n) ≫ (concCokerSheafIso E hχ a hU hEta n).hom =
      (concCokerSheafIso E hχ a hU hEta (n + 1)).hom ≫
        (concFun M).map (concQuotTransMod E χ hχ a n) :=
  concCoker_trans_aux E hχ a n _ _ (concCokerSheafIso_π E hχ a hU hEta n)
    (concCokerSheafIso_π E hχ a hU hEta (n + 1))

omit [E.IsElliptic] hU hEta in
theorem concF_comm (n : ℕ) :
    concF E χ hχ a (n + 1) ≫ (concS E χ hχ).trans n = (concS E χ hχ).trans n ≫ concF E χ hχ a n := by
  have h := (concS E χ hχ).compat n (seqRingLimProj cycTransition (n + 1) a)
  rwa [seqRingLimProj_compat] at h

omit [E.IsElliptic] hU hEta in
theorem concCokerIso_trans (n : ℕ) :
    (concCokerIso E χ hχ a (n + 1)).hom ≫ concQuotTransMod E χ hχ a n =
      cokernel.map _ _ ((concS E χ hχ).trans n) ((concS E χ hχ).trans n) (concF_comm E hχ a n) ≫
        (concCokerIso E χ hχ a n).hom := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [← Category.assoc, concCokerIso_π, concQuotπ_trans, ← Category.assoc, cokernel.π_desc,
    Category.assoc, concCokerIso_π]

omit [E.IsElliptic] in
/-- **(S2) Compatibility with the transitions**, in the form
`cokernel (actMor a n) ≅ F(cokernel f_n)`. -/
theorem concCokerIsoF_trans (n : ℕ) :
    cokernel.map _ _ (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (actMor_comm (conc_hc (M := M) E χ hχ) a n) ≫ (concCokerIsoF E hχ a hU hEta n).hom =
      (concCokerIsoF E hχ a hU hEta (n + 1)).hom ≫
        (concFun M).map (cokernel.map _ _ ((concS E χ hχ).trans n) ((concS E χ hχ).trans n)
          (concF_comm E hχ a n)) := by
  have h : concQuotTransMod E χ hχ a n ≫ (concCokerIso E χ hχ a n).inv =
      (concCokerIso E χ hχ a (n + 1)).inv ≫
        cokernel.map _ _ ((concS E χ hχ).trans n) ((concS E χ hχ).trans n) (concF_comm E hχ a n) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← concCokerIso_trans, Iso.inv_hom_id_assoc]
  change _ ≫ ((concCokerSheafIso E hχ a hU hEta n).hom ≫
      (concFun M).map (concCokerIso E χ hχ a n).inv) =
    ((concCokerSheafIso E hχ a hU hEta (n + 1)).hom ≫
      (concFun M).map (concCokerIso E χ hχ a (n + 1)).inv) ≫ _
  rw [← Category.assoc, concCokerSheafIso_trans, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, h]

end Sheaf

section DegreeZero

variable (E : WeierstrassCurve ℚ) {χ : Gal(Qb/ℚ) →* ℤˣ}
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing) {M : ℕ} [NeZero M]

/-- `H⁰(U, coker a_n)`. -/
abbrev concH0C (M : ℕ) [NeZero M] (n : ℕ) : Type :=
  (k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n))

/-- The transitions `t_n` of `H⁰(U, coker a_n)`. -/
abbrev concT (n : ℕ) : concH0C E hχ a M (n + 1) →+ concH0C E hχ a M n :=
  ((k16TermF (Xs := k16U ℚ M) 0).map (cokernel.map _ _
    (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
    (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
    (actMor_comm (conc_hc (M := M) E χ hχ) a n))).hom

variable (hU : ∀ n, EtaUnramOutside M ((concS E χ hχ).mod n)) (hEta : EtaPushEpiOfUnram M)

/-- `e_n : H⁰(U, coker a_n) →+ M_n / a_n M_n`: `H⁰(U, F(Q_n)) = Q_n^G ⊆ Q_n`. -/
def concE (n : ℕ) :
    (k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n)) →+ concQuot E χ hχ a n :=
  (invariants (ObjectProperty.FullSubcategory.obj (concQuotMod E χ hχ a n)) ⊤).subtype.comp
    ((k16H0Equiv (M := M) (concQuotMod E χ hχ a n)).toAddMonoidHom.comp
      ((k16TermF (Xs := k16U ℚ M) 0).map (concCokerSheafIso E hχ a hU hEta n).hom).hom)

theorem concE_injective (n : ℕ) : Function.Injective (concE E hχ a hU hEta n) := by
  refine Subtype.val_injective.comp ((k16H0Equiv (M := M) (concQuotMod E χ hχ a n)).injective.comp ?_)
  exact ((k16TermF (Xs := k16U ℚ M) 0).mapIso
    (concCokerSheafIso E hχ a hU hEta n)).addCommGroupIsoToAddEquiv.injective

/-- The image of `e_n` is Galois invariant. -/
theorem concE_fix (n : ℕ) (g : Gal(Qb/ℚ)) (x : (k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n))) :
    concQuotG E χ hχ a n g (concE E hχ a hU hEta n x) = concE E hχ a hU hEta n x :=
  (k16H0Equiv (M := M) (concQuotMod E χ hχ a n)
    (((k16TermF (Xs := k16U ℚ M) 0).map (concCokerSheafIso E hχ a hU hEta n).hom) x)).2 g
    (Subgroup.mem_top g)

/-- `e_n` is compatible with the transitions. -/
theorem concE_trans (n : ℕ) (x : (k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a (n + 1)))) :
    concE E hχ a hU hEta n (concT E hχ a n x) =
      concQuotTrans E χ hχ a n (concE E hχ a hU hEta (n + 1) x) := by
  have h := congrArg (fun φ => ((k16TermF (Xs := k16U ℚ M) 0).map φ).hom x)
    (concCokerSheafIso_trans E hχ a hU hEta n)
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  change (k16H0Equiv (M := M) (concQuotMod E χ hχ a n)
    (((k16TermF (Xs := k16U ℚ M) 0).map (concCokerSheafIso E hχ a hU hEta n).hom)
      (concT E hχ a n x))).1 = _
  rw [h]
  exact k16H0Equiv_naturality (concQuotTransMod E χ hχ a n) _

/-- `φ : compatFamilies t →+ concFam a`, componentwise `e_n`. -/
def concφOf : compatFamilies (A := concH0C E hχ a M) (concT E hχ a (M := M)) →+ concFam E χ hχ a where
  toFun c := ⟨fun n => concE E hχ a hU hEta n (c.1 n), fun n => by
    change concQuotTrans E χ hχ a n (concE E hχ a hU hEta (n + 1) (c.1 (n + 1))) =
      concE E hχ a hU hEta n (c.1 n)
    rw [← concE_trans, c.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (concE E hχ a hU hEta n))
  map_add' c d := Subtype.ext (funext fun n => map_add (concE E hχ a hU hEta n) _ _)

theorem concφOf_injective : Function.Injective (concφOf E hχ a hU hEta) := by
  intro c d hcd
  apply Subtype.ext
  funext n
  exact concE_injective E hχ a hU hEta n (congrFun (congrArg Subtype.val hcd) n)

theorem concφOf_fix (c : compatFamilies (A := concH0C E hχ a M) (concT E hχ a (M := M))) (g : Gal(Qb/ℚ)) :
    concFamG E χ hχ a g (concφOf E hχ a hU hEta c) = concφOf E hχ a hU hEta c :=
  Subtype.ext (funext fun n => concE_fix E hχ a hU hEta n g (c.1 n))

include hU hEta in
theorem conc_hCfinOf [E.IsElliptic] (n : ℕ) : Finite ((k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) a n))) := by
  have : Finite (concMk E χ n) := concFinite E χ hχ n
  exact Finite.of_injective _ (concE_injective E hχ a hU hEta n)

end DegreeZero

section Final

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : ℤ) (s : Qb)
  (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
  (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hMilne : MilneEC2Prop81C E S)
  {M : ℕ} [NeZero M] (hSM : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → p ∉ S ∧ ¬ (p : ℤ) ∣ h)
  (a : cycIwasawaRing) (hEta : EtaPushEpiOfUnram M)

include hW h2 hΔ hMilne hSM hEta

/-- **`hCfin` for the concrete system**, `χ = quadChar s`. -/
theorem conc_hCfin :
    ∀ n, Finite ((k16TermF (Xs := k16U ℚ M) 0).obj (cokernel (actMor
      (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
        (concS E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) a n))) :=
  conc_hCfinOf E (isOpen_ker_quadChar s hs hs0) a
    (conc_mod_unram E h s hs hs0 W hW S h2 hΔ hMilne hSM) hEta

/-- **`φ : compatFamilies t →+ N`** for the concrete system, `N = concFam a`, `χ = quadChar s`. -/
def concφ :
    compatFamilies (A := concH0C E (isOpen_ker_quadChar s hs hs0) a M)
        (concT E (isOpen_ker_quadChar s hs hs0) a (M := M)) →+
      concFam E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) a :=
  concφOf E (isOpen_ker_quadChar s hs hs0) a (conc_mod_unram E h s hs hs0 W hW S h2 hΔ hMilne hSM)
    hEta

/-- **`φ` is injective.** -/
theorem concφ_injective :
    Function.Injective (concφ E h s hs hs0 W hW S h2 hΔ hMilne hSM a hEta) :=
  concφOf_injective E (isOpen_ker_quadChar s hs hs0) a
    (conc_mod_unram E h s hs hs0 W hW S h2 hΔ hMilne hSM) hEta

/-- **The image of `φ` is Galois invariant.** -/
theorem concφ_fix (c : compatFamilies (A := concH0C E (isOpen_ker_quadChar s hs hs0) a M)
    (concT E (isOpen_ker_quadChar s hs hs0) a (M := M))) (g : Gal(Qb/ℚ)) :
    concFamG E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) a g
        (concφ E h s hs hs0 W hW S h2 hΔ hMilne hSM a hEta c) =
      concφ E h s hs hs0 W hW S h2 hΔ hMilne hSM a hEta c :=
  concφOf_fix E (isOpen_ker_quadChar s hs hs0) a
    (conc_mod_unram E h s hs hs0 W hW S h2 hΔ hMilne hSM) hEta c g

/-- **(S2)** `cokernel (actMor a n) ≅ F(cokernel f_n)` for the concrete system, `χ = quadChar s`. -/
def concCokerIsoFQuad (n : ℕ) :
    cokernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
      (concS E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) a n) ≅
      (concFun M).obj (cokernel (concF E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) a n)) :=
  concCokerIsoF E (isOpen_ker_quadChar s hs hs0) a
    (conc_mod_unram E h s hs hs0 W hW S h2 hΔ hMilne hSM) hEta n

end Final

end ZInQ.Contrib.K16CoeffSheaf
