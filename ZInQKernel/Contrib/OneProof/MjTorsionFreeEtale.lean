import ZInQKernel.Contrib.OneProof.DerivedCohSequence
import ZInQKernel.Contrib.OneProof.MjTorsionFreeTower
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Induced
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActive

/-! # Torsion-freeness of `Mfull` (hence `Mj`) for the `Λ`-linear K16 tower

Setting (`katoK16LamTower K M hc`, the tower behind `katoK16ConeDataMod` /
`katoK16ConeDataApprox'`): coefficient objects `X n` in an abelian category (étale sheaves on
`U = Spec 𝓞_K[1/(2M)]`), transitions `τ n`, rings `O n` with `ρ`, compatible actions
`act n : O n →+* End (X n)`, `Λ = seqRingLim ρ`, and `H¹(U, −) = H¹(RΓ(−[0]))`.

For `a ∈ Λ`, `α n := act n (a_n)` acts on `X n`. With `K_n = ker α_n`, `I_n = im α_n`,
`C_n = coker α_n`, the short exact sequences `0 → K_n → X_n → I_n → 0` and
`0 → I_n → X_n → C_n → 0` and the long exact sequences of `H^•(U, −)` (`DerivedCohSequence`)
give `TowerCoeffData` for the tower `H¹(U, X_n)` (`coeffDataOfAct`). Hence
(`lamTower_noZeroSMulDivisors_limHf1`) `NoZeroSMulDivisors R (R ⊗[Λ] (katoK16LamTower K M hc).limHf1)`
for `R` a DVR, flat over `Λ`, `2` a unit and `a` a uniformizer, under:
* `hK`: the kernels `K_n` are pro-zero as objects (iterated transitions vanish);
* `hCfin`: `H⁰(U, C_n)` finite;
* `hC`: compatible families of `H⁰(U, C_n)` are killed by `2^e`.

Then `K16ConeData.noZeroSMulDivisors_Mj` gives `Mj` for every cone data whose `Mfull` is
`R ⊗[Λ] (katoK16LamTower K M hc).limHf1`, in particular `K16ConeData.ofLimitsR R
(katoK16LamTower K M hc) …` (`ofLimitsR_noZeroSMulDivisors_Mj`).
-/

universe w w' v v' u u'

open CategoryTheory Limits TensorProduct ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

section Iter

variable {C : Type*} [Category* C] [Preadditive C]

/-- Iterated transitions of objects: `A (n + m) ⟶ A n`. -/
def iterMor {A : ℕ → C} (t : ∀ n, A (n + 1) ⟶ A n) : ∀ m n, A (n + m) ⟶ A n
  | 0, n => 𝟙 (A n)
  | m + 1, n => t (n + m) ≫ iterMor t m n

lemma iterT_map {A : ℕ → C} (t : ∀ n, A (n + 1) ⟶ A n) (H : C ⥤ AddCommGrpCat.{v})
    [H.Additive] : ∀ m n (y : H.obj (A (n + m))),
      iterT (A := fun n => H.obj (A n)) (fun n => (H.map (t n)).hom) m n y =
        (H.map (iterMor t m n)).hom y
  | 0, n, y => by
    change y = (H.map (𝟙 _)).hom y
    rw [H.map_id]
    rfl
  | m + 1, n, y => by
    change iterT (A := fun n => H.obj (A n)) (fun n => (H.map (t n)).hom) m n ((H.map (t (n + m))).hom y) =
      (H.map (t (n + m) ≫ iterMor t m n)).hom y
    rw [iterT_map t H m n, H.map_comp]
    rfl

end Iter

section Coeff

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}]
  (F : C ⥤ AddCommGrpCat.{v'}) [F.Additive]
  {O : ℕ → Type u'} [∀ n, CommRing (O n)] {ρ : ∀ n, O (n + 1) →+* O n}
  {X : ℕ → C} {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, O n →+* End (X n)}

/-- `α n = a_n` acting on `X n`. -/
abbrev actMor (a : seqRingLim ρ) (n : ℕ) : X n ⟶ X n := (act n (seqRingLimProj ρ n a)).asHom

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}] in
lemma actMor_comm (hc : IsCompatAction ρ X τ act) (a : seqRingLim ρ) (n : ℕ) :
    actMor (act := act) a (n + 1) ≫ τ n = τ n ≫ actMor (act := act) a n := by
  have h := hc n (seqRingLimProj ρ (n + 1) a)
  rwa [seqRingLimProj_compat] at h

variable {F}

/-- `0 → ker f → Y → im f → 0`. -/
def ses1 {Y : C} (f : Y ⟶ Y) : ShortComplex C :=
  ShortComplex.mk (kernel.ι f) (factorThruImage f)
    (by rw [← cancel_mono (image.ι f), Category.assoc, image.fac, kernel.condition, zero_comp])

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}] in
lemma ses1_shortExact {Y : C} (f : Y ⟶ Y) : (ses1 f).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι _ _ (fun {W'} (k : W' ⟶ Y) hk => kernel.lift f k
        (by
          have hk' : k ≫ factorThruImage f = 0 := hk
          rw [← image.fac f, ← Category.assoc, hk', zero_comp]))
      (fun k hk => kernel.lift_ι _ _ _)
      (fun k hk m hm => by
        apply (cancel_mono (kernel.ι f)).1
        erw [kernel.lift_ι]
        exact hm))
  mono_f := inferInstanceAs (Mono (kernel.ι f))
  epi_g := inferInstanceAs (Epi (factorThruImage f))

/-- `0 → im f → Y → coker f → 0`. -/
def ses2 {Y : C} (f : Y ⟶ Y) : ShortComplex C :=
  ShortComplex.mk (image.ι f) (cokernel.π f)
    (by rw [← cancel_epi (factorThruImage f), image.fac_assoc, cokernel.condition, comp_zero])

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}] in
lemma ses2_shortExact {Y : C} (f : Y ⟶ Y) : (ses2 f).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ _ _ (fun {Z'} (k : Y ⟶ Z') hk => cokernel.desc f k
        (by
          have hk' : image.ι f ≫ k = 0 := hk
          rw [← image.fac f, Category.assoc, hk', comp_zero]))
      (fun k hk => cokernel.π_desc _ _ _)
      (fun k hk m hm => by
        apply (cancel_epi (cokernel.π f)).1
        erw [cokernel.π_desc]
        exact hm))
  mono_f := inferInstanceAs (Mono (image.ι f))
  epi_g := inferInstanceAs (Epi (cokernel.π f))

/-- The square `f ≫ t = t ≫ f'` as a morphism of arrows. -/
abbrev sqArrow {Y Y' : C} (f : Y ⟶ Y) (f' : Y' ⟶ Y') (t : Y ⟶ Y') (h : f ≫ t = t ≫ f') :
    Arrow.mk f ⟶ Arrow.mk f' :=
  Arrow.homMk t t h.symm

/-- The induced map on images. -/
abbrev imMap {Y Y' : C} (f : Y ⟶ Y) (f' : Y' ⟶ Y') (t : Y ⟶ Y') (h : f ≫ t = t ≫ f') :
    image f ⟶ image f' :=
  image.map (sqArrow f f' t h)

/-- The induced morphism of `ses1`. -/
def ses1Map {Y Y' : C} (f : Y ⟶ Y) (f' : Y' ⟶ Y') (t : Y ⟶ Y') (h : f ≫ t = t ≫ f') :
    ses1 f ⟶ ses1 f' where
  τ₁ := kernel.map f f' t t h
  τ₂ := t
  τ₃ := imMap f f' t h
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (image.factor_map (sqArrow f f' t h)).symm

/-- The induced morphism of `ses2`. -/
def ses2Map {Y Y' : C} (f : Y ⟶ Y) (f' : Y' ⟶ Y') (t : Y ⟶ Y') (h : f ≫ t = t ≫ f') :
    ses2 f ⟶ ses2 f' where
  τ₁ := imMap f f' t h
  τ₂ := t
  τ₃ := cokernel.map f f' t t h
  comm₁₂ := (image.map_ι (sqArrow f f' t h))
  comm₂₃ := (cokernel.π_desc _ _ _).symm

omit [Abelian C] [HasDerivedCategory.{w} C] [EnoughInjectives C] [HasDerivedCategory.{w'} AddCommGrpCat.{v'}] in
lemma map_comp_apply' (H : C ⥤ AddCommGrpCat.{v'}) {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    (x : H.obj A) : (H.map g).hom ((H.map f).hom x) = (H.map (f ≫ g)).hom x := by
  rw [H.map_comp]
  rfl

variable (F)

/-- **The coefficient data for `a ∈ Λ` on the tower `H¹(RF(X_n[0]))`.** -/
def coeffDataOfAct (hc : IsCompatAction ρ X τ act) (a : seqRingLim ρ)
    (tX : ∀ n, lamObj ρ X act (dTerm' F 1) (n + 1) →ₗ[seqRingLim ρ] lamObj ρ X act (dTerm' F 1) n)
    (htX : ∀ n x, tX n x = ((dTerm' F 1).map (τ n)).hom x)
    (hK : ∀ n, ∃ m, iterMor (A := fun n => kernel (actMor (act := act) a n))
      (fun n => kernel.map (actMor (act := act) a (n + 1))
      (actMor (act := act) a n) (τ n) (τ n) (actMor_comm hc a n)) m n = 0)
    (hCfin : ∀ n, Finite ((dTerm' F 0).obj (cokernel (actMor (act := act) a n)))) :
    TowerCoeffData (fun n => lamObj ρ X act (dTerm' F 1) n) tX a where
  I n := (dTerm' F 1).obj (image (actMor (act := act) a n))
  K n := (dTerm' F 1).obj (kernel (actMor (act := act) a n))
  C n := (dTerm' F 0).obj (cokernel (actMor (act := act) a n))
  finC := hCfin
  tI n := ((dTerm' F 1).map (imMap _ _ (τ n) (actMor_comm hc a n))).hom
  tK n := ((dTerm' F 1).map (kernel.map _ _ (τ n) (τ n) (actMor_comm hc a n))).hom
  tC n := ((dTerm' F 0).map (cokernel.map _ _ (τ n) (τ n) (actMor_comm hc a n))).hom
  p n := ((dTerm' F 1).map (factorThruImage (actMor (act := act) a n))).hom
  j n := ((dTerm' F 1).map (image.ι (actMor (act := act) a n))).hom
  kk n := ((dTerm' F 1).map (kernel.ι (actMor (act := act) a n))).hom
  δ n := (dδ' F (ses2_shortExact (actMor (act := act) a n)) 0).hom
  hμ n x := by
    change ((dTerm' F 1).map (image.ι _)).hom (((dTerm' F 1).map (factorThruImage _)).hom x) =
      ((dTerm' F 1).map (actMor (act := act) a n)).hom x
    refine (map_comp_apply' (dTerm' F 1) _ _ x).trans ?_
    rw [image.fac]
  hpk n x hx := dTerm'_exact₂ F (ses1_shortExact (actMor (act := act) a n)) 1 x hx
  hjδ n i hi := dδ'_exists_of F (ses2_shortExact (actMor (act := act) a n)) 0 i hi
  hp n x := by
    rw [htX]
    refine (map_comp_apply' (dTerm' F 1) _ _ x).trans (Eq.trans ?_
      (map_comp_apply' (dTerm' F 1) _ _ x).symm)
    have e : factorThruImage (actMor (act := act) a (n + 1)) ≫
        imMap _ _ (τ n) (actMor_comm hc a n) = τ n ≫ factorThruImage (actMor (act := act) a n) :=
      image.factor_map (sqArrow _ _ (τ n) (actMor_comm hc a n))
    rw [e]
  hk n y := by
    rw [htX]
    refine (map_comp_apply' (dTerm' F 1) _ _ y).trans (Eq.trans ?_
      (map_comp_apply' (dTerm' F 1) _ _ y).symm)
    rw [kernel.lift_ι]
  hδ n c := by
    have h := dδ'_naturality F (ses2_shortExact (actMor (act := act) a (n + 1)))
      (ses2_shortExact (actMor (act := act) a n))
      (ses2Map _ _ (τ n) (actMor_comm hc a n)) 0
    exact (congrArg (fun φ => φ.hom c) h).symm
  hpro n := by
    obtain ⟨m, hm⟩ := hK n
    refine ⟨m, fun y => ?_⟩
    erw [iterT_map (A := fun n => kernel (actMor (act := act) a n))
      (fun n => kernel.map (actMor (act := act) a (n + 1)) (actMor (act := act) a n) (τ n) (τ n)
        (actMor_comm hc a n)) (dTerm' F 1) m n y, hm, Functor.map_zero]
    rfl

variable (R : Type*) [CommRing R] [Algebra (seqRingLim ρ) R] [Module.Flat (seqRingLim ρ) R]
  [IsDomain R] [IsDiscreteValuationRing R]

/-- **`R ⊗[Λ] lim_n H¹(RF(X_n[0]))` is torsion-free** under the coefficient hypotheses. -/
theorem noZeroSMulDivisors_lamTower (hc : IsCompatAction ρ X τ act) (a : seqRingLim ρ)
    (ha : Irreducible (algebraMap (seqRingLim ρ) R a)) (h2 : IsUnit (2 : R))
    (tX : ∀ n, lamObj ρ X act (dTerm' F 1) (n + 1) →ₗ[seqRingLim ρ] lamObj ρ X act (dTerm' F 1) n)
    (htX : ∀ n x, tX n x = ((dTerm' F 1).map (τ n)).hom x)
    (hK : ∀ n, ∃ m, iterMor (A := fun n => kernel (actMor (act := act) a n))
      (fun n => kernel.map (actMor (act := act) a (n + 1))
      (actMor (act := act) a n) (τ n) (τ n) (actMor_comm hc a n)) m n = 0)
    (hCfin : ∀ n, Finite ((dTerm' F 0).obj (cokernel (actMor (act := act) a n))))
    (e : ℕ) (hC : ∀ c : ∀ n, (dTerm' F 0).obj (cokernel (actMor (act := act) a n)),
      (∀ n, ((dTerm' F 0).map (cokernel.map _ _ (τ n) (τ n) (actMor_comm hc a n))).hom
        (c (n + 1)) = c n) → ∀ n, (2 ^ e : ℕ) • c n = 0) :
    NoZeroSMulDivisors R (R ⊗[seqRingLim ρ] seqLim (A := fun n => lamObj ρ X act (dTerm' F 1) n) tX) :=
  noZeroSMulDivisors_seqLim_of_coeff R ha h2 (coeffDataOfAct F hc a tX htX hK hCfin) e
    (fun c hc' n => hC c hc' n)

end Coeff

section Bound

/-- Compatible families of an inverse system of groups. -/
def compatFamilies {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] (t : ∀ n, A (n + 1) →+ A n) :
    AddSubgroup (∀ n, A n) where
  carrier := {c | ∀ n, t n (c (n + 1)) = c n}
  zero_mem' := fun n => map_zero _
  add_mem' := fun {x y} hx hy n => by
    change t n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' := fun {x} hx n => by
    change t n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- **The bound `hC` from Ribet**: compatible families `c` of `H⁰(U, coker a_n)` are killed by
`2^e` if they inject (`φ`) into the `G`-invariants of a module `N` (`= (T ⊗ Λ/a)^G`) with an
equivariant map `ι : N → V ⊗[ℚ₂] W` whose kernel is killed by `2^e`, where `V` carries the
untwisted action, a subgroup `H` acts trivially on `W`, and `RibetVanishing` holds for `V`
and `H`. -/
theorem hC_of_ribet {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] (t : ∀ n, A (n + 1) →+ A n)
    {G : Type*} [Group G] {N : Type*} [AddCommGroup N] {V W : Type*} [AddCommGroup V]
    [Module ℚ_[2] V] [AddCommGroup W] [Module ℚ_[2] W]
    (σ : G → N →+ N) (σV : G → V →ₗ[ℚ_[2]] V) (σW : G → W →ₗ[ℚ_[2]] W) (H : Subgroup G)
    (hW : ∀ h ∈ H, σW h = LinearMap.id) (hV : RibetVanishing (fun g => (σV g).toAddMonoidHom) H)
    (ι : N →+ V ⊗[ℚ_[2]] W) (hι : ∀ g m, ι (σ g m) = TensorProduct.map (σV g) (σW g) (ι m))
    (e : ℕ) (hker : ∀ m, ι m = 0 → (2 ^ e : ℕ) • m = 0)
    (φ : compatFamilies t →+ N) (hφ : Function.Injective φ) (hφfix : ∀ c g, σ g (φ c) = φ c)
    (c : ∀ n, A n) (hc : ∀ n, t n (c (n + 1)) = c n) : ∀ n, (2 ^ e : ℕ) • c n = 0 := by
  have h0 : (2 ^ e : ℕ) • φ ⟨c, hc⟩ = 0 :=
    fixed_two_pow_of_rational σ (fun g => (TensorProduct.map (σV g) (σW g)).toAddMonoidHom) ι hι
      (fun v hv => tensor_invariants_eq_zero σV σW H hW hV v hv) e hker _ (hφfix _)
  have h1 : (2 ^ e : ℕ) • (⟨c, hc⟩ : compatFamilies t) = 0 :=
    hφ (by rw [map_nsmul, map_zero]; exact h0)
  intro n
  exact congrFun (congrArg (fun y : compatFamilies t => (y : ∀ n, A n)) h1) n

end Bound

section Concrete

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (K : Type u) [Field K] (M : ℕ) {O : ℕ → Type u} [∀ n, CommRing (O n)]
  {ρ : ∀ n, O (n + 1) →+* O n} {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, O n →+* End (X n)}

/-- `H^q(U, −)` of the glue is `dTerm'` of `Γ(U, −)`. -/
theorem k16TermF_eq (q : ℤ) :
    k16TermF (Xs := k16U K M) q = dTerm' (etaleGamma (k16U K M)) q := rfl

variable (R : Type) [CommRing R] [Algebra (seqRingLim ρ) R] [Module.Flat (seqRingLim ρ) R]
  [IsDomain R] [IsDiscreteValuationRing R]

/-- **`Mfull = R ⊗[Λ] (katoK16LamTower K M hc).limHf1` is torsion-free.** Hypotheses: `a ∈ Λ`
mapping to a uniformizer of `R`, `2` a unit in `R`, the kernels of `a` on `X n` pro-zero, the
groups `H⁰(U, coker a_n)` finite, and compatible families of `H⁰(U, coker a_n)` killed by
`2^e`. -/
theorem lamTower_noZeroSMulDivisors_limHf1 (hc : IsCompatAction ρ X τ act) (a : seqRingLim ρ)
    (ha : Irreducible (algebraMap (seqRingLim ρ) R a)) (h2 : IsUnit (2 : R))
    (hK : ∀ n, ∃ m, iterMor (A := fun n => kernel (actMor (act := act) a n))
      (fun n => kernel.map (actMor (act := act) a (n + 1))
      (actMor (act := act) a n) (τ n) (τ n) (actMor_comm hc a n)) m n = 0)
    (hCfin : ∀ n, Finite ((k16TermF (Xs := k16U K M) 0).obj (cokernel (actMor (act := act) a n))))
    (e : ℕ) (hC : ∀ c : ∀ n, (k16TermF (Xs := k16U K M) 0).obj (cokernel (actMor (act := act) a n)),
      (∀ n, ((k16TermF (Xs := k16U K M) 0).map
        (cokernel.map _ _ (τ n) (τ n) (actMor_comm hc a n))).hom (c (n + 1)) = c n) →
        ∀ n, (2 ^ e : ℕ) • c n = 0) :
    NoZeroSMulDivisors R (R ⊗[seqRingLim ρ] (katoK16LamTower K M hc).limHf1) :=
  noZeroSMulDivisors_lamTower (etaleGamma (k16U K M)) R hc a ha h2
    (katoK16LamTower K M hc).pHf1 (fun _ _ => rfl) hK hCfin e hC

section MjZero

variable (K : Type) [Field K] (M : ℕ) {O : ℕ → Type} [∀ n, CommRing (O n)]
  {ρ : ∀ n, O (n + 1) →+* O n} {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, O n →+* End (X n)} (R : Type) [CommRing R] [Algebra (seqRingLim ρ) R]
  [Module.Flat (seqRingLim ρ) R]

/-- **`Mj` of the cone data assembled from `katoK16LamTower`** (`K16ConeData.ofLimitsR R
(katoK16LamTower K M hc) …`, as in `katoK16ConeDataApprox'` / `katoK16ConeDataMod`) is
torsion-free under the hypotheses of `lamTower_noZeroSMulDivisors_limHf1`. -/
theorem ofLimitsR_noZeroSMulDivisors_Mj (hc : IsCompatAction ρ X τ act)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type) [∀ q, AddCommGroup (Wq q)]
    [∀ q, Module (seqRingLim ρ) (Wq q)] [∀ q, Module.Free (seqRingLim ρ) (Wq q)]
    [∀ q, Module.Finite (seqRingLim ρ) (Wq q)] (ψ : ∀ q, Wq q →ₗ[seqRingLim ρ] Wq q)
    (hT : Function.Injective (katoK16LamTower K M hc).limF₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₁ (katoK16LamTower K M hc).limPi₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₂ (katoK16LamTower K M hc).limC₂)
    (e₃R : R ⊗[seqRingLim ρ] (katoK16LamTower K M hc).limHc1 ≃ₗ[R]
      ∀ q, LinearMap.ker ((ψ q).baseChange R))
    (e₆R : R ⊗[seqRingLim ρ] (katoK16LamTower K M hc).limHc2 ≃ₗ[R]
      ∀ q, (R ⊗[seqRingLim ρ] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R))
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R))
    [hfull : NoZeroSMulDivisors R (R ⊗[seqRingLim ρ] (katoK16LamTower K M hc).limHf1)] :
    NoZeroSMulDivisors R
      (ZInQ.Manuscript.RC.Even.K16ConeData.ofLimitsR R (katoK16LamTower K M hc) Wq ψ hT e₃R e₆R hφ).Mj :=
  haveI : NoZeroSMulDivisors R
      (ZInQ.Manuscript.RC.Even.K16ConeData.ofLimitsR R (katoK16LamTower K M hc) Wq ψ hT e₃R e₆R hφ).Mfull := hfull
  ZInQ.Manuscript.RC.Even.K16ConeData.noZeroSMulDivisors_Mj _

end MjZero

end Concrete

end ZInQ.Contrib.MjTorsionFree
