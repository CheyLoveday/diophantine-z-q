import ZInQKernel.Contrib.OneProof.HochschildSerreTwistedNatural
import ZInQKernel.Contrib.OneProof.HochschildSerreExt
import ZInQKernel.Contrib.OneProof.ProcyclicDiscreteCohomology
import ZInQKernel.Contrib.OneProof.KatoGaloisCoinduction

/-! # Shapiro's lemma for an open subgroup, and top-degree vanishing on open subgroups

Let `G` be a topological group and `U ≤ G` an open subgroup of finite index. Write
`resU U : DiscMod G ⥤ DiscMod U` for restriction and `coindU U hU : DiscMod U ⥤ DiscMod G`
for coinduction, `N ↦ {f : G → N | f (u g) = u • f g}` (the coinduction `galCoind` of the
coinduction package, along the inclusion `U → G`).

* `coindU_preservesHomology`, `coindU_injective`: coinduction is exact and preserves
  injectives (it is right adjoint to the exact restriction, `coindAdj`).
* `invariantsCoindIso : invariantsTop U ≅ coindU U hU ⋙ invariantsTop G`.
* **Shapiro** (`shapiroIso`): `H^q(U, A) ≅ H^q(G, CoInd A)` for every discrete `U`-module `A`
  and every `q` (NSW, *Cohomology of Number Fields*, (1.6.4); Serre, *Galois Cohomology*,
  I.2.5). For `U` normal with `q : G ↠ Γ`, `ker q = U`, `CoInd (Res A) ≅ A ⊗ ℤ[Γ]`
  (`galCoindTensor`), whence `shapiroTensorIso : H^q(U, A) ≅ H^q(G, A ⊗ ℤ[Γ])`.
* `IsFinTwo M`: the underlying group of `M` is finite and killed by a power of `2`
  (a finite discrete module of `2`-power order). Coinduction preserves it
  (`coindU_isFinTwo`).
* `TopDegreeVanishing G`: `H³(G, B) = 0` for every finite `B` of `2`-power order — the
  literature hypothesis `cd₂ G ≤ 2` in degree three; `topDegreeVanishing_of_open` derives
  it for every open subgroup of finite index, by Shapiro.

The generic step (`derivedCompIso`): for an exact functor `F` preserving injectives and an
isomorphism `G ≅ F ⋙ G'` of additive functors, `H^q(RG(N)) ≅ H^q(RG'(F N))`, computed on
an injective resolution.
-/

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.ProcyclicCohomology

noncomputable section

namespace ZInQ.Contrib.TopDegreeDescent

section Generic

variable {𝒜 𝒜' ℬ : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ] [Abelian 𝒜]
  [Abelian 𝒜'] [Abelian ℬ] [HasDerivedCategory 𝒜] [HasDerivedCategory 𝒜']
  [HasDerivedCategory ℬ] [EnoughInjectives 𝒜] [EnoughInjectives 𝒜']

/-- The image of an injective model under an exact functor preserving injectives. -/
def injModelMap (F : 𝒜 ⥤ 𝒜') [F.Additive] [F.PreservesHomology]
    (hF : ∀ J : 𝒜, Injective J → Injective (F.obj J)) {N : 𝒜} (m : InjModel N) :
    InjModel (F.obj N) where
  K := (F.mapHomologicalComplex _).obj m.K
  isStrictlyGE := inferInstance
  injective n := hF _ (m.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app N ≫
    (F.mapHomologicalComplex _).map m.ι
  quasiIso := inferInstance

/-- `G(K) ≅ G'(F(K))` for `G ≅ F ⋙ G'`. -/
def compComplexIso {G : 𝒜 ⥤ ℬ} {G' : 𝒜' ⥤ ℬ} (F : 𝒜 ⥤ 𝒜') [G.Additive] [G'.Additive]
    [F.Additive] (e : G ≅ F ⋙ G') (K : CochainComplex 𝒜 ℤ) :
    (G.mapHomologicalComplex _).obj K ≅
      (G'.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => e.app (K.X n))
    (fun i j _ => (e.hom.naturality (K.d i j)).symm)

/-- **`H^q(RG(N)) ≅ H^q(RG'(F N))`** for `G ≅ F ⋙ G'`, `F` exact preserving injectives. -/
def derivedCompIso (F : 𝒜 ⥤ 𝒜') [F.Additive] [F.PreservesHomology]
    (hF : ∀ J : 𝒜, Injective J → Injective (F.obj J)) (G : 𝒜 ⥤ ℬ) (G' : 𝒜' ⥤ ℬ)
    [G.Additive] [G'.Additive] (e : G ≅ F ⋙ G') (N : 𝒜) (q : ℤ) :
    (homologyFunctor ℬ q).obj (Plus.ι.obj (G.rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor 𝒜 0).obj N))) ≅
      (homologyFunctor ℬ q).obj (Plus.ι.obj (G'.rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor 𝒜' 0).obj (F.obj N)))) :=
  (InjModel.ofResolution (InjectiveResolution.of N)).homologyIso G q ≪≫
    HomologicalComplex.homologyMapIso
      (compComplexIso F e (InjModel.ofResolution (InjectiveResolution.of N)).K) q ≪≫
    ((injModelMap F hF (InjModel.ofResolution (InjectiveResolution.of N))).homologyIso G' q).symm

end Generic

section DiscModLemmas

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma discMod_mono_of_injective {M N : DiscMod G} (f : M ⟶ N)
    (hf : Function.Injective f.hom.hom.hom) : Mono f := by
  have := mono_of_injective ((DiscMod.ι G).map f) hf
  exact (DiscMod.ι G).mono_of_mono_map this

lemma discMod_epi_of_surjective {M N : DiscMod G} (f : M ⟶ N)
    (hf : Function.Surjective f.hom.hom.hom) : Epi f := by
  have h1 : Epi ((Action.forget AddCommGrpCat.{u} G).map ((DiscMod.ι G).map f)) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hf
  have h2 : Epi ((DiscMod.ι G).map f) := (Action.forget AddCommGrpCat.{u} G).epi_of_epi_map h1
  exact (DiscMod.ι G).epi_of_epi_map h2

omit [IsTopologicalGroup G] in
lemma discMod_injective_of_mono {M N : DiscMod G} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  injective_of_mono ((DiscMod.ι G).map f)

/-- Exactness in `DiscMod G` from exactness of the underlying groups. -/
lemma discMod_exact_of_apply {S : ShortComplex (DiscMod G)}
    (h : ∀ x : S.X₂.obj.V, S.g.hom.hom.hom x = 0 → ∃ y, S.f.hom.hom.hom y = x) : S.Exact := by
  have := discMod_ι_preservesHomology (G := G)
  rw [← ShortComplex.exact_map_iff_of_faithful S (DiscMod.ι G ⋙ Action.forget _ G)]
  exact (ShortComplex.ab_exact_iff _).2 h

end DiscModLemmas

section Coind

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]

scoped instance subtype_range_finiteIndex : U.subtype.range.FiniteIndex := by
  rw [Subgroup.range_subtype]
  infer_instance

/-- Restriction `DiscMod G ⥤ DiscMod U`. -/
def resU : DiscMod G ⥤ DiscMod U := galCoindRes U.subtype continuous_subtype_val

/-- Coinduction `DiscMod U ⥤ DiscMod G`. -/
def coindU : DiscMod U ⥤ DiscMod G := galCoind U.subtype hU.isOpenMap_subtype_val

/-- Frobenius reciprocity `resU ⊣ coindU`. -/
def coindAdj : resU U ⊣ coindU U hU :=
  galCoindAdj U.subtype continuous_subtype_val hU.isOpenMap_subtype_val

instance resU_additive : (resU U).Additive where
  map_add := rfl

instance coindU_additive : (coindU U hU).Additive := (coindAdj U hU).right_adjoint_additive

instance resU_preservesMonomorphisms : (resU U).PreservesMonomorphisms where
  preserves f _ := discMod_mono_of_injective ((resU U).map f) (discMod_injective_of_mono f)

omit [TopologicalSpace G] [IsTopologicalGroup G] [U.FiniteIndex] in
lemma rightRel_out_mem (g : G) :
    g * ((Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out)⁻¹ ∈ U := by
  have h := Quotient.mk_out (s := QuotientGroup.rightRel U) g
  exact (QuotientGroup.rightRel_apply).1 h

omit [TopologicalSpace G] [IsTopologicalGroup G] [U.FiniteIndex] in
lemma rightRel_out_mul (u : U) (g : G) :
    (Quotient.mk'' ((u : G) * g) : Quotient (QuotientGroup.rightRel U)).out =
      (Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out := by
  congr 1
  apply Quotient.sound
  change QuotientGroup.rightRel U ((u : G) * g) g
  rw [QuotientGroup.rightRel_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  exact U.inv_mem u.2

/-- Lifting along a map of `U`-modules: a coinduced function whose values lift lifts. -/
lemma coind_lift {N N' : DiscMod U} (p : N ⟶ N') (F' : ((coindU U hU).obj N').obj.V)
    (h : ∀ g : G, ∃ n : N.obj.V, p.hom.hom.hom n = F'.1 g) :
    ∃ F : ((coindU U hU).obj N).obj.V, ((coindU U hU).map p).hom.hom.hom F = F' := by
  choose n hn using h
  let s : G → G := fun g => (Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out
  let Fv : G → N.obj.V := fun g =>
    (N.obj.ρ ⟨g * (s g)⁻¹, rightRel_out_mem U g⟩).asHom.hom (n (s g))
  have key : ∀ (y a b : G) (hab : a = b) (ha : y * a⁻¹ ∈ U) (hb : y * b⁻¹ ∈ U),
      (N.obj.ρ ⟨y * a⁻¹, ha⟩).asHom.hom (n a) = (N.obj.ρ ⟨y * b⁻¹, hb⟩).asHom.hom (n b) := by
    intro y a b hab _ _
    subst hab
    rfl
  have hF : Fv ∈ galCoindSubgroup U.subtype N.obj := by
    intro u g
    change (N.obj.ρ ⟨(u : G) * g * (s ((u : G) * g))⁻¹, _⟩).asHom.hom (n (s ((u : G) * g))) =
      (N.obj.ρ u).asHom.hom ((N.obj.ρ ⟨g * (s g)⁻¹, rightRel_out_mem U g⟩).asHom.hom (n (s g)))
    refine (key ((u : G) * g) (s ((u : G) * g)) (s g) (rightRel_out_mul U u g) _
      (by rw [mul_assoc]; exact U.mul_mem u.2 (rightRel_out_mem U g))).trans ?_
    rw [← rho_mul_apply]
    have hm : ∀ v w : U, (v : G) = w →
        (N.obj.ρ v).asHom.hom (n (s g)) = (N.obj.ρ w).asHom.hom (n (s g)) :=
      fun v w h => by rw [Subtype.ext h]
    exact hm _ _ (mul_assoc _ _ _)
  refine ⟨⟨Fv, hF⟩, Subtype.ext (funext fun g => ?_)⟩
  change p.hom.hom.hom ((N.obj.ρ ⟨g * (s g)⁻¹, rightRel_out_mem U g⟩).asHom.hom (n (s g))) = F'.1 g
  rw [hom_ρ_apply p.hom, hn]
  have h2 : F'.1 (g * (s g)⁻¹ * s g) =
      (N'.obj.ρ ⟨g * (s g)⁻¹, rightRel_out_mem U g⟩).asHom.hom (F'.1 (s g)) :=
    F'.2 ⟨g * (s g)⁻¹, rightRel_out_mem U g⟩ (s g)
  rw [← h2, inv_mul_cancel_right]

lemma coindU_exact (S : ShortComplex (DiscMod U)) (hS : S.Exact) :
    (S.map (coindU U hU)).Exact := by
  apply discMod_exact_of_apply
  intro x hx
  have hx' : ∀ g, S.g.hom.hom.hom (x.1 g) = 0 := fun g =>
    congrArg (fun F : ((coindU U hU).obj S.X₃).obj.V => F.1 g) hx
  exact coind_lift U hU S.f x (fun g => discMod_exact_apply hS _ (hx' g))

instance coindU_preservesHomology : (coindU U hU).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (coindU_exact U hU)

lemma coindU_injective (J : DiscMod U) (hJ : Injective J) : Injective ((coindU U hU).obj J) :=
  (coindAdj U hU).map_injective J hJ

/-- Restricting a trivial module gives the trivial module. -/
def trivialResIso : trivialFunctor G ⋙ resU U ≅ trivialFunctor U :=
  NatIso.ofComponents (fun _ => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _)
    (fun _ => rfl))) (fun _ => rfl)

/-- **`(−)^U ≅ CoInd(−)^G`.** -/
def invariantsCoindIso : invariantsTop U ≅ coindU U hU ⋙ invariantsTop G :=
  (invariantsTopAdjunction U).rightAdjointUniq
    (((invariantsTopAdjunction G).comp (coindAdj U hU)).ofNatIsoLeft (trivialResIso U))

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **Shapiro's lemma**: `H^q(U, A) ≅ H^q(G, CoInd A)`. -/
def shapiroIso (A : DiscMod U) (q : ℤ) : groupCoh U q A ≅ groupCoh G q ((coindU U hU).obj A) :=
  derivedCompIso (coindU U hU) (coindU_injective U hU) (invariantsTop U) (invariantsTop G)
    (invariantsCoindIso U hU) A q

/-- `H^q(G, −)` applied to an isomorphism. -/
def groupCohMapIso (q : ℤ) {M M' : DiscMod G} (e : M ≅ M') : groupCoh G q M ≅ groupCoh G q M' :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso
    (Plus.ι.mapIso ((derivedInvariants G).mapIso ((Plus.singleFunctor _ 0).mapIso e)))

section Normal

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : G →* Γ) (hqs : Function.Surjective q) (hker : q.ker = U.subtype.range)
  (hq : Continuous q)

/-- **Shapiro for a normal open subgroup**: `H^n(U, A) ≅ H^n(G, A ⊗ ℤ[Γ])`, `Γ = G/U`. -/
def shapiroTensorIso (A : DiscMod G) (n : ℤ) :
    groupCoh U n ((resU U).obj A) ≅ groupCoh G n ((galCoindTensor q hq).obj A) :=
  shapiroIso U hU ((resU U).obj A) n ≪≫
    groupCohMapIso n ((galCoindResIso U.subtype q hqs hker hq continuous_subtype_val
      hU.isOpenMap_subtype_val).app A)

end Normal

end Coind

section FinTwo

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- `M` is a finite discrete module of `2`-power order: finite, killed by a power of `2`. -/
def IsFinTwo (M : DiscMod H) : Prop :=
  Finite M.obj.V ∧ ∃ k : ℕ, ∀ x : M.obj.V, (2 ^ k : ℕ) • x = 0

variable [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
lemma IsFinTwo.of_injective {M N : DiscMod H} (f : M ⟶ N) (hf : Function.Injective f.hom.hom.hom)
    (hN : IsFinTwo N) : IsFinTwo M := by
  obtain ⟨hfin, k, hk⟩ := hN
  refine ⟨Finite.of_injective _ hf, k, fun x => hf ?_⟩
  rw [map_nsmul, hk, map_zero]

omit [IsTopologicalGroup H] in
lemma IsFinTwo.of_mono {M N : DiscMod H} (f : M ⟶ N) [Mono f] (hN : IsFinTwo N) : IsFinTwo M :=
  IsFinTwo.of_injective f (discMod_injective_of_mono f) hN

omit [IsTopologicalGroup H] in
lemma IsFinTwo.of_iso {M N : DiscMod H} (e : M ≅ N) (hN : IsFinTwo N) : IsFinTwo M :=
  IsFinTwo.of_mono e.hom hN

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

variable (H) in
/-- **Top-degree vanishing** `H³(H, B) = 0` for finite `B` of `2`-power order.

Literature hypothesis (NSW, *Cohomology of Number Fields*, 2nd ed., (7.1.8) Theorem (i),
p. 376): "The cohomological dimension of G_k is cd_p(k) = 2, if p ≠ char(k); 1, if
p = char(k), and cd_p(L) ≤ 1 for every extension L|k of degree divisible by p^∞."
For `H = G_k` with `k` a local field of characteristic `≠ 2` and `p = 2`, `cd₂ H ≤ 2` gives
`H³(H, B) = 0` for every finite `2`-primary `B`; this is the consumed form. -/
def TopDegreeVanishing : Prop :=
  ∀ B : DiscMod H, IsFinTwo B → IsZero (groupCoh H 3 B)

end FinTwo

section CoindFinTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]

lemma coindU_isFinTwo (A : DiscMod U) (hA : IsFinTwo A) : IsFinTwo ((coindU U hU).obj A) := by
  obtain ⟨hfin, k, hk⟩ := hA
  have : Finite (Quotient (QuotientGroup.rightRel U)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel U).symm
  refine ⟨?_, k, fun x => Subtype.ext (funext fun g => ?_)⟩
  · let r : ((coindU U hU).obj A).obj.V → (Quotient (QuotientGroup.rightRel U) → A.obj.V) :=
      fun F c => F.1 c.out
    refine Finite.of_injective r (fun F₁ F₂ h => Subtype.ext (funext fun g => ?_))
    have h1 := F₁.2 ⟨g * ((Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out)⁻¹,
      rightRel_out_mem U g⟩ (Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out
    have h2 := F₂.2 ⟨g * ((Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out)⁻¹,
      rightRel_out_mem U g⟩ (Quotient.mk'' g : Quotient (QuotientGroup.rightRel U)).out
    change F₁.1 (g * _ * _) = _ at h1
    change F₂.1 (g * _ * _) = _ at h2
    rw [inv_mul_cancel_right] at h1 h2
    rw [h1, h2]
    exact congrArg _ (congrFun h (Quotient.mk'' g))
  · exact hk (x.1 g)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

include hU in
/-- **`H³(U, −) = 0` on finite `2`-primary modules**, for `U` open of finite index, from
`TopDegreeVanishing G` and Shapiro. -/
theorem topDegreeVanishing_of_open (h : TopDegreeVanishing G) : TopDegreeVanishing U :=
  fun B hB => IsZero.of_iso (h _ (coindU_isFinTwo U hU B hB)) (shapiroIso U hU B 3)

end CoindFinTwo

end ZInQ.Contrib.TopDegreeDescent
