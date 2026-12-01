import ZInQKernel.Contrib.OneProof.RC.Even.AppENSWDualQ2
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalCont
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalH2loc
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2Lim
import ZInQKernel.Contrib.OneProof.KatoEtaleGlueBridge

/-!
# Appendix E, cone clause 2: the local terms of the glue limit as continuous `H²`, and Shapiro facts

Write `Ω` for the algebraic closure `katoLCOmega2` of `ℚ₂`, `G₂ = Gal(Ω/ℚ₂)`, and `G_ℚ = Gal(Q̄/ℚ)`.
For a discrete `G_ℚ`-module `X`, the local term of Kato's glue at the place `2` is
`(katoGPLocTerm M 2).obj ((katoDCSheaf M).obj X)`, the étale `H²` at `Spec ℚ₂` of the pulled-back
Galois sheaf. The world identifies it with étale `H²` of the restricted module
(`katoGPLocTermIso`, natural in `X` by `katoKLLocTermIso_nat`) and that with continuous cohomology
(`katoKLHqContEquiv`, natural). Composing gives:

PROVED:
* `katoLocTermContX X` — the local term of `X` is `H²(G₂, Res X)` (continuous cochains);
* `katoLocTermContX_natural` — naturality in maps `f : X ⟶ Y` of discrete `G_ℚ`-modules.

For the level-`k` coefficient `X_k = Coind_{Γ_k}(A_k)` of the glue (`katoGLX`), the `Λ`-action of a
group element and the transitions are images of maps of discrete `G_ℚ`-modules (`katoGLAct_single`,
`katoGLτ`), so:
* `katoLocTermCont k`, `katoGLAct_single_eq`, `katoLocTermCont_act`, `katoLocTermCont_trans`.

Shapiro facts (generic over a continuous `q : G → Γ`, `Γ` finite discrete, then at level `k` with
`q = q_k ∘ ι : G₂ → Γ_k`, which is surjective):
* `coindHomRes_injective` / `katoIk_hom_mu_injects` — for `q` surjective, a morphism `Coind N ⟶ μ` is
  determined by its restriction along `δ₁ : N → Coind N`; so `Hom_{G₂}(I_k, μ)` embeds additively in
  `Hom(Res A_k, μ)`;
* `coindHomFixedEquiv` / `katoIk_hom_mu_inv` — the translation-fixed morphisms `Coind N ⟶ μ` are the
  morphisms `N ⟶ μ` (`φ ↦ φ ∘ δ₁`, inverse `ψ ↦ (∑_Γ) ≫ ψ`).
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Manuscript.RC.IwasawaLimit

section Term

variable (M : ℕ) [NeZero M]

/-- The world's local-term isomorphism `katoGPLocTermIso` at `X`, as an additive equivalence onto the
étale `H²` of the restricted module (PROVED: definition). -/
noncomputable def katoLocTermIsoX (X : DiscreteGMod Gal(katoGTOmega/ℚ)) :
    ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj X)) ≃+
      ↑((katoKLHq 2).obj (katoLCResDecomp.obj X)) :=
  ((katoGPLocTermIso M ((2 : ℕ) : ℤ)).app X).addCommGroupIsoToAddEquiv

/-- Naturality of `katoLocTermIsoX` (PROVED, from `katoKLLocTermIso_nat`). -/
theorem katoLocTermIsoX_natural {X Y : DiscreteGMod Gal(katoGTOmega/ℚ)} (f : X ⟶ Y)
    (y : ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj X))) :
    katoLocTermIsoX M Y
        (AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map ((katoDCSheaf M).map f)) y) =
      AddCommGrpCat.Hom.hom ((katoKLHq 2).map (katoLCResDecomp.map f)) (katoLocTermIsoX M X y) :=
  congrArg (fun g => g.hom y) (katoKLLocTermIso_nat M 2 f)

/-- **The local term of a global coefficient as continuous `H²`** (PROVED: composite of the world's
`katoGPLocTermIso` and `katoKLHqContEquiv`). -/
noncomputable def katoLocTermContX (X : DiscreteGMod Gal(katoGTOmega/ℚ)) :
    ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj X)) ≃+ locH2 (katoLCResDecomp.obj X) :=
  (katoLocTermIsoX M X).trans (katoKLHqContEquiv 2 (katoLCResDecomp.obj X))

/-- The value of the identification (PROVED). -/
theorem katoLocTermContX_apply (X : DiscreteGMod Gal(katoGTOmega/ℚ))
    (y : ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj X))) :
    katoLocTermContX M X y = katoKLHqContEquiv 2 (katoLCResDecomp.obj X) (katoLocTermIsoX M X y) := by
  unfold katoLocTermContX
  exact AddEquiv.trans_apply _ _ _

/-- **Naturality of the identification** in maps of discrete `G_ℚ`-modules (PROVED). -/
theorem katoLocTermContX_natural {X Y : DiscreteGMod Gal(katoGTOmega/ℚ)} (f : X ⟶ Y)
    (y : ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj X))) :
    katoLocTermContX M Y
        (AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map ((katoDCSheaf M).map f)) y) =
      locH2Map (katoLCResDecomp.map f) (katoLocTermContX M X y) := by
  rw [katoLocTermContX_apply, katoLocTermContX_apply, katoLocTermIsoX_natural M f y]
  exact katoKLHqContEquiv_natural 2 (katoLCResDecomp.map f) (katoLocTermIsoX M X y)

end Term

section Level

attribute [local instance] katoGLTop katoGLDiscrete

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ))))

/-- `I_k = Res (Coind_{Γ_k} A_k)`: the level-`k` coefficient of the glue restricted to `G₂`. -/
noncomputable abbrev katoIk (k : ℕ) : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  katoLCResDecomp.obj ((katoGLCoind k).obj (concA E χ hχ k))

/-- **The `k`-th local term of the glue as continuous `H²(G₂, I_k)`**: `katoLocTermContX` at the
level-`k` coefficient `Coind_{Γ_k}(A_k)`, whose sheaf is `katoGLX M E χ hχ k` (PROVED: definition). -/
noncomputable abbrev katoLocTermCont (k : ℕ) :
    ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj ((katoGLCoind k).obj (concA E χ hχ k)))) ≃+
      locH2 (katoIk E χ hχ k) :=
  katoLocTermContX M ((katoGLCoind k).obj (concA E χ hχ k))

/-- Translation by `γ ∈ Γ_k` on the level-`k` coefficient `Coind_{Γ_k}(A_k)` (definition). -/
noncomputable def katoCoindTranslate (k : ℕ) (γ : CycGroup k) :
    (katoGLCoind k).obj (concA E χ hχ k) ⟶ (katoGLCoind k).obj (concA E χ hχ k) :=
  (galCoindTensorTranslate (katoGLq k) (katoGLq_continuous k) γ).app (concA E χ hχ k)

/-- The glue's `Λ`-action of a group element `γ` is the sheaf map of translation by `γ⁻¹` (PROVED:
the world's `katoGLAct_single`). -/
theorem katoGLAct_single_eq (k : ℕ) (γ : CycGroup k) :
    ((katoGLAct M E χ hχ k) (MonoidAlgebra.single γ 1)).asHom =
      (katoDCSheaf M).map (katoCoindTranslate E χ hχ k γ⁻¹) :=
  katoGLAct_single M E χ hχ k γ

/-- **Translation on the coefficient corresponds to translation on `I_k`** (PROVED). -/
theorem katoLocTermCont_act (k : ℕ) (γ : CycGroup k)
    (y : ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj ((katoDCSheaf M).obj ((katoGLCoind k).obj (concA E χ hχ k))))) :
    katoLocTermCont M E χ hχ k (AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map
        ((katoDCSheaf M).map (katoCoindTranslate E χ hχ k γ))) y) =
      locH2Map (katoLCResDecomp.map (katoCoindTranslate E χ hχ k γ)) (katoLocTermCont M E χ hχ k y) :=
  katoLocTermContX_natural M _ y

/-- **The glue's transitions correspond to the restricted coefficient transitions** (PROVED). The
glue's transition `katoGLτ M E χ hχ k` is the sheaf map of `katoGLTrans` (by definition). -/
theorem katoLocTermCont_trans (k : ℕ)
    (y : ↑((katoGPLocTerm M ((2 : ℕ) : ℤ)).obj
      ((katoDCSheaf M).obj ((katoGLCoind (k + 1)).obj (concA E χ hχ (k + 1)))))) :
    katoLocTermCont M E χ hχ k
        (AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map
          ((katoDCSheaf M).map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) k))) y) =
      locH2Map (katoLCResDecomp.map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) k))
        (katoLocTermCont M E χ hχ (k + 1) y) :=
  katoLocTermContX_natural M _ y

end Level

section Shapiro

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ] [DecidableEq Γ]
  (q : G →* Γ) (hq : Continuous q)

/-- The action of `σ` on a discrete module, as an additive map. -/
abbrev actOn (N : DiscreteGMod G) (σ : G) : ↑N.obj.V →+ ↑N.obj.V :=
  AddCommGrpCat.Hom.hom (N.obj.ρ σ).asHom

/-- A morphism of discrete modules, as an additive map. -/
abbrev homOn {N N' : DiscreteGMod G} (φ : N ⟶ N') : ↑N.obj.V →+ ↑N'.obj.V :=
  AddCommGrpCat.Hom.hom φ.hom.hom

omit [IsTopologicalGroup G] in
/-- Morphisms commute with the actions (PROVED). -/
theorem homOn_actOn {N N' : DiscreteGMod G} (φ : N ⟶ N') (σ : G) (x : ↑N.obj.V) :
    homOn φ (actOn N σ x) = actOn N' σ (homOn φ x) := by
  have := ConcreteCategory.congr_hom (φ.hom.comm σ) x
  simpa using this

/-- `δ₁ : N → Coind N`, `a ↦ (1 ↦ a, γ ≠ 1 ↦ 0)` (PROVED: definition). -/
def coindDelta (N : DiscreteGMod G) : ↑N.obj.V →+ ↑((galCoindTensor q hq).obj N).obj.V :=
  AddMonoidHom.single (fun _ : Γ => (↑N.obj.V : Type)) 1

/-- The action of `σ` on `δ₁ b` (PROVED: `σ · δ₁ b = δ_{q(σ)⁻¹} (σ b)`). -/
theorem actOn_coindDelta (N : DiscreteGMod G) (σ : G) (b : ↑N.obj.V) :
    actOn ((galCoindTensor q hq).obj N) σ (coindDelta q hq N b) =
      (Pi.single (q σ)⁻¹ (actOn N σ b) : Γ → ↑N.obj.V) := by
  funext x
  change actOn N σ ((Pi.single (1 : Γ) b : Γ → ↑N.obj.V) (x * q σ)) = _
  by_cases hx : x = (q σ)⁻¹
  · subst hx
    simp
  · have hx' : x * q σ ≠ 1 := fun h => hx (eq_inv_of_mul_eq_one_left h)
    rw [Pi.single_eq_of_ne hx', map_zero, Pi.single_eq_of_ne hx]

/-- Restriction of a morphism out of `Coind N` along `δ₁` (PROVED: definition). -/
def coindHomRes (N μ : DiscreteGMod G) :
    ((galCoindTensor q hq).obj N ⟶ μ) →+ (↑N.obj.V →+ ↑μ.obj.V) where
  toFun φ := (homOn φ).comp (coindDelta q hq N)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Shapiro, injectivity**: for `q` surjective, a morphism `Coind N ⟶ μ` is determined by its
restriction along `δ₁` (PROVED). -/
theorem coindHomRes_injective (hqs : Function.Surjective q) (N μ : DiscreteGMod G) :
    Function.Injective (coindHomRes q hq N μ) := by
  classical
  have := Fintype.ofFinite Γ
  intro φ ψ h
  have hδ : ∀ b, homOn φ (coindDelta q hq N b) = homOn ψ (coindDelta q hq N b) :=
    fun b => DFunLike.congr_fun h b
  have hsingle : ∀ (γ : Γ) (a : ↑N.obj.V),
      homOn φ (Pi.single γ a : Γ → ↑N.obj.V) = homOn ψ (Pi.single γ a : Γ → ↑N.obj.V) := by
    intro γ a
    obtain ⟨σ, hσ⟩ := hqs γ⁻¹
    have key : (Pi.single γ a : Γ → ↑N.obj.V) =
        actOn ((galCoindTensor q hq).obj N) σ (coindDelta q hq N (actOn N σ⁻¹ a)) := by
      rw [actOn_coindDelta, hσ, inv_inv]
      congr 1
      rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← End.mul_asHom, ← map_mul,
        mul_inv_cancel, map_one]
      rfl
    rw [key, homOn_actOn, homOn_actOn, hδ]
  ext f
  let Φ : (Γ → ↑N.obj.V) →+ ↑μ.obj.V := homOn φ
  let Ψ : (Γ → ↑N.obj.V) →+ ↑μ.obj.V := homOn ψ
  have hΦΨ : Φ = Ψ := AddMonoidHom.functions_ext _ Φ Ψ hsingle
  exact DFunLike.congr_fun hΦΨ f

omit [DecidableEq Γ] in
/-- Translation, pointwise (PROVED: the world's `galCoindTensorTranslate_app_apply`). -/
theorem homOn_translate_apply (N : DiscreteGMod G) (γ : Γ) (f : ↑((galCoindTensor q hq).obj N).obj.V)
    (x : Γ) :
    (homOn ((galCoindTensorTranslate q hq γ).app N) f : Γ → ↑N.obj.V) x = (f : Γ → ↑N.obj.V) (γ * x) :=
  congrFun (galCoindTensorTranslate_app_apply q hq γ N f) x

/-- Translation by `γ` sends `δ₁ b` to `δ_{γ⁻¹} b` (PROVED). -/
theorem homOn_translate_coindDelta (N : DiscreteGMod G) (γ : Γ) (b : ↑N.obj.V) :
    homOn ((galCoindTensorTranslate q hq γ).app N) (coindDelta q hq N b) =
      (Pi.single γ⁻¹ b : Γ → ↑N.obj.V) := by
  funext x
  refine (homOn_translate_apply q hq N γ _ x).trans ?_
  change (Pi.single (1 : Γ) b : Γ → ↑N.obj.V) (γ * x) = _
  by_cases hx : x = γ⁻¹
  · subst hx
    rw [mul_inv_cancel, Pi.single_eq_same, Pi.single_eq_same]
  · have hx' : γ * x ≠ 1 := fun h => hx (eq_inv_of_mul_eq_one_right h)
    rw [Pi.single_eq_of_ne hx', Pi.single_eq_of_ne hx]

/-- The morphisms `Coind N ⟶ μ` fixed by every translation (definition). -/
def coindHomFixed (N μ : DiscreteGMod G) : AddSubgroup ((galCoindTensor q hq).obj N ⟶ μ) where
  carrier := {φ | ∀ γ : Γ, (galCoindTensorTranslate q hq γ).app N ≫ φ = φ}
  zero_mem' := fun _ => Limits.comp_zero
  add_mem' := fun ha hb γ => by rw [Preadditive.comp_add, ha γ, hb γ]
  neg_mem' := fun ha γ => by rw [Preadditive.comp_neg, ha γ]

/-- A fixed morphism takes the same value on `δ_γ a` and `δ₁ a` (PROVED). -/
theorem coindHomFixed_single {N μ : DiscreteGMod G} (φ : coindHomFixed q hq N μ) (γ : Γ)
    (a : ↑N.obj.V) :
    homOn φ.1 (Pi.single γ a : Γ → ↑N.obj.V) = homOn φ.1 (coindDelta q hq N a) := by
  have e : (Pi.single γ a : Γ → ↑N.obj.V) =
      homOn ((galCoindTensorTranslate q hq γ⁻¹).app N) (coindDelta q hq N a) := by
    rw [homOn_translate_coindDelta, inv_inv]
  exact (congrArg (homOn φ.1) e).trans
    (DFunLike.congr_fun (congrArg homOn (φ.2 γ⁻¹)) (coindDelta q hq N a))

/-- `φ ∘ δ₁` is equivariant for a fixed `φ` (PROVED). -/
theorem coindHomFixed_delta_actOn {N μ : DiscreteGMod G} (φ : coindHomFixed q hq N μ) (σ : G)
    (a : ↑N.obj.V) :
    homOn φ.1 (coindDelta q hq N (actOn N σ a)) = actOn μ σ (homOn φ.1 (coindDelta q hq N a)) := by
  rw [← homOn_actOn, actOn_coindDelta]
  exact (coindHomFixed_single q hq φ (q σ)⁻¹ (actOn N σ a)).symm

/-- The restriction `φ ∘ δ₁` of a fixed morphism, as a morphism `N ⟶ μ` (definition). -/
def coindFixedRes {N μ : DiscreteGMod G} (φ : coindHomFixed q hq N μ) : N ⟶ μ :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom ((homOn φ.1).comp (coindDelta q hq N))
      comm := fun σ => by
        ext a
        exact coindHomFixed_delta_actOn q hq φ σ a }

section Sum

variable [Fintype Γ]

/-- The sum over `Γ`, `Coind N → N`, `f ↦ ∑ γ, f γ`, as an additive map (definition). -/
def coindSumAdd (N : DiscreteGMod G) : ↑((galCoindTensor q hq).obj N).obj.V →+ ↑N.obj.V where
  toFun f := ∑ γ, (f : Γ → ↑N.obj.V) γ
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

omit [DecidableEq Γ] in
/-- The sum is equivariant (PROVED). -/
theorem coindSumAdd_actOn (N : DiscreteGMod G) (σ : G) (f : ↑((galCoindTensor q hq).obj N).obj.V) :
    coindSumAdd q hq N (actOn ((galCoindTensor q hq).obj N) σ f) =
      actOn N σ (coindSumAdd q hq N f) := by
  change ∑ x, (actOn ((galCoindTensor q hq).obj N) σ f : Γ → ↑N.obj.V) x =
    actOn N σ (∑ x, (f : Γ → ↑N.obj.V) x)
  exact (Fintype.sum_equiv (Equiv.mulRight (q σ)) _ (fun x => actOn N σ ((f : Γ → ↑N.obj.V) x))
    (fun x => galCoindTensorObj_rho_apply q N.obj σ f x)).trans
    (map_sum (actOn N σ) (fun x => (f : Γ → ↑N.obj.V) x) Finset.univ).symm

/-- The sum over `Γ` as a morphism of discrete modules `Coind N ⟶ N` (definition). -/
def coindSumHom (N : DiscreteGMod G) : (galCoindTensor q hq).obj N ⟶ N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (coindSumAdd q hq N)
      comm := fun σ => by
        ext f
        exact coindSumAdd_actOn q hq N σ f }

omit [DecidableEq Γ] in
/-- The sum is invariant under translation (PROVED). -/
theorem translate_comp_coindSumHom (N : DiscreteGMod G) (γ : Γ) :
    (galCoindTensorTranslate q hq γ).app N ≫ coindSumHom q hq N = coindSumHom q hq N := by
  ext f
  exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun x => homOn_translate_apply q hq N γ f x)

theorem coindSumHom_coindDelta (N : DiscreteGMod G) (a : ↑N.obj.V) :
    homOn (coindSumHom q hq N) (coindDelta q hq N a) = a :=
  Fintype.sum_pi_single' (1 : Γ) a

/-- **Shapiro on invariants**: translation-fixed morphisms `Coind N ⟶ μ` are the morphisms
`N ⟶ μ` (PROVED; forward `φ ↦ φ ∘ δ₁`, inverse `ψ ↦ (∑_Γ) ≫ ψ`; no surjectivity needed). -/
noncomputable def coindHomFixedEquiv (N μ : DiscreteGMod G) :
    coindHomFixed q hq N μ ≃+ (N ⟶ μ) where
  toFun φ := coindFixedRes q hq φ
  invFun ψ := ⟨coindSumHom q hq N ≫ ψ, fun γ => by
    rw [← Category.assoc, translate_comp_coindSumHom]⟩
  left_inv φ := by
    apply Subtype.ext
    ext f
    let Φ : (Γ → ↑N.obj.V) →+ ↑μ.obj.V := homOn (coindSumHom q hq N ≫ coindFixedRes q hq φ)
    let Ψ : (Γ → ↑N.obj.V) →+ ↑μ.obj.V := homOn φ.1
    have hΦΨ : Φ = Ψ := AddMonoidHom.functions_ext _ Φ Ψ (fun γ a =>
      (congrArg (fun z => homOn φ.1 (coindDelta q hq N z)) (Fintype.sum_pi_single' γ a)).trans
        (coindHomFixed_single q hq φ γ a).symm)
    exact DFunLike.congr_fun hΦΨ f
  right_inv ψ := by
    ext a
    exact congrArg (homOn ψ) (coindSumHom_coindDelta q hq N a)
  map_add' _ _ := rfl

end Sum

/-- Morphisms `X ⟶ μ` fixed by a family `t` of endomorphisms of `X` (definition). -/
def homFixedBy {X : DiscreteGMod G} (t : Γ → (X ⟶ X)) (μ : DiscreteGMod G) : AddSubgroup (X ⟶ μ) where
  carrier := {φ | ∀ γ, t γ ≫ φ = φ}
  zero_mem' := fun _ => Limits.comp_zero
  add_mem' := fun ha hb γ => by rw [Preadditive.comp_add, ha γ, hb γ]
  neg_mem' := fun ha γ => by rw [Preadditive.comp_neg, ha γ]

/-- Precomposition with an isomorphism `X ≅ Coind N`, then restriction along `δ₁` (definition). -/
def coindHomResVia {X : DiscreteGMod G} (N μ : DiscreteGMod G) (e : X ≅ (galCoindTensor q hq).obj N) :
    (X ⟶ μ) →+ (↑N.obj.V →+ ↑μ.obj.V) :=
  (coindHomRes q hq N μ).comp (Preadditive.leftComp μ e.inv)

/-- **Shapiro, injectivity through an isomorphism** (PROVED). -/
theorem coindHomResVia_injective (hqs : Function.Surjective q) {X : DiscreteGMod G}
    (N μ : DiscreteGMod G) (e : X ≅ (galCoindTensor q hq).obj N) :
    Function.Injective (coindHomResVia q hq N μ e) :=
  fun _ _ hgh => (cancel_epi e.inv).1 (coindHomRes_injective q hq hqs N μ hgh)

/-- Transport of fixed morphisms along an isomorphism `X ≅ Coind N` intertwining `t` with the
translations (PROVED: definition). -/
def homFixedTransport {X : DiscreteGMod G} (N μ : DiscreteGMod G) (e : X ≅ (galCoindTensor q hq).obj N)
    (t : Γ → (X ⟶ X)) (ht : ∀ γ, t γ ≫ e.hom = e.hom ≫ (galCoindTensorTranslate q hq γ).app N) :
    homFixedBy t μ ≃+ coindHomFixed q hq N μ where
  toFun φ := ⟨e.inv ≫ φ.1, fun γ => by
    have h' : e.inv ≫ t γ = (galCoindTensorTranslate q hq γ).app N ≫ e.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ht γ, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← h', Category.assoc, φ.2 γ]⟩
  invFun ψ := ⟨e.hom ≫ ψ.1, fun γ => by rw [← Category.assoc, ht γ, Category.assoc, ψ.2 γ]⟩
  left_inv φ := Subtype.ext (Iso.hom_inv_id_assoc _ _)
  right_inv ψ := Subtype.ext (Iso.inv_hom_id_assoc _ _)
  map_add' _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

end Shapiro

section LevelShapiro

attribute [local instance] katoGLTop katoGLDiscrete

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ))))

/-- The local level map `q_k ∘ ι : G₂ → Γ_k` (definition). -/
noncomputable abbrev katoLocQ (k : ℕ) : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* CycGroup k :=
  (katoGLq k).comp katoLCIota

theorem katoLocQ_continuous (k : ℕ) : Continuous (katoLocQ k) :=
  (katoGLq_continuous k).comp katoLCIota_continuous

/-- **`G₂` surjects onto `Γ_k`** (PROVED: `katoLCQ2_eq_comp`, `katoLCQ2_surjective`, and
surjectivity of the cyclotomic projection). -/
theorem katoLocQ_surjective (k : ℕ) : Function.Surjective (katoLocQ k) := by
  intro γ
  obtain ⟨u, hu⟩ := ZInQ.Contrib.KatoDeltaComponent.deltaC_cycProj_surjective k γ
  obtain ⟨τ, hτ⟩ := katoLCQ2_surjective k ((ZInQ.Contrib.KatoDeltaComponent.deltaCChi k).symm u)
  refine ⟨τ, ?_⟩
  change ZInQ.Contrib.KatoDeltaComponent.deltaCPi k (katoGBQ k (katoLCIota τ)) = γ
  rw [katoLCQ2_eq_comp, hτ]
  change cycProjHom k ((ZInQ.Contrib.KatoDeltaComponent.deltaCChi k)
    ((ZInQ.Contrib.KatoDeltaComponent.deltaCChi k).symm u)) = γ
  rw [MulEquiv.apply_symm_apply, hu]

/-- `Res A_k` over `G₂` (definition). -/
noncomputable abbrev katoAk (k : ℕ) : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  katoLCResDecomp.obj (concA E χ hχ k)

/-- `Coind_{Γ_k}(Res A_k)` over `G₂`, along `katoLocQ k` (definition). -/
noncomputable abbrev katoIkCoind (k : ℕ) : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  (galCoindTensor (katoLocQ k) (katoLocQ_continuous k)).obj (katoAk E χ hχ k)

/-- Translation by `γ` on `I_k` (definition: the restriction of `katoCoindTranslate`). -/
noncomputable abbrev katoIkTranslate (k : ℕ) (γ : CycGroup k) : katoIk E χ hχ k ⟶ katoIk E χ hχ k :=
  katoLCResDecomp.map (katoCoindTranslate E χ hχ k γ)

/-- Translation by `γ` on `Coind_{Γ_k}(Res A_k)` (definition). -/
noncomputable abbrev katoIkCoindTranslate (k : ℕ) (γ : CycGroup k) :
    katoIkCoind E χ hχ k ⟶ katoIkCoind E χ hχ k :=
  (galCoindTensorTranslate (katoLocQ k) (katoLocQ_continuous k) γ).app (katoAk E χ hχ k)

/-- `I_k ≅ Coind_{Γ_k}(Res A_k)` over `G₂` (the world's `galCoindTensorResIso`, inverted). -/
noncomputable def katoIkIso (k : ℕ) : katoIk E χ hχ k ≅ katoIkCoind E χ hχ k :=
  ((galCoindTensorResIso katoLCIota katoLCIota_continuous (katoGLq k) (katoGLq_continuous k)).app
    (concA E χ hχ k)).symm

/-- The isomorphism intertwines the translations (PROVED). -/
theorem katoIkIso_translate (k : ℕ) (γ : CycGroup k) :
    (katoIkIso E χ hχ k).inv ≫ katoIkTranslate E χ hχ k γ =
      katoIkCoindTranslate E χ hχ k γ ≫ (katoIkIso E χ hχ k).inv := by
  ext f
  funext y
  rfl

/-- The same intertwining, for the forward map (PROVED). -/
theorem katoIkIso_translate' (k : ℕ) (γ : CycGroup k) :
    katoIkTranslate E χ hχ k γ ≫ (katoIkIso E χ hχ k).hom =
      (katoIkIso E χ hχ k).hom ≫ katoIkCoindTranslate E χ hχ k γ := by
  ext f
  funext y
  rfl

/-- **Shapiro, injectivity at level `k`**: `Hom_{G₂}(I_k, μ)` embeds in `Hom(Res A_k, μ)` as an
additive group (PROVED: `ι φ = φ ∘ (I_k ≅ Coind) ∘ δ₁`). -/
theorem katoIk_hom_mu_injects (k : ℕ) :
    ∃ ι : (katoIk E χ hχ k ⟶ muDisc) →+ (↑(katoAk E χ hχ k).obj.V →+ ↑muDisc.obj.V),
      Function.Injective ι := by
  classical
  exact ⟨coindHomResVia (katoLocQ k) (katoLocQ_continuous k) (katoAk E χ hχ k) muDisc
      (katoIkIso E χ hχ k),
    coindHomResVia_injective (katoLocQ k) (katoLocQ_continuous k) (katoLocQ_surjective k)
      (katoAk E χ hχ k) muDisc (katoIkIso E χ hχ k)⟩

/-- The morphisms `I_k ⟶ μ` fixed by every translation `γ ∈ Γ_k` on the coefficient (definition).
The glue's `Λ`-action of `γ` is translation by `γ⁻¹` (`katoGLAct_single_eq`); invariance under all
translations `γ` and under all `γ⁻¹` is the same condition. -/
noncomputable def katoIkHomFixed (k : ℕ) : AddSubgroup (katoIk E χ hχ k ⟶ muDisc) :=
  homFixedBy (katoIkTranslate E χ hχ k) muDisc

/-- **Shapiro on invariants at level `k`**: translation-fixed morphisms `I_k ⟶ μ` are the
morphisms `Res A_k ⟶ μ` (PROVED). -/
noncomputable def katoIk_hom_mu_inv (k : ℕ) :
    katoIkHomFixed E χ hχ k ≃+ (katoAk E χ hχ k ⟶ muDisc) :=
  haveI := Fintype.ofFinite (CycGroup k)
  (homFixedTransport (katoLocQ k) (katoLocQ_continuous k) (katoAk E χ hχ k) muDisc
    (katoIkIso E χ hχ k) (katoIkTranslate E χ hχ k) (katoIkIso_translate' E χ hχ k)).trans
    (coindHomFixedEquiv _ _ _ muDisc)

end LevelShapiro

end ZInQ.Manuscript.RC.Even.LocDual
