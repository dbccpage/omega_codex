import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.Families.Classicality.CochainExactness
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TripleExactSequence

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y]
theorem cochainMap_ofLe_apply_eq_ite {𝒜 ℬ 𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A)
    {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : IntegralDuality.coch 𝒜.fr ℬ.fr N j) (y : Fin (j + 1) → Γ × Y) :
    ((cyM (IntegralDuality.Mor.ofLe hA hB) u).f j c).1 y = if 𝒜'.fr.mem (Set.range y) then u.hom (c.1 y) else 0 := rfl
end

section
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]

theorem ses_of_nested_triple (𝒩 : RepTower R Γ) (𝒜 ℬ 𝒞 : IntegralDuality.InvariantDownwardFamily Γ Y) (h : ℬ.FamilyLe 𝒜) (h' : 𝒞.FamilyLe ℬ) :
    ComplexTower₂.Ses U (𝒩.idH.cy (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := 𝒞) (fun _ a => a) fun A _ a => h' A a)
      (𝒩.idH.cy (𝒜 := 𝒜) (ℬ := 𝒞) (𝒜' := ℬ) (ℬ' := 𝒞) h fun _ _ a => a) where
  cf := tendsto_id
  cg := tendsto_id
  zero i := Eventually.of_forall fun n j v => Subtype.ext (funext fun y => by
    erw [cochainMap_ofLe_apply_eq_ite, cochainMap_ofLe_apply_eq_ite]
    split_ifs with hb ha
    · exact v.2.2 y (Or.inr hb)
    · rfl
    · rfl)
  surj i := Eventually.of_forall fun n j c => ⟨⟨c.1, c.2.1, fun y hy => hy.elim
      (fun ha => c.2.2 y (Or.inl fun hb => ha (h _ hb))) fun hc => c.2.2 y (Or.inr hc)⟩,
    Subtype.ext (funext fun y => by
      erw [cochainMap_ofLe_apply_eq_ite]
      split_ifs with hb
      · rfl
      · exact (c.2.2 y (Or.inl hb)).symm)⟩
  mid i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => ⟨⟨v.1, v.2.1, fun y hy => hy.elim
      (fun ha => v.2.2 y (Or.inl ha)) fun hb => by
        have := congrArg (fun w => w.1 y) hv
        erw [cochainMap_ofLe_apply_eq_ite, if_pos hb] at this
        exact this⟩,
    Subtype.ext (funext fun y => by
      show (if 𝒜.fr.mem (Set.range y) then (𝟙 (𝒩.N n i) : 𝒩.N n i ⟶ 𝒩.N n i).hom (v.1 y) else 0) =
        (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (le_refl i)).hom (v.1 y) else 0)
      split_ifs with ha
      · exact (𝒩.tr_id n i _).symm
      · rfl
)⟩⟩
  inj i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (le_refl i)).hom (v.1 y) else 0) = 0
    have := congrArg (fun w => w.1 y) hv
    erw [cochainMap_ofLe_apply_eq_ite] at this
    split_ifs at this ⊢ with ha
    · exact (𝒩.tr_id n i _).trans this
    · rfl)⟩
end

end TripleExactSequence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerModuleExactSequence
open FreeActionCochainLift CoefficientFunctorKernelLift InducedCochainLift TripleExactSequence CoefficientFunctorMiddleExact

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y]
theorem cochainMap_ofLe_apply {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜.mem A → ℬ.mem A → ℬ.mem A)
    {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : IntegralDuality.coch 𝒜.fr ℬ.fr N j) (y : Fin (j + 1) → Γ × Y) :
    ((cyM (IntegralDuality.Mor.ofLe hA hB) u).f j c).1 y = u.hom (c.1 y) := by
  rw [cochainMap_ofLe_apply_eq_ite]
  split_ifs with h
  · rfl
  · rw [c.2.2 y (Or.inl h), map_zero]
end

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem sees_M {M N L : ProfiniteCoefficientModule A P.Δ} {f : ProfiniteCoefficientModule.Hom M N} {g : ProfiniteCoefficientModule.Hom N L} (hN : 𝒳.Sees N) (hs : ProfiniteCoefficientModule.Ses f g) :
    𝒳.Sees M := fun i => by
  obtain ⟨k, hk⟩ := hs.2.2.2.1 i
  obtain ⟨m, hm⟩ := hN k
  exact ⟨m, fun x hx v => hk _ (by rw [map_smul]; exact hm x hx (f.1 v))⟩
theorem sees_L {M N L : ProfiniteCoefficientModule A P.Δ} {f : ProfiniteCoefficientModule.Hom M N} {g : ProfiniteCoefficientModule.Hom N L} (hN : 𝒳.Sees N) (hs : ProfiniteCoefficientModule.Ses f g) :
    𝒳.Sees L := fun i => by
  obtain ⟨k, hk⟩ := g.2.2 i
  obtain ⟨m, hm⟩ := hN k
  refine ⟨m, fun x hx w => ?_⟩
  obtain ⟨v, rfl⟩ := hs.2.1 w
  rw [← map_smul]
  exact hk _ (hm x hx v)

def mQ {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) {k i : ℕ} (h : M.F k ≤ (N.F i).comap f.1) : FiniteCoefficientModule.Hom (M.q k) (N.q i) :=
  ⟨Submodule.mapQ _ _ f.1 h, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (f.2.1 δ v)⟩

theorem tower_ses_of_module_ses {M N L : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N L) (φ : (𝒳.tw P M).Hom (𝒳.tw P N))
    (ψ : (𝒳.tw P N).Hom (𝒳.tw P L)) (hM : 𝒳.Sees M) (hN : 𝒳.Sees N) (hL : 𝒳.Sees L) (hs : ProfiniteCoefficientModule.Ses f g)
    (hφ : IsTowerHomOfModuleMap 𝒳 P f.1 φ) (hψ : IsTowerHomOfModuleMap 𝒳 P g.1 ψ) :
    ComplexTower₂.Ses U (φ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a) (ψ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a) where
  cf := hφ.1
  cg := hψ.1
  zero i := Eventually.of_forall fun n j v => Subtype.ext (funext fun y => by
    obtain ⟨h1, e1⟩ := hψ.2 i
    obtain ⟨h2, e2⟩ := hφ.2 (ψ.σ i)
    have := 𝒳.add n
    have E : (Submodule.mapQ _ _ g.1 h1) ∘ₗ (Submodule.mapQ _ _ f.1 h2) = 0 :=
      Submodule.linearMap_qext _ (LinearMap.ext fun w => by
        show Submodule.Quotient.mk (g.1 (f.1 w)) = (0 : L.X ⧸ L.F i)
        rw [show g.1 (f.1 w) = 0 from LinearMap.mem_ker.1 (hs.2.2.1 ▸ LinearMap.mem_range_self f.1 w),
          Submodule.Quotient.mk_zero])
    refine (cochainMap_ofLe_apply _ _ (ψ.f n i) j _ y).trans ?_
    refine (congrArg (ψ.f n i).hom (cochainMap_ofLe_apply _ _ (φ.f n (ψ.σ i)) j v y)).trans ?_
    refine ind_ext P (𝒳.F n) _ _ fun g' => (e1 n _ g').trans ?_
    refine (congrArg (fm (𝒳.F n) (Submodule.mapQ _ _ g.1 h1)) (e2 n _ g')).trans ?_
    exact (functorMap_comp₂ _ _ _ _).trans ((congrArg (fun θ => fm (𝒳.F n) θ _) E).trans (functorMap_zero₂ _ _)))
  surj i := by
    obtain ⟨h1, e1⟩ := hψ.2 i
    have hs' : Function.Surjective (Submodule.mapQ (N.F (ψ.σ i)) (L.F i) g.1 h1) := fun w => by
      induction w using Submodule.Quotient.induction_on with
      | H w =>
        obtain ⟨v, rfl⟩ := hs.2.1 w
        exact ⟨Submodule.Quotient.mk v, rfl⟩
    filter_upwards [kl_q 𝒳 N hN (ψ.σ i)] with n hn j c
    exact ci_lift 𝒜 ℬ P (𝒳.F n) (mQ P g h1) (ψ.f n i) (fun v g' => e1 n v g') j c fun y g' => ex_surj 𝒳 n _ hn hs' _
  mid i := by
    obtain ⟨k, hk⟩ := hs.2.2.2.2 i
    obtain ⟨i', hi1, hi2⟩ := ((hψ.1.eventually (eventually_ge_atTop i)).and (eventually_ge_atTop k)).exists
    obtain ⟨h1, e1⟩ := hψ.2 i'
    obtain ⟨h2, e2⟩ := hφ.2 i
    refine ⟨i', hi1, ?_⟩
    have hsub : ∀ x, Submodule.mapQ _ _ g.1 h1 x = 0 →
        (quotientTransition N hi1).1 x ∈ LinearMap.range (Submodule.mapQ (M.F (φ.σ i)) (N.F i) f.1 h2) := fun x hx => by
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        have hx' : g.1 v ∈ L.F i' := (Submodule.Quotient.mk_eq_zero _).1 hx
        obtain ⟨v₀, hv₀, e₀⟩ := hk _ (L.anti hi2 hx')
        have hker : v - v₀ ∈ LinearMap.ker g.1 := by rw [LinearMap.mem_ker, map_sub, e₀, sub_self]
        rw [← hs.2.2.1] at hker
        obtain ⟨m, hm⟩ := hker
        refine ⟨Submodule.Quotient.mk m, ?_⟩
        show (Submodule.Quotient.mk (f.1 m) : N.X ⧸ N.F i) = Submodule.Quotient.mk v
        rw [hm, Submodule.Quotient.eq, sub_sub_cancel_left]
        exact neg_mem hv₀
    filter_upwards [kl_q 𝒳 N hN (ψ.σ i'), kl_q 𝒳 L hL i', kl_q 𝒳 M hM (φ.σ i)] with n hnN hnL hnM j v hv
    refine ci_lift 𝒜 ℬ P (𝒳.F n) (mQ P f h2) (φ.f n i) (fun w g' => e2 n w g') j _ fun y g' => ?_
    have hv' : fm (𝒳.F n) (Submodule.mapQ _ _ g.1 h1) ((show IndS P (𝒳.F n) (N.q (ψ.σ i')) from v.1 y).1 g') = 0 :=
      (e1 n _ g').symm.trans ((congrArg (fun w => (show IndS P (𝒳.F n) (L.q i') from w).1 g')
        (cochainMap_ofLe_apply _ _ (ψ.f n i') j v y)).symm.trans (congrArg (fun c => (show IndS P (𝒳.F n) (L.q i') from c.1 y).1 g') hv))
    obtain ⟨z, hz⟩ := exists_preimage_of_map_eq_zero 𝒳 n (Submodule.mapQ _ _ g.1 h1) (Submodule.mapQ _ _ f.1 h2) (quotientTransition N hi1).1 hnN hnL hnM hsub _ hv'
    refine ⟨z, hz.trans ?_⟩
    have e := coefficientChangeMap_val 𝒜 ℬ ((𝒳.tw P N).tr n hi1) j v y
    exact (congrArg (fun w => (show IndS P (𝒳.F n) (N.q i) from w).1 g') e).symm
  inj i := by
    obtain ⟨k, hk⟩ := hs.2.2.2.1 i
    obtain ⟨i', hi1, hi2⟩ := ((hφ.1.eventually (eventually_ge_atTop i)).and (eventually_ge_atTop k)).exists
    obtain ⟨h2, e2⟩ := hφ.2 i'
    refine ⟨i', hi1, ?_⟩
    have hsub : ∀ x, Submodule.mapQ _ _ f.1 h2 x = 0 → (quotientTransition M hi1).1 x = 0 := fun x hx => by
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        have hx' : f.1 v ∈ N.F i' := (Submodule.Quotient.mk_eq_zero _).1 hx
        exact (Submodule.Quotient.mk_eq_zero _).2 (hk v (N.anti hi2 hx'))
    filter_upwards [kl_q 𝒳 M hM (φ.σ i'), kl_q 𝒳 N hN i'] with n hnM hnN j v hv
    refine Subtype.ext (funext fun y => (coefficientChangeMap_val 𝒜 ℬ _ j v y).trans (ind_ext P (𝒳.F n) _ _ fun g' => ?_))
    have hv' : fm (𝒳.F n) (Submodule.mapQ _ _ f.1 h2) ((show IndS P (𝒳.F n) (M.q (φ.σ i')) from v.1 y).1 g') = 0 :=
      (e2 n _ g').symm.trans ((congrArg (fun w => (show IndS P (𝒳.F n) (N.q i') from w).1 g')
        (cochainMap_ofLe_apply _ _ (φ.f n i') j v y)).symm.trans (congrArg (fun c => (show IndS P (𝒳.F n) (N.q i') from c.1 y).1 g') hv))
    exact finj 𝒳 n (Submodule.mapQ _ _ f.1 h2) (quotientTransition M hi1).1 hnM hnN hsub _ hv'
end

end TowerModuleExactSequence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

noncomputable section
namespace Classicality

theorem twMaps_holds : Classicality.T.TwMaps := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ
  refine ⟨fun M hS => ⟨InducedCochainLift.onto 𝒳 P 𝒜 ℬ M hS, fun x hx => InducedCochainLift.nil 𝒳 P 𝒜 ℬ M hS x hx,
      fun i i' h => InducedCochainLift.tr_onto 𝒳 P M hS h, fun 𝒞 h h' => TripleExactSequence.ses_of_nested_triple _ 𝒜 ℬ 𝒞 h h'⟩,
    fun M N f => ⟨_, ReindexedTower.isTowerHom_towerHom 𝒳 P f⟩,
    fun M N L f g φ ψ hN hs hφ hψ => ⟨TowerModuleExactSequence.sees_M 𝒳 P hN hs, TowerModuleExactSequence.sees_L 𝒳 P hN hs,
      TowerModuleExactSequence.tower_ses_of_module_ses 𝒳 P 𝒜 ℬ f g φ ψ (TowerModuleExactSequence.sees_M 𝒳 P hN hs) hN (TowerModuleExactSequence.sees_L 𝒳 P hN hs) hs hφ hψ⟩,
    fun M x φ hφ i i' h₁ h₂ n v => InducedCochainLift.hom_transition_eq_smul 𝒳 P M x φ hφ i i' h₁ h₂ n v,
    fun 𝒴 τ M => ⟨_, ReindexedTower.isTowerNatTrans_towerNatTrans P M τ⟩⟩

end Classicality

end
end
section

namespace Classicality

theorem five_holds : T.Five := ShortFiveLemma.holds

theorem extExB_holds : T.ExtExB := BaseChangeLevel.holdsB

theorem extEx_holds : T.ExtEx := fun O A Γ _ _ _ _ U R₀ _ _ 𝒳₀ I h0 hI =>
  let ⟨𝒳, e, h1, h2, _⟩ := BaseChangeLevel.holdsB O A Γ U R₀ 𝒳₀ I h0 hI
  ⟨𝒳, e, h1, h2⟩

end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DepthPiecesDefs
def Pieces : Prop := T.TwLaw → T.TwMaps → T.Coef → T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ u : A) (D : ℕ) (θ : List (∀ n, MvPolynomial σ (R n))), 𝒳.Sees M → FinAll 𝒳 P 𝒜 ℬ D →
    FibSh P a ϖ M → ∀ i : ℕ,
    ∃ (T₁ T₂ T₃ T₄ : ComplexTower₂ fun n => MvPolynomial σ (R n)) (f₁ : T₁.Hom T₂) (g₁ : T₂.Hom T₃)
      (f₂ : T₂.Hom ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ))
      (g₂ : ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).Hom T₄),
      ComplexTower₂.Ses U f₁ g₁ ∧ ComplexTower₂.Ses U f₂ g₂ ∧ T₁.Bdd U ∧ T₂.Bdd U ∧ T₃.Bdd U ∧ T₄.Bdd U ∧
      ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).Bdd U ∧
      T₁.Onto U ∧ T₂.Onto U ∧ T₃.Onto U ∧ T₄.Onto U ∧ ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).Onto U ∧
      (∀ β : ∀ n, MvPolynomial σ (R n), (∀ j (x : ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).L U j), β • x = 0) →
        ∀ j (x : T₁.L U j), β • x = 0) ∧
      (∀ j (x : T₃.L U j), 𝒳.cA σ u ^ (2 ^ (θ.length + 1)) • x = 0) ∧
      ∀ (β : ∀ n, MvPolynomial σ (R n)) j, (∀ x : T₄.L U j, β • x = 0) →
        ∀ x : ((((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).kos θ).UltraproductCohomology₂ U j i, β • x = 0
end DepthPiecesDefs
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace LevelOfPieces
theorem lev_of_pieces (hP : DepthPiecesDefs.Pieces) : T.Lev := by
  intro hLes hLaw hMaps hCoef A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M a ϖ u D θ hS hF hFib b hb j i
  obtain ⟨T₁, T₂, T₃, T₄, f₁, g₁, f₂, g₂, s₁, s₂, b₁, b₂, b₃, b₄, bT, o₁, o₂, o₃, o₄, oT, k₁, k₃, k₄⟩ :=
    hP hLaw hMaps hCoef A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ M a ϖ u D θ hS hF hFib i
  have e₂ := UltrafilterKillingExtension.kill_mid hLes f₁ g₁ s₁ b₁ b₂ b₃ o₁ o₂ o₃ b _ (k₁ b hb) k₃
  have e₄ := UltrafilterKillingExtension.kill_quo hLes f₂ g₂ s₂ b₂ bT b₄ o₂ oT o₄ b _ hb e₂
  have e := UltrafilterKillingExtension.ultra_kill _ j i _ (k₄ _ j (e₄ j))
  filter_upwards [e] with n hn x
  have hx := hn x
  rwa [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, ← sq] at hx
end LevelOfPieces
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace FilteredModuleSubQuotient
variable {A Δ : Type} [CommRing A] [Monoid Δ]

def sub (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule A Δ where
  X := M.F i
  act := { toFun := fun δ => (M.act δ).restrict (fun v hv => M.stab i δ v hv)
           map_one' := by ext v; simp [LinearMap.restrict_apply]
           map_mul' := fun δ δ' => by ext v; simp [LinearMap.restrict_apply, map_mul] }
  F i' := (M.F i').comap (M.F i).subtype
  anti := fun _ _ h => Submodule.comap_mono (M.anti h)
  stab i' δ v hv := M.stab i' δ _ hv
  fin i' := by
    have := M.fin i'
    refine Finite.of_injective (Submodule.mapQ ((M.F i').comap (M.F i).subtype) (M.F i') (M.F i).subtype le_rfl) ?_
    intro x y h
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at h
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
    exact h

def quoBy (N : ProfiniteCoefficientModule A Δ) (W : Submodule A N.X) (hW : ∀ δ, ∀ v ∈ W, N.act δ v ∈ W) : ProfiniteCoefficientModule A Δ where
  X := N.X ⧸ W
  act := { toFun := fun δ => Submodule.mapQ W W (N.act δ) (fun v hv => hW δ v hv)
           map_one' := by ext v; simp
           map_mul' := fun δ δ' => by ext v; simp [map_mul] }
  F i' := (N.F i').map W.mkQ
  anti := fun _ _ h => Submodule.map_mono (N.anti h)
  stab i' δ v hv := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨N.act δ w, N.stab i' δ w hw, rfl⟩
  fin i' := by
    have := N.fin i'
    refine Finite.of_surjective (Submodule.mapQ (N.F i') ((N.F i').map W.mkQ) W.mkQ (Submodule.le_comap_map _ _)) ?_
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      induction y using Submodule.Quotient.induction_on with
      | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩

def quo (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule A Δ := quoBy M (M.F i) (M.stab i)

def wk (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) : ProfiniteCoefficientModule A Δ where
  X := M.X
  act := M.act
  F i' := (M.F i' ⊓ M.F i).comap ((ϖ ^ k) • LinearMap.id)
  anti := fun _ _ h => Submodule.comap_mono (inf_le_inf_right _ (M.anti h))
  stab i' δ v hv := by
    simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, Submodule.mem_inf] at hv ⊢
    rw [← map_smul]
    exact ⟨M.stab i' δ _ hv.1, M.stab i δ _ hv.2⟩
  fin i' := by
    have := M.fin i'
    have hle : M.F i' ≤ (M.F i' ⊓ M.F i).comap ((ϖ ^ k) • LinearMap.id) := fun v hv =>
      ⟨Submodule.smul_mem _ _ hv, hk v⟩
    refine Finite.of_surjective (Submodule.mapQ (M.F i') ((M.F i' ⊓ M.F i).comap ((ϖ ^ k) • LinearMap.id)) LinearMap.id
      (fun v hv => hle hv)) ?_
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
end FilteredModuleSubQuotient

namespace FilteredModuleSubQuotient
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def incl (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule.Hom (sub M i) M := ⟨(M.F i).subtype, fun _ _ => rfl, fun i' => ⟨i', fun _ hv => hv⟩⟩
def proj (N : ProfiniteCoefficientModule A Δ) (W : Submodule A N.X) (hW : ∀ δ, ∀ v ∈ W, N.act δ v ∈ W) : ProfiniteCoefficientModule.Hom N (quoBy N W hW) :=
  ⟨W.mkQ, fun _ _ => rfl, fun i' => ⟨i', fun v hv => ⟨v, hv, rfl⟩⟩⟩
theorem shortExact_incl_proj (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule.Ses (incl M i) (proj M (M.F i) (M.stab i)) :=
  ⟨Submodule.injective_subtype _, Submodule.mkQ_surjective _, by
    show LinearMap.range (M.F i).subtype = LinearMap.ker (M.F i).mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ],
    fun i' => ⟨i', fun _ hv => hv⟩, fun i' => ⟨i', fun w hw => Submodule.mem_map.1 hw⟩⟩
def mulL (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) : M.X →ₗ[A] M.F i :=
  LinearMap.codRestrict (M.F i) ((ϖ ^ k) • LinearMap.id) hk
theorem mulL_act (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) (δ : Δ) (v : M.X) :
    mulL M ϖ k i hk (M.act δ v) = (sub M i).act δ (mulL M ϖ k i hk v) :=
  Subtype.ext (by show ϖ ^ k • M.act δ v = M.act δ (ϖ ^ k • v); rw [map_smul])
def mulPowHom (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) : ProfiniteCoefficientModule.Hom (wk M ϖ k i hk) (sub M i) :=
  ⟨mulL M ϖ k i hk, mulL_act M ϖ k i hk, fun i' => ⟨i', fun _ hv => (Submodule.mem_inf.1 hv).1⟩⟩
theorem range_stab (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) :
    ∀ δ, ∀ v ∈ LinearMap.range (mulL M ϖ k i hk), (sub M i).act δ v ∈ LinearMap.range (mulL M ϖ k i hk) := by
  rintro δ _ ⟨w, rfl⟩
  exact ⟨M.act δ w, mulL_act M ϖ k i hk δ w⟩
def qk (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) : ProfiniteCoefficientModule A Δ :=
  quoBy (sub M i) (LinearMap.range (mulL M ϖ k i hk)) (range_stab M ϖ k i hk)
theorem pow_inj {M : ProfiniteCoefficientModule A Δ} {ϖ : A} (h : ∀ v : M.X, ϖ • v = 0 → v = 0) : ∀ (k : ℕ) (v : M.X), ϖ ^ k • v = 0 → v = 0
  | 0, v, hv => by rwa [pow_zero, one_smul] at hv
  | k + 1, v, hv => h v (pow_inj h k _ (by rwa [pow_succ, mul_smul] at hv))
theorem ses_mulk_proj (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) (h : ∀ v : M.X, ϖ • v = 0 → v = 0) :
    ProfiniteCoefficientModule.Ses (mulPowHom M ϖ k i hk) (proj (sub M i) _ (range_stab M ϖ k i hk)) :=
  ⟨fun v w e => by
      have e' : ϖ ^ k • (v - w) = 0 := by
        rw [smul_sub]; exact sub_eq_zero.2 (congrArg Subtype.val e)
      exact sub_eq_zero.1 (pow_inj h k _ e'),
    Submodule.mkQ_surjective _, by
      show LinearMap.range (mulL M ϖ k i hk) = LinearMap.ker (LinearMap.range (mulL M ϖ k i hk)).mkQ
      rw [Submodule.ker_mkQ],
    fun i' => ⟨i', fun v hv => ⟨hv, hk v⟩⟩, fun i' => ⟨i', fun w hw => Submodule.mem_map.1 hw⟩⟩
def idToPowFiltration (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i) : ProfiniteCoefficientModule.Hom M (wk M ϖ k i hk) :=
  ⟨LinearMap.id, fun _ _ => rfl, fun i' => ⟨i', fun v hv => ⟨Submodule.smul_mem _ _ hv, hk v⟩⟩⟩
def idFromPowFiltration (M : ProfiniteCoefficientModule A Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i)
    (hc : ∀ i', ∃ i'', ∀ v, ϖ ^ k • v ∈ M.F i'' → v ∈ M.F i') : ProfiniteCoefficientModule.Hom (wk M ϖ k i hk) M :=
  ⟨LinearMap.id, fun _ _ => rfl, fun i' => ⟨(hc i').choose, fun v hv => (hc i').choose_spec v (Submodule.mem_inf.1 hv).1⟩⟩
end FilteredModuleSubQuotient
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢]
theorem FilteredModuleSubQuotient.qk_act_eq_zero (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ) (M : ProfiniteCoefficientModule A P.Δ) (ϖ : A) (k i : ℕ) (hk : ∀ v, ϖ ^ k • v ∈ M.F i)
    (hact : ∀ v ∈ M.F i, ∃ v', M.act (P.t a) v = ϖ ^ k • v') : ∀ x ∈ P.rep a, ∀ v, (FilteredModuleSubQuotient.qk M ϖ k i hk).act x v = 0 := by
  intro x hx v
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a x hx
  have ex : x = ⟨k₁, P.le k₁ h₁⟩ * P.t a * ⟨k₂, P.le k₂ h₂⟩ := Subtype.ext (by simpa using e)
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨v', hv'⟩ := hact _ (M.stab i ⟨k₂, P.le k₂ h₂⟩ v.1 v.2)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨M.act ⟨k₁, P.le k₁ h₁⟩ v', Subtype.ext ?_⟩
    show ϖ ^ k • M.act _ v' = M.act x v.1
    rw [ex, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv', map_smul]
end
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PieceKillingDefs
def CofKill : Prop := T.TwLaw → T.TwMaps → T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ (M N : ProfiniteCoefficientModule A P.Δ) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N M) (c : ∀ n, MvPolynomial σ (R n))
    (θ : List (∀ n, MvPolynomial σ (R n))), (∀ v, g.1 (f.1 v) = v) → (∀ v, f.1 (g.1 v) = v) →
    ∀ β : ∀ n, MvPolynomial σ (R n), (∀ j (x : ((((𝒳.tw P M).cy 𝒜 ℬ).cone c).kos θ).L U j), β • x = 0) →
      ∀ j (x : ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).kos θ).L U j), β • x = 0
def ZeroKill : Prop := T.TwLaw → T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ (N : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A), (∀ x ∈ P.rep a, ∀ v, N.act x v = 0) →
    ∀ j, (((𝒳.tw P N).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ u)).KillsCohomology₂ U j (𝒳.cA σ u)
def ConstKill : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : ∀ n, MvPolynomial σ (R n)) (θ : List (∀ n, MvPolynomial σ (R n)))
    (β : ∀ n, MvPolynomial σ (R n)) (j : ℕ),
    (∀ x : ((((𝒳.tw P (FilteredModuleSubQuotient.quo M i)).cy 𝒜 ℬ).cone c).kos θ).L U j, β • x = 0) →
      ∀ x : ((((𝒳.tw P M).cy 𝒜 ℬ).cone c).kos θ).UltraproductCohomology₂ U j i, β • x = 0
end PieceKillingDefs
end Classicality
end
end
