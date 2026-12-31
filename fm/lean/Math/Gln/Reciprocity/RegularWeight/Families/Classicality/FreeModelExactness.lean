import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.Families.Classicality.SupportPoints
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FreeModelCochainExactness
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N₁ N₂ N₃ : Rep.{0} T Γ}

theorem coefficientChangeMap_val_eq_ite (u : N₁ ⟶ N₂) (j : ℕ) (v) (y : Fin (j + 1) → Γ × Y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0 := rfl

theorem coefficientChangeMap_injective_of_inj (u : N₁ ⟶ N₂) (hu : ∀ x x', u.hom x = u.hom x' → x = x') (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ u).f j) := fun v v' h => Subtype.ext (funext fun y => by
  have e := congrArg (fun c => c.1 y) h
  simp only [coefficientChangeMap_val_eq_ite] at e
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · rw [if_pos hy, if_pos hy] at e
    exact hu _ _ e
  · rw [v.2.2 y (Or.inl hy), v'.2.2 y (Or.inl hy)])

theorem coefficientChangeMap_exact (u : N₁ ⟶ N₂) (w : N₂ ⟶ N₃) (hu : ∀ x x', u.hom x = u.hom x' → x = x')
    (hx : ∀ x, w.hom x = 0 ↔ ∃ z, u.hom z = x) (j : ℕ) :
    Function.Exact ((coefficientChangeMap 𝒜 ℬ u).f j) ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  intro v
  constructor
  · intro h
    have key : ∀ y, ∃ z, u.hom z = v.1 y := fun y => by
      by_cases hy : 𝒜.fr.mem (Set.range y)
      · refine (hx _).1 ?_
        have e := congrArg (fun c => c.1 y) h
        simp only [coefficientChangeMap_val_eq_ite] at e
        rw [if_pos hy] at e
        exact e
      · exact ⟨0, by rw [map_zero, v.2.2 y (Or.inl hy)]⟩
    choose c hc using key
    refine ⟨⟨c, fun γ y => hu _ _ ?_, fun y hy => hu _ _ ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · rw [hc, v.2.1, ← hc y, Rep.hom_comm_apply]
    · rw [hc, v.2.2 y hy, map_zero]
    · show (if 𝒜.fr.mem (Set.range y) then u.hom (c y) else 0) = v.1 y
      split_ifs with hy
      · exact hc y
      · exact (v.2.2 y (Or.inl hy)).symm
  · rintro ⟨c, rfl⟩
    refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then w.hom (if 𝒜.fr.mem (Set.range y) then u.hom (c.1 y) else 0) else 0) = 0
    split_ifs with hy
    · exact (hx _).2 ⟨_, rfl⟩
    · rfl

theorem coefficientChangeMap_surjective_of_exists (w : N₂ ⟶ N₃) (hw : ∀ z, ∃ x, w.hom x = z) (j : ℕ) : Function.Surjective ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  intro v
  choose L hL using hw
  let L0 : N₃ → N₂ := fun z => if z = 0 then 0 else L z
  have hL0 : ∀ z, w.hom (L0 z) = z := fun z => by
    by_cases hz : z = 0
    · subst hz
      show w.hom (if (0 : N₃) = 0 then 0 else L 0) = 0
      rw [if_pos rfl, map_zero]
    · simp only [L0, if_neg hz, hL]
  have hL00 : L0 0 = 0 := if_pos rfl
  let c : (Fin (j + 1) → Γ × Y) → N₂ := fun y => N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y)))
  have eqv : ∀ (γ : Γ) y, c (γ • y) = N₂.ρ γ (c y) := by
    intro γ y
    have h1 : ((γ • y) 0).1 = γ * (y 0).1 := rfl
    have h2 : ((γ • y) 0).1⁻¹ • (γ • y) = (y 0).1⁻¹ • y := by rw [h1, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    show N₂.ρ ((γ • y) 0).1 (L0 (v.1 (((γ • y) 0).1⁻¹ • (γ • y)))) = N₂.ρ γ (N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y))))
    rw [h2, h1, map_mul, Module.End.mul_apply]
  have supp : ∀ y, ¬ 𝒜.fr.mem (Set.range y) ∨ ℬ.fr.mem (Set.range y) → c y = 0 := by
    intro y hy
    have : v.1 ((y 0).1⁻¹ • y) = 0 := v.2.2 _ (by rwa [𝒜.fr.smul_iff, ℬ.fr.smul_iff])
    show N₂.ρ _ (L0 _) = 0
    rw [this, hL00, map_zero]
  refine ⟨⟨c, eqv, supp⟩, Subtype.ext (funext fun y => ?_)⟩
  show (if 𝒜.fr.mem (Set.range y) then w.hom (c y) else 0) = v.1 y
  split_ifs with hy
  · show w.hom (N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y)))) = v.1 y
    rw [Rep.hom_comm_apply, hL0, ← v.2.1, smul_smul, mul_inv_cancel, one_smul]
  · exact (v.2.2 y (Or.inl hy)).symm
end FreeModelCochainExactness
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedCoefficientExactness
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) {N₁ N₂ N₃ : FiniteCoefficientModule A P.Δ}

theorem functorMap_act_act_of_mem (N : FiniteCoefficientModule A P.Δ) (a b : 𝒢) (ha : a ∈ P.Δ) (hb : b ∈ P.Δ) (v) :
    fm F (N.act ⟨a, ha⟩) (fm F (N.act ⟨b, hb⟩) v) = fm F (N.act ⟨a * b, mul_mem ha hb⟩) v := by
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]; rfl

theorem functorMap_hom_act_comm (u : FiniteCoefficientModule.Hom N₁ N₂) (δ : P.Δ) (v) :
    fm F u.1 (fm F (N₁.act δ) v) = fm F (N₂.act δ) (fm F u.1 v) := by
  rw [functorMap_comp₂, functorMap_comp₂]; congr 2; exact LinearMap.ext fun w => u.2 δ w

theorem ind_inj (u : FiniteCoefficientModule.Hom N₁ N₂) (hu : Function.Injective (fm F u.1)) (x x' : indRep P F N₁)
    (h : (indMap P F u).hom x = (indMap P F u).hom x') : x = x' := Subtype.ext (funext fun g => by
  have e := congrArg (fun c : indRep P F N₂ => c.1 g) h
  exact hu e)

theorem ind_exact (u : FiniteCoefficientModule.Hom N₁ N₂) (w : FiniteCoefficientModule.Hom N₂ N₃) (hu : Function.Injective (fm F u.1))
    (hx : Function.Exact (fm F u.1) (fm F w.1)) (x : indRep P F N₂) :
    (indMap P F w).hom x = 0 ↔ ∃ z, (indMap P F u).hom z = x := by
  constructor
  · intro h
    have key : ∀ g, ∃ z, fm F u.1 z = x.1 g := fun g =>
      (hx _).1 (congrArg (fun c : indRep P F N₃ => c.1 g) h)
    choose c hc using key
    refine ⟨⟨c, fun k hk g => hu ?_⟩, Subtype.ext (funext fun g => hc g)⟩
    rw [functorMap_hom_act_comm, hc, hc, x.2 k hk g]
  · rintro ⟨z, rfl⟩
    exact Subtype.ext (funext fun g => hx.apply_apply_eq_zero (z.1 g))

theorem ind_surj (w : FiniteCoefficientModule.Hom N₂ N₃) (hw : Function.Surjective (fm F w.1)) (z : indRep P F N₃) :
    ∃ x, (indMap P F w).hom x = z := by
  choose L hL using hw
  have hk : ∀ g : 𝒢, ∃ h : P.K, ((QuotientGroup.mk g : 𝒢 ⧸ P.K).out : 𝒢) = g * h := fun g =>
    QuotientGroup.mk_out_eq_mul P.K g
  choose kk hkk using hk
  let f₂ : 𝒢 → FX P F N₂ := fun g => fm F (N₂.act ⟨kk g, P.le _ (kk g).2⟩)
    (L (z.1 ((QuotientGroup.mk g : 𝒢 ⧸ P.K).out)))
  have hr : ∀ g, ∀ k ∈ P.K, ((QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K).out : 𝒢) = (QuotientGroup.mk g : 𝒢 ⧸ P.K).out := by
    intro g k hk
    rw [QuotientGroup.eq.2]
    rw [show (g * k)⁻¹ * g = k⁻¹ by group]
    exact inv_mem hk
  refine ⟨⟨f₂, fun k hk g => ?_⟩, Subtype.ext (funext fun g => ?_)⟩
  · show fm F (N₂.act ⟨k, _⟩) (fm F (N₂.act ⟨kk (g * k), _⟩) (L (z.1 ((QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K).out)))) =
      fm F (N₂.act ⟨kk g, _⟩) (L (z.1 ((QuotientGroup.mk g : 𝒢 ⧸ P.K).out)))
    rw [functorMap_act_act_of_mem]
    have e1 := hkk (g * k)
    rw [hr g k hk, hkk g, mul_assoc] at e1
    have e2 : k * (kk (g * k) : 𝒢) = kk g := (mul_left_cancel e1).symm
    simp only [e2, hr g k hk]
  · show fm F w.1 (fm F (N₂.act ⟨kk g, _⟩) (L (z.1 ((QuotientGroup.mk g : 𝒢 ⧸ P.K).out)))) = z.1 g
    rw [functorMap_hom_act_comm, hL, hkk g]
    exact z.2 _ (kk g).2 g
end InducedCoefficientExactness
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainExactnessCoefficient

theorem c1 : CoefficientClauses.C1 := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M₁ M₂ M₃ hS ⟨f, g, hf, hg, hfi, hgs, hex, hF⟩
  have hF1 : ∀ i, ∀ v ∈ M₁.F i, f v ∈ M₂.F i := fun i v hv => by
    rw [← (hF i).1] at hv; exact hv
  have hF2 : ∀ i, ∀ v ∈ M₂.F i, g v ∈ M₃.F i := fun i v hv => (hF i).2 ▸ Submodule.mem_map_of_mem hv
  refine ⟨fun i => ?_, fun i => ?_, CoefficientQuotientIsomorphism.shL 𝒳 P 𝒜 ℬ f hf hF1, CoefficientQuotientIsomorphism.shL 𝒳 P 𝒜 ℬ g hg hF2, fun i => ?_⟩
  · obtain ⟨k, hk⟩ := hS i
    refine ⟨k, fun x hx v => ?_⟩
    rw [← (hF i).1]
    show f (x • v) ∈ M₂.F i
    rw [map_smul]
    exact hk x hx (f v)
  · obtain ⟨k, hk⟩ := hS i
    refine ⟨k, fun x hx v => ?_⟩
    rw [← (hF i).2]
    obtain ⟨w, rfl⟩ := hgs v
    have := Submodule.mem_map_of_mem (f := g) (hk x hx w)
    rwa [map_smul] at this
  obtain ⟨k, hk⟩ := hS i
  filter_upwards [𝒳.lim.eventually (eventually_ge_atTop k)] with n hn j
  obtain ⟨a1, a2, a3⟩ := 𝒳.exact n (M₁.q i).X (M₂.q i).X (M₃.q i).X (CoefficientQuotientIsomorphism.qMap f hf hF1 i).1
    (CoefficientQuotientIsomorphism.qMap g hg hF2 i).1 (M₂.q i).fin (QuotientMapExactness.qBot 𝒳.I i k (𝒳.κ n) hn hk)
    (QuotientMapExactness.qInj f hf hF1 i (hF i).1) (QuotientMapExactness.qSurj g hg hF2 i hgs) (QuotientMapExactness.qExact f g hf hg hF1 hF2 i hex (hF i).2)
  have i1 := InducedCoefficientExactness.ind_inj P (𝒳.F n) (CoefficientQuotientIsomorphism.qMap f hf hF1 i) a1
  have s1 := InducedCoefficientExactness.ind_surj P (𝒳.F n) (CoefficientQuotientIsomorphism.qMap g hg hF2 i) a2
  have e1 := InducedCoefficientExactness.ind_exact P (𝒳.F n) (CoefficientQuotientIsomorphism.qMap f hf hF1 i) (CoefficientQuotientIsomorphism.qMap g hg hF2 i) a1 a3
  exact ⟨FreeModelCochainExactness.coefficientChangeMap_injective_of_inj 𝒜 ℬ _ i1 j, FreeModelCochainExactness.coefficientChangeMap_surjective_of_exists 𝒜 ℬ _ s1 j,
    (LinearMap.exact_iff.1 (FreeModelCochainExactness.coefficientChangeMap_exact 𝒜 ℬ _ _ i1 e1 j)).symm⟩
end CochainExactnessCoefficient
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ReindexedTower
open InducedCochainLift

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)

def sg {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (i : ℕ) : ℕ := i + (Finset.range (i + 1)).sup fun j => (f.2.2 j).choose
theorem monotone_filtrationShift {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) : Monotone (sg P f) := fun i i' h =>
  Nat.add_le_add h (Finset.sup_mono (Finset.range_subset_range.2 (Nat.succ_le_succ h)))
theorem filtrationShift_le_comap {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (i : ℕ) : M.F (sg P f i) ≤ (N.F i).comap f.1 := fun v hv =>
  (f.2.2 i).choose_spec v (M.anti ((Finset.le_sup (f := fun j => (f.2.2 j).choose)
    (Finset.mem_range.2 (Nat.lt_succ_self i))).trans (Nat.le_add_left _ _)) hv)
def mH {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) (i : ℕ) : FiniteCoefficientModule.Hom (M.q (sg P f i)) (N.q i) :=
  ⟨Submodule.mapQ _ _ f.1 (filtrationShift_le_comap P f i), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (f.2.1 δ v)⟩
def twH {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) : (𝒳.tw P M).Hom (𝒳.tw P N) where
  σ := sg P f
  mono := monotone_filtrationShift P f
  f n i := indMap P (𝒳.F n) (mH P f i)
  comm n i i' h v := ind_ext P (𝒳.F n) _ _ fun g => by
    have E : (mH P f i).1 ∘ₗ (quotientTransition M (monotone_filtrationShift P f h)).1 = (quotientTransition N h).1 ∘ₗ (mH P f i').1 :=
      Submodule.linearMap_qext _ (LinearMap.ext fun w => rfl)
    exact (functorMap_comp₂ _ _ _ _).trans ((congrArg (fun ψ => fm (𝒳.F n) ψ _) E).trans (functorMap_comp₂ _ _ _ _).symm)
theorem isTowerHom_towerHom {M N : ProfiniteCoefficientModule A P.Δ} (f : ProfiniteCoefficientModule.Hom M N) : IsTowerHomOfModuleMap 𝒳 P f.1 (twH 𝒳 P f) :=
  ⟨tendsto_atTop_mono (fun i => Nat.le_add_right i _) tendsto_id, fun i => ⟨filtrationShift_le_comap P f i, fun n v g => rfl⟩⟩
end

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  {F G : ModuleCat.{0} A ⥤ Rep.{0} R Γ}
theorem natTrans_app_functorMap (τ : F ⟶ G) {X Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Z] [Module A Z] (φ : X →ₗ[A] Z) (v) :
    (τ.app (ModuleCat.of A Z)).hom (fm F φ v) = fm G φ ((τ.app (ModuleCat.of A X)).hom v) :=
  congrArg (fun f => f.hom v) (τ.naturality (ModuleCat.ofHom φ))
def heckeLinearMapOfComm {M M' : FiniteCoefficientModule A P.Δ} (φ : IndS P F M →ₗ[R] IndS P G M') (h : ∀ a f, φ (indU P F M a f) = indU P G M' a (φ f)) :
    Ind P F M →ₗ[MvPolynomial σ R] Ind P G M' where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c f := by
    suffices H : ∀ f : IndS P F M, φ (indA P F M c f) = indA P G M' c (φ f) from H f
    intro f
    induction c using MvPolynomial.induction_on generalizing f with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [indA_X, hp, h]
def inducedNatTrans (τ : F ⟶ G) (M : FiniteCoefficientModule A P.Δ) : indRep P F M ⟶ indRep P G M := Rep.ofHom
  ⟨heckeLinearMapOfComm P { toFun := fun (f : IndS P F M) => (⟨fun g => (τ.app (ModuleCat.of A M.X)).hom (f.1 g), fun k hk g => by
                              beta_reduce
                              rw [← natTrans_app_functorMap, f.2 k hk g]⟩ : IndS P G M)
                            map_add' := fun f f' => Subtype.ext (funext fun g => (τ.app (ModuleCat.of A M.X)).hom.toLinearMap.map_add _ _)
                            map_smul' := fun c f => Subtype.ext (funext fun g => (τ.app (ModuleCat.of A M.X)).hom.toLinearMap.map_smul c _) }
      fun a f => Subtype.ext (funext fun g => by
        show (τ.app _).hom (∑ x ∈ P.rep a, _) = ∑ x ∈ P.rep a, fm G (M.act x) ((τ.app _).hom (f.1 (g * x)))
        rw [map_sum]; exact Finset.sum_congr rfl fun x _ => natTrans_app_functorMap τ _ _),
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show (τ.app (ModuleCat.of A M.X)).hom ((F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P.ι γ⁻¹ * g))) =
        (G.obj (ModuleCat.of A M.X)).ρ γ ((τ.app (ModuleCat.of A M.X)).hom (f.1 (P.ι γ⁻¹ * g)))
      exact Rep.hom_comm_apply (τ.app _) γ _)⟩
end

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {𝒳 𝒴 : PrimeToPFunctor A Γ U R} (P : HeckeMonoidDatum Γ 𝒢 σ)
def twN (M : ProfiniteCoefficientModule A P.Δ) (τ : 𝒳.Nat 𝒴) : (𝒳.tw P M).Hom (𝒴.tw P M) where
  σ := id
  mono := monotone_id
  f n i := inducedNatTrans P (τ n) (M.q i)
  comm n i i' h v := ind_ext P (𝒴.F n) _ _ fun g => natTrans_app_functorMap (τ n) (quotientTransition M h).1 ((show IndS P (𝒳.F n) (M.q i') from v).1 g)
theorem isTowerNatTrans_towerNatTrans (M : ProfiniteCoefficientModule A P.Δ) (τ : 𝒳.Nat 𝒴) : IsTowerHomOfNatMap P M τ (twN P M τ) :=
  ⟨rfl, fun n i v v' hv g => by
    have e : v = v' := eq_of_heq hv
    subst e; rfl⟩
end

end ReindexedTower
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace KilledGeneratorsFiniteQuotient
open IdealTorsionFiniteness

theorem kill_gen {A T M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module T M] (α : A →+* T) (p c r : ℕ)
    (y : Fin r → M) (hy : ∀ x : M, ∃ a : Fin r → A, (p : T) ^ c • x = ∑ k, α (a k) • y k) (s : T)
    (hs : ∀ k, s • y k = 0) (x : M) : (s * (p : T) ^ c) • x = 0 := by
  obtain ⟨a, ha⟩ := hy x
  rw [mul_smul, ha, Finset.smul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_comm, hs k, smul_zero]

theorem exists_ideal_finite_quotient (A T M : Type) [CommRing A] [IsNoetherianRing A] [CommRing T] [AddCommGroup M] [Module T M]
    (α : A →+* T) (p : ℕ) (hF : IsFiniteUpToPower α p M) : ∃ (I : Ideal T) (c : ℕ), ((Ideal.Quotient.mk I).comp α).Finite ∧
    (∀ t ∈ I, ∀ x : M, ((p : T) ^ c * t) • x = 0) ∧
    ∀ t : T, (∀ x : M, ∃ e : ℕ, ((p : T) ^ e * t) • x = 0) → t ∈ I := by
  obtain ⟨c, r, y, hy⟩ := hF
  let I : Ideal T := annihilatorModTorsion M p
  let mA : Module A M := Module.compHom M α
  let tA : Module A T := Module.compHom T α
  let N : Submodule A M := Submodule.span A (Set.range y)
  have hN : ∀ x : M, (p : T) ^ c • x ∈ N := by
    intro x
    obtain ⟨a, ha⟩ := hy x
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem N (a k) (Submodule.subset_span ⟨k, rfl⟩)
  haveI : IsNoetherian A N := isNoetherian_of_fg_of_noetherian N (Submodule.fg_span (Set.finite_range y))
  let ψ : T →ₗ[A] (Fin r → N) :=
    { toFun := fun t k => ⟨((p : T) ^ c * t) • y k, by rw [mul_smul]; exact hN _⟩
      map_add' := fun a b => by
        funext k
        apply Subtype.ext
        show ((p : T) ^ c * (a + b)) • y k = ((p : T) ^ c * a) • y k + ((p : T) ^ c * b) • y k
        rw [mul_add, add_smul]
      map_smul' := fun a t => by
        funext k
        apply Subtype.ext
        show ((p : T) ^ c * (α a * t)) • y k = α a • (((p : T) ^ c * t) • y k)
        rw [← mul_smul]
        congr 1
        ring }
  have hψ : ∀ t k, ((ψ t k : N) : M) = ((p : T) ^ c * t) • y k := fun t k => rfl
  have hker : ∀ t, ψ t = 0 → t ∈ I := by
    intro t ht x
    refine ⟨c + c, ?_⟩
    have h0 : ∀ k, ((p : T) ^ c * t) • y k = 0 := fun k => by
      rw [← hψ, ht]
      rfl
    have := kill_gen α p c r y hy _ h0 x
    rw [← this]
    congr 1
    ring
  obtain ⟨e0, he0⟩ := pow_bound (X := Fin r → N) (p : A)
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.range ψ))
  have hpre : ∀ i, ∃ t, ψ t = s i := fun i => LinearMap.mem_range.1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g hg using hpre
  refine ⟨I, e0 + c + c, fin_of_gen α I g fun t => ?_, ?_, fun t ht => ht⟩
  · have hmem : ψ t ∈ Submodule.span A (Set.range s) := hs.symm ▸ LinearMap.mem_range_self ψ t
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hmem
    refine ⟨a, hker _ ?_⟩
    rw [map_sub, map_sum, ← ha, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hg i]
    exact (ψ.map_smul (a i) (g i)).symm
  · intro t ht x
    have hk : ∀ k, ∃ e : ℕ, ((p : T) ^ e * t) • y k = 0 := fun k => ht (y k)
    choose e he using hk
    have htor : (p : A) ^ (Finset.univ.sup e) • ψ t = 0 := by
      funext k
      apply Subtype.ext
      show α ((p : A) ^ (Finset.univ.sup e)) • (((p : T) ^ c * t) • y k) = 0
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) (Finset.mem_univ k))
      rw [map_pow, map_natCast, ← mul_smul, hd, pow_add,
        show (p : T) ^ e k * (p : T) ^ d * ((p : T) ^ c * t) = ((p : T) ^ d * (p : T) ^ c) * ((p : T) ^ e k * t) by ring,
        mul_smul, he k, smul_zero]
    have h1 := he0 (ψ t) _ htor
    have h2 : ∀ k, ((p : T) ^ e0 * ((p : T) ^ c * t)) • y k = 0 := fun k => by
      have h3 := congrArg (fun v : Fin r → N => ((v k : N) : M)) h1
      change α ((p : A) ^ e0) • (((p : T) ^ c * t) • y k) = 0 at h3
      rwa [map_pow, map_natCast, ← mul_smul] at h3
    have := kill_gen α p c r y hy _ h2 x
    rw [← this]
    congr 1
    ring

end KilledGeneratorsFiniteQuotient
end Classicality
end
end
section

namespace Classicality

theorem finiteQuotient_holds : Classicality.T.OperatorQuotientFinite := fun A T M _ _ _ _ _ α p hF => KilledGeneratorsFiniteQuotient.exists_ideal_finite_quotient A T M α p hF

theorem intPt_holds (hK : AnnihilatorSmallness.SmallOnImageAnnihilator) : Classicality.T.IntPt := IntegralPointOfSupport.intPt_of hK

end Classicality

end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellRestrictionHeckeOperator
open CellFiltrationInjSurj
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : _root_.Classicality.Cells P j ℓ w Q φ)
  (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ) (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : Fin r)
theorem cellRestriction_heckeOperator (a : σ) (f : _root_.Classicality.IndS P F (M.q i)) (hf : f ∈ InducedSupportFiltration.SR P F (M.q i) ℓ c.val) :
    _root_.Classicality.CellFiltrationInjSurj.cellRestriction hc F M i c (indU P F (M.q i) a f) = indU (Q c) F ((_root_.Classicality.resP (φ c) M).q i) a (_root_.Classicality.CellFiltrationInjSurj.cellRestriction hc F M i c f) := by
  refine _root_.Subtype.ext (funext fun x => ?_)
  show ∑ y ∈ P.rep a, fm F ((M.q i).act y) (f.1 (j x * w c * y)) =
    ∑ y' ∈ (Q c).rep a, fm F ((M.q i).act (φ c y')) (f.1 (j (x * y') * w c))
  choose s hs using fun y' hy' => _root_.Classicality.CellFiltrationInjSurj.ex_s hc c a y' hy'
  have gphi : ∀ y' : (Q c).Δ, j x * w c * ((φ c y' : P.Δ) : 𝒢) = j (x * y') * w c := fun y' => by
    rw [phi_val hc, map_mul]; group
  have hfil := (Finset.sum_filter_of_ne (s := P.rep a) (f := fun y : P.Δ => fm F ((M.q i).act y) (f.1 (j x * w c * y)))
    (p := fun y => ℓ (j x * w c * y) = c) fun y hy hne => by
      by_contra hlt
      apply hne
      have h0 := hc.down (j x * w c) y y.2
      rw [cellIndex_parabolic_mul_rep hc] at h0
      have : (ℓ (j x * w c * y)).val < c.val := lt_of_le_of_ne (Fin.le_def.1 h0) fun h => hlt (_root_.Fin.ext h)
      show fm F ((M.q i).act y) (f.1 (j x * w c * y)) = 0
      rw [hf _ this, map_zero]).symm
  refine hfil.trans ?_
  · symm
    refine Finset.sum_bij (fun y' hy' => s y' hy') (fun y' hy' => Finset.mem_filter.2 ⟨(hs y' hy').1, ?_⟩)
      (fun y1 h1 y2 h2 e => _root_.Classicality.CellFiltrationInjSurj.s_inj hc c a y1 y2 h1 h2 (s y1 h1) (hs y1 h1).2 (e ▸ (hs y2 h2).2)) (fun y hy => ?_)
      (fun y' hy' => ?_)
    · rw [show j x * w c * (s y' hy' : 𝒢) = j x * w c * ((φ c y' : P.Δ) : 𝒢) *
          (((s y' hy' : 𝒢))⁻¹ * ((φ c y' : P.Δ) : 𝒢))⁻¹ by group, l_rk hc _ _ (_root_.InvMemClass.inv_mem (hs y' hy').2), gphi, cellIndex_parabolic_mul_rep hc]
    · obtain ⟨hyr, hl⟩ := Finset.mem_filter.1 hy
      obtain ⟨y', hy', hK⟩ := s_surj hc c a x y hyr hl
      refine ⟨y', hy', rep_eq P a _ _ (hs y' hy').1 hyr ?_⟩
      rw [show ((s y' hy' : 𝒢))⁻¹ * y = (((s y' hy' : 𝒢))⁻¹ * ((φ c y' : P.Δ) : 𝒢)) *
        ((y : 𝒢)⁻¹ * ((φ c y' : P.Δ) : 𝒢))⁻¹ by group]
      exact mul_mem (hs y' hy').2 (_root_.InvMemClass.inv_mem hK)
    · rw [← gphi y']; exact induced_act_eq_of_coset P F (M.q i) f (j x * w c) (s y' hy') (φ c y') (hs y' hy').2
end
end CellRestrictionHeckeOperator
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellRestrictionMaps
open CellFiltrationInjSurj CellRestrictionHeckeOperator
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : _root_.Classicality.Cells P j ℓ w Q φ)
  (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ) (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : Fin r)
theorem cellRestriction_heckeAlgebra_action (p : MvPolynomial σ R) (f : _root_.Classicality.IndS P F (M.q i)) (hf : f ∈ InducedSupportFiltration.SR P F (M.q i) ℓ c.val) :
    _root_.Classicality.CellFiltrationInjSurj.cellRestriction hc F M i c (indA P F (M.q i) p f) = indA (Q c) F ((_root_.Classicality.resP (φ c) M).q i) p (_root_.Classicality.CellFiltrationInjSurj.cellRestriction hc F M i c f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply]; rw [hp f hf, hq f hf]
  | mul_X p a hp =>
    rw [map_mul, map_mul, indA_X, indA_X, _root_.Module.End.mul_apply, _root_.Module.End.mul_apply,
      hp _ (InducedSupportFiltration.sr_U P F (M.q i) hc.down c.val a f hf), cellRestriction_heckeOperator hc F M i c a f hf]
def cellRestrictionOnFiltration : _root_.Classicality.InducedSupportFiltration.S P F (M.q i) hc.down c.val →ₗ[MvPolynomial σ R] _root_.Classicality.Ind (Q c) F ((_root_.Classicality.resP (φ c) M).q i) where
  toFun f := _root_.Classicality.CellFiltrationInjSurj.cellRestriction hc F M i c f.1
  map_add' f f' := map_add _ _ _
  map_smul' p f := cellRestriction_heckeAlgebra_action hc F M i c p f.1 f.2
def cellRestrictionRepHom : _root_.Classicality.InducedSupportFiltration.rep P F (M.q i) hc.down (cellIndex_iota_mul hc) c.val ⟶ indRep (Q c) F ((_root_.Classicality.resP (φ c) M).q i) := Rep.ofHom
  ⟨_root_.Classicality.CellRestrictionMaps.cellRestrictionOnFiltration hc F M i c, fun γ => _root_.LinearMap.ext fun f => _root_.Subtype.ext (funext fun x => by
    show (F.obj (_root_.ModuleCat.of A (M.q i).X)).ρ γ ((f.1 : _root_.Classicality.IndS P F (M.q i)).1 (P.ι γ⁻¹ * (j x * w c))) =
      (F.obj (_root_.ModuleCat.of A (M.q i).X)).ρ γ ((f.1 : _root_.Classicality.IndS P F (M.q i)).1 (j ((Q c).ι γ⁻¹ * x) * w c))
    rw [map_mul, hc.iot, mul_assoc])⟩
end
end CellRestrictionMaps
end Classicality
end
end
