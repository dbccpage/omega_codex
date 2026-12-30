import Gln.Results.AllFields.ProperCorrespondences.SelfIntersectionLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)
open CharactersWithLocalConditions (Qb)
open DirectSum (lof)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal Dual st_cup)
open Chow.GradedCompositionPairing (app pull_pull)
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct form mul pullTotal pushTotal integral push trace

namespace Linear

variable {ℓ : ℕ} [Fact ℓ.Prime] {d e : ℕ} {T X E E' : Scheme.{0}} {h : Hyper ℓ Qb} {f : X ⟶ Sp Qb}

theorem commute_of (β : Total ℓ E →ₗ[ℚ_[ℓ]] Total ℓ E →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (nd : ∀ x, (∀ w, β x w = 0) → x = 0) (u : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ E)
    (v : Total ℓ E →ₗ[ℚ_[ℓ]] Total ℓ X) (μ : Module.End ℚ_[ℓ] (Total ℓ E))
    (c : ∀ a m x y, β (u (v (μ (lof ℚ_[ℓ] ℕ (H ℓ E) a x)))) (lof ℚ_[ℓ] ℕ (H ℓ E) m y) = β (μ (u (v (lof ℚ_[ℓ] ℕ (H ℓ E) a x)))) (lof ℚ_[ℓ] ℕ (H ℓ E) m y)) :
    Commute (u ∘ₗ v : Module.End ℚ_[ℓ] _) μ := by
  refine ext β nd _ _ fun a m x y => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, app, app, c]

theorem zero_of (β : Total ℓ E' →ₗ[ℚ_[ℓ]] Total ℓ E' →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (nd : ∀ x, (∀ w, β x w = 0) → x = 0) (u : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ E')
    (v : Total ℓ E →ₗ[ℚ_[ℓ]] Total ℓ X) (c : ∀ a m x y, β (u (v (lof ℚ_[ℓ] ℕ (H ℓ E) a x))) (lof ℚ_[ℓ] ℕ (H ℓ E') m y) = 0) : u ∘ₗ v = 0 := by
  refine ext β nd _ _ fun a m x y => ?_
  rw [app, c, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

theorem dual (P : St_Perfect) (C : InverseDirectImageCalculus h) (hf : IsSmoothProper d f) : Nonempty (Dual d (integral h d f)) :=
  exists_dual (integral h d f) (P ℓ d X f hf).2.1 fun i k c x o => (P ℓ d X f hf).2.2.2 i k c x fun y => by rw [C.integral, o, zero_smul]

theorem square (j : E ⟶ X) (j' : E' ⟶ X) : (pullback.snd (j ≫ f) (j' ≫ f) ≫ j') ≫ f = (pullback.fst (j ≫ f) (j' ≫ f) ≫ j) ≫ f := by
  rw [Category.assoc, Category.assoc, pullback.condition]

theorem isEmpty {j : E ⟶ X} {j' : E' ⟶ X} (dis : Disjoint (Set.range j) (Set.range j')) (a : T ⟶ E) (b : T ⟶ E') (o : b ≫ j' = a ≫ j) : IsEmpty T :=
  ⟨fun t => Set.disjoint_left.1 dis ⟨a t, rfl⟩ ⟨b t, by rw [← Scheme.Hom.comp_apply, o, Scheme.Hom.comp_apply]⟩⟩

section

variable (Δ : St_Diagonal) (hf : IsSmoothProper d f) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t)

include Δ hf

theorem diag_sub (j : E ⟶ X) [Mono j] (p₁ p₂ : T ⟶ E) (sq : (p₂ ≫ j) ≫ f = (p₁ ≫ j) ≫ f) {i : ℕ} (w : H ℓ E i) :
    adicCupProduct _ rfl (D.diag (p₂ ≫ j) (p₁ ≫ j)) (pull p₁ i w - pull p₂ i w) = 0 := by
  refine support Δ hf D _ _ sq rfl _ fun F ι o => ?_
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at o
  rw [map_sub, pull_pull ι p₁, pull_pull ι p₂, o, sub_self]

theorem diag_move (j : E ⟶ X) [Mono j] (p₁ p₂ : T ⟶ E) (sq : (p₂ ≫ j) ≫ f = (p₁ ≫ j) ≫ f) {i a m s n : ℕ} (τ : H ℓ T n →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (w : H ℓ E i)
    (x : H ℓ E a) (y : H ℓ E m) (hs : 2 * d + s = n) (c : i + a + m = s) (c' : a + (i + m) = s) :
    τ (adicCupProduct _ hs (D.diag (p₂ ≫ j) (p₁ ≫ j)) (adicCupProduct _ c (pull p₁ (i + a) (adicCupProduct _ rfl w x)) (pull p₂ m y))) =
      (-1) ^ (i * a) * τ (adicCupProduct _ hs (D.diag (p₂ ≫ j) (p₁ ≫ j)) (adicCupProduct _ c' (pull p₁ a x) (pull p₂ (i + m) (adicCupProduct _ rfl w y)))) := by
  have o := diag_sub Δ hf D j p₁ p₂ sq w
  generalize D.diag (p₂ ≫ j) (p₁ ≫ j) = η at o ⊢
  rw [(st_cup ℓ).pull_cup p₁, (st_cup ℓ).pull_cup p₂]
  exact (congrArg τ (move η _ _ _ _ o hs c c')).trans (τ.map_smul _ _)

theorem diag_disjoint {j : E ⟶ X} {j' : E' ⟶ X} (dis : Disjoint (Set.range j) (Set.range j')) (p₁ : T ⟶ E) (p₂ : T ⟶ E') (sq : (p₂ ≫ j') ≫ f = (p₁ ≫ j) ≫ f)
    {s n : ℕ} (hs : 2 * d + s = n) (v : H ℓ T s) : adicCupProduct _ hs (D.diag (p₂ ≫ j') (p₁ ≫ j)) v = 0 := by
  refine support Δ hf D _ _ sq hs _ fun F ι o => ?_
  rw [← Category.assoc, ← Category.assoc] at o
  have := isEmpty dis _ _ o
  exact ((st_cup ℓ).empty F _).elim _ _

end

theorem exists_square (G : St_Geo) (C : InverseDirectImageCalculus h) {j : E ⟶ X} {j' : E' ⟶ X} (hj : IsSmoothProper e (j ≫ f)) (hj' : IsSmoothProper e (j' ≫ f))
    (hn : 2 * e + 2 * e = 2 * (e + e)) : ∃ (T : Scheme.{0}) (p₁ : T ⟶ E) (p₂ : T ⟶ E') (τ : H ℓ T (2 * (e + e)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), (p₂ ≫ j') ≫ f = (p₁ ≫ j) ≫ f ∧
      ∀ x x', τ (adicCupProduct _ hn (pull p₁ _ x) (pull p₂ _ x')) = 1 * integral h e (j ≫ f) x * integral h e (j' ≫ f) x' := by
  obtain ⟨τ, hτ⟩ := exists_product G C hj hj' hn
  exact ⟨_, _, _, τ, square j j', hτ⟩

variable (G : St_Geo) (P : St_Perfect) (Δ : St_Diagonal) (C : InverseDirectImageCalculus h) (hf : IsSmoothProper d f) {j : E ⟶ X} (hj : IsSmoothProper e (j ≫ f))

include G P Δ C hf hj

theorem closed [Mono j] {i a m : ℕ} (w : H ℓ E i) (x : H ℓ E a) (y : H ℓ E m) :
    form h e (j ≫ f) (pullTotal ℓ j (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) (i + a) (adicCupProduct _ rfl w x)))) (lof ℚ_[ℓ] ℕ (H ℓ E) m y) =
      (-1) ^ (i * a) * form h e (j ≫ f) (pullTotal ℓ j (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) a x))) (lof ℚ_[ℓ] ℕ (H ℓ E) (i + m) (adicCupProduct _ rfl w y)) := by
  obtain ⟨D⟩ := dual P C hf
  have hn : 2 * e + 2 * e = 2 * (e + e) := by omega
  obtain ⟨T, p₁, p₂, τ, sq, hτ⟩ := exists_square G C hj hj hn
  by_cases hs : 2 * d + (i + a + m) = 2 * (e + e)
  · have c' : a + (i + m) = i + a + m := by omega
    exact (pairing j j _ y P C hf hj hj D p₁ p₂ hn τ hτ hs rfl).trans ((diag_move Δ hf D j p₁ p₂ sq τ w x y hs rfl c').trans
      (congrArg (HMul.hMul _) (pairing j j x _ P C hf hj hj D p₁ p₂ hn τ hτ hs c').symm))
  · exact (pairing_ne j j _ y _ hs).trans ((mul_zero _).symm.trans (congrArg (HMul.hMul _) (pairing_ne j j x _ _ (by omega)).symm))

theorem commute [Mono j] {i : ℕ} (w : H ℓ E i) : Commute (pullTotal ℓ j ∘ₗ pushTotal h e d f j : Module.End ℚ_[ℓ] _) (mul w) := by
  refine commute_of (form h e (j ≫ f)) (C.perfect hj).2.1 _ _ _ fun a m x y => ?_
  rw [mul_lof w x]
  exact (closed G P Δ C hf hj w x y).trans (pairing_mul j j x y _ w).symm

theorem disjoint {j' : E' ⟶ X} (hj' : IsSmoothProper e (j' ≫ f)) (dis : Disjoint (Set.range j) (Set.range j')) : pullTotal ℓ j' ∘ₗ pushTotal h e d f j = 0 := by
  obtain ⟨D⟩ := dual P C hf
  have hn : 2 * e + 2 * e = 2 * (e + e) := by omega
  obtain ⟨T, p₁, p₂, τ, sq, hτ⟩ := exists_square G C hj hj' hn
  refine zero_of (form h e (j' ≫ f)) (C.perfect hj').2.1 _ _ fun a m x y => ?_
  by_cases hs : 2 * d + (a + m) = 2 * (e + e)
  · exact (pairing j j' x y P C hf hj hj' D p₁ p₂ hn τ hτ hs rfl).trans ((congrArg τ (diag_disjoint Δ hf D dis p₁ p₂ sq hs _)).trans τ.map_zero)
  · exact pairing_ne j j' x y _ hs

end Linear

theorem linear (G : St_Geo) (P : St_Perfect) (Δ : St_Diagonal) (C : St_Calc) : St_Linear := fun ℓ _ h _ _ _ _ _ _ hf hj =>
  ⟨fun _ _ w => Linear.commute G P Δ (C ℓ h) hf hj w, fun _ _ hj' dis => Linear.disjoint G P Δ (C ℓ h) hf hj hj' dis⟩

end MainClauses.ArithmeticGeometry.ProperChow
