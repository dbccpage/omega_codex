import Gln.GaussianModel.TensorProducts.LocalCalculus.NormalForms

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset Theory Calculus

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {U : ι → P → ℝ} {w : ι → P → ℂ} {X : ι → Loc P} {S : ι → Set P}

namespace Calculus
variable {m : ι → P → ℝ} {η e : ι → Poly P} {f : ι → P → ℝ → ℂ} {Q : ι → ℝ}

theorem Mono.lives (h : Mono 𝒯 (fun _ _ => 0) S η) : 𝒯.Lives S fun i => poly (η i) := by
  induction h with
  | one => exact .of_tame .one (by simp)
  | good _ g a => exact a.mul_right (.dv g)
  | pos _ g z a => exact (a.mul (.dv g z)).mono fun i p m h => ⟨h.1, by simpa using (z i p m).lt_of_ne' h.2⟩
  | mono _ l a => exact a.mono fun i _ _ h => l i h

theorem Mono.null (h : Mono 𝒯 m S η) (k : Kill 𝒯 m e) (b : 𝒯.Slim U) (q : Bounded R Q) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → U i p ≤ Q i * |m i p|) :
    𝒯.Null fun i => dv (U i) * poly (η i) * poly (e i) := by
  have te : 𝒯.Tame fun i => poly (e i) := by obtain ⟨-, rfl⟩ | ⟨_, f, rfl⟩ := k; exacts [.one, .dv f.good]
  induction h generalizing U Q with
  | one =>
    have : 𝒯.Below U m := ⟨Q, _, q, .zero, fun i p g => by simpa [abs_of_nonneg (b.nonneg i p g)] using l i p g trivial⟩
    obtain ⟨k, rfl⟩ | ⟨_, f, rfl⟩ := k
    · exact (Null.idle (this.idle k)).congr (by simp)
    exact (Null.flat_dv b.good b.nonneg (f.mono this)).congr fun _ => by rw [map_one, mul_one]; rfl
  | good _ g a => exact ((a b q l).mul (.dv g)).congr fun _ => by rw [map_mul]; simp only [dv, divisorCondition]; ring
  | mono _ s a => exact a b q fun i p g h => l i p g (s i h)
  | @pos S η u h g z a =>
    have μ := b.min_good g z
    have x := a μ (q.abs.add (.const 1)) fun i p g h => by
      have := abs_nonneg (m i p)
      by_cases c : |m i p| < u i p
      · grw [min_le_left, l i p g ⟨h, c⟩]; gcongr; linarith [le_abs_self (Q i)]
      grw [min_le_right]; nlinarith [abs_nonneg (Q i)]
    have y := ((Lives.dv (b.good.sub μ.good) (by simp)).mul (.dv (g.sub μ.good) (by simp))).null fun i p _ ⟨(a : _ ≠ _), (b : _ ≠ _)⟩ => by grind
    refine ((x.mul (.dv ((b.good.add g).sub μ.good))).add (y.mul (h.tame.mul te))).congr fun i => ?_
    simp only [map_mul, divisor_sub₂, divisor_add₂, show poly (gen (u i)) = dv (u i) from rfl]; ring

theorem lives_integral_cut_mul_of_dead (s : ∀ i, Step (X i)) (d : 𝒯.VanishesOnGoodPlaces X) : 𝒯.Lives S fun i => integ (cut (U i) * X i) :=
  .dead (fun _ => .poly _) fun i => by rw [((Step.cut _).mul (s i)).pull_integ, map_mul, d i, mul_zero, map_zero]

theorem Scal.integ_eq (h : Scal 𝒯 f) (i U η) : integ (GaussianTensorProducts.cut U * (scal (f i) * poly η)) = divisorCondition (fun p => ∫ t in 0..max (U p) 0, f i p t) * poly η :=
  congrArg poly (Loc.total_cut U (fun _ => h.integrable i _ 0) η)

theorem Scal.vertical (h : Scal 𝒯 f) (b : 𝒯.Slim U) : 𝒯.Vertical fun i p => ‖∫ t in 0..max (U i p) 0, f i p t‖ :=
  let ⟨_, q, l⟩ := h.bounded
  (Below.of_le_mul q fun i p m => by
    rw [abs_norm, max_eq_left (b.nonneg i p m)]
    exact (h.norm_integral_le i p ⟨b.nonneg i p m, le_rfl⟩).trans (h.integral_le (l i p m) (b.nonneg i p m))).trans b.vertical

theorem exists_scal (h : 𝒯.Tame X) : ∃ f, Scal 𝒯 f ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ s : NNReal, f i p s = Poly.lift 0 (X i p s) := by
  induction h with
  | const b => exact ⟨_, .const b, by simp⟩
  | dv _ => exact ⟨_, .const (.const 0), by simp⟩
  | cut u => exact ⟨_, .cut u, by simp [cut, ind]⟩
  | faint w => exact ⟨_, .faint w, by simp⟩
  | @dead _ _ 𝒯 X _ d =>
    refine ⟨_, .const (.const 0), fun i p m s => ?_⟩
    refine ((congrArg (Poly.lift (B := ℂ) 0) (congrFun₂ (d i) ⟨p, m⟩ s)).trans (map_zero _)).symm.trans ?_
    rw [Loc.pull_apply]; induction X i p s using Poly.induction <;> simp [*]
  | add _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.add b, fun i p m s => by simp [x i p m, y i p m]⟩
  | mul _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.mul b, fun i p m s => by simp [x i p m, y i p m]⟩
  | @sum_finset _ _ _ _ t _ b _ a =>
    obtain ⟨f, a, x⟩ := a
    exact ⟨_, .sum (s := fun _ => univ) (fun i a => f ⟨i, a⟩) (by simpa using b) (a.comp fun x : Σ i, univ (α := t i) => ⟨x.1, x.2⟩),
      fun i p m s => by simp [← sum_attach (t i), fun a => x ⟨i, a⟩ p m]⟩

end Calculus
namespace Theory

protected theorem Lives.integ (a : 𝒯.Lives S fun i => GaussianTensorProducts.cut (U i) * X i) (b : 𝒯.Slim U) : 𝒯.Lives S fun i => integ (GaussianTensorProducts.cut (U i) * X i) := by
  refine Lives.congr (terms_of_lives a U _ (Closed.comap (C := fun _ e => (𝒯.comp e).Lives fun k => S (e k)) ⟨.add, fun _ b a => by exact .sum_finset b a⟩
    fun i => integ.toAddMonoidHom.comp (.mulLeft (GaussianTensorProducts.cut (U i)))) ?_) (by simp [← mul_assoc])
  rintro κ e _ (⟨s, d⟩ | ⟨s, h, -, l⟩)
  · exact lives_integral_cut_mul_of_dead s d
  refine (((Lives.divisorCondition (s.good (b.comp e)) (s.vertical (b.comp e))).mul h.lives).mono fun i p m h => by_contra fun k => h.1 ?_).congr fun _ => (s.integ_eq ..).symm
  exact norm_le_zero_iff.1 ((s.norm_integral_le i p ⟨le_max_right .., le_rfl⟩).trans (by simpa using l i p m h.2 k))

protected theorem Tame.integ (a : 𝒯.Tame fun i => GaussianTensorProducts.cut (U i) * X i) (b : 𝒯.Slim U) : 𝒯.Tame fun i => integ (GaussianTensorProducts.cut (U i) * X i) :=
  ((Lives.of_tame (S := fun _ => .univ) a (by simp)).integ b).tame

protected theorem Null.integ (a : 𝒯.Null fun i => cut (U i) * X i) (b : 𝒯.Slim U) : 𝒯.Null fun i => integ (cut (U i) * X i) := by
  refine Null.congr (terms_of_null a b _ (Closed.comap (C := fun _ e => (𝒯.comp e).Null) ⟨.add, fun _ b a => by exact .sum_finset b a⟩
    fun i => integ.toAddMonoidHom.comp (.mulLeft (cut (U i)))) ?_) (by simp [← mul_assoc])
  rintro κ e _ ⟨m, ε, _, k, ⟨s, d⟩ | @⟨f, η, T, Q, s, h, q, l⟩, eq⟩
  · exact .of_lives (lives_integral_cut_mul_of_dead (fun i => eq i ▸ (s i).mul (.poly _)) fun i => by rw [eq, map_mul, d i, zero_mul])
  let F (i p) := ∫ t in 0..max (U (e i) p) 0, f i p t
  have key {u} (g : (𝒯.comp e).Good u) (le : ∀ i p, |u i p| ≤ ‖F i p‖) := h.null k (.posPart g ((s.vertical (b.comp e)).of_le fun i p _ => le i p)) q fun i p g t =>
    ((max_le (le_abs_self _) (abs_nonneg _)).trans (le i p)).trans ((s.norm_integral_le i p ⟨le_max_right .., le_rfl⟩).trans (l i p g t id))
  replace key {u} (g : (𝒯.comp e).Good u) (le : ∀ i p, |u i p| ≤ ‖F i p‖) : (𝒯.comp e).Null fun i => dv (u i) * poly (η i) * poly (ε i) :=
    ((key g le).sub (key g.neg (by simpa using le))).congr fun i => by simp only [← sub_mul, ← divisor_sub₂, max_zero_sub_max_neg_zero_eq_self]
  refine ((key (s.good (b.comp e)).re fun _ _ => Complex.abs_re_le_norm _).add
    ((key (s.good (b.comp e)).im fun _ _ => Complex.abs_im_le_norm _).smul (.const .I))).congr fun i => ?_
  change _ = integ (_ * _)
  rw [eq, mul_assoc (scal _), ← map_mul, s.integ_eq, dvc_eq_dv_re_add_I_smul_dv_im, map_mul]; simp only [Algebra.smul_def]; ring

theorem Tame.goodComplex_mul_of_tame (a : 𝒯.Tame fun i => GaussianTensorProducts.cut (U i) * lab (w i)) (b : 𝒯.Slim U) : 𝒯.GoodComplex fun i p => w i p * U i p := by
  obtain ⟨f, s, e⟩ := exists_scal a
  refine (s.good b).congr fun i p m => ?_
  have z := b.nonneg i p m
  rw [max_eq_left z, intervalIntegral.integral_of_le z, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun (g := fun _ => w i p) measurableSet_Ioo fun t h => by simpa [GaussianTensorProducts.cut, h.1.le, h.2] using e i p m t.toNNReal]
  simp [z, mul_comm]

theorem Tame.bounded (a : 𝒯.Tame fun i => GaussianTensorProducts.cut (U i) * lab (w i)) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ‖w i p‖ ≤ Q i :=
  let ⟨_, s, e⟩ := exists_scal a; let ⟨Q, q, l⟩ := s.bounded
  ⟨Q, q, fun i p m z => le_of_eq_of_le (by rw [e i p m 0]; simp [GaussianTensorProducts.cut, z]) (l i p m (0 : NNReal))⟩

end Theory
end GaussianTensorProducts
