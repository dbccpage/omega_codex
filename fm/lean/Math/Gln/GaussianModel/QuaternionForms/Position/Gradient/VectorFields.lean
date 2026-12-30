import Gln.GaussianModel.QuaternionForms.Position.Gradient.HigherGradients

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion
set_option linter.unusedSectionVars false

variable {D C X X' : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [SecondCountableTopology C]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V}
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {p q : X' → X}
  {W : Cut H' (p ⁻¹' V ∩ q ⁻¹' V)} {G : Y.Gradient} {π : X → C} {G' : W.Gradient}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] {P : Profile D} {K : Set ℝ} {α : ℝ → ℝ} {u : C → ℍ} {φ : C → ℝ}

theorem exists_supp (h : HasCompactSupport φ) : ∃ K, IsCompact K ∧ Supp K φ :=
  ⟨_, h.isCompact.image continuous_level, fun a n => image_eq_zero_of_notMem_tsupport fun m => n ⟨a, m, rfl⟩⟩

theorem Covers.eq_zero (c : Covers G π) (s : Sm H V π φ) {N : Set ℝ} {a : C} (n : N ∈ 𝓝 (level a))
    (h : ∀ f K, Sm H V π f → IsCompact K → Supp K f → K ⊆ N → ∫ a, f a * (Real.exp (-level a) * φ a) ∂vol C = 0) : φ a = 0 := by
  obtain ⟨χ, k, t, -, p, -⟩ := exists_cutoff n
  have := h _ _ ((c.rad k.smooth).1.mul ((c.rad k.smooth).1.mul ((c.rad Real.contDiff_exp).1.mul s))) k.compact (supp_level_mul _ _) t
  simpa [p.ne'] using eq_zero_of_integral ((c.rad k.smooth).1.mul s).1 (hasCompactSupport_level k.compact).mul_right
    ((integral_congr_ae (.of_forall fun a => by simp only [Real.exp_neg]; field_simp)).trans this).le a

variable (D G π) in
def Inverts : Prop := ∀ ⦃P : Profile D⦄ ⦃f ρ : C → ℝ⦄ ⦃K b⦄, Sm H V π f → HasCompactSupport f → Continuous ρ → IsCompact K → Supp K ρ →
  (∀ᵐ x ∂G.μ, G.Δ (fun x => f (π x)) x = Real.exp (level (π x) / 2) * ρ (π x) * ‖eta G π x‖ ^ 2) → level b ∈ clear P K →
    Real.exp (level b / 2) * U P ρ b = -∫ σ, P σ * f (σ • b) ∂haar D

namespace Couples
variable (c : Couples D G π G')

def algebra : Subalgebra ℝ (C → ℝ) where
  carrier := {f | ∀ n, f ∈ (up D G π)^[n] (base D G π)}
  mul_mem' a b n := ((sheaf_base c.toCovers).iterate c.toCovers n).mul (a n) (b n)
  add_mem' a b n := ((sheaf_base c.toCovers).iterate c.toCovers n).add (a n) (b n)
  algebraMap_mem' r n := ((sheaf_base c.toCovers).iterate c.toCovers n).const r

theorem exists_grad (f : c.algebra) :
    ∃ u : C → ℍ, (∀ σ : D, Has G π (fun a => f.1 (σ • a)) fun a => u (σ • a)) ∧ ∀ s, (fun a => part s (u a)) ∈ c.algebra := by
  have m (n) := iterate_succ_apply' (up D G π) n _ ▸ f.2 (n + 1)
  obtain ⟨u, h, -⟩ := (m 0).2
  refine ⟨u, h, fun s n => ?_⟩
  obtain ⟨w, k, p⟩ := has_of_up (m n)
  exact c.unique (w := u) k (by simpa using h 1) ▸ p s

@[irreducible] def grad (f : c.algebra) : C → ℍ := (c.exists_grad f).choose

theorem has_grad_move (f : c.algebra) (σ : D) : Has G π (fun a => f.1 (σ • a)) fun a => c.grad f (σ • a) := by
  rw [grad]; exact (c.exists_grad f).choose_spec.1 σ

theorem has_grad (f : c.algebra) : Has G π f.1 (c.grad f) := by simpa using c.has_grad_move f 1
theorem grad_eq (f : c.algebra) (h : Has G π f.1 u) : c.grad f = u := c.unique (c.has_grad f) h

def op (s : Fin 4) : Module.End ℝ c.algebra where
  toFun f := ⟨fun a => part s (c.grad f a), by rw [grad]; exact (c.exists_grad f).choose_spec.2 s⟩
  map_add' f g := by ext; simp [c.grad_eq (f + g) ((c.has_grad f).add (c.has_grad g))]
  map_smul' r f := by ext; simp [c.grad_eq (r • f) ((c.const r).mul (c.has_grad f))]

theorem op_apply (s f a) : (c.op s f).1 a = part s (c.grad f a) := rfl

theorem op_mul (s f g) : c.op s (f * g) = c.op s f * g + f * c.op s g := by
  ext; simp [op_apply, c.grad_eq (f * g) ((c.has_grad f).mul (c.has_grad g))]; ring

def square (g : c.algebra) (a : C) : ℍ := ∑ i, (star (c.grad (c.op i g) a) * unit i - (c.op i g).1 a • unit i)

theorem part_square (g : c.algebra) (s a) : part s (c.square g a) =
    (![c.op 0 * c.op 0 - c.op 0 + c.op 1 * c.op 1 + c.op 2 * c.op 2 + c.op 3 * c.op 3,
      c.op 0 * c.op 1 - c.op 1 * c.op 0 - (c.op 1 + (c.op 2 * c.op 3 - c.op 3 * c.op 2)),
      c.op 0 * c.op 2 - c.op 2 * c.op 0 - (c.op 2 + (c.op 3 * c.op 1 - c.op 1 * c.op 3)),
      c.op 0 * c.op 3 - c.op 3 * c.op 0 - (c.op 3 + (c.op 1 * c.op 2 - c.op 2 * c.op 1))] s g).1 a := by
  fin_cases s <;> simp [square, Fin.sum_univ_four, op_apply, part_apply] <;> simp [unit] <;> ring

theorem smooth_square₂ (g : c.algebra) (s) : Sm H V π fun a => part s (c.square g a) := by simp only [part_square]; exact (c.has_grad _).1

theorem integral_square (g : c.algebra) (f : Sm H V π φ) (k : IsCompact K) (s : Supp K φ) (i) :
    ∫ a, φ a * (Real.exp (-level a) * part i (c.square g a)) ∂vol C = part i (∫ x, φ (π x) * G.Δ (fun x => g.1 (π x)) x ∂G.μ : ℝ) := by
  rw [c.laplacian (e := unit) (by simpa only [op_apply, sum_part] using c.has_grad g) (fun i => c.has_grad (c.op i g)) f k s, ← (part i).integral_comp_comm]
  · simp only [map_smul, square, smul_eq_mul]
  have := f.1; have := fun i => (c.has_grad (c.op i g)).1.1; have := fun i => (c.has_grad (c.op i g)).2
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (s.compact k).smul_right

theorem square_real (g : c.algebra) (s : Fin 3) (a) : part s.succ (c.square g a) = 0 :=
  c.eq_zero (c.smooth_square₂ g _) univ_mem fun _ _ f k t _ => by rw [c.integral_square g f k t]; fin_cases s <;> rfl

theorem laplacian_eq (g : c.algebra) : ∀ᵐ x ∂G.μ, G.Δ (fun x => g.1 (π x)) x = part 0 (c.square g (π x)) * ‖eta G π x‖ ^ 2 := by
  choose ρ s N n e using (g.2 0).2 1
  simp only [one_smul] at e
  obtain ⟨T, k, cov⟩ := TopologicalSpace.countable_cover_nhds fun τ => interior_mem_nhds.2 (n τ)
  filter_upwards [(ae_ball_iff k).2 fun τ _ => e τ] with x p
  obtain ⟨τ, t, m⟩ := mem_iUnion₂.1 (cov.ge (mem_univ (level (π x))))
  have := c.eq_zero ((s τ).add ((Sm.const (-1)).mul (c.smooth_square₂ g 0))) (mem_interior_iff_mem_nhds.1 m) fun f K a k t l => by
    have int {ρ} (s : Sm H V π ρ) : Integrable (fun a => f a * (Real.exp (-level a) * ρ a)) (vol C) := by
      have := a.1; have := s.1; exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (t.compact k).mul_right
    simp only [neg_one_mul, ← sub_eq_add_neg, mul_sub]
    rw [integral_sub (int (s τ)) (int (c.smooth_square₂ g 0)), c.integral_square g a k t, ← c.integral (int (s τ)).1, sub_eq_zero]
    refine integral_congr_ae ((e τ).mono fun x e => ?_)
    by_cases m : level (π x) ∈ K
    · simp only [e (l m), Real.exp_neg, smul_eq_mul]; field_simp
    · simp [t _ m]
  rw [p τ t (interior_subset m)]; congr 1; linarith

theorem integral_op {f : c.algebra} (h : HasCompactSupport f.1) (s) : ∫ a, (c.op s f).1 a ∂vol C = 0 := by
  obtain ⟨K, k, t⟩ := exists_supp h
  obtain ⟨i, z⟩ := c.green_affine (c.has_grad f).1 k t fun _ m _ => c.affine m
  let L : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨star, star_add⟩, Quaternion.star_smul⟩
  have := (part s ∘L L).integral_comp_comm i
  rw [z, map_zero] at this
  rw [← c.integral (c.has_grad _).1.1.aestronglyMeasurable, ← this]
  refine integral_congr_ae ?_
  filter_upwards [(c.has_grad f).eq, (c.rad Real.contDiff_exp).eq] with x u v
  rw [u, v, Vec.op_smul_coe]; simp [L, herm_self_smul, op_apply, mul_assoc]

@[instance_reducible] def calculus : Calculus C where
  El := c.algebra
  ev := c.algebra.val
  injective := Subtype.val_injective
  continuous f := (c.has_grad f).1.1
  glue f h := ⟨⟨f, fun n => ((sheaf_base c.toCovers).iterate c.toCovers n).glue fun τ => let ⟨g, e⟩ := h τ; ⟨g, g.2 n, e⟩⟩, rfl⟩
  R := c.op 0
  J s := c.op s.succ
  R_mul := c.op_mul 0
  J_mul _ := c.op_mul _
  rad {α} a := by
    let f : c.algebra := ⟨fun a => α (level a), fun n => ((sheaf_base c.toCovers).iterate c.toCovers n).rad a⟩
    have e (s b) : (c.op s f).1 b = part s (deriv α (level b) : ℝ) := by rw [op_apply, c.grad_eq f (c.rad a)]
    exact ⟨f, fun _ => rfl, e 0, fun s => Subtype.ext (funext fun b => (e _ b).trans (by fin_cases s <;> rfl))⟩
  integral_R h := c.integral_op h 0
  integral_J _ h := c.integral_op h _
  nahmEquation s := sub_eq_zero.1 <| LinearMap.ext fun g => Subtype.ext <| funext fun a => by
    have := (c.part_square g _ a).symm.trans (c.square_real g s a)
    fin_cases s <;> exact this

theorem mul_potential_mem_algebra (a : ContDiff ℝ ∞ α) (k : IsCompact K) (s : Supp K φ) (t : tsupport α ⊆ clear P K) (m : ∀ n, φ ∈ (up D G π)^[n] {f | Continuous f}) :
    (fun b => α (level b) * U P φ b) ∈ c.algebra := fun n => c.sends_tower c.sends_base (sheaf_base c.toCovers) n a k s t (m (n + 2))

theorem solves (inv : Inverts D G π) : letI := c.calculus; Solves D C := by
  let := c.calculus
  refine ⟨fun σ f => ?_, fun {P α K φ} a k s o => ?_, fun S h f m => ?_, fun {P f K b} h k s o => ?_⟩
  · let g : c.algebra := ⟨fun a => f.1 (σ • a), fun n => ((sheaf_base c.toCovers).iterate c.toCovers n).move σ (f.2 n)⟩
    have e (s a) : (c.op s g).1 a = (c.op s f).1 (σ • a) := congr(part s ($(c.grad_eq g (c.has_grad_move f σ)) a))
    exact ⟨g, fun a => ⟨rfl, e 0 a, fun s => e s.succ a⟩⟩
  · have t : tsupport α ⊆ clear P K := fun y m x n => o x n y m
    have mono : Monotone (up D G π) := fun S T l f ⟨m, u, a, p⟩ => ⟨l m, u, a, fun s => l (p s)⟩
    let g : c.algebra := ⟨_, c.mul_potential_mem_algebra a k s t fun n => mono.iterate n (fun _ m => m.1.1.1) (φ.2 n)⟩
    have e (i b) : (c.op i g).1 b = deriv α (level b) * U P φ b * part i 1 + α (level b) * U P (c.op i φ).1 b := by
      rw [op_apply, c.grad_eq g (c.has (φ := φ) k (c.has_grad φ).1 s a t)]
      by_cases z : α (level b) = 0; · simp [z]
      simpa using .inl ((c.has_grad φ).part_potential_slope c.toCovers k s i (t (subset_closure z)))
    refine ⟨g, fun b => ⟨rfl, (e 0 b).trans congr($(mul_one _) + _), fun i => (e i.succ b).trans ?_⟩⟩
    rw [show part i.succ 1 = 0 by fin_cases i <;> rfl, mul_zero, zero_add]; rfl
  · have step {T T'} (j : Sends D T T') (l : S ⊆ T) : S ⊆ T' := fun f m => by
      obtain ⟨φ, n, P, α, K, a, k, s, o, e⟩ := (h f m).2
      exact funext e ▸ j a k s (fun y m x n => o x n y m) (l n)
    have all (n) : S ⊆ (up D G π)^[n] {f | Continuous f} := by
      induction n with
      | zero => exact fun f m => (h f m).1
      | succ n i => obtain ⟨T, u, v⟩ := c.sends_iterate n; exact step v (step u i)
    exact ⟨⟨f, fun n => step (c.sends_tower c.sends_base (sheaf_base c.toCovers) n) (all (n + 2)) m⟩, rfl⟩
  obtain ⟨w, v, r, j⟩ := Calculus.rad (C := C) (α := fun τ => Real.exp (τ / 2)) (by fun_prop)
  have v (a) : w a = Real.exp (level a / 2) := v a
  have r : R w = (2⁻¹ : ℝ) • w := El.ext fun a => (r a).trans (by simp [((hasDerivAt_id' _).div_const 2).exp.deriv, v, mul_comm])
  have lap (g : El C) (a) : part 0 (c.square g a) = R (R g) a - R g a + J 0 (J 0 g) a + J 1 (J 1 g) a + J 2 (J 2 g) a := c.part_square g 0 a
  have := inv (f := (w * f : El C)) (c.has_grad (w * f : El C)).1 h.mul_left (El.continuous _) k s ((c.laplacian_eq (w * f)).mono fun x e => e.trans <| by
    rw [lap]; congr 1; simp [R_mul, J_mul, r, j, v, casimir_apply, Fin.sum_univ_three]; ring) o
  refine mul_left_cancel₀ (Real.exp_ne_zero _) (this.trans ?_)
  rw [mul_neg, ← integral_const_mul]; congr with σ; simp [v, add_div, Real.exp_add]; ring

end Couples
end QuaternionForms.Position
