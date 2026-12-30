import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Tables

noncomputable section
namespace SteinbergForms.Descent
open Filter Function Topology

variable {Λ X E : Type} [DecidableEq Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : (Λ → ℝ) → E} {u u' : Λ → ℝ}

namespace Kernel
variable [Fintype Λ] {Q : (Λ → X) → Prop}

theorem path_induction (a b : Λ → X) (h : Q a)
    (k : ∀ x l, (∀ k, x k = a k ∨ x k = b k) → (∀ k, update x l (b l) k = a k ∨ update x l (b l) k = b k) → Q x → Q (update x l (b l))) : Q b := by
  have m (s : Finset Λ) (k) : s.piecewise b a k = a k ∨ s.piecewise b a k = b k := by by_cases m : k ∈ s <;> simp [m]
  suffices ∀ s : Finset Λ, Q (s.piecewise b a) by simpa using this .univ
  refine Finset.induction (by simpa) fun l s _ H => ?_
  have := m (insert l s)
  rw [Finset.piecewise_insert] at *; exact k _ l (m s) this H

theorem box_induction (a b : Λ → X) (h : ∀ s : Finset Λ, Q (s.piecewise b a)) (k : ∀ x l, Q (update x l (a l)) → Q (update x l (b l)) → Q x) (x) : Q x := by
  classical
  suffices ∀ (s : Finset Λ) x, (∀ l ∉ s, x l = a l ∨ x l = b l) → Q x from this .univ x (by simp)
  refine Finset.induction (fun x e => ?_) fun l s _ H x e => k x l (H _ (by grind)) (H _ (by grind))
  convert h {l | x l = b l}; ext; grind [Finset.piecewise]

end Kernel

open Kernel

namespace MultiAffine

theorem of (h : ∀ u l, ∃ A B, ∀ s, p (update u l s) = A + s • B) : MultiAffine p := fun u l s => by
  obtain ⟨A, B, h⟩ := h u l; simp [h]

variable (h : MultiAffine p)
include h

theorem line (u l) : ∃ A B, ∀ s, p (update u l s) = A + s • B := ⟨_, _, h u l⟩

theorem translate (c : Λ → ℝ) : MultiAffine fun u => p (u + c) := of fun u l => by
  obtain ⟨A, B, e⟩ := h.line (u + c) l
  refine ⟨A + c l • B, B, fun s => ?_⟩
  rw [add_assoc, ← add_smul, ← e]; congr; ext k; by_cases e : k = l <;> simp [e, add_comm]

theorem interpolate (u l) {a b : ℝ} (n : a ≠ b) : p u = p (update u l a) + ((u l - a) / (b - a)) • (p (update u l b) - p (update u l a)) := by
  obtain ⟨A, B, e⟩ := h.line u l
  have := sub_ne_zero.2 n.symm
  nth_rw 1 [← update_eq_self l u]; rw [e, e, e]; match_scalars <;> field

variable [Fintype Λ]

theorem continuous : Continuous p := by
  suffices ∀ (s : Finset Λ) c, Continuous fun u => p (s.piecewise u c) by simpa using this .univ 0
  refine Finset.induction (by simp [continuous_const]) fun l s m H c => ?_
  simp only [Finset.piecewise_insert]
  conv => enter [1, u]; rw [h]
  simp only [s.update_piecewise_of_notMem _ _ m]
  exact (H _).add ((continuous_apply l).smul ((H _).sub (H _)))

theorem eventually_ne (n : p u ≠ 0) : ∀ᶠ z in residual _, p z ≠ 0 := by
  refine residual_of_dense_open (isOpen_ne_fun h.continuous continuous_const) (Metric.dense_iff.2 fun x r e => by_contra fun k => n ?_)
  refine box_induction (Q := (p · = 0)) x (x · + r / 2) (fun s => by_contra fun n => k ⟨_, (dist_pi_lt_iff e).2 fun l => ?_, n⟩) (fun y l a b => ?_) u
  · by_cases m : l ∈ s <;> simp [m, e, abs_of_pos]
  · simp [h.interpolate y l (show x l ≠ x l + r / 2 by linarith), a, b]

theorem iff_of_coordinate_steps {Q : (Λ → ℝ) → Prop} (k : ∀ u l s, u l ≤ s → p u ≠ 0 → p (update u l s) ≠ 0 → (Q u ↔ Q (update u l s))) (n : p u ≠ 0) (n' : p u' ≠ 0) :
    Q u ↔ Q u' := by
  suffices H : ∀ u, p u ≠ 0 → ∀ᶠ z in residual _, (Q u ↔ Q z) by
    obtain ⟨z, a, b⟩ := (dense_of_mem_residual ((H u n).and (H u' n'))).nonempty; rw [a, b]
  intro u n
  have a (s : Finset Λ) : MultiAffine fun z => p (s.piecewise z u) := of fun z l => by
    by_cases m : l ∈ s
    · simpa only [s.update_piecewise_of_mem _ _ m] using h.line (s.piecewise z u) l
    · exact ⟨p (s.piecewise z u), 0, fun t => by rw [smul_zero, add_zero]; congr 1; ext; grind [Finset.piecewise]⟩
  filter_upwards [eventually_all.2 fun s => (a s).eventually_ne (u := u) (by simpa [Finset.piecewise_same])] with z H
  have H (x : Λ → ℝ) (e : ∀ k, x k = u k ∨ x k = z k) : p x ≠ 0 := by convert H {l | x l = z l}; ext; grind [Finset.piecewise]
  refine path_induction (Q := fun z => Q u ↔ Q z) u z .rfl fun x l a b e => e.trans ?_
  obtain o | o := le_total (x l) (z l)
  · exact k _ _ _ o (H _ a) (H _ b)
  · simpa using (k (update x l (z l)) l (x l) (by simpa) (H _ b) (by simpa using H _ a)).symm

theorem exists_grid (n : p u ≠ 0) (h' : MultiAffine q) (n' : q u' ≠ 0) :
    ∃ D : Λ → Set ℝ, (∀ l, Dense (D l)) ∧ (∀ l, (D l).Countable) ∧ ∀ u, (∀ l, u l ∈ D l) → p u ≠ 0 ∧ q u ≠ 0 := by
  obtain ⟨z, k⟩ := (dense_of_mem_residual (eventually_countable_forall.2 fun q : Λ → ℚ =>
    ((h.translate (q ·)).eventually_ne (u := u - fun l => (q l : ℝ)) (by simpa)).and
      ((h'.translate (q ·)).eventually_ne (u := u' - fun l => (q l : ℝ)) (by simpa)))).nonempty
  refine ⟨fun l => Set.range fun q : ℚ => z l + q, fun l => (add_left_surjective (z l)).denseRange.comp Rat.denseRange_cast (by fun_prop),
    fun _ => Set.countable_range _, fun u m => ?_⟩
  choose q e using m
  exact funext e ▸ k q

end MultiAffine

namespace Table
variable {T T' : Table Λ} {L : Set Λ} {l : Λ} {s : ℝ}

theorem Only.update (o : T.Only L) (m : l ∉ L) (u s) : T.p (update u l s) = T.p u ∧ T.deg (update u l s) = T.deg u := o (by grind)

@[simps] def mul (o : T.Only L) (o' : T'.Only Lᶜ) : Table Λ where
  p u := T.p u * T'.p u
  deg u := T.deg u + T'.deg u
  affine u l s := by
    by_cases m : l ∈ L
    · simp only [o'.update (not_not.2 m), T.affine u l s, smul_eq_mul]; ring
    · simp only [o.update m, T'.affine u l s, smul_eq_mul]; ring
  sign u := by rw [zpow_add₀ (by simp)]; linarith [mul_nonneg (T.sign u) (T'.sign u)]
  same {u l s} := by
    rw [mul_mul_mul_comm]
    by_cases m : l ∈ L
    · simp only [o'.update (not_not.2 m)]; intro h; rw [T.same (pos_of_mul_pos_left h (mul_self_nonneg _))]
    · simp only [o.update m]; intro h; rw [T'.same (pos_of_mul_pos_right h (mul_self_nonneg _))]
  falls {u l s} e := by
    rw [mul_mul_mul_comm]
    by_cases m : l ∈ L
    · simp only [o'.update (not_not.2 m)]; intro h; rw [T.falls e (neg_of_mul_neg_left h (mul_self_nonneg _))]; ring
    · simp only [o.update m]; intro h; rw [T'.falls e (neg_of_mul_neg_right h (mul_self_nonneg _))]; ring

variable {α : Type} {𝓕 : Filter α} {U : α → Table Λ} {p : (Λ → ℝ) → ℝ}

theorem eventually_step (t : ∀ u, Tendsto (fun a => (U a).p u) 𝓕 (𝓝 (p u))) (e : u l ≤ s) (n : p u ≠ 0) (n' : p (update u l s) ≠ 0) :
    ∀ᶠ a in 𝓕, (U a).deg (update u l s) = (U a).deg u - if p u * p (update u l s) < 0 then 1 else 0 := by
  obtain o | o := (mul_ne_zero n n').lt_or_gt
  · filter_upwards [((t _).mul (t _)).eventually_lt_const o] with a h; simp [o, (U a).falls e h]
  · filter_upwards [((t _).mul (t _)).eventually_const_lt o] with a h; simp [o.not_gt, (U a).same h]

variable [Fintype Λ]

theorem exists_deg (h : MultiAffine p) (t : ∀ u, Tendsto (fun a => (U a).p u) 𝓕 (𝓝 (p u))) (n : p u ≠ 0) (n' : p u' ≠ 0) :
    ∃ c, ∀ᶠ a in 𝓕, (U a).deg u' = (U a).deg u + c := by
  refine (h.iff_of_coordinate_steps (Q := fun u' => ∃ c, ∀ᶠ a in 𝓕, (U a).deg u' = (U a).deg u + c) (fun x l s e n n' => ?_) n n').1 ⟨0, by simp⟩
  have := eventually_step t e n n'
  generalize (if p x * p (update x l s) < 0 then 1 else 0 : ℤ) = d at this
  exact ⟨fun ⟨c, k⟩ => ⟨c - d, by filter_upwards [k, this]; omega⟩, fun ⟨c, k⟩ => ⟨c + d, by filter_upwards [k, this]; omega⟩⟩

theorem eventually_deg (t : ∀ u, Tendsto (fun a => (U a).p u) 𝓕 (𝓝 (T.p u))) (n : T.p u ≠ 0) (n' : T.p u' ≠ 0) :
    ∀ᶠ a in 𝓕, T.deg u - T.deg u' = (U a).deg u - (U a).deg u' := by
  refine (T.affine.iff_of_coordinate_steps (Q := fun u' => ∀ᶠ a in 𝓕, T.deg u - T.deg u' = (U a).deg u - (U a).deg u') (fun x l s e n n' => eventually_congr ?_) n n').1 (by simp)
  filter_upwards [eventually_step t e n n', eventually_step (U := fun _ => T) (fun _ => tendsto_const_nhds) e n n']; omega

theorem deg_sub_eq (e : T.p = T'.p) (h : T.p u ≠ 0) (h' : T.p u' ≠ 0) : T.deg u - T.deg u' = T'.deg u - T'.deg u' :=
  (eventually_deg (U := fun _ : Unit => T') (𝓕 := ⊤) (by simp [e]) h h').exists.choose_spec

end Table
end SteinbergForms.Descent
