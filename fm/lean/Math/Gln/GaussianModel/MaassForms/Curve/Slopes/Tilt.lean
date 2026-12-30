import Gln.GaussianModel.MaassForms.Curve.Slopes.Additivity
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {M : Marking Ω G P ι} {l : List (ℝ × Ω.Sub ι)} {X : Ω.Sub ι} {ε : ℝ}

def total (l : List (ℝ × Ω.Sub ι)) (f : Ω.Sub ι → ℝ) : ℝ := (l.map fun p => p.1 * f p.2).sum

@[simp] theorem total_nil (f : Ω.Sub ι → ℝ) : total [] f = 0 := rfl
@[simp] theorem total_cons (p f) : total (p :: l) f = p.1 * f p.2 + total l f := rfl

theorem exists_parts {κ : Type} (s : Finset κ) (R : κ → Ω.Sub ι) {a : κ → ℝ} (p : 0 ≤ a) (e : 0 < ε) : ∃ l : List (ℝ × Ω.Sub ι),
    (∀ p ∈ l, 0 < p.1 ∧ p.2 ∈ Set.range R) ∧ (l.map (·.1 ^ 2)).sum ≤ ε ∧ ∀ f, total l f = ∑ k ∈ s, a k * f (R k) := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨[], nofun, e.le, by simp⟩
  | cons k s _ h =>
    obtain z | z : 0 = a k ∨ 0 < a k := (p k).eq_or_lt
    · simpa only [Finset.sum_cons, ← z, zero_mul, zero_add] using h e
    obtain ⟨l, m, b, t⟩ := h (half_pos e)
    obtain ⟨n, c, q⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (a k ^ 2)).eventually_le_const (half_pos e)).and (eventually_gt_atTop 0)).exists
    refine ⟨.replicate n (a k / n, R k) ++ l, List.forall_mem_append.2 ⟨fun p i => List.eq_of_mem_replicate i ▸ ⟨by positivity, k, rfl⟩, m⟩, ?_, fun f => ?_⟩
    · refine le_of_eq_of_le ?_ ((add_le_add c b).trans (add_halves ε).le)
      simp; field_simp
    · rw [Finset.sum_cons, ← t]; simp [total]; field_simp

variable (v) in
def IsTilt (l : List (ℝ × Ω.Sub ι)) : Prop := ∀ p ∈ l, 0 < p.1 ∧ v.field p.2

def tilted (k : v.IsMarking M) (t : IsTilt v l) : Super (Ω.Sub ι) :=
  Super.subContinuous ⟨(v.Subbundle₃ ·), (-v.htm M ·), ⟨⊥, v.Subbundle₃.bot⟩, v.Subbundle₃.sup, v.Subbundle₃.inf, (marked k).supermodular, ⟨0, fun _ x => neg_nonpos.2 (markedHeight_nonneg k x)⟩,
      fun c => by simpa only [le_neg] using v.isClosed_setOf_markedHeight_le k (-c)⟩
    (fun X => total l (exc X)) (continuous_list_sum _ fun _ _ => by fun_prop)
    (fun _ => List.sum_nonneg (List.forall_mem_map.2 fun p m => mul_nonneg (t p m).1.le (exc_nonneg ..))) fun {X Y} x y => by
      have := List.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (Super.excess_submodular₃ X Y p.2) (t p m).1.le
      simp only [mul_add, List.sum_map_add, total] at this ⊢
      linarith [v.markedHeight_sup_add_inf_le k x y]

theorem tilted_d (k : v.IsMarking M) (t : IsTilt v l) : (tilted k t).d X = -v.htm M X - total l (exc X) := rfl

variable (v) in
def fineCellFamilyFilter : List (ℝ × Ω.Sub ι) → Marking Ω G P ι → Filter (Marking Ω G P ι)
  | [], M => pure M
  | p :: l, M => (fine v p.1).bind fun c => fineCellFamilyFilter l (M ∪ c.marks p.2)

theorem fineCellFamilyFilter_neBot (t : IsTilt v l) (M) : (fineCellFamilyFilter v l M).NeBot := by
  induction l generalizing M with
  | nil => exact pure_neBot
  | cons p l h =>
    obtain ⟨⟨a, -⟩, t⟩ := List.forall_mem_cons.1 t
    have := fine_neBot (v := v) a
    exact ⟨fun e => (eventually_bind.1 (eventually_false_iff_eq_bot.2 e)).exists.elim fun c f => (h t _).ne (eventually_false_iff_eq_bot.1 f)⟩

variable [IsRich Ω]

theorem fineCellFamilyFilter_marking (k : v.IsMarking M) (t : IsTilt v l) : ∀ᶠ N in fineCellFamilyFilter v l M, v.IsMarking N := by
  induction l generalizing M with
  | nil => exact k
  | cons p l h =>
    obtain ⟨⟨-, r⟩, t⟩ := List.forall_mem_cons.1 t
    exact eventually_bind.2 (.of_forall fun c => h (marking_union k (c.marking r)) t)

theorem fineCellFamilyFilter_on {S : Set Site} (k : ∀ m ∈ M, On S m.2) (t : ∀ p ∈ l, v.field p.2 ∧ On S p.2) : ∀ᶠ N in fineCellFamilyFilter v l M, ∀ m ∈ N, On S m.2 := by
  induction l generalizing M with
  | nil => exact k
  | cons p l h =>
    obtain ⟨⟨r, o⟩, t⟩ := List.forall_mem_cons.1 t
    exact eventually_bind.2 (.of_forall fun c => h (c.on_union r o k) t)

theorem fineCellFamilyFilter_le {f : Marking Ω G P ι → ℝ} {g : Ω.Sub ι → ℝ} (k : v.IsMarking M) (t : IsTilt v l)
    (H : ∀ p ∈ l, ∀ M, v.IsMarking M → ∀ ε > 0, ∀ᶠ c in fine v p.1, f (M ∪ c.marks p.2) - f M ≤ p.1 * g p.2 + ε) (e : 0 < ε) :
    ∀ᶠ N in fineCellFamilyFilter v l M, f N ≤ f M + total l g + ε := by
  induction l generalizing M ε with
  | nil => simpa [fineCellFamilyFilter] using e.le
  | cons p l h =>
    obtain ⟨⟨-, r⟩, t⟩ := List.forall_mem_cons.1 t
    obtain ⟨H, H'⟩ := List.forall_mem_cons.1 H
    exact eventually_bind.2 <| (H M k _ (half_pos e)).mono fun c a => (h (marking_union k (c.marking r)) t H' (half_pos e)).mono fun N b => by
      rw [total_cons]; linarith

theorem fineCellFamilyFilter_parabola {b : ℝ → ℝ} {q : ℝ} (k : v.IsMarking M) (t : IsTilt v l) (H : ∀ u w, (tilted k t).H u ≤ b w + q * (u - w) ^ 2) :
    ∀ᶠ N in fineCellFamilyFilter v l M, ∀ w, v.h0m N ⊤ w ≤ b w + (4 * q + 1) * (l.map (·.1 ^ 2)).sum := by
  induction l generalizing M b with
  | nil =>
    intro w
    have := ((tilted k t).le_H (v.bdl_stepm_of_field k v.field.top w) w).trans (H w w)
    simp [tilted_d, h0m_eq k v.field.top] at this ⊢; linarith
  | cons p l h =>
    obtain ⟨a, R⟩ := p
    obtain ⟨⟨p, r⟩, t'⟩ : (0 < a ∧ v.field R) ∧ IsTilt v l := ⟨t _ (.head _), fun p m => t p (.tail _ m)⟩
    have : ∀ᶠ c in fine v a, ∃ g : {g : Ω.Sub ι → ℝ // ∀ X Y, g X ≤ g Y + a * dist X Y}, ∀ X, v.Subbundle₃ X → a * exc X R - c.cost M R X = g.1 X := by
      filter_upwards [cost_eventually_fine_markedHeight_increment_mem_Icc k r] with c rate
      have : LipschitzOnWith _ (fun X => a * exc X R - c.cost M R X) {X | v.Subbundle₃ X} := .of_le_add_mul ⟨a, p.le⟩ fun X x Y y => by
        have : exc X R - exc Y R + (rk Y - rk (Y ⊓ X)) ≤ dist X Y := by linarith [excess_triangle₄ X Y R, dist_eq_excess_add_excess X Y, excess_eq_rank_sub_rank_inf₂ Y X]
        show _ ≤ _ + a * _
        linarith [(rate _ _ (v.Subbundle₃.inf y x) x inf_le_right).1, (rate _ _ (v.Subbundle₃.inf y x) y inf_le_left).2, mul_le_mul_of_nonneg_left this p.le]
      obtain ⟨g, lip, e⟩ := this.extend_real
      exact ⟨⟨g, lip.le_add_mul⟩, fun X x => e x⟩
    have _ : Nonempty {g : Ω.Sub ι → ℝ // ∀ X Y, g X ≤ g Y + a * dist X Y} := ⟨0, fun X Y => by simp [p]⟩
    have _ := fine_neBot (v := v) p
    obtain ⟨g, eq⟩ := this.choice
    refine eventually_bind.2 ?_
    filter_upwards [eq, (tilted k t).width_step_le_average (l := fine v a) p (pow_pos p 2) (fun c => (g c).2) fun X x =>
      .congr' (eq.mono fun _ e => e X x) (by simpa using (cost_tendsto_mul_excess_fine k r x p).const_sub (a * exc X R))] with c eq step
    refine (h (b := fun w => b w + (4 * q + 1) * a ^ 2) (marking_union k (c.marking r)) t' fun u w => Super.H_le _ fun X x => ?_).mono fun N h w => ?_
    · have := step u X x
      simp only [tilted_d, ← eq X x, total_cons, CellFamily.cost] at this ⊢
      linarith [H (u + 2 * a) w, H (u - 2 * a) w]
    · rw [List.map_cons, List.sum_cons]; linarith [h w]

variable (v ι) in
theorem tilts_are_marks (e : 0 < ε) : ∃ δ > 0, ∀ (l : List (ℝ × Ω.Sub ι)) (t : IsTilt v l), (l.map (·.1 ^ 2)).sum ≤ δ → ∀ K, IsCompact K →
    ∀ᶠ N in fineCellFamilyFilter v l ∅, ∀ w ∈ K, |v.h0m N ⊤ w - (tilted marking_empty t).H w| ≤ ε := by
  set q := rk (⊤ : Ω.Sub ι) ^ 2 / ε with hq
  have p : 0 < 4 * q + 1 := by positivity
  refine ⟨_, div_pos (half_pos e) p, fun l t small K c => ?_⟩
  set S := tilted marking_empty t
  have up := fineCellFamilyFilter_parabola (b := fun w => S.H w + ε / 2) (q := q) marking_empty t fun u w => by
    have : |u - w| * rk (⊤ : Ω.Sub ι) ≤ ε / 2 + q * |u - w| ^ 2 := by
      rw [hq]; field_simp; nlinarith [sq_nonneg (|u - w| * rk (⊤ : Ω.Sub ι) - ε), sq_nonneg (|u - w| * rk (⊤ : Ω.Sub ι))]
    rw [sq_abs] at this; linarith [S.H_le_add w u]
  have low : ∀ᶠ N in fineCellFamilyFilter v l ∅, ∀ w ∈ K, S.H w ≤ v.h0m N ⊤ w + ε := by
    refine c.induction_on (by simp) (fun _ _ s h => h.mono fun _ h w m => h w (s m))
      (fun _ _ h h' => (h.and h').mono fun _ h w => Or.rec (h.1 w) (h.2 w)) fun w _ => ?_
    have x : v.Subbundle₃ (S.best w) := S.best_mem w
    have near : ∀ᶠ u in 𝓝 w, S.H u < S.d (S.best w) + u * rk (S.best w) + ε / 2 :=
      S.continuous_H.continuousAt.eventually_lt (by fun_prop) (by linarith [S.H_eq w])
    refine ⟨_, nhdsWithin_le_nhds near, ?_⟩
    filter_upwards [fineCellFamilyFilter_marking marking_empty t, fineCellFamilyFilter_le (f := (v.htm · (S.best w))) marking_empty t
      (fun p m M k ε e => (cost_tendsto_mul_excess_fine k (t p m).2 x (t p m).1).eventually_le_const (lt_add_of_pos_right _ e)) (half_pos e)] with N n h u (i : _ < _)
    rw [tilted_d] at i; linarith [le_h0m n v.field.top x le_top u]
  filter_upwards [up, low] with N up low w m
  rw [le_div_iff₀ p] at small
  exact abs_le.2 ⟨by linarith [low w m], by linarith [up w]⟩

end Maass.Slopes
