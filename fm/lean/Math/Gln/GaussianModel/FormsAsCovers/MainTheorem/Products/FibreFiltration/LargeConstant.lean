import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.LocalStability

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι P' ι' : Type} [Divisors P] [Divisors P'] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {U : Setup F}
  {X' : Summit.Model P' d} {H' : (convex P').Convex} {F' : Frame ι' X' H'} {U' : Setup F'} {q : ℕ} {Λ ε : ℝ} {n : ℚ≥0 → ℕ}

variable (d) in
def breadth (n : ℕ) : ℕ := 2 * (half d + 2 * (Rough.eventually_isNear d n).exists.choose + 1) + n

theorem wide_of_span {w n} (h : F.span w = n) (l : breadth d n < q) : 2 * F.centre w + F.span w < q := by subst h; exact l

theorem Scale.congr (sc : Scale U q Λ) (r : F'.r₁ = F.r₁) (v : U'.w = grid q 1 0 1) (C : U'.C = U.C) (D : U'.D = U.D) (A : U'.A = U.A) : Scale U' q Λ := by
  have span : F'.span (grid q 1 0 1) = F.span (grid q 1 0 1) := by rw [F.span_flat, F'.span_flat, r]
  have margin : F'.margin (grid q 1 0 1) = F.margin (grid q 1 0 1) := congrArg (fun n => (Rough.eventually_isNear d n).exists.choose) span
  have centre : F'.centre (grid q 1 0 1) = F.centre (grid q 1 0 1) := by simp only [Frame.centre, margin]
  have rule : F'.ruleCostThreshold (grid q 1 0 1) = F.ruleCostThreshold (grid q 1 0 1) :=
    congrArg (fun n : ℕ => (((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose_spec.1 (n + 1)).exists.choose) centre
  have cost : F'.cost (grid q 1 0 1) = F.cost (grid q 1 0 1) := by simp only [Frame.cost, Frame.ruleNearThresholdCost, Frame.nearCostConst₂, Frame.irregularityLipschitzConstantCost, span, margin, centre, rule]
  have box : F'.box (grid q 1 0 1) = F.box (grid q 1 0 1) := by simp only [Frame.box, centre]
  have wide : F'.wideBox (grid q 1 0 1) = F.wideBox (grid q 1 0 1) := by simp only [Frame.wideBox, centre, span]
  have axis j : (F'.axis j).i = (F.axis j).i := by fin_cases j <;> rfl
  have w := sc.window
  have flaw : U'.flawCostConstant = U.flawCostConstant := by simp only [Setup.flawCostConstant, v, w, box, axis, r, C, D]
  have shift : U'.C₀ = U.C₀ := by simp only [Setup.C₀, Setup.rowCost, flaw, v, w, wide, cost, C, A]
  refine ⟨v, ?_, sc.dim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [v, centre, span, C, D, A, r, box, wide, cost, flaw, shift]
  exacts [sc.wide, sc.reg, sc.fault, w ▸ sc.box, w ▸ sc.wideBox, w ▸ sc.cost, w ▸ sc.norm, sc.flaw, sc.shift]

structure IsLarge (U : Setup F) (q : ℕ) (n : ℚ≥0 → ℕ) (Λ : ℝ) : Prop where
  scale : Scale U q Λ
  trim : trimmingCostConstant (U.C 1) ≤ Λ
  embeds : ∀ a ≤ q, 2 * n (a / q) + 2 ≤ Λ

theorem IsLarge.one_le (h : IsLarge U q n Λ) : 1 ≤ Λ ^ 30 := one_le_pow₀ (by linarith [h.scale.big])

theorem IsLarge.small (h : IsLarge U q n Λ) (p : 0 < ε) (l : Λ ^ 30 * ε ≤ 1) : ε ≤ 1 ∧ U.C₀ * ε ≤ (3 * (d + 1) : ℝ)⁻¹ ∧ U.C₀ * ε ≤ 1 ∧ U.C₁ * ε ≤ 1 / 2 := by
  have big := h.scale.big; have c := mul_pos U.C₀_pos p; have z := mul_nonneg d.cast_nonneg c.le
  have := (mul_le_mul_of_nonneg_right ((mul_le_mul h.scale.dim h.scale.shift U.C₀_pos.le (by linarith)).trans
    ((sq Λ).ge.trans (pow_le_pow_right₀ (by linarith) (by simp : 2 ≤ 30)))) p.le).trans l
  exact ⟨(le_mul_of_one_le_left p.le h.one_le).trans l, by rw [← one_div, le_div_iff₀ (by positivity)]; linarith only [this, c, z], by linarith only [this, c, z],
    by rw [Setup.C₁]; linarith only [this, c, z]⟩

variable (d) in
theorem exists_isLarge (r q C D A n) (wide : breadth d (r + 5) < q) : ∃ Λ ≥ 1, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H}
    (U : Setup F), F.r₁ = r → U.w = grid q 1 0 1 → U.C = C → U.D = D → U.A = A → IsLarge U q n Λ := by
  by_contra! h
  obtain ⟨_, _, _, _, _, F, U, rfl, w, rfl, rfl, rfl, -⟩ := h 1 le_rfl
  obtain ⟨Λ, sc, trim, all⟩ := ((eventually_scale w (wide_of_span F.span_flat wide)).and ((eventually_ge_atTop (trimmingCostConstant (U.C 1))).and
    ((eventually_all_finset (Iic q)).2 fun a _ => eventually_ge_atTop (2 * n (a / q) + 2 : ℝ)))).exists
  obtain ⟨_, _, _, _, _, _, _, r, w, C, D, A, h⟩ := h Λ (by linarith [sc.big])
  exact h ⟨sc.congr r w C D A, C ▸ trim, fun a l => all a (mem_Iic.2 l)⟩

end FormsAsCovers.Summit.Products.Steps
