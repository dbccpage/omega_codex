import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
variable {K : Lin} [Tensor K] {P : Type} {X Y Z X' V V' Q : Samp K P} {w : Weight P} {n : ℕ} {e : P → ℝ} {q t t' x ε η : ℝ}

theorem IsSub.exists_avoiding {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] {F : Set Site} (h : Y.IsSub (sampledSystem₂ N A)) (f : F.Countable)
    (n : On Fᶜ N) (a : ∀ z, On Fᶜ (A z)) : ∃ C ≤ N, On Fᶜ C ∧ sampledSystem₂ C A = Y := by
  obtain ⟨J, l, rfl⟩ := isSub_iff.1 h
  obtain ⟨C, l, o, -, e⟩ := (step_sampled_excess_sup (B := fun _ => ⊥) n a (Class.top _) (fun _ => Class.bot _) (le_inf l le_top)).exists_off n a (Class.top _)
    (fun _ => Class.bot _) f n a (Class.top _) fun _ => Class.bot _
  exact ⟨C, l.trans inf_le_left, o, e⟩

def CancelsFactor (q : ℝ) (X X' : Samp K P) : Prop := ∃ (S : Set Site) (E N A : _) (c : Cancel S ⊥ E) (_ : HasLim A), rk E = q ∧ N ≤ E ∧
  On c.newᶜ N ∧ (∀ z, On (S ∪ c.new)ᶜ (A z)) ∧ S.Countable ∧ sampledSystem₂ N A = X ∧ sampledSystem₂ (c.down N) A = X'

theorem CancelsFactor.rank_eq (h : CancelsFactor q X X') (z) : X'.rank z = X.rank z / q := by
  obtain ⟨S, E, N, A, c, _, rfl, l, n, a, -, rfl, rfl⟩ := h
  simp [c.excess_down_left_eq_div n (a z), l]

theorem IsSpectator.unscales [Complete K] [IsRich K] (h : Q.IsSpectator) (p : 0 < Q.size) (X : Samp K P) : CancelsFactor Q.size (X * Q) X := by
  obtain ⟨N, A, T, t, -, n, a, -, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨E, o, rfl⟩ := h.exists_off t
  obtain ⟨S, i, s, e⟩ := On.exists_countable o
  have := HasLim.of_on t a
  obtain ⟨c, d⟩ := exists_cancel (E' := ⊥) (E := E) (bot_lt_iff_ne_bot.2 (by rintro rfl; simp at p)) s (Class.bot _) e t
  refine ⟨S, E, E ⊓ N, A, c, this, by simp, inf_le_left, by sites, fun z => by sites [a z], s, ?_, ?_⟩
  · rw [sampledSystem_mul n a o fun _ => Class.bot _, inf_comm]; simp
  · rw [c.down_inf_off (by sites) (by simp), show c.down E = ⊤ by simpa using c.down_source (κ := Unit), top_inf_eq]

theorem Cuts.unscales (h : Cuts V n e X Y) (u : CancelsFactor q X X') : ∃ Y', Cuts V n (fun z => e z / q) X' Y' ∧ CancelsFactor q Y Y' := by
  have q0 : 0 ≤ q := by obtain ⟨S, E, N, A, c, _, rfl, -⟩ := u; exact rk_nonneg _
  induction h with
  | zero j d p =>
    obtain ⟨S, E, N, A, c, _, r, l, n, a, s, rfl, rfl⟩ := u
    obtain ⟨C, i, o, rfl⟩ := j.exists_avoiding c.countable n fun z => by sites [a z]
    exact ⟨_, .zero (isSub_sampled_of_le (c.down_mono i)) (by fun_prop) fun z => div_nonneg (p z) q0, S, E, C, A, c, ‹_›, r, i.trans l, o, a, s, rfl, rfl⟩
  | @succ n e₁ e₂ e X Y Z h step d le ih =>
    obtain ⟨Y', k, S, E, N, A, c, _, r, l, n, a, s, rfl, rfl⟩ := ih u
    obtain ⟨T, t, n', a'⟩ := exists_common_sites N A
    obtain ⟨M, B, U, u, dj, m, b, -, rfl⟩ := V.exists_off ((s.union c.countable).union t)
    have := HasLim.of_on u b; have := step.bdd
    obtain ⟨C, i, o, small, rfl⟩ := step.exists_off n' a' (by sites) (fun z => by sites [b z]) c.countable n (fun z => by sites [a z]) (by sites)
      fun z => by sites [b z]
    have j : C ≤ E := (i.trans inf_le_left).trans l
    refine ⟨_, .succ (e₂ := fun z => e₂ z / q) k ((step_sampled_excess_sup (c.on_down n') (fun z => On.inr (a' z)) (On.compl m dj) (fun z => On.compl (b z) dj)
      ?_).mono fun z => ?_) (by fun_prop) fun z => ?_, S, E, C, A, c, ‹_›, r, j, o, a, s, rfl, rfl⟩
    · rw [← c.down_inf_off (by sites) (by simp)]; exact c.down_mono i
    · rw [c.excess_down_left_eq_div o (by sites [a z, b z])]; simpa [j, r] using div_le_div_of_nonneg_right (small z) q0
    · linear_combination q⁻¹ * le z

def BareCut (X : Samp K P) (w : Weight P) (V : Samp K P) (t η : ℝ) (Y : Samp K P) : Prop := ∃ n e, Cuts V n e X Y ∧ t ≤ n ∧ w e ≤ n * η

theorem HasDoubleCut.bare [Complete K] [IsRich K] (h : X.HasDoubleCut w V V' t t' x ε) (v : V.size = 1) (v' : V'.size = 1) :
    ∃ Y Z, X.BareCut w V t (ε * x * w V.rank) Y ∧ Y.BareCut w V' t' (ε * x * w V'.rank) Z ∧ (1 - ε) * x * w.mass ≤ w Z.rank := by
  obtain ⟨-, Y, _, ⟨-, -, Q, n, e, q, p, c, rfl, time, small⟩, -, Z, _, ⟨-, -, Q', n', e', q', p', c', rfl, time', small'⟩, g⟩ := h
  have g := g.le_mean
  simp only [v, v', one_pow, mul_one, one_mul] at time time' small small' g
  have c := c.mul_right Q'
  rw [mul_assoc] at c
  obtain ⟨Y', c, u⟩ := c.unscales ((q.mul q').unscales (by rw [size_mul]; positivity) X)
  obtain ⟨Z', c', u⟩ := c'.unscales u
  refine ⟨Y', Z', ⟨_, _, c, time, ?_⟩, ⟨_, _, c', time', ?_⟩, ?_⟩
  · simp only [q' _, w.div_const, w.mul_const, size_mul]; rw [div_le_iff₀ (by positivity)]; linear_combination Q'.size * small
  · rw [w.div_const, size_mul, div_le_iff₀ (by positivity)]; linear_combination small'
  · rw [funext u.rank_eq, w.div_const, size_mul, le_div_iff₀ (by positivity)]; linear_combination g

end RankTwoForms.Samp
