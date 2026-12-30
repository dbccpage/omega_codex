import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Hulls
variable {K : Lin} [Tensor K] {P : Type} {X Y Z L V V' : Samp K P} {w : Weight P} {n : ℕ} {e : P → ℝ} {t t' η s x r v v' c ε Λ Λ' : ℝ}

theorem IsSub.cost_hull_le_of_isSub₂ (h : L.IsSub X) (w : Weight P) (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ X.size - L.size + Λ * w L.rank := by
  linarith [h.hull_le_add w l, L.hull_le_mul w Λ]

theorem le_hull_of_forall_isSub_for_cost (h : ∀ L : Samp K P, L.IsSub X → c ≤ X.size - L.size + Λ * w L.rank) (l : 0 ≤ Λ := by positivity) : c ≤ X.hull w Λ := by
  induction X using ind with | _ N A =>
  rw [hull_sampled _ _ _ l]; exact w.le_hull_of_le fun J j => by simpa [excess_of_ge₂ j] using h _ (isSub_sampled_of_le j)

theorem Step.corank (h : Step V e X Y) (i : L.IsSub X) : ∃ L₁ L₂ : Samp K P, L₁.IsSub Y ∧ L₂.IsSub (X * V) ∧ (∀ z, L₁.rank z ≤ V.size * L.rank z) ∧
    (∀ z, L₂.rank z ≤ L.rank z * V.rank z + e z) ∧ Y.size - L₁.size + (X.size * V.size - L₂.size) = V.size * (X.size - L.size) := by
  obtain ⟨J, N, A, _, i, rfl, rfl⟩ := i
  obtain ⟨S, s, n, j, a⟩ := exists_common_sites₂ N J A
  obtain ⟨M, B, U, u, d, m, b, -, rfl⟩ := V.exists_off s
  have := HasLim.of_on u b
  replace m := On.compl m d; replace b z := On.compl (b z) d
  obtain ⟨C, l, -, k, rfl⟩ := h.exists_off n a m b Set.countable_empty (by simp) (by simp) (by simp) (by simp)
  rw [sampledSystem_mul n a m b]
  refine ⟨_, _, isSub_sampled_of_le (inf_le_right (a := J ⊓ M)), isSub_sampled_of_le (sup_le (inf_le_inf_right M i) l), fun z => ?_, fun z => ?_, ?_⟩ <;>
    simp only [rank_sampledSystem, size_sampled]
  · grw [inf_le_left (b := C)]; simpa [mul_comm] using (excess_inf_sup_of_on_compl₂ j (a z) m (Class.bot _)).le
  · grw [excess_sup_le₂, k z, excess_inf_sup_of_on_compl₂ j (a z) m (b z)]
  · linarith [rk_sup_add_inf (J ⊓ M) C, (On.indep_compl j m).rk_inf]

theorem Cuts.corank (h : Cuts V n e X Y) (p : 0 < V.size) (i : L.IsSub X) : ∃ L' : Samp K P, L'.IsSub Y ∧ (∀ z, L'.rank z ≤ V.size ^ n * L.rank z) ∧
    ∀ (w : Weight P), ∀ Λ ≥ 0, V.size * (Y.size - L'.size) + n * (Y * V).hull w Λ ≤
      V.size ^ n * (V.size * (X.size - L.size) + n * Λ * w (L * V).rank) + V.size * Λ * w e := by
  induction h with
  | zero j d q =>
    obtain ⟨C, N, A, _, j, rfl, rfl⟩ := j
    obtain ⟨J, le, rfl⟩ := isSub_iff.1 i
    refine ⟨_, isSub_sampled_of_le (inf_le_right (a := J)), fun z => by simpa using excess_mono₃ inf_le_left le_rfl, fun w Λ l => ?_⟩
    simp only [size_sampled]; push_cast
    linear_combination V.size * (rk_mono (sup_le le j) - rk_sup_add_inf J C + Λ * w.nonneg q d)
  | @succ n e₁ e₂ e X Y Z h s d le ih =>
    obtain ⟨L', i', r', k⟩ := ih i
    obtain ⟨L₁, L₂, i₁, i₂, r₁, r₂, sum⟩ := s.corank i'
    refine ⟨L₁, i₁, fun z => by linear_combination r₁ z + V.size * r' z, fun w Λ l => ?_⟩
    have := h.bdd; have := s.bdd
    have a := w.mono le
    have b := w.mono (f := L₂.rank) (g := fun z => V.size ^ n * (L * V).rank z + e₂ z) fun z => by
      have := V.rank_nonneg z; rw [rank_mul]; linear_combination r₂ z + V.rank z * r' z
    have c := i₂.cost_hull_le_of_isSub₂ w l
    simp only [w.map_add, w.const_mul, size_mul] at a b c; push_cast
    linear_combination V.size * (k w Λ l + sum + c + Λ * (a + b)) + (n + 1) * ((s.isPart p).mul_right V).hull_le w l

theorem CutsTo.corank (h : X.CutsTo w V t η Y s) (i : L.IsSub X) (t0 : 0 ≤ t := by positivity) :
    ∃ L' : Samp K P, L'.IsSub Y ∧ (∀ z, L'.rank z ≤ s * L.rank z) ∧
      ∀ Λ ≥ 0, Y.size - L'.size + t * (Y * V).hull w Λ ≤ s * (X.size - L.size + t * Λ * (w (L * V).rank + η)) := by
  obtain ⟨p, o, Q, n, e, q, a, c, rfl, time, k⟩ := h
  obtain ⟨L', i, r, b⟩ := c.corank p (i.mul_right Q)
  refine ⟨L', i, fun z => (r z).trans_eq (by rw [rank_mul, q z]; ring), fun Λ l => ?_⟩
  rw [mul_right_comm L, rank_mul' _ Q] at b
  have b₀ := b w 0 le_rfl; have b₁ := b w Λ l
  simp only [q _, w.mul_const, size_mul, hull_zero] at b₀ b₁
  refine le_of_mul_le_mul_left ?_ p
  obtain d | d := le_total ((Y * V).hull w Λ) (Q.size * V.size ^ n * Λ * (w (L * V).rank + η))
  · linear_combination b₀ + t * V.size * d
  · linear_combination b₁ + Λ * k + mul_le_mul_of_nonneg_right time (sub_nonneg.2 d)

theorem CutsTo.newton (h : X.CutsTo w V t η Y s) (k : V.RankLE w v) (Λ Λ' : ℝ) (l : 0 ≤ Λ := by positivity) (l' : 0 ≤ Λ' := by positivity)
    (t0 : 0 ≤ t := by positivity) (v0 : 0 ≤ v := by positivity) :
    Y.hull w Λ + t * (Y * V).hull w Λ' ≤ s * (X.hull w (Λ + t * v * Λ') + t * Λ' * η) := by
  have p := h.pos
  rw [← div_le_iff₀' p, ← sub_le_iff_le_add]
  refine le_hull_of_forall_isSub_for_cost fun L i => ?_
  obtain ⟨L', i, r, b⟩ := h.corank i
  have a := w.mono r
  rw [w.const_mul] at a; rw [rank_mul'] at b
  rw [sub_le_iff_le_add, div_le_iff₀' p]
  linear_combination b Λ' l' + i.cost_hull_le_of_isSub₂ w l + Λ * a + s * t * Λ' * k.mean_mul_le L.rank_nonneg

variable [Complete K] [IsRich K]

theorem HasCut.newton (h : X.HasCut w V t x ε) (k : V.RankLE w v) (z : Z.RankLE w r) (Λ Λ' : ℝ) (l : 0 ≤ Λ := by positivity)
    (l' : 0 ≤ Λ' := by positivity) (t0 : 0 ≤ t := by positivity) (v0 : 0 ≤ v := by positivity) (r0 : 0 ≤ r := by positivity) :
    x * (Z.hull w Λ + t * (Z * V).hull w Λ') ≤ (X * Z).hull w (Λ + t * v * Λ') + ε * x * r * w.mass * (Λ + 2 * t * v * Λ') := by
  have ⟨_, _, _, _⟩ := h.generates
  obtain ⟨-, Y, s, c, g⟩ := h
  have p := c.pos
  have a := (c.mul_right z).newton k Λ Λ'
  rw [mul_assoc Y] at a
  refine le_of_mul_le_mul_left ?_ p
  linear_combination a + g.mul_hull_le z l + t * g.mul_hull_le (z.mul k) l' + s * t * Λ' * ε * x * r * k.mean_le

theorem HasDoubleCut.newton (h : X.HasDoubleCut w V V' t t' x ε) (k : V.RankLE w v) (k' : V'.RankLE w v') (z : Z.RankLE w r) (Λ : ℝ)
    (l : 0 ≤ Λ := by positivity) (t0 : 0 ≤ t := by positivity) (t0' : 0 ≤ t' := by positivity) (v0 : 0 ≤ v := by positivity)
    (v0' : 0 ≤ v' := by positivity) (r0 : 0 ≤ r := by positivity) :
    x * t * t' * (Z * V * V').hull w Λ ≤ (X * Z).hull w (t * v * (t' * v' * Λ)) + 3 * ε * x * r * w.mass * (t * v * (t' * v' * Λ)) := by
  have ⟨_, _, _, _⟩ := h.left.generates
  obtain ⟨-, Y, s, c, g⟩ := h
  have p := c.pos
  have a := (c.mul_right z).newton k 0 (t' * v' * Λ)
  have b := g.newton k' (z.mul k) 0 Λ
  simp only [hull_zero, zero_add, mul_assoc Y] at a b
  refine le_of_mul_le_mul_left ?_ p
  linear_combination a + t * b + s * t * (t' * v' * Λ) * ε * x * r * k.mean_le

end RankTwoForms.Samp
