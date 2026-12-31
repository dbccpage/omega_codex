import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Hulls Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {X P Q : Sys Ω} {v x y γ ε δ ρ Λ : ℝ}

theorem hull_le_of_spanned {k F : SubField Ω} (h : Sys.Spanned k ρ ε δ P Q) (p : P.Over k F) (q : Q.Over k F) (x : X.Over k F) (r : 0 ≤ ρ) (l : 0 ≤ Λ) :
    (P * Q * X).hull k (ρ * Λ) ≤ ρ * ((P * X).hull k Λ + ε * Λ) + δ * (X.size / X.rank) := by
  obtain ⟨N, A, rfl⟩ := P.exists_rep
  obtain ⟨S, s, n, a⟩ := Sys.exists_sites N A
  obtain ⟨M, B, S', s', d, m, b, rfl⟩ := X.exists_off s
  obtain ⟨kn, -, p⟩ := Sys.over_sys.1 p
  obtain ⟨km, -, x⟩ := Sys.over_sys.1 x
  obtain ⟨_, sub, min, -⟩ := Sys.exists_minimiser (X := sys (N ⊓ M) (A ⊔ B)) (Sys.source_mem_sys.2 (k.inf kn km)) l
  obtain ⟨K, kk, le, rfl⟩ := Sys.isSub_sys_iff.1 sub
  obtain ⟨R, c, o, -⟩ := Sys.exists_sites K K
  obtain ⟨N', A', T, -, d', n', a', rfl⟩ := Q.exists_off ((s.union s').union c)
  obtain ⟨-, -, q⟩ := Sys.over_sys.1 q
  obtain ⟨U, J, ku, kj, lu, -, u, j, ru, share, span⟩ := h S T _ N A N' A' ((s.union s').union c) (by sites) d' n a n' a' rfl rfl
  have h₁ := rankModulo_le_of_spanned (R := S ∪ S' ∪ R) (W := M) (N := N) (N' := N') (J := K) (K := J) (by sites) (by sites) (by sites) u (by sites) (by sites)
  have h₂ := excess_inf_sup_of_on_compl₂ (S := S ∪ S' ∪ R) (N := K) (A := A ⊔ B) (A' := A') (by sites) (by sites) u (by sites)
  have h₃ := excess_inf_sup_of_on_compl₂ (N' := J) (A' := A ⊔ A') m b (by sites) (by sites)
  have h₄ := (le_add_of_nonneg_right (exc_nonneg ..)).trans (excess_submodular₄ (K ⊓ U) (A ⊔ A' ⊔ B) (M ⊓ J) (A ⊔ A' ⊔ B))
  have h₅ := rawHull_le (N := M ⊓ N ⊓ N') (A := A ⊔ A' ⊔ B) (mul_nonneg r l) (k.sup (k.inf kk ku) (k.inf km kj))
  rw [sup_right_comm] at h₂
  rw [sup_comm] at h₃
  rw [sup_idem, h₂, h₃] at h₄
  have h₆ : exc U A' ≤ exc N' A' := by gcongr
  rw [Sys.raw_sys_eq_unnormalisedHull, Sys.size_sys, Sys.size_sys, Sys.rank_sys, ← show exc (M ⊓ N) K = rk (N ⊓ M) - rk K by rw [inf_comm, exc, sup_eq_left.2 le]] at min
  rw [sys_mul_of_disjoint d n a m b, sys_mul n a (N' := N') (by sites) (by sites), sys_mul (S := S ∪ T) (N' := M) (by sites) (by sites) (by sites) (by sites),
    Sys.hull_sys, Sys.hull_sys, min, excess_inf_sup_of_on_compl₂ (S := S ∪ T) (N := N ⊓ N') (by sites) (by sites) (by sites) (by sites), excess_inf_sup_of_on_compl₂ n a (by sites) (by sites),
    excess_inf_sup_of_on_compl₂ n a (by sites) (by sites), Sys.size_sys, Sys.rank_sys, div_le_iff₀ (by positivity), inf_comm _ M, ← inf_assoc]
  have := exc_nonneg (M ⊓ N) K
  have := exc_nonneg K (A ⊔ B)
  have := rk_nonneg M
  grw [h₅, h₁, h₄, h₆, ru, share, span]
  exact le_of_eq (by field)

theorem hull_add_le (o : X.Over V.const V.field) (x0 : 0 < x) (y0 : 0 < y) (l : 0 ≤ Λ) :
    V.hull X (fun _ => x + y) Λ ≤ (1 + y / x) ^ 2 * V.hull X (fun _ => x) Λ := by
  have := V.pads_neBot x0
  have := V.pads_neBot y0
  refine Degree.le_of_small (fun ε => (1 + y / x) ^ 2 * (V.hull X (fun _ => x) Λ + ε * Λ) + ε * (X.size / X.rank)) fun ε e => ?_
  refine le_of_tendsto_of_tendsto (tendsto_hull_mul V o x0 y0 l) ((((V.tendsto_pads x o l).add_const _).const_mul _).add_const _) ?_
  filter_upwards [V.pads_spanned x0 y0 e, V.pads_over x] with p h ⟨op, p0⟩
  refine le_of_tendsto (V.tendsto_pads y (op.mul o) l) ?_
  filter_upwards [h, V.pads_over y] with q h ⟨oq, q0⟩
  rw [div_le_iff₀ q0, mul_left_comm, ← mul_assoc]
  refine (Sys.hull_mono (by positivity) ?_).trans ((hull_le_of_spanned h op oq o (by positivity) (mul_nonneg l p0.le)).trans_eq (by field))
  exact (le_mul_of_one_le_left (a := (1 + y / x) ^ 2) (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))).trans_eq (by field)

omit [Complete Ω] in
theorem box_of_terms {W : ℕ → Sys Ω} {a} (b : ∀ n : ℕ, ∃ B, Height.IsBox V.height B a (1 / (n + 1)) (1 / (n + 1)) ∧ ∏ i, B i = W n) : V.family.Box W a :=
  fun ε e => (small e).mono fun n l => (b n).imp fun _ h => ⟨by simpa using! h.1.mono l l, h.2⟩

theorem isPad_mul {T W : ℕ → Sys Ω} {κ} (t : V.family.IsPad T κ fun _ => y) (w : V.family.Box W fun _ => v) (ab : V.family.Absorbed (T * W) κ)
    (h : ∀ Λ ≥ 0, V.family.hullIn (T * W) κ Λ = V.family.hullAt W (fun _ => y) Λ) : V.family.IsPad (T * W) κ fun _ => y + v :=
  ⟨fun i => add_pos_of_pos_of_nonneg (t.pos i) (w.even.nonneg i), t.unit_pos, t.box.mul w,
    by simpa using (h _ (sq_nonneg (y + v))).trans (w.hullAt_eq (t.pos 0) (sq_nonneg _)), ab⟩

theorem exists_covers (v : ℝ) (y0 : 0 < y) (e : 0 < ε) : ∃ η > 0, ∀ B B', Height.IsBox V.height B (fun _ => v) η η → Height.IsBox V.height B' (fun _ => v) η η →
    ∀ᶠ p in V.pads y, Sys.Covers V.const ε (p.1 * ∏ i, B i) (∏ i, B' i) := by
  by_contra! h
  choose B B' b b' h using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have w := box_of_terms V fun n => ⟨_, b n, rfl⟩
  have w' := box_of_terms V fun n => ⟨_, b' n, rfl⟩
  obtain ⟨Y, o, emb⟩ := w'.exists_embeds fun _ => lt_add_of_pos_left v y0
  obtain ⟨n, c⟩ := (V.family.eventually_pads (X := ![fun n => ∏ i, B n i, (fun n => ∏ i, B n i) * Y])
    (P := fun n p => Sys.Covers V.const ε (p.1 * ∏ i, B n i) (∏ i, B' n i)) (Fin.forall_fin_two.2 ⟨w.even.over, w.even.over.mul o⟩) y0 fun T κ t ab eq => by
      have p := isPad_mul V t w (ab 0) (eq 0)
      filter_upwards [emb _ κ p (mul_assoc T _ Y ▸ ab 1) _ (half_pos e), p.box.even.over, w'.even.over] with n h a b
      exact (h.covers V.rich b a).mono (by linarith)).exists
  exact h n (by simpa using c)

theorem exists_hull_add (v0 : 0 < v) (y0 : 0 < y) (g : 0 < γ) : ∃ η > 0, ∀ {B X Λ}, Height.IsBox V.height B (fun _ => v) η η → Sys.Over X V.const V.field → 0 ≤ Λ →
    |V.hull ((∏ i, B i) * X) (fun _ => y) Λ - V.hull X (fun _ => v + y) Λ| ≤ γ * Λ := by
  obtain ⟨x, x0, lt⟩ := Degree.exists_small (fun x => (1 + x / y) ^ 2 - 1 + x) (b := γ) (by simpa)
  obtain ⟨η, e, c⟩ := exists_covers V v x0 x0
  refine ⟨η, e, fun {B X Λ} b o l => ?_⟩
  have := V.pads_neBot x0
  have := V.pads_neBot v0
  have key {B B'} (b : Height.IsBox V.height B (fun _ => v) η η) (b' : Height.IsBox V.height B' (fun _ => v) η η) :
      V.hull ((∏ i, B' i) * X) (fun _ => y) Λ - V.hull ((∏ i, B i) * X) (fun _ => y) Λ ≤ γ * Λ := by
    have w := (Sys.Over.prod (s := .univ) fun i _ => b.over i).mul o
    have h : V.hull ((∏ i, B' i) * X) (fun _ => y) Λ ≤ _ := ge_of_tendsto ((tendsto_hull_mul V w x0 y0 l).add_const (x * Λ)) <| by
      filter_upwards [c B B' b b', V.pads_over x] with p c q
      exact hull_le_of_covers V (mul_assoc p.1 _ X ▸ c.mul_right o) (q.1.mul w) ((Sys.Over.prod fun i _ => b'.over i).mul o) y0 l
    rw [add_comm x] at h
    linear_combination h + hull_add_le V w y0 x0 l + Λ * lt.le + (2 * (x / y) + (x / y) ^ 2) * (hull_mem V w y0 l).2
  exact le_of_tendsto ((tendsto_hull_mul V o v0 y0 l).const_sub _).abs ((V.pads_isPad ∅ v e).mono fun p ⟨⟨B', b', q⟩, _, _⟩ => q ▸ abs_sub_le_iff.2 ⟨key b' b, key b b'⟩)

end RankTwoForms.Descent.Image
