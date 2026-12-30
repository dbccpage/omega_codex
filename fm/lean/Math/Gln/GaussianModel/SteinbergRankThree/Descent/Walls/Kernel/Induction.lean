import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Kernel.SlopeRefinement

namespace SteinbergRankThree.Descent.Walls.Kernel
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Slopes

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {C : (Fun F.k).Sub Unit} {R A N N' J : (Fun K.k).Sub Unit} {μ ε θ v w : ℝ}

variable (R A μ ε) in
structure IsNearlyBox : Prop where
  slope_pos : 0 < μ
  error_pos : 0 < ε
  const : K.S.V.const R
  subsheaf : K.S.V.Subsheaf A
  le : A ≤ R
  pos : 0 < exc R A
  bound : K.S.SlopeBound (1, 0) A R μ
  bogomolov (N J : _) : K.S.V.const N → N ≤ R → K.S.V.Subsheaf J → J ≤ N ⊓ A → exc N J ≤ 2 * exc R A → μ * exc R A * (rk N / rk R - ε) ≤ 𝔥 J

variable (R A μ N J) in
structure IsStage : Prop where
  const : K.S.V.const N
  inside : N ≤ R
  subsheaf : K.S.V.Subsheaf J
  le : J ≤ N ⊓ A
  min {Z} : K.S.V.Subsheaf Z → Z ≤ N ⊓ A → 𝔥 J - μ * rk J ≤ 𝔥 Z - μ * rk Z

theorem height_const_inf (n : K.S.V.const N) (a : K.S.V.Subsheaf A) : 𝔥 (N ⊔ A) + 𝔥 (N ⊓ A) ≤ 𝔥 A := by
  simpa only [Chern.const n, dot_zero_right, zero_add] using submodular nef_one (subsheaf_const n) a

namespace IsStage
variable (s : IsStage R A N J μ) (h : IsNearlyBox R A μ ε)
include s h

theorem bounds : 𝔥 J + μ * exc N J ≤ 2 * μ * exc R A ∧ 𝔥 J ≤ μ * exc N A ∧ μ * exc R A * (rk N / rk R - ε) ≤ 𝔥 J := by
  have m := h.slope_pos
  have n := subsheaf_const s.const
  have a : 𝔥 J + μ * exc N J ≤ 2 * μ * exc N A := by
    rw [excess_of_ge₂ (s.le.trans inf_le_left), excess_eq_rank_sub_rank_inf₂]
    linear_combination s.min (Class.inf _ n h.subsheaf) le_rfl + height_const_inf s.const h.subsheaf +
      h.bound (Class.sup _ n h.subsheaf) le_sup_right (sup_le s.inside h.le) + μ * rk_sup_add_inf N A
  have b : 𝔥 J + μ * exc N J ≤ 2 * μ * exc R A := by grw [a, s.inside]
  exact ⟨b, by linear_combination a + μ * excess_mono₃ (le_refl N) (s.le.trans inf_le_right),
    h.bogomolov N J s.const s.inside s.subsheaf s.le (le_of_mul_le_mul_left (by linarith [height_nonneg (S := K.S) J]) m)⟩

theorem slopeBound : K.S.SlopeBound (1, 0) J A 0 := fun Y y i j => by
  have m := h.slope_pos
  linear_combination s.min (Class.inf _ (subsheaf_const s.const) y) (inf_le_inf_left _ j) + height_const_inf s.const y +
    height_nonneg (S := K.S) (N ⊔ Y) + μ * rk_mono (le_inf (s.le.trans inf_le_left) i)

theorem exists_next (n : K.S.V.const N') (i : N ≤ N') (j : N' ≤ R) : ∃ J', J ≤ J' ∧ IsStage R A N' J' μ := by
  have l := s.le.trans (inf_le_inf_right _ i)
  obtain ⟨Y, y, lo, hi, min⟩ := exists_raise s.subsheaf.1 (Class.inf _ (subsheaf_const n) h.subsheaf) l (-μ)
  refine ⟨Y, lo, n, j, y, hi, fun {Z} z k => ?_⟩
  linear_combination (min _ (Class.sup _ z s.subsheaf) le_sup_right (sup_le k l)).1 + s.min (Class.inf _ z s.subsheaf) (inf_le_right.trans s.le) +
    submodular nef_one z s.subsheaf - μ * rk_sup_add_inf Z J

end IsStage

variable (e C R A μ N v) in
def IsStageFiltered : Prop := ∃ J, IsStage R A N J μ ∧ Reach e C μ ⊥ J (μ * exc R A * v - 𝔥 J - μ * (loss e C N - loss e C J))

namespace IsNearlyBox
variable (h : IsNearlyBox R A μ ε)
include h

theorem climbed_bot : IsStageFiltered e C R A ⊥ μ 0 :=
  have b : K.S.V.Subsheaf (⊥ : (Fun K.k).Sub Unit) := Class.bot _
  ⟨⊥, ⟨K.S.V.const.toClass.bot, bot_le, b, bot_le, fun _ l => by rw [le_bot_iff.1 (l.trans inf_le_left)]⟩,
    (Reach.single b b le_rfl (fun _ _ _ l => by simp [le_bot_iff.1 l]) le_rfl h.slope_pos.le).mono (by simp)⟩

theorem climb (c : IsStageFiltered e C R A N μ v) (n : IsStep e C R θ N') (l : N ≤ N') (t0 : 0 < θ) (t1 : θ ≤ 1) (k : v + θ * (2 * (1 - rk N / rk R) + 3 * ε) ≤ w) :
    IsStageFiltered e C R A N' μ w := by
  obtain ⟨J, s, r⟩ := c
  obtain ⟨J', le, s'⟩ := s.exists_next h n.const l n.le
  have m := h.slope_pos; have p := h.pos; have e0 := h.error_pos
  obtain ⟨ln, la⟩ := le_inf_iff.1 s'.le
  refine ⟨J', s', (r.trans (reach_piece (η := μ * exc R A * θ * ε)
    (d := θ * (exc N' J' - exc N A) + (loss e C N - loss e C J) - (loss e C N' - loss e C J')) s.subsheaf s'.subsheaf le m.le t1 (by positivity)
    (fun _ y i j => s.slopeBound h y i (j.trans la)) (fun _ y j => s'.min y (j.trans s'.le)) fun E i j => ?_)).mono ?_⟩
  · have : exc N A ≤ rk (N ⊔ E) - rk E := excess_mono₃ le_rfl (j.trans la)
    rw [excess_of_ge₂ ln]
    linear_combination n.min (N ⊔ E) + loss_submodular (e := e) (C := C) N E + loss_mono (e := e) (C := C) (le_inf (s.le.trans inf_le_left) i) + θ * this
  · linear_combination θ * ((s'.bounds h).1 + (s.bounds h).2.1 + 2 * (s.bounds h).2.2) + μ * exc R A * k

theorem climbed (c : F.S.V.const C) (l : C ≤ Fun.map e.emb R) (n : IsStep e C R θ N) (t0 : 0 < θ) (t1 : θ ≤ 1) :
    IsStageFiltered e C R A N μ (8 * (loss e C N / rk R) + θ * (4 * (1 - rk N / rk R) + 6 * ε) + 2 * ε) := by
  have r := h.pos.trans_le (excess_le_rk₂ ..)
  obtain ⟨i, k⟩ := pow_unbounded_of_one_lt (θ / ε) one_lt_two
  rw [div_lt_iff₀ h.error_pos] at k
  induction i generalizing θ N with
  | zero =>
    refine h.climb h.climbed_bot n bot_le t0 t1 ?_
    rw [show rk (⊥ : (Fun K.k).Sub Unit) = 0 by simp]
    linear_combination 2 * k + 8 * div_nonneg (loss_nonneg (e := e) (C := C) N) r.le + θ * (4 * div_le_one_of_le₀ (rk_mono n.le) r.le + 3 * h.error_pos)
  | succ i ih =>
    obtain ⟨M, m⟩ := exists_isStep (θ := θ / 2) h.const c l (by linarith)
    refine h.climb (ih m (half_pos t0) (by linarith) (by linear_combination k / 2)) n (m.mono n (half_lt_self t0)) t0 t1 ?_
    linear_combination 8 * (rk R)⁻¹ * m.min N

theorem reach (c : F.S.V.const C) (l : C ≤ Fun.map e.emb R) (big : (1 - ε) * rk R ≤ rk C) : Reach e C μ ⊥ A (-(μ * exc R A * (1 - 17 * ε))) := by
  have m := h.slope_pos; have p := h.pos; have r := p.trans_le (excess_le_rk₂ ..)
  obtain ⟨N, n⟩ := exists_isStep h.const c l le_rfl
  obtain ⟨J, s, f⟩ := h.climbed c l n one_pos le_rfl
  have a : loss e C N / rk R + 1 - rk N / rk R ≤ ε := by
    have := n.min R
    rw [loss.eq_1 e C R, inf_of_le_left l] at this
    field_simp; linarith
  refine (f.trans (.single s.subsheaf h.subsheaf (s.le.trans inf_le_right) (by rw [neg_zero]; exact s.slopeBound h) le_rfl m.le)).mono ?_
  linear_combination (s.bounds h).2.2 + μ * loss_mono (e := e) (C := C) (s.le.trans inf_le_left) + μ * exc R A * (8 * a + 3 * div_le_one_of_le₀ (rk_mono n.le) r.le)

end IsNearlyBox

end SteinbergRankThree.Descent.Walls.Kernel
