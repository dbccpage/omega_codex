import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.MixtureDegree
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Semicontinuity
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Stack
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Ranks

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ψ : Profile G}
  {θ x ε δ p τ : ℝ} {R T : Set Site} {N W K C X A Y : Ω.Sub Unit} {F : ℝ → Ω.Sub Unit} {Z : Sys Ω} {U : ℕ → Ω.Sub Unit}

theorem mul_excess_shade_le (e : S.IsCell ψ) (a : v.field A) (n : v.field N) (y : v.field Y) (oA : On R A) (oN : On R N) (oY : On R Y) (oC : On Rᶜ C)
    (l : X ≤ N ⊓ C) (c : 0 < rk C) (t : τ ≤ 1) (h : ∀ Y, v.field Y → On R Y → Y ≤ N → |exc (Y ⊓ C) X - v.acts ψ Y A * rk C| ≤ δ * rk C)
    (m : p * rk C * exc Y (v.shade ψ τ A) ≤ exc (Y ⊓ X) (v.shade ψ τ A)) : (p + τ - 1) * exc Y (v.shade ψ τ A) ≤ 2 * δ := by
  have o := Class.inf _ oY oN
  have o' := Class.inf _ o (v.on_shade e a oA τ)
  have h₁ := (abs_le.1 (h _ (Class.inf _ y n) o inf_le_right)).1
  have h₂ := (abs_le.1 (h _ (Class.inf _ (Class.inf _ y n) (v.field_shade e a τ)) o' (by order))).2
  have h₃ := v.acts_sup_add_inf e a a (Y ⊓ N) (v.shade ψ τ A)
  have h₄ := v.shade_max e a τ (Y ⊓ N ⊔ v.shade ψ τ A)
  generalize v.shade ψ τ A = E at *
  have h₅ := mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left (a := Y) (b := N)) (le_refl E)) (sub_nonneg.2 t)
  rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl o oC).rk_inf, show Y ⊓ N ⊓ C ⊓ X = Y ⊓ X by order] at h₁
  rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl o' oC).rk_inf, show Y ⊓ N ⊓ E ⊓ C ⊓ X = Y ⊓ X ⊓ E by order] at h₂
  rw [sup_idem, inf_idem] at h₃
  rw [excess_eq_rank_sub_rank_inf₂] at h₅
  rw [excess_eq_rank_sub_rank_inf₂ (Y ⊓ X)] at m
  refine le_of_mul_le_mul_right ?_ c
  linear_combination m + h₁ + h₂ + rk C * (h₃ + h₄ + h₅ - τ * rk_sup_add_inf (Y ⊓ N) E)

variable [v.Pointed]

theorem exists_copies (e : S.IsCell ψ) (x : (sys N A).Over v.const v.field) (l : A ≤ N) (r : R.Countable) (oN : On R N) (oA : On R A) {η : ℝ}
    (h : 0 < η) : ∃ k : ℕ, ∃ δ > 0, ∀ (W K 𝒜 : Ω.Sub Unit) (θ), v.variety.Finite (sys W K) → On Rᶜ W → On Rᶜ K → N ⊓ W ⊓ K ≤ 𝒜 →
      Tame v.variety (sys (N ⊓ W) 𝒜) → v.H ⬝ v.variety.cls (sys (N ⊓ W) 𝒜) ≤ v.H ⬝ v.variety.cls (sys W K) + θ →
      (∀ Y, v.field Y → On R Y → |exc (Y ⊓ W) 𝒜 / exc W K - v.acts ψ Y A| ≤ δ) → ∃ B Q, v.IsJets ψ A B ∧ (sys W K ^ k).Twist (sys N B) Q η ∧
        v.variety.Finite Q ∧ v.H ⬝ v.variety.cls Q ≤ v.H ⬝ v.variety.cls (sys W K ^ k) + θ := by
  have ⟨kn, a, pos⟩ := Sys.over_sys.1 x
  have nef : Nef v.H := v.tower.nef_H
  have n : Twist v.variety R N ⊥ N := twist_const kn (by rintro rfl; simp [exc] at pos) oN
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt (mul_pos (lt_min h one_half_pos) pos) 13
  obtain ⟨k, k0, k1, tail⟩ := ((eventually_ne_atTop 0).and (((tendsto_natCast_atTop_atTop.const_mul_atTop e0).eventually_ge_atTop 1).and
    (eventually_chernoff e0))).exists
  have := NeZero.mk k0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ ε * ε / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨k, δ, d0, fun W₀ K₀ 𝒜 θ fin oW oK le tm deg near => ?_⟩
  obtain ⟨T₀, C₀, t, cT, d, o⟩ := exists_twist fin r oW oK 𝒜
  have ⟨good, sur⟩ := (n.source t d).good (θ := θ) nef le tm <| by
    rw [← bot_sup_eq K₀, ← n.sys_mul t d, cls_mul n.finite fin, cls_const (X := sys N ⊥) ⟨by simpa, by simp, n.finite.over.pos⟩]
    simpa [chern] using mul_le_mul_of_nonneg_left deg (exc_nonneg (N ⊓ W₀) 𝒜)
  replace near (Y) (y : v.field Y) (o : On R Y) (l : Y ≤ N) : |exc (Y ⊓ C₀) (N ⊓ C₀ ⊓ 𝒜) - v.acts ψ Y A * rk C₀| ≤ δ * rk C₀ := by
    have := near Y y o
    rwa [t.excess_eq_rank_complement, div_sub' t.pos.ne', abs_div, abs_of_pos t.pos, div_le_iff₀ t.pos, mul_comm, ← t.excess_kernel le (On.compl o d.symm) l] at this
  have oX : On (R ∪ T₀) (N ⊓ C₀ ⊓ 𝒜) := Class.inf _ (n.source t d).on_C o
  obtain ⟨F, hF⟩ := exists_shadow v.field oX
  have s : Step v.H θ (rk A - δ) R N (fun p => F (p * rk C₀)) _ T₀ W₀ K₀ C₀ _ := ⟨t, rfl, cT, d, good, oX, sur, by
    have := (abs_le.1 (near N (v.const_le kn) oN le_rfl)).2
    rw [v.acts_const_left e a kn, excess_of_ge₂ l, excess_of_ge₂ good.le, t.rk_inf d oN] at this
    linarith, fun p _ y o => ((hF _).2.2 _ y o).1⟩
  obtain ⟨T, W, K, C, U, c⟩ := s.exists_chain nef r n (fun _ => (hF _).2.1) k
  obtain ⟨u, L, w, q, -, dL, oL⟩ := v.variety.packings.exists_isUniform (r.union c.countable)
  have ou : u.In (On (R ∪ T)ᶜ) := fun s => On.compl (oL s) dL
  obtain ⟨f, m, hf, slot⟩ := exists_slots k
  obtain ⟨g, sur, rank⟩ := c.mix nef (Q := u.partition f m) q.partition ou.partition n fun i => by rw [← slot i, ← w]; exact u.rk_eq (m i)
  have int := Label.hasIntegral_mix f m fun i : Fin k => ou.off_compl (c.on (i + 1))
  generalize (u.partition f m).mix (fun a => U (a + 1)) = M at *
  have off := ou.off_compl (On.inl oA)
  have j := v.isJets_stack e a w q off
  have oB : On (R ∪ L) (v.stack ψ u A) := v.on_stack e a off (fun s => On.inr (oL s)) (On.inl oA)
  have oC := On.compl c.on_C c.disjoint
  have key : exc M (v.stack ψ u A) ≤ 2 * ε * rk C + 4 * ε * rk C := by
    have uC (i) : U i ≤ C := (c.good i).le.trans inf_le_right
    rw [w.exc_eq_intervalIntegral int (v.hasIntegral_stack e a off)]
    simp only [← excess_inf_right_of_le₂ (uC _) (v.shade ..)]
    refine integral_excess_le_of_shift_right (monotone_const.inf (v.monotone_shade e a)) (by positivity) (by have := c.pos; positivity) (fun _ => uC _)
      (fun _ => inf_le_left) fun τ t0 t1 => ?_
    have p0 : 0 ≤ 1 - τ - 3 * ε := by linarith
    have ⟨y, oY, hY⟩ := hF ((1 - τ - 3 * ε) * rk C₀)
    have oS := v.on_shade e a oA (τ + 4 * ε)
    have h₁ := c.tail (f τ) 1 p0 (by linarith) e0.le
    have h₂ := mul_excess_shade_le e a (v.const_le kn) y oA oN oY (On.compl t.on_C d) good.le t.pos t1.le near
      (hY _ (v.field_shade e a _) (On.compl oS d.symm)).2
    replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right (tail _ _ p0 (f τ).2.le (by linarith [hf τ t0])) c.pos.le)
    simp only [Finset.sum_range_one, add_zero] at h₁
    generalize F _ = Y at *
    replace h₁ : exc (U (f τ + 1)) Y ≤ ε * rk C := le_of_mul_le_mul_left (h₁.trans_eq (by ring)) (by positivity)
    replace h₂ : exc Y (v.shade ψ (τ + 4 * ε) A) ≤ ε := le_of_mul_le_mul_left (by linarith) e0
    refine (excess_triangle₄ _ (C ⊓ Y) _).trans ?_
    rw [excess_inf_right_of_le₂ (uC _), excess_inf_right_of_le₂ inf_le_left, inf_comm, excess_inf_eq_mul_rk₂ oY oS oC]
    linarith [mul_le_mul_of_nonneg_right h₂ c.pos.le]
  generalize v.stack ψ u A = B at *
  have dT : Disjoint (R ∪ L) T := Set.disjoint_union_left.2 ⟨c.disjoint, (Set.disjoint_union_left.1 dL).2.symm⟩
  have rB := excess_inf_sup_of_on_compl₂ (On.inl oN) oB (On.compl c.on_W dT) (On.compl c.on_K dT)
  rw [j.excess_eq_of_const_of_le e a kn l, c.excess_eq_rank_complement] at rB
  have close : dist (N ⊓ W ⊓ (B ⊔ K)) (N ⊓ W ⊓ (M ⊔ K)) ≤ min η (1 / 2) * exc (N ⊓ W) (B ⊔ K) := by
    rw [Including.dist_kernel, rB, (n.source c.toTwist c.disjoint).excess_sup_eq_rank_sub g.le, c.rk_inf c.disjoint oN]
    have := c.pos
    linear_combination 2 * (excess_mono₃ (inf_le_right (a := N ⊓ W)) le_rfl).trans ((excess_sup_right_le M B K).trans key) + rank +
      rk C * (small.le + d1 - excess_of_ge₂ l)
  have pQ := excess_pos_of_dist (rB ▸ mul_pos pos c.pos) close ((min_le_right ..).trans_lt one_half_lt_one)
  refine ⟨B, sys (N ⊓ W) (M ⊔ K), j, ⟨_, W, K, N, B, M ⊔ K, On.inl oN, oB, On.compl c.on_W dT, On.compl c.on_K dT, c.eq, rfl, by rw [inf_comm],
    by order, ?_⟩, (tame_sys.1 g.tame).2.2 pQ, ?_⟩
  · rw [inf_comm W, dist_comm, ← c.eq, Sys.rank_sys, Sys.rank_sys, c.excess_eq_rank_complement, j.excess_eq_of_const_of_le e a kn l, mul_comm (rk C), ← rB, sup_comm K]
    exact close.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (exc_nonneg ..))
  have z : v.variety.cls (sys (N ⊓ W) K) = v.variety.cls (sys W K) := by
    rw [← bot_sup_eq K, ← n.sys_mul c.toTwist c.disjoint, cls_mul n.finite c.finite, cls_const (X := sys N ⊥) ⟨by simpa, by simp, n.finite.over.pos⟩]
    simp
  rw [surplus, z, c.eq, chern, dot_smul, Sys.rank_sys, sub_nonpos] at sur
  exact le_of_mul_le_mul_left sur pQ

end SteinbergRankThree.Twisted
