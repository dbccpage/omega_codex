import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Frames
import Gln.GaussianModel.SteinbergForms.Canonical.RationalFunctions

namespace SteinbergForms.Canonical.Generators
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub
open Cover.Rational (gens_act_eq gens_trans preact_sup_act)

variable {K : Lin} [Tensor K] [ValuedField K] {a b c : Type} [Finite a] [Finite b] [Finite c] {θ δ : ℝ}

theorem dist_preimage_le_two_mul_excess_range_sub (f g : K.Map a c) (Z) : dist (f.preimage Z) (g.preimage Z) ≤ 2 * exc (f - g).range Z := by
  have k {A B : K.Sub a} (l : (f - g).preimage Z ⊓ A ≤ B) : exc A B ≤ exc (f - g).range Z := by
    rw [excess_range₂]; exact (excess_mono₃ (by simp) l).trans (excess_inf_right_le ⊤ _ A)
  rw [dist_eq_excess_add_excess, two_mul]
  exact add_le_add (k fun x h => by simpa using sub_mem (Lin.Map.mem_preimage.1 h.2) (Lin.Map.mem_preimage.1 h.1))
    (k fun x h => by simpa using add_mem (Lin.Map.mem_preimage.1 h.1) (Lin.Map.mem_preimage.1 h.2))

theorem dist_ker (g : K.Map a c) (f : K.Map b c) (t : K.Map a b) (Z) : dist t.ker (g.preimage Z) ≤ 2 * exc (g - f.comp t).range Z + rk (f.preimage Z) := by
  grw [dist_comm, dist_triangle _ ((f.comp t).preimage Z), dist_preimage_le_two_mul_excess_range_sub, Lin.Map.preimage_comp, dist_eq_excess_add_excess, Lin.Map.ker, t.excess_preimage_le₄, t.excess_preimage_le₄]
  simp [excess_bot₂, excess_eq_zero₂.2 bot_le]

theorem rk_preimage (f : K.Map b c) (Z) : rk (f.preimage Z) = Nat.card b - exc f.range Z := by rw [excess_range₂, excess_of_ge₂ le_top]; simp

theorem rk_preimage_le (f : K.Map b c) (Z t) : rk (f.preimage Z) ≤ Nat.card b - exc ⊤ Z + gens (ball t) (f.act (ball 0) ⊔ sub Z) := by
  grw [← Cover.Rational.excess_le_generators _ _, rk_preimage]
  simp [exc, span_act, Lin.Map.range]; linarith

theorem excess_range_le_of_eq_comp {f : K.Map a c} (g : K.Map b c) (t : K.Map a b) (Z) (e : f = g.comp t) : exc f.range Z ≤ exc g.range Z :=
  excess_mono₃ (by rw [e, Lin.Map.range, Lin.Map.image_comp]; exact g.image_mono le_top) le_rfl

theorem excess_range_add_le (f g : K.Map a c) (Z) : exc (f + g).range Z ≤ exc f.range Z + exc g.range Z :=
  (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_sup.2
    ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, _, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, rfl⟩)) le_rfl).trans (excess_sup_le₂ f.range g.range Z)

theorem exists_solve (g : K.Map a c) (f : K.Map b c) (Z) :
    ∃ t : K.Map a b, t.act (ball 0) ≤ ball 0 ∧ exc (g - f.comp t).range Z ≤ gens (g.act (ball 0)) (f.act (ball 0) ⊔ sub Z) := by
  obtain ⟨t, i, r⟩ := exists_trim ((g.comp (.ofMat .fst) - f.comp (.ofMat .snd)).preimage Z)
  have e : rk (t.graph ⊓ (g.comp (.ofMat .fst) - f.comp (.ofMat .snd)).preimage Z) = rk ((g - f.comp t).preimage Z) := by
    rw [← rk_map_eq (f := .fst) fun x h z => by
      have := Lin.Map.mem_graph.1 h.1
      simp only [Mat.pull_app] at z; rw [z, map_zero] at this; ext (i | i); exacts [congrFun z i, (congrFun this i).symm]]
    congr 1; ext x; rw [mem_map_fst]; simp; simp [Lin.Sub.Rel]
  have l : g.submodulePreimage (f.act (ball 0) ⊔ sub Z) ⊓ ball 0 ≤ (lat ((g.comp (.ofMat .fst) - f.comp (.ofMat .snd)).preimage Z)).map .fst := fun x h => by
    obtain ⟨_, u, v, k, e⟩ := mem_sup.1 ((mem_preact _).1 h.1)
    obtain ⟨z, m, rfl⟩ := (mem_act _).1 u
    exact ⟨Sum.elim x z, ⟨by rw [← preact_sub]; exact (mem_preact _).2 (by simpa [← e] using k), (ball_prod 0).le (mem_prod.2 ⟨h.2, m⟩)⟩, by simp⟩
  have k := (rk_mono (fib.mono l)).trans r
  rw [fib_inf_ball, e, rk_preimage] at k
  exact ⟨t, i, by rw [gens_act_eq, gens_ball, lead]; simp only [neg_zero, twist_zero]; linarith⟩

theorem exists_solve_on {S R : Set Site} (s : S.Countable) (r : R.Countable) (off : Disjoint R S) : ∃ U, Disjoint R U ∧ U.Countable ∧
    ∀ {K : Lin} [Tensor K] [ValuedField K] (g : K.Map a c) (f : K.Map b c) (Z), On S g.graph → On S f.graph → On S Z →
      ∃ t : K.Map a b, On U t.graph ∧ t.act (ball 0) ≤ ball 0 ∧ exc (g - f.comp t).range Z ≤ gens (g.act (ball 0)) (f.act (ball 0) ⊔ sub Z) := by
  obtain ⟨U, l, c, h⟩ := exists_perm_into s r off
  refine ⟨U, l, c, fun g f Z og of oZ => ?_⟩
  obtain ⟨t, i, d⟩ := exists_solve g f Z
  obtain ⟨T, k, n⟩ := exists_on t.graph
  obtain ⟨σ, e, m⟩ := h T k
  refine ⟨(perm σ).onMap t, by simpa using On.mono (On.image n σ) m, by simpa [move_act] using (move σ).mono i, d.trans_eq' ?_⟩
  have eg : (perm σ).onMap g = g := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed og e])
  have ef : (perm σ).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed of e])
  let := Fintype.ofFinite
  conv_lhs => rw [← HodgeMetricFramesVote.excess_perm₃ σ, On.fixed oZ e, Hom.map_image]
  simp [eg, ef]

theorem gens_le_act (f : K.Map a c) (M N Z) (w : M ⊔ N ≲ ball 0 := by within) : gens M N ≤ gens (f.act M) (f.act N ⊔ sub Z) + rk (f.preimage Z) := by
  rw [gens_act_eq, preact_sup_act, preact_sub]
  simpa [excess_bot₂] using Pure.gens_sup_sub M N ⊥ (f.preimage Z) w

theorem gens_le_range (f g : K.Map a c) (Z) : gens (f.act (ball 0)) (g.act (ball 0) ⊔ sub Z) ≤ exc (f - g).range Z := by
  grw [gens_act_eq, gens_anti (Z := lat ((f - g).preimage Z)) _ (act_le_iff.1 ?_), excess_range₂, excess_of_ge₂ le_top, gens_ball]
  · simp [lead]
  nth_rw 1 [← add_sub_cancel g f]
  exact (act_add_le ..).trans (sup_le_sup (act_mono _ (lat_le_ball _)) (act_le_iff.2 (by rw [preact_sub]; exact lat_le_sub _)))

theorem len_le_deeper {M J J' : K.Mod a} (p : 0 ≤ δ) (l : twist δ J' ≤ J) (w : M ≲ J') : len M J ≤ len M J' + δ * rk (span M) := by
  have k := ((twist δ).mono (inf_le_right (a := M))).trans l
  grw [len_triangle M (M ⊓ J') J (within_inf_iff.2 ⟨.rfl, w⟩) ⟨δ, k⟩, len_self_inf, len_le_mul_gens p k, gens_le_rk, inf_le_left]

theorem len_le_gens {M N : K.Mod Unit} (p : 0 ≤ δ) (z : 0 ≤ θ) (i : M ≤ ball 0) : len M (N ⊔ ball θ) ≤ δ + θ * gens (twist δ M) N := by
  grw [len_triangle M (twist δ M) _ ⟨δ, le_rfl⟩ (torsion ((twist_le M p).trans i) le_sup_right), len_le_mul_gens p le_rfl, gens_le_rk M, rk_le_one, mul_one,
    len_le_mul_gens z (by grw [twist_le M p, i]; simp), gens_anti _ le_sup_left]

theorem le_len_mult (τ f : K.Map Unit c) {q : K.Map Unit Unit} (Z D) (i : q.act (ball 0) ≤ ball 0) (j : f.act (ball 0) ≤ ball 0) (p : 0 ≤ δ) (z : 0 ≤ θ) :
    θ - δ - θ * (gens (f.act (ball 0)) (ball D ⊔ sub Z) + gens (ball (δ + D)) (τ.act (ball 0) ⊔ sub Z) + exc (τ - f.comp q).range Z + rk (f.preimage Z)) ≤
      len (q.act (ball 0)) (ball θ) := by
  have k := len_le_gens (N := q.act (ball 0)) p z le_rfl
  have w : f.act (twist δ (ball 0)) ≤ ball 0 := by grw [twist_le _ p, j]
  have l : τ.act (ball 0) ⊔ sub Z ≤ f.act (q.act (ball 0)) ⊔ sub ((τ - f.comp q).range ⊔ Z) := by
    rw [Hom.map_sup, ← sup_assoc]; gcongr
    nth_rw 1 [← add_sub_cancel (f.comp q) τ]
    grw [act_add_le, act_comp, Lin.Map.range, ← act_sub]; gcongr; simp
  grw [len_colength i z, gens_le_act f _ _ Z (sup_le (twist_le _ p) i).within,
    Pure.gens_sup_sub _ _ Z ((τ - f.comp q).range ⊔ Z) (sup_le w (by grw [i, j])).within, gens_anti _ l, excess_sup_le₂,
    gens_trans _ (twist δ (ball D)) _ _ (sup_within_iff.2 ⟨w.within, by within⟩), act_twist, Cover.Rational.gens_twist_sub] at k
  simp at k ⊢; linarith

end SteinbergForms.Canonical.Generators
