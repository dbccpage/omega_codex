import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (pol)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι]

theorem exists_integral_retract [Nonempty ι] {X : K.Sub ι} (h : rk X ≤ 1) : ∃ (a : K.Map Unit ι) (b : K.Map ι Unit),
    a.act (ball 0) ≤ ball 0 ∧ b.act (ball 0) ≤ ball 0 ∧ a.range ≤ X ∧ ∀ x ∈ X, a (b x) = x := by
  inhabit ι
  let d : Mat Unit ι := .pull fun _ => ()
  let q : Mat ι Unit := .pull fun _ => default
  have : 1 ≤ rk ((⊤ : K.Sub Unit).map d) := by
    have e : ((⊤ : K.Sub Unit).map d).map q = ⊤ := top_unique fun x _ => mem_map.2 ⟨d.app x, mem_map.2 ⟨x, mem_top, rfl⟩, by simp [d, q]⟩
    simpa [e] using rk_map_le q ((⊤ : K.Sub Unit).map d)
  obtain ⟨A, -, -, l, r⟩ := (rich_top (Ω := K)).exists_between (N' := ⊥) trivial trivial bot_le (by simp) (h.trans this)
  obtain ⟨a, i, m⟩ := exists_act_lat (A := A) (M := lat X) (by simp) (by simpa)
  obtain ⟨e, -, e₁, e₂⟩ := exists_proj_act (ball 0) A
  obtain ⟨p, -, p₁, p₂⟩ := exists_proj_act (ball 0) X
  have u : (a.comp (e.comp (.ofMat d))).act (ball 0) ≤ lat X := by
    rw [act_comp, act_comp, ← m, lat, inf_comm, ← e₂, act_ofMat]; gcongr; exact map_le_ball d le_rfl
  have w : a.image A = X := by simpa using congr(span $m)
  refine ⟨_, (Lin.Map.ofMat q).comp ((a.inv i).comp p), u.trans inf_le_right, ?_, by simpa using span.mono u, fun x k => ?_⟩
  · rw [act_comp, act_comp, p₂, inf_comm, ← lat, ← m, ← act_comp a, Lin.Map.inv_comp, act_one, act_ofMat]
    exact map_le_ball q inf_le_right
  · obtain ⟨y, k', rfl⟩ := Lin.Map.mem_image.1 (w ▸ k)
    have : d.app (q.app y) = y := by obtain ⟨v, -, rfl⟩ := mem_map.1 (l k'); simp [d, q]
    simp only [Lin.Map.comp_apply, p₁ _ k, Lin.Map.inv_apply_apply, Lin.Map.ofMat_apply, this, e₁ _ k']

theorem exists_retract {X : K.Sub ι} (h : rk X ≤ 1) :
    ∃ a b : ι → Bop K, (column a).range ≤ X ∧ ∀ c : ι → Bop K, (column c).range ≤ X → ∀ k, a k * ∑ n, b n * c n = c k := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, fun x _ => Subsingleton.elim 0 x ▸ zero_mem X, by simp⟩
  obtain ⟨a, b, p, q, r, e⟩ := exists_integral_retract h
  let d (k : ι) : Mat Unit ι := .of fun x n => if n = k then x () else 0
  refine ⟨fun k => .mk ((Lin.Map.ofMat (.pull fun _ => k)).comp a) ⟨0, ?_⟩, fun k => .mk (b.comp (.ofMat (d k))) ⟨0, ?_⟩, ?_, fun c l k => ?_⟩
  · rw [Divisible, act_comp, act_ofMat]; exact map_le_ball _ p
  · rw [Divisible, act_comp, act_ofMat]; exact (act_mono _ (map_le_ball _ le_rfl)).trans q
  · convert r; ext; simp [column]
  · ext x
    have := e (column c x) (l (by simp))
    have s : ∑ n, (d n).app (Bop.val (c n) x) = column c x := by ext; simp [d, column]
    simp only [map_mul, map_sum, Bop.val_mk, Lin.Map.mul_apply, Lin.Map.sum_apply, Lin.Map.comp_apply, Lin.Map.ofMat_apply]
    rw [← map_sum, ← map_sum, ← map_sum, s, this]; simp [column]

variable [Datum] {x : ℕ → Bop K} {ε : ℕ → ℝ} {a : Bop K}

theorem exists_rank_limit (b : ∀ n, ‖x n‖ ≤ 1) (t : Tendsto ε atTop (𝓝 0)) (h : ∀ m n, (x m - x n).rank ≤ ε m + ε n) :
    ∃ a : Bop K, ‖a‖ ≤ 1 ∧ ∀ n, (a - x n).rank ≤ ε n := by
  have d m n : dist (Bop.val (x m)).graph (Bop.val (x n)).graph ≤ 2 * (ε m + ε n) := by grw [Bop.dist_graph, h]
  have : CauchySeq fun n => (Bop.val (x n)).graph := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => d n.1 n.2) (by
      rw [← prod_atTop_atTop_eq]; simpa using ((t.comp tendsto_fst).add (t.comp tendsto_snd)).const_mul 2)
  obtain ⟨R, l⟩ := cauchySeq_tendsto_of_complete this
  have p : R.map .fst = ⊤ := (isClosed_eq (f := fun R : K.Sub _ => R.map .fst) (by fun_prop) continuous_const).mem_of_tendsto l (by simp)
  have q : R.comap .inr = ⊥ := (isClosed_eq (f := fun R : K.Sub _ => R.comap .inr) (by fun_prop) continuous_const).mem_of_tendsto l (by simp)
  have i : Divisible 0 (.ofGraph R p q) := by
    have b n := pol_le_iff.2 (Bop.norm_le_one_iff.1 (b n))
    refine pol_le_iff.1 ?_
    rw [pol, Lin.Map.graph_ofGraph]
    have c : Continuous fun R : K.Res.Sub (Unit ⊕ Unit) => rk (R.comap .inr) := by fun_prop
    exact le_of_tendsto' (((c.comp red.toSpec.continuous).tendsto _).comp l) b
  refine ⟨.mk _ ⟨0, i⟩, Bop.norm_le_one_iff.2 i, fun n => ?_⟩
  have := le_of_tendsto_of_tendsto' (l.dist tendsto_const_nhds) ((t.add_const (ε n)).const_mul 2) (d · n)
  have e := Bop.dist_graph (.mk _ ⟨0, i⟩) (x n)
  rw [Bop.val_mk, Lin.Map.graph_ofGraph] at e
  linarith

theorem eq_of_rank_le {b : Bop K} (t : Tendsto ε atTop (𝓝 0)) (h : ∀ n, (a - x n).rank ≤ ε n) (k : ∀ n, (b - x n).rank ≤ ε n) : a = b := by
  refine sub_eq_zero.1 (Bop.rank_eq_zero.1 (le_antisymm (ge_of_tendsto' (by simpa using t.add t) fun n => ?_) (Bop.rank_nonneg _)))
  grw [Bop.rank_triangle a (x n), Bop.rank_sub_comm _ b, h, k]

theorem norm_le_of_rank_le (b : ∀ n, ‖x n‖ ≤ 1) (t : Tendsto ε atTop (𝓝 0)) (h : ∀ n, (a - x n).rank ≤ ε n) : ‖a‖ ≤ 1 := by
  obtain ⟨c, l, k⟩ := exists_rank_limit b t fun m n => by grw [Bop.rank_triangle _ a, Bop.rank_sub_comm _ a, h, h]
  rwa [eq_of_rank_le t h k]

end SteinbergRankThree.Lam
