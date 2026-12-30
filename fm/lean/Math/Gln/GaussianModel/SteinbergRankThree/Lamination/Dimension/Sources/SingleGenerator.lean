import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Columns
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Operators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P]

omit [Datum] in
theorem dim_span_smul_le_rank {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] (c : Bop K) (x : M) :
    dim (Submodule.span (Bop K)ᵐᵒᵖ {op c • x}) ≤ .ofReal c.rank := by
  let f : Bop K →ₗ[(Bop K)ᵐᵒᵖ] M := ⟨⟨fun c => op c • x, by simp [add_smul]⟩, by simp [mul_smul]⟩
  simpa [Submodule.map_span, dim_span_op, f] using dim_map_le f (.span _ {c})

namespace Jets

variable (J : Jets K P) (S : Finset P) (V : J.Sub)

def jetsAt : J.Fun →ₗ[(Bop K)ᵐᵒᵖ] S → Bop K := .pi fun z => J.jetAt z

@[simp] theorem jetsAt_apply (s z) : J.jetsAt S s z = s z := rfl

def Controls : Prop := ∀ r R, ∃ t, ∀ s ∈ V, (∀ z ∈ S, ‖s z‖ ≤ r) → J.Bdd R t s

namespace Controls

variable {J S V} (h : J.Controls S V) {s s' : J.Fun}

include h

theorem exists_norm_le (r z) : ∃ t, ∀ s ∈ V, (∀ z ∈ S, ‖s z‖ ≤ r) → ‖s z * dilate K t‖ ≤ 1 := by
  obtain ⟨R, m⟩ := exists_region z
  obtain ⟨t, h⟩ := h r R
  refine ⟨-(t + Fintype.card (Var P) * (R + 1)), fun s a b => ?_⟩
  grw [norm_mul_dilate, (h s a b).norm_le m, ← Real.rpow_add (mod_cast ell_pos), add_neg_cancel, Real.rpow_zero]

theorem eq_zero (m : s ∈ V) (e : ∀ z ∈ S, s z = 0) : s = 0 := by
  refine Fun.ext fun z => ?_
  obtain ⟨R, k⟩ := exists_region z
  obtain ⟨t, h⟩ := h 0 R
  refine congr($(eq_zero_of_bdd k fun u => ?_) z)
  have := (h _ (V.smul_mem (op (dilate K (t - u))) m) fun z m => by simp [e z m]).mul_right (norm_dilate (u - t)).le
  simpa [mul_assoc, ← dilate_add] using this

theorem ext (m : s ∈ V) (m' : s' ∈ V) (e : ∀ z ∈ S, s z = s' z) : s = s' :=
  sub_eq_zero.1 (h.eq_zero (sub_mem m m') fun z m => by simp [e z m])

theorem dim_map {A : J.Sub} (l : A ≤ V) : dim (A.map (J.jetsAt S)) = dim A :=
  dim_map_eq fun _ m e => h.eq_zero (l m) fun z k => congrFun e ⟨z, k⟩

theorem rank_le (m : s ∈ V) (a : S → Bop K) {c} (e : ∀ z : S, s z = a z * c) (z) : (s z).rank ≤ c.rank := by
  have e : J.jetsAt S s = op c • a := funext e
  have := (dim_map_le (J.jetAt z) _).trans (h.dim_map ((Submodule.span_singleton_le_iff_mem ..).2 m)).ge
  simp only [Submodule.map_span, Set.image_singleton, e, dim_span_op] at this
  exact (ENNReal.ofReal_le_ofReal_iff c.rank_nonneg).1 (this.trans (dim_span_smul_le_rank ..))

theorem exists_limit {s : ℕ → J.Fun} (m : ∀ n, s n ∈ V) {r} (b : ∀ n, ∀ z ∈ S, ‖s n z‖ ≤ r) {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0))
    (c : ∀ z m n, (s m z - s n z).rank ≤ ε m + ε n) : ∃ u : J.Fun, ∀ z n, (u z - s n z).rank ≤ ε n := by
  have lim z : ∃ u, ∀ n, (u - s n z).rank ≤ ε n := by
    obtain ⟨d, k⟩ := h.exists_norm_le r z
    obtain ⟨u, -, k⟩ := exists_rank_limit (fun n => k _ (m n) (b n)) t fun m n => by grw [← sub_mul, Bop.rank_mul_le_left, c]
    exact ⟨u * dilate K (-d), fun n => by simpa [sub_mul, mul_assoc, ← dilate_add] using (Bop.rank_mul_le_left _ (dilate K (-d))).trans (k n)⟩
  choose u k using lim
  refine ⟨.mk u fun R => (h r R).imp fun _ h A q o l => ?_, k⟩
  refine norm_le_of_rank_le (ε := fun n => A.card * ε n) (fun n => h _ (m n) (b n) A q o l) (by simpa using t.const_mul _) fun n => ?_
  grw [← Finset.sum_sub_distrib, Bop.rank_sum_le, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun z _ => by grw [← mul_sub, Bop.rank_mul_le_right, k]

theorem full_map (f : Full V) : Full (V.map (J.jetsAt S)) := fun A l a k => by
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  have t : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose e i _ r s m x using fun n => almost_iff.1 l a k (1 - ε n) (sub_lt_self _ Nat.one_div_pos_of_nat)
  replace r n : (1 - e n).rank ≤ ε n := by linarith [Bop.rank_one_sub (i n), r n]
  replace x n (z : S) : s n z = a z * e n := congrFun (x n) z
  have b n : ‖e n‖ ≤ 1 := Bop.norm_le_one_iff.2 (by apply_assumption)
  obtain ⟨u, c⟩ := h.exists_limit m (r := ‖a‖) (fun n z k => by grw [x n ⟨z, k⟩, norm_mul_le, b, mul_one, norm_le_pi_norm a]) t fun z n n' => by
    refine (h.rank_le (sub_mem (m n) (m n')) a (c := e n - e n') (by simp [x, mul_sub]) z).trans ?_
    grw [Bop.rank_triangle _ 1, Bop.rank_sub_comm _ 1, r, r]
  have y n : op (e n) • u = s n := Fun.ext fun z => by
    refine eq_of_rank_le (x := fun k => s k z * e n) t (fun k => by grw [smul_apply, unop_op, ← sub_mul, Bop.rank_mul_le_left, c]) fun k => ?_
    refine (h.rank_le (sub_mem (m n) (V.smul_mem (op (e n)) (m k))) a (c := (1 - e k) * e n) (by simp [x, mul_sub, sub_mul, mul_assoc]) z).trans ?_
    grw [Bop.rank_mul_le_left, r]
  refine ⟨u, f (A := .span _ {u}) ?_ (Submodule.mem_span_singleton_self u), funext fun z => eq_of_rank_le t (c z) fun n => ?_⟩
  · refine le_bot_iff.1 (ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal t) fun n => ?_)
    have : op (1 - e n) • V.mkQ u = V.mkQ u := by
      rw [op_sub, sub_smul, op_one, one_smul, sub_eq_self, ← map_smul, y]; simpa using m n
    grw [Submodule.map_span, Set.image_singleton, ← this, dim_span_smul_le_rank, r]
  · grw [x, ← mul_one_sub, Bop.rank_mul_le_right, r]

theorem exists_generator (f : Full V) (d : dim V ≤ 1) : ∃ t ∈ V, ∃ b : S → Bop K, ∀ s ∈ V, op (∑ z, b z * s z) • t = s := by
  rw [← h.dim_map le_rfl, dim_eq_rk_colSpan, ENNReal.ofReal_le_one] at d
  obtain ⟨a, b, l, e⟩ := exists_retract d
  obtain ⟨t, m, rfl⟩ := (h.full_map f).le_of_dim_le (A := columnsOf (colSpan (V.map (J.jetsAt S)))) (by simp [dim_eq_rk_colSpan])
    (by simp [dim_eq_rk_colSpan, colSpan_inf]) l
  exact ⟨t, m, b, fun s k => h.ext (V.smul_mem _ m) k fun z n => e _ (le_colSpan ⟨s, k, rfl⟩) ⟨z, n⟩⟩

theorem dim_le {A : J.Sub} (l : A ≤ V) {e : Bop K} (k : ∀ s ∈ A, ∀ z, e * s z = s z) : dim A ≤ .ofReal (S.card * e.rank) := by
  have : A.map (J.jetsAt S) ≤ .pi .univ fun _ => .span _ {e} := by
    rintro _ ⟨s, m, rfl⟩ z -; exact Submodule.mem_span_singleton.2 ⟨op (s z), k s m z⟩
  grw [← h.dim_map l, this, dim_pi]
  simp [dim_span_op]

end Controls

end Jets

end SteinbergRankThree.Lam
