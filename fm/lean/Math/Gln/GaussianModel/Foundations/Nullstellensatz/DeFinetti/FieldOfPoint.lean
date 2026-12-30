import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.MixtureOfPoints
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv Filter Topology GaussianFoundations.Flag Real Finset

variable {K L N : Lin} [Tensor K]

namespace Model
variable {P : Shape} (M : Model P K)

def expressions : Class M.N where
  Mem X := ∃ e, IsExpr {some 1} e ∧ e M = X
  top := ⟨_, .const ⊤, by simp⟩
  inf := fun ⟨_, x, e⟩ ⟨_, y, e'⟩ => ⟨_, x.inf y, by rw [e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, x, e⟩ => ⟨_, x.map f, by rw [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, x, e⟩ => ⟨_, x.comap f, by rw [e]⟩

variable {M} (h : M.IsPoint)
include h

theorem IsPoint.exists_field : ∃ (E : Extension K) (τ : SitedFieldEmbedding E.Ω M.N) (ρ : RankOneConstantFlag E.Ω), τ.comp E.j = M.i ∧ img τ.toEmb ρ = M.y (some 1) := by
  let C := M.expressions.closure
  have st {ι : Type} [Finite ι] (g) {X : M.N.Sub ι} (x : C X) : C (perm g X) :=
    map_mem_closure (perm g).continuous x fun _ ⟨_, x, e⟩ => ⟨_, x.copy g, by rw [e]⟩
  have seq {ι : Type} [Finite ι] {X : M.N.Sub ι} (x : C X) : ∃ (e : ℕ → ∀ M : Model P K, M.N.Sub ι) (S : Set Site), S.Countable ∧
      (∀ n, IsExpr {some 1} (e n)) ∧ (∀ n M, On S (e n M)) ∧ Tendsto (e · M) atTop (𝓝 X) := by
    obtain ⟨Y, m, t⟩ := mem_closure_iff_seq_limit.1 x
    choose e x q using m
    choose S c o using fun n => (x n).exists_on
    exact ⟨e, _, Set.countable_iUnion c, x, fun n M => On.mono (o n M) (Set.subset_iUnion S n), by simpa only [q] using t⟩
  have mul {ι κ : Type} [Finite ι] [Finite κ] {X : M.N.Sub ι} {Y : M.N.Sub κ} (x : C X) (y : C Y) (i : Indep X Y) : rk (X.tens Y) = rk X * rk Y := by
    obtain ⟨S, T, s, t, d, ox, oy⟩ := i.exists_countable
    obtain ⟨e, A, a, x, oa, tx⟩ := seq x; obtain ⟨e', B, b, y, ob, ty⟩ := seq y
    obtain ⟨g, k, f, f', d⟩ := Site.exists_move_apart s t a b d
    replace tx : Tendsto (fun n => perm g (e n M)) atTop (𝓝 X) := ((perm g).continuous.tendsto' _ _ (On.fixed ox f)).comp tx
    replace ty : Tendsto (fun n => perm k (e' n M)) atTop (𝓝 Y) := ((perm k).continuous.tendsto' _ _ (On.fixed oy f')).comp ty
    have i n (M : Model P K) : Indep (perm g (e n M)) (perm k (e' n M)) := On.indep (On.image (oa n M) g) (On.image (ob n M) k) d
    have q n := @h ι κ _ _ (fun M => perm g (e n M)) (fun M => perm k (e' n M)) ((x n).copy g).univ ((y n).copy k) (i n)
    exact tendsto_nhds_unique ((tendsto_rk (Lin.Sub.tendsto_tens tx ty)).congr q) ((tendsto_rk tx).mul (tendsto_rk ty))
  let _ : Tensor C.lin := { toSited := C.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← C.rk_incl]
                              simpa [Lin.Sub.tens] using mul (C.incl_mem X) (C.incl_mem Y) ⟨S, (C.on_incl @st).2 x, (C.on_incl @st).2 y⟩ }
  have := C.complete_lin M.expressions.closed_closure
  let τ : SitedFieldEmbedding C.lin M.N := ⟨C.emb, C.incl_perm st⟩
  have onto {ι : Type} [Finite ι] {X : M.N.Sub ι} (x : C X) : ∃ Y, τ Y = X := ⟨C.toLin X x, rfl⟩
  obtain ⟨j, e⟩ := τ.exists_lift M.i fun _ _ X => τ.range_apply.2 (onto (subset_closure ⟨_, .const X, rfl⟩))
  obtain ⟨ρ, q⟩ := Shadow.exists_img (C := M.y (some 1)) τ.toEmb fun t =>
    onto ((M.near _).isIn (M.expressions.closed_closure _) (fun t => subset_closure ⟨_, .var t rfl, rfl⟩) t)
  exact ⟨⟨C.lin, j⟩, τ, ρ, SitedFieldEmbedding.ext fun _ _ => e, q⟩

theorem IsPoint.lawSupportedIn_Icc_mul_mean {b : ℝ} (r : P.Rel (some 1) none b) (b0 : 0 < b) : (M.y (some 1)).LawSupportedIn (.Icc 0 (b * (M.y none).mean)) := by
  refine lawSupportedIn_Icc_iff.2 ⟨(M.pos _).isWeight.eq_top le_rfl, fun t l => by_contra fun n => ?_⟩
  have e : rk (M.y none (t / b) ⊓ M.y (some 1) t) = rk (M.y none (t / b)) * rk (M.y (some 1) t) := by
    refine (M.near _).isIn (P := fun X => rk (X ⊓ M.y (some 1) t) = rk X * rk (M.y (some 1) t)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun s => ?_) _
    refine (M.near _).isIn (P := fun X => rk (M.Y none s ⊓ X) = rk (M.Y none s) * rk X) (isClosed_eq (by fun_prop) (by fun_prop)) (fun t => ?_) _
    rw [← h (.var (o := none) s trivial) (.var t rfl) fun M => P.indep (M.on none s) (M.on_Y t), ← rk_reindex (.prodPUnit Unit), Lin.Sub.tens_unit, Lin.Sub.pow_unit]
  rw [inf_eq_right.2 ((M.rel r t).trans (Flag.smul_apply _ b0 t).le), right_eq_mul₀ (by simpa)] at e
  have := Shadow.le_meanOn_sub bot_le (eq_of_le_of_rk_le (le_top (a := M.y none (t / b))) (by simp [e])).ge
  exact l.not_ge (by simpa [div_le_iff₀' b0] using this)

end Model

variable [Tensor L] [Complete L] [Sited N] [Complete N] (P : Spins) {ρ : RankOneConstantFlag L}

theorem Pos.statePower {y : RankOneConstantFlag N} (h : Pos y) (d) : Pos (P.statePower y d) :=
  let ⟨_, p, _, s⟩ := h; ⟨_, pow_pos p d, _, P.lawSupportedIn_statePower s p.le d⟩

theorem exists_sum (τ : Emb L N) (z : RankOneConstantFlag N) (y : ℕ → RankOneConstantFlag L) (n) : ∃ S : RankOneConstantFlag L, S.mean = ∑ v ∈ range n, (y v).mean ∧
    (∀ a : ℕ → ℝ, ((range n).inf fun v => y v (a v)) ≤ S (∑ v ∈ range n, a v)) ∧ ∑ v ∈ range n, pair z (img τ (y v)) ≤ pair z (img τ S) := by
  induction n with
  | zero => exact ⟨0, by simp [Flag.zero_apply]⟩
  | succ n ih =>
    obtain ⟨S, m, l, p⟩ := ih
    refine ⟨y n + S, by simp [sum_range_succ_comm, m], fun a => ?_, ?_⟩ <;> rw [sum_range_succ_comm]
    · rw [range_add_one, inf_insert]; exact (inf_le_inf_left _ (l a)).trans (inf_le_add _ _ le_rfl)
    · rw [img.eq_1 τ (_ + S), (Map.isEmb_ofEmb τ).map_add]; linarith [le_pair_add_right z (img τ (y n)) (img τ S)]

theorem sum_cross_le (s : IsState (P.sites {0}) ρ) (p : Pos ρ) (τ : SitedFieldEmbedding L N) (z : RankOneConstantFlag N) {j : ℕ} (j0 : 0 < j) :
    ∑ v ∈ range (j + 1), cross z (img (perm (P.move (swap v j))) (img τ.toEmb (P.statePower ρ j))) ≤ j * cross z (img τ.toEmb (P.statePower ρ (j + 1))) := by
  have pp := p.statePower P
  have j0' : (0 : ℝ) < j := by simpa
  have m d : (lg (P.statePower ρ d)).mean = d * (lg ρ).mean := by
    induction d with
    | zero => rw [show lg (P.statePower ρ 0) = 0 from Flag.ext fun t => by rw [(pp 0).logFlag_apply]; simp [const_apply, Flag.zero_apply]]; simp
    | succ d ih => rw [P.statePower_succ, (pp d).lg_times_eq_add (p.map _), mean_add, p.logFlag_map, (Map.isEmb_ofEmb _).mean, ih]; push_cast; ring
  obtain ⟨S, mean, le, pr⟩ := exists_sum τ.toEmb z (fun v => img (perm (P.move (swap v j))) (lg (P.statePower ρ j))) (j + 1)
  obtain rfl : (j : ℝ) • lg (P.statePower ρ (j + 1)) = S := by
    refine eq_of_le_of_mean_le (le_of_lt_steps fun u t l => ?_) (by simp [mean, mean_smul, (Map.isEmb_ofEmb _).mean, m, mul_left_comm])
    rw [Flag.smul_apply _ j0', (pp _).logFlag_apply, ← inf_top_eq (P.statePower _ _ _)]
    refine P.statePower_inf_le s (s := exp (u / j)) (Class.top _) (exp_pos _) (by gcongr) fun a a0 k => ?_
    rw [← le_log_iff_exp_le (prod_pos fun n _ => a0 n), log_prod fun n _ => (a0 n).ne', div_le_iff₀ j0'] at k
    refine le_trans (Finset.le_inf fun v hv => ?_) ((le fun v => ∑ n ∈ range (j + 1), log (a n) - log (a v)).trans (S.antitone (by simp; linarith)))
    rw [← Perm.sum_comp (swap v j) _ _ (by grind), sum_range_succ, swap_apply_right, add_sub_cancel_right, Flag.map_apply, (pp j).logFlag_apply, exp_sum]
    refine le_trans ?_ ((perm _).mono (P.inf_le_statePower p.isWeight (fun _ => exp_nonneg _) j))
    simp only [Hom.map_finsetInf, exp_log (a0 _), P.move_copy (s.on _)]
    exact Finset.le_inf fun n m => inf_le_of_left_le (Finset.inf_le (b := swap v j n) (by clear * - m hv; grind))
  rw [((pp _).map _).cross_eq, (pp _).logFlag_map, ← pair_smul_right _ _ j0'.le, ← Flag.map_smul]
  refine (sum_congr rfl fun v _ => ?_).trans_le pr
  rw [(((pp j).map _).map _).cross_eq, ((pp j).map _).logFlag_map, (pp j).logFlag_map]
  exact congrArg _ (Flag.ext fun _ => (τ.map_perm ..).symm)

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
