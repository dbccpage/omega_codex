import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.Place
import Gln.GaussianModel.Cohomology.Field.Continuity

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Matrix Topology GaussianCohomology MulOpposite MeasureTheory TopologicalSpace
variable {α β N : Type} [Fintype α] [Fintype β] [Ring N] [Norm N] [Neumann N] {ε : ℝ}

theorem abs_mrank_le {X Y : Matrix α β N} (h : ∀ p q, ‖X p q - Y p q‖ ≤ ε) : |mrank X - mrank Y| ≤ Fintype.card α * Fintype.card β * ε :=
  (abs_mrank_sub_le ..).trans ((mrank_le_sum _).trans ((Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q).trans (by simp [mul_assoc])))

theorem norm_mul_unit {u : N} (h : IsUnit u) (x : N) : ‖x * u‖ = ‖x‖ :=
  (Neumann.mul_le_left ..).antisymm (by simpa [mul_assoc] using Neumann.mul_le_left (x * u) ↑h.unit⁻¹)

theorem mrank_mul_scalar (X : Matrix α β N) (u : N) : mrank (X.map (· * u)) ≤ mrank X := by
  classical exact (isMatrixRank_mrank.mul_le 1 X (diagonal fun _ => u)).trans_eq' (congrArg mrank (by ext; simp))

theorem exists_regular_matrix (X : Matrix α β N) : ∃ Y : Matrix β α N, X * Y * X = X := by
  classical
  obtain ⟨Y, e⟩ := Neumann.regular (fromBlocks 0 (fromCols X 0) 0 0 : Matrix (α ⊕ β ⊕ Unit) (α ⊕ β ⊕ Unit) N)
  exact ⟨Y.submatrix (.inr <| .inl ·) .inl, Matrix.ext fun p q => by simpa [Matrix.mul_apply] using congrFun₂ e (.inl p) (.inr (.inl q))⟩

theorem mrank_le_of_regular {S N' : Type} [Ring S] [Ring N'] [Norm N'] [Neumann N'] (f : S →+* N) (g : S →+* N') (h : ∀ X : Matrix α α S, mrank (X.map g) ≤ mrank (X.map f))
    {Y : Matrix α β S} {Z : Matrix β α S} (e : Y.map f * Z.map f * Y.map f = Y.map f) : mrank (Y.map f) ≤ mrank (Y.map g) := by
  classical
  have x : mrank (g.mapMatrix (1 - Y * Z)) ≤ mrank (f.mapMatrix (1 - Y * Z)) := h _
  simp only [map_sub, _root_.map_one, RingHom.mapMatrix_apply _ (Y * Z), Matrix.map_mul] at x
  have y := mrank_add_le (1 - Y.map g * Z.map g) (Y.map g * Z.map g); have z := mrank_sylvester (1 - Y.map f * Z.map f) (Y.map f)
  rw [sub_add_cancel, mrank_one] at y; rw [Matrix.sub_mul, e, Matrix.one_mul, sub_self, mrank_zero] at z
  linarith [mrank_mul_le_left (Y.map g) (Z.map g)]

variable [Ground] {v : L.Place} {D : ℕ} {x x' : Ops}

theorem dist_graph (x y : Ops) : dist (toMap x).graph (toMap y).graph = 2 * ‖x - y‖ := by rw [graph_toMap, graph_toMap, Op.dist_graph]; rfl

theorem exists_integral (x : Ops) (pos : 0 < ε) : ∃ y : (integralOperators₂ v)ᵐᵒᵖ, ‖up y - x‖ ≤ tailOf .fst (toMap x).graph v 0 + ε := by
  obtain ⟨X, b, d⟩ := Degrees.dense.exists_dist_lt (toMap x).graph (show 0 < ε / 3 by positivity)
  obtain ⟨y, m, l⟩ := exists_section (v := v) b (show 0 < ε / 3 by positivity)
  refine ⟨op ⟨y, m⟩, ?_⟩
  have e := dist_graph (up (op ⟨y, m⟩)) x; have t := (abs_le.1 (abs_tailOf_sub_le .fst (toMap x).graph X v 0)).1
  have k := excess_triangle₄ y.graph X (toMap x).graph
  rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, Lin.Map.rk_graph, show (toMap (up _)).graph = y.graph from graph_asMap y] at e
  rw [tailOf_eq _ b] at t; rw [excess_eq_rank_sub_rank_inf₂ _ X, Op.rk_graph, inf_comm] at k
  linarith [excess_le_dist₂ X (toMap x).graph, dist_comm X (toMap x).graph]

variable (v) in
def typical : Set Ops := closure {x | Bdl.HasMap (toMap x) ∧ Tendsto (tail (dom (toMap x)) v) atTop (𝓝 0)} ∩
  {x | tailOf .snd (toMap x).graph v 0 = 1 - rk ((value v x).map .snd)}

theorem isClosed_typical : IsClosed (typical v) :=
  have c : Continuous fun x : Ops => (toMap x).graph := (LipschitzWith.of_dist_le_mul (K := 2) (by simp [dist_graph, dist_eq_norm])).continuous
  isClosed_closure.inter (isClosed_eq ((continuous_tailOf ..).comp c) (Continuous.comp (g := fun X => 1 - rk ((val v X).map .snd)) (by fun_prop) c))

theorem dense_setOf_hasMap_toMap : Dense {x : Ops | Bdl.HasMap (toMap x)} := fun x => Metric.mem_closure_iff.2 fun ε pos => by
  obtain ⟨X, b, d⟩ := Degrees.dense.exists_dist_lt (toMap x).graph (half_pos pos)
  have ex (Z : L.Sub Unit) := (Integers.rich (le_refl (Integers.constants L))).exists_isCompl (Maass.exchangeable_of_constants_le le_rfl Z)
  obtain ⟨C, c, h⟩ := ex (X.comap .inr); obtain ⟨E, e, k⟩ := ex ((X ⊓ C.comap .snd).map .fst)
  have g := Lin.Map.graph_ofGraph (X ⊓ C.comap .snd ⊔ E.map .inl) (by rw [Lin.Sub.map_sup, map_map_eq E _ _ 1, Lin.Sub.map_one, k.sup_eq_top]) <| eq_bot_iff.2 fun u m => by
    obtain ⟨a, p, _, ⟨z, q, rfl⟩, s⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 m)
    obtain rfl := eq_sub_of_add_eq s
    obtain rfl : z = 0 := k.1.le_bot ⟨⟨_, neg_mem p, by simp⟩, q⟩
    exact h.1.le_bot (by simpa using p)
  refine ⟨toMap.symm _, show Bdl _ from (congrArg (Lin.Map.graph ·) (toMap.apply_symm_apply _)).trans g ▸ Bdl.sup (Bdl.inf b (Class.comap _ c.1)) (Class.map _ e.1), ?_⟩
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ two_pos, ← dist_graph, dist_eq_two_mul_excess, Lin.Map.rk_graph, Lin.Map.rk_graph, toMap.apply_symm_apply, g]
  have p := dist_comap_le .inr (toMap x).graph X; have q := rk_sup_add_inf (X.comap .inr) C; have r := excess_comap_le₄ (.snd (ι := Unit)) ⊤ C
  simp only [Lin.Map.graph_functional, dist_of_le bot_le, h.sup_eq_top, h.inf_eq_bot, rk_bot, Lin.Sub.comap_top, excess_eq_rank_sub_rank_inf₂ ⊤ C, top_inf_eq] at p q r
  have : exc X (X ⊓ C.comap .snd ⊔ E.map .inl) ≤ exc ⊤ (C.comap (.snd (ι := Unit))) := by grw [← le_sup_left, excess_eq_rank_sub_rank_inf₂ X, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, ← le_top (a := X)]
  linarith [excess_triangle₄ (toMap x).graph X (X ⊓ C.comap .snd ⊔ E.map .inl), excess_le_dist₂ (toMap x).graph X]

theorem ae_typical (x : Ops) : ∀ᵐ v, x ∈ typical v := by
  obtain ⟨y, b, lim⟩ := mem_closure_iff_seq_limit.1 (dense_setOf_hasMap_toMap x)
  filter_upwards [ae_all_iff.2 fun n => ae_tendsto_tail (dom (toMap (y n))), ae_tailOf_zero .snd (toMap x).graph] with v h k
  exact ⟨mem_closure_of_tendsto lim (.of_forall fun n => ⟨b n, by simpa [sheafCorank, dom, Sheaf.sat_sheaf (b n)] using h n⟩), by simpa using! k⟩

variable (v) in
def IsTame (S : Set Ops) : Prop := S ⊆ typical v ∧ ∀ (a b) (X : Matrix (Fin a) (Fin b) Ops), (∀ p q, X p q ∈ S) → ∀ ε > 0,
  ∃ (Y : Matrix _ _ Ops) (Z : Matrix _ _ Ops), Y * Z * Y = Y ∧ ∀ p q, Y p q ∈ typical v ∧ Z q p ∈ typical v ∧ ‖X p q - Y p q‖ ≤ ε

theorem ae_isTame {S : Set Ops} (h : IsSeparable S) : ∀ᵐ v, IsTame v S := by
  obtain ⟨C, c, l⟩ := h
  have := c.to_subtype
  choose Z e using fun a b (Y : Fin a → Fin b → C) => exists_regular_matrix (of (Y · · |>.1))
  filter_upwards [ae_all_iff.2 fun x : C => ae_typical x, show ∀ᵐ v, ∀ a b Y p q, Z a b Y p q ∈ typical v by simp only [ae_all_iff, ae_typical, implies_true]] with v h k
  refine ⟨l.trans (closure_minimal (h ⟨·, ·⟩) isClosed_typical), fun a b X m ε pos => ?_⟩
  choose Y n d using fun p q => Metric.mem_closure_iff.1 (l (m p q)) ε pos
  exact ⟨_, _, e a b (⟨_, n · ·⟩), fun p q => ⟨h ⟨_, n p q⟩, k _ _ _ _ _, (dist_eq_norm ..).ge.trans (d p q).le⟩⟩

namespace Root
variable (ρ : Root D v)

def power (k : ℕ) : (integralOperators₂ v)ᵐᵒᵖ := op ρ.π ^ k

theorem power_comm (k y) : Commute (ρ.power k) y := (IsCentral.comm y.unop).op.pow_left k
theorem up_comm (k x) : Commute (up (ρ.power k)) x := congrArg op (Op.tensor (Op.apart_iff.2 (ρ.indep k (unop x)))).1.symm

theorem exists_scaled (h : x ∈ typical v) (pos : 0 < ε) : ∀ᶠ k in atTop, ∃ y, ‖up (v := v) y - x * up (ρ.power k)‖ ≤ ε := by
  obtain ⟨u, ⟨b, lim⟩, d⟩ := Metric.mem_closure_iff.1 h.1 (ε / 4) (by positivity)
  obtain ⟨a, a0, small⟩ := ((eventually_ge_atTop 0).and (lim.eventually_le_const (u := ε / 4) (by positivity))).exists
  obtain ⟨δ, δ0, big⟩ := ρ.exists_order
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).atTop_mul_const δ0).eventually ((eventually_gt_atTop a).and (eventually_ge_atTop (4 * a / ε)))] with k ⟨l, m⟩
  obtain ⟨y, n⟩ := exists_integral (v := v) (u * up (ρ.power (k + 1))) (ε := ε / 4) (by positivity)
  have p := lenTo_dom_le (y := unop u) (pow_mem ρ.π.2 (k + 1)) (graph_asMap _ ▸ b) (ρ.indep ..) (a0.trans l.le) ((big k).antisymm' (tail_le_one ..))
  have q := le_lenTo_sub (dom (asMap (unop u))) v a0 l.le
  rw [tailOf_eq _ (show Bdl.HasMap (toMap (u * _)) from (ρ.π ^ (k + 1)).2.bdl.comp b)] at n
  have : tail (dom (asMap (ρ.π.1 ^ (k + 1) * unop u))) v 0 ≤ ε / 2 := le_of_mul_le_mul_left (by
    rw [div_le_iff₀ pos] at m; grw [Nat.card_unique, Nat.cast_one, show tail (dom (asMap (unop u))) v a ≤ _ from small] at q
    all_goals linarith [lenTo_nonneg (dom (asMap (unop u))) v a, mul_nonneg a0 pos.le]) (a0.trans_lt l)
  refine ⟨y, (Neumann.triangle _ _ _).trans ((add_le_add (n.trans (add_le_add this le_rfl)) (Neumann.mul_sub_le ..)).trans ?_)⟩
  rw [sub_self, norm_zero, ← dist_eq_norm']; linarith

variable (θ : (integralOperators₂ v)ᵐᵒᵖ →+* N)

def extension : Subring (Ops × N) where
  carrier := {x | ∀ ε > 0, ∀ᶠ k in atTop, ∃ y, ‖up y - x.1 * up (ρ.power k)‖ ≤ ε ∧ ‖θ y - x.2 * θ (ρ.power k)‖ ≤ ε}
  zero_mem' _ p := .of_forall fun _ => ⟨0, by simp [p.le]⟩
  one_mem' _ p := .of_forall fun k => ⟨ρ.power k, by simp [p.le]⟩
  neg_mem' h ε p := (h ε p).mono fun k ⟨y, h⟩ => ⟨-y, by simpa only [map_neg, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_sub', Neumann.norm_neg] using h⟩
  add_mem' h k ε p := ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun k ⟨⟨y, a, b⟩, z, c, d⟩ => ⟨y + z, by
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_mul, add_sub_add_comm]; constructor <;> grw [Neumann.add_le] <;> linarith⟩
  mul_mem' {x x'} h k ε p := by
    obtain ⟨j, y, a, b⟩ := (h (ε / 4) (by positivity)).exists
    rw [← map_add_atTop_eq_nat j, eventually_map]
    filter_upwards [k (ε / 4) (by positivity)] with k ⟨z, c, d⟩
    have key {N : Type} [Ring N] [Norm N] [Neumann N] (θ : (integralOperators₂ v)ᵐᵒᵖ →+* N) {x x'} (a : ‖θ y - x * θ (ρ.power j)‖ ≤ ε / 4) (c : ‖θ z - x' * θ (ρ.power k)‖ ≤ ε / 4) :
        ‖θ (y * z) - x * x' * θ (ρ.power (k + j))‖ ≤ ε := by
      grw [show θ (y * z) - _ = (θ y - x * θ (ρ.power j)) * θ z + x * (θ z - x' * θ (ρ.power k)) * θ (ρ.power j) by
        simp [show ρ.power (k + j) = ρ.power k * ρ.power j from pow_add .., mul_sub, sub_mul, mul_assoc, ((ρ.power_comm j z).map θ).eq],
        Neumann.add_le, Neumann.mul_le_mid, Neumann.mul_le_left]; linarith
    exact ⟨y * z, key up.toRingHom a c, key θ b d⟩

theorem mem_extension (y) : (up y, θ y) ∈ ρ.extension θ := fun _ p => .of_forall fun k => ⟨y * ρ.power k, by simp [p.le]⟩

variable {ρ θ} (unit : IsUnit (θ (op ρ.π)))
include unit

theorem isUnit_power (k) : IsUnit (θ (ρ.power k)) := (map_pow θ ..).symm ▸ unit.pow k

theorem mrank_le (X : Matrix α β (ρ.extension θ)) : mrank (X.map (·.1.2)) ≤ mrank (X.map (·.1.1)) := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (half_pos pos) (Fintype.card α * Fintype.card β)
  obtain ⟨k, h⟩ := (eventually_all.2 fun p => eventually_all.2 fun q => (X p q).2 η pos).exists
  choose y a b using h
  have := mrank_mul_scalar ((X.map (·.1.2)).map (· * θ (ρ.power k))) ↑(isUnit_power unit k).unit⁻¹
  rw [show Matrix.map _ _ = X.map (·.1.2) by ext; simp [mul_assoc]] at this
  linarith [mrank_le_up θ (of y), mrank_mul_scalar (X.map (·.1.1)) (up (ρ.power k)), abs_le.1 (abs_mrank_le (X := (of y).map up) (Y := (X.map (·.1.1)).map (· * up (ρ.power k))) a),
    abs_le.1 (abs_mrank_le (X := (of y).map θ) (Y := (X.map (·.1.2)).map (· * θ (ρ.power k))) b)]

theorem norm_le {z z'} (h : (x, z) ∈ ρ.extension θ) (k : (x', z') ∈ ρ.extension θ) : ‖z - z'‖ ≤ ‖x - x'‖ := by
  simpa [mrank_unique] using mrank_le unit (of fun _ _ : Unit => ⟨_, sub_mem h k⟩)

theorem unique {z z'} (h : (x, z) ∈ ρ.extension θ) (k : (x, z') ∈ ρ.extension θ) : z = z' :=
  sub_eq_zero.1 (Neumann.eq_zero (((norm_le unit h k).trans (by simp)).antisymm (Neumann.nonneg _)))

theorem exists_value (h : x ∈ typical v) : ∃ z, (x, z) ∈ ρ.extension θ := by
  choose k y l using fun n : ℕ => (ρ.exists_scaled h (ε := 2⁻¹ ^ n / 2) (by positivity)).exists
  choose z e using fun n => (isUnit_power unit (k n)).unit.mulRight.surjective (θ (y n))
  have key (n j u) : ‖θ u - z n * θ (ρ.power j)‖ ≤ ‖up u - x * up (ρ.power j)‖ + 2⁻¹ ^ n / 2 := by
    rw [← norm_mul_unit (isUnit_power unit (k n)), sub_mul, ((ρ.power_comm ..).map θ).right_comm, show z n * θ _ = _ from e n, ← map_mul, ← map_mul, ← map_sub]
    grw [norm_le_up, show up (_ - _) = (up u - x * up (ρ.power j)) * up (ρ.power (k n)) - (up (y n) - x * up (ρ.power (k n))) * up (ρ.power j) by
      simp [sub_mul, (ρ.up_comm j _).right_comm], Neumann.sub_le (_ * _), Neumann.mul_le_left, Neumann.mul_le_left, l]
  obtain ⟨w, lim⟩ := Neumann.complete z fun n => by
    grw [← norm_mul_unit (isUnit_power unit (k (n + 1))), sub_mul, show z _ * θ _ = _ from e _, key, l, pow_succ]; linarith [show (0 : ℝ) ≤ 2⁻¹ ^ n by positivity]
  refine ⟨w, fun ε pos => (ρ.exists_scaled h pos).mono fun j ⟨u, l⟩ => ⟨u, l, ?_⟩⟩
  refine (ge_of_tendsto' ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).div_const 2).const_add ε).add lim) fun n => ?_).trans (by simp)
  grw [Neumann.triangle _ (z n * θ (ρ.power j)), key, l, ← sub_mul, Neumann.mul_le_left]

theorem mrank_eq {S} (h : IsTame v S) (X : Matrix α β (ρ.extension θ)) (m : ∀ p q, (X p q).1.1 ∈ S) : mrank (X.map (·.1.2)) = mrank (X.map (·.1.1)) := by
  suffices ∀ a b (X : Matrix (Fin a) (Fin b) (ρ.extension θ)), (∀ p q, (X p q).1.1 ∈ S) → mrank (X.map (·.1.1)) ≤ mrank (X.map (·.1.2)) from (mrank_le unit X).antisymm <| by
    simpa [← submatrix_map] using this _ _ (X.submatrix (Fintype.equivFin α).symm (Fintype.equivFin β).symm) fun _ _ => m ..
  refine fun a b X m => le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (half_pos pos) (Fintype.card (Fin a) * Fintype.card (Fin b))
  obtain ⟨Y, Z, e, k⟩ := h.2 a b (X.map (·.1.1)) m η pos
  choose y hy using fun p q => exists_value unit (k p q).1
  choose z hz using fun p q => exists_value unit (k q p).2.1
  have : mrank Y ≤ mrank (of y) := mrank_le_of_regular ((RingHom.fst ..).comp (ρ.extension θ).subtype) ((RingHom.snd ..).comp (ρ.extension θ).subtype) (mrank_le unit)
    (Y := of fun p q => ⟨_, hy p q⟩) (Z := of fun p q => ⟨_, hz p q⟩) e
  linarith only [this, small, abs_le.1 (abs_mrank_le (k · · |>.2.2)), abs_le.1 (abs_mrank_le (X := X.map (·.1.2)) (Y := of y) fun p q => (norm_le unit (X p q).2 (hy p q)).trans (k p q).2.2)]

end Root
end GaussianVarieties.Integral
