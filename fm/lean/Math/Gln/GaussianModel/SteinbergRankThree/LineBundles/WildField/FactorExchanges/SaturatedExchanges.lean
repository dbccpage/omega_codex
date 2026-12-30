import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.FactorExchanges.FromGenerators

noncomputable section
namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Equiv Filter Topology
open GaussianFoundations.Laurent (Op Products)

variable {K : Lin} [Tensor K] [ValuedField K] {g : Perm Site} {R : Set Site}

private def lift (a : Bop K) : Op K := (Op.exists_graph.2 ⟨a.val.graph_total, a.val.graph_functional⟩).choose

private theorem graph_lift (a : Bop K) : (lift a).graph = a.val.graph := (Op.exists_graph.2 ⟨a.val.graph_total, a.val.graph_functional⟩).choose_spec

private theorem lift_apply (a : Bop K) (x) : lift a x = a.val (fun _ => x) () := (Op.rel_graph (v := fun _ => x)).1 (by rw [graph_lift, Lin.Map.rel_graph])

def asOp : Bop K →+* Op K := .mk' ⟨⟨lift, by ext; simp [lift_apply]⟩, fun _ _ => by ext; simp [lift_apply]⟩ fun _ _ => by ext; simp [lift_apply]

@[simp] theorem graph_asOp (a : Bop K) : (asOp a).graph = a.val.graph := graph_lift a

@[simp] theorem asOp_smul (g : Perm Site) (a : Bop K) : asOp (g • a) = g • asOp a := Op.graph_inj.1 (by simp)

@[simp] theorem asOp_inj {a b : Bop K} : asOp a = asOp b ↔ a = b := by
  rw [← Op.graph_inj, graph_asOp, graph_asOp, Lin.Map.graph_injective.eq_iff, Bop.ext_iff]

@[simp] theorem norm_asOp (a : Bop K) : ‖asOp a‖ = a.rank := by
  have := Op.dist_graph (x := asOp a) (y := asOp 0)
  rw [graph_asOp, graph_asOp, Bop.dist_graph] at this; simpa using this.symm

theorem denseRange_asOp : DenseRange (asOp (K := K)) := Metric.denseRange_iff.2 fun x ε p => by
  obtain ⟨a, l⟩ := Bop.exists_near (.ofGraph _ x.graph_fst x.graph_inr) (half_pos p)
  have := Lin.Map.dist_graph a.val (.ofGraph _ x.graph_fst x.graph_inr)
  rw [Lin.Map.graph_ofGraph, ← graph_asOp, Op.dist_graph_eq, dist_comm] at this
  exact ⟨a, by linarith⟩

variable [Datum]

theorem exists_asOp_of_const {x : Op K} (h : Data.const x.graph) : ∃ a : Bop K, ‖a‖ ≤ 1 ∧ asOp a = x := by
  let σ := (red.toPPoint (Data.const (K := K))).toPartialFieldEmb fun _ _ _ _ x y => by simp [← red_sup_const x y]
  have e : red (x.graph.map .fst) = (red x.graph).map .fst := σ.map_map .fst h
  obtain ⟨a, i, e⟩ := exists_integral_graph (R := x.graph) (by simp [← e]) (by simp)
  exact ⟨.mk a ⟨0, i⟩, Bop.norm_le_one_iff.2 i, Op.graph_inj.1 ((graph_asOp _).trans e)⟩

theorem exists_near_swap (c : R.Countable) (f : ∀ s ∈ R, g s = s) {α : Type} [Finite α] (a : α → Bop K) {ε : ℝ} (p : 0 < ε) :
    ∃ θ η : Bop K, ‖θ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ θ * η = 1 ∧ θ.On Rᶜ ∧ ∀ n, (θ * a n - g • a n * θ).rank ≤ ε := by
  obtain ⟨_, k, o, q, d⟩ := const_isRich.exists_swap_family (fun n => const_compatibility (asOp (a n)).graph) g c f p
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := Op.exists_unit q
  have e : u⁻¹.1.graph = u.1.graph.relSymm := by
    ext x; rw [← Sum.elim_comp_inl_inr x]
    change Lin.Sub.Rel .. ↔ Lin.Sub.Rel ..
    simp only [Lin.Sub.rel_relSymm, Op.rel_graph]
    constructor <;> intro h <;> simp only [← h, ← Op.mul_apply, u.mul_inv, u.inv_mul, Op.one_apply]
  obtain ⟨θ, l, t⟩ := exists_asOp_of_const k
  obtain ⟨η, l', t'⟩ := exists_asOp_of_const (x := u⁻¹.1) (e ▸ Class.relSymm _ k)
  refine ⟨θ, η, l, l', asOp_inj.1 (by simp [t, t']), by rwa [Bop.On, ← graph_asOp, t], fun n => ?_⟩
  have := d n
  rw [(Op.turn_graph u.isUnit (y := asOp (θ * a n * η))).2 (by simp [t, t']), ← Op.graph_smul, Op.dist_graph, ← asOp_smul, ← map_sub, norm_asOp] at this
  rw [show θ * a n - g • a n * θ = (θ * a n * η - g • a n) * θ from asOp_inj.1 (by simp [sub_mul, t, t'])]
  exact (Bop.rank_mul_le_left ..).trans (by linarith)

variable [SaturatedField K]

theorem exists_integral_swap (c : R.Countable) (f : ∀ s ∈ R, g s = s) {α : Type} [Countable α] (a : α → Bop K) :
    ∃ θ : (Bop K)ˣ, ‖θ.1‖ ≤ 1 ∧ ‖θ⁻¹.1‖ ≤ 1 ∧ θ.1.On Rᶜ ∧ ∀ n, θ * a n = g • a n * θ := by
  classical
  choose θ η b b' i o r using fun t : Finset α × ℕ => exists_near_swap c f (fun n : t.1 => a n) (Nat.one_div_pos_of_nat (n := t.2))
  let ψ := FreeRing.lift (Sum.elim (cond · θ η) fun (n : α ⊕ α) _ => n.elim a (g • a))
  let v := ψ.rangeRestrict ∘ .of
  have := ψ.rangeRestrict_surjective.countable
  have B (p) : ∃ C, ∀ t, ‖ψ p t‖ ≤ C := p.induction_on ⟨1, by simp⟩
    (by rintro ((_ | _) | n); exacts [⟨1, by simp [ψ, b']⟩, ⟨1, by simp [ψ, b]⟩, ⟨‖n.elim a (g • a)‖, by simp [ψ]⟩])
    (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun t => by rw [map_add]; exact norm_add_le_of_le (h t) (k t)⟩)
    fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun t => by rw [map_mul]; exact norm_mul_le_of_le (h t) (k t)⟩
  obtain ⟨φ, k⟩ := Bop.exists_limit (.of (atTop ×ˢ atTop)) ψ.range (by rintro _ ⟨p, rfl⟩; exact (B p).imp fun _ => .of_forall)
    (fun X => if X.1 = θ then Rᶜ else .univ) (fun _ => .of_forall fun t => by split_ifs with e; exacts [e ▸ o t, on_univ _]) Set.countable_empty
  choose on norm rank const _ using k
  have e : φ (v (.inl true)) * φ (v (.inl false)) = 1 := by rw [← map_mul]; exact const _ _ (by simp [v, ψ, i])
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, norm _ _ (by simp [v, ψ, b]), norm _ _ (by simp [v, ψ, b']),
    by convert on (v (.inl true)); simp [v, ψ], fun n => ?_⟩
  rw [← const (v (.inr (.inr n))) (g • a n) (by simp [v, ψ]), ← const (v (.inr (.inl n))) (a n) (by simp [v, ψ]), Units.val_mk, ← map_mul, ← map_mul,
    ← sub_eq_zero, ← map_sub, ← Bop.rank_eq_zero]
  refine (Bop.rank_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => rank _ _ (Ultrafilter.of_le _ ?_))
  filter_upwards [(eventually_ge_atTop ({n} : Finset α)).prod_mk (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)] with t h
  simpa [v, ψ] using (r t ⟨n, by simpa using h.1⟩).trans h.2

instance products_of_saturated : Products K := by
  refine ⟨const_isRich.packings.mono le_top, fun g R ι _ X c f _ => ?_⟩
  have _ n := Fintype.ofFinite (ι n)
  have null n : ∃ A : ι n → ι n → Op K, Op.null A = X n := by
    obtain ⟨e, m, p, -⟩ := exists_proj_act (ball 0) (X n)
    obtain ⟨A, h⟩ := Op.exists_matrix (Γ := (e - 1).graph) (by simp) (by simp [eq_comm])
    refine ⟨A, ?_⟩; ext v
    exact (show _ ↔ e v = v by simpa [sub_eq_zero] using (h v 0).symm).trans ⟨(· ▸ m v), p v⟩
  choose A e using null
  have near (x : Op K) : ∃ a : ℕ → Bop K, x ∈ closure (.range (asOp ∘ a)) := by
    choose a h using Metric.mem_closure_range_iff_nat.1 (denseRange_asOp x)
    exact ⟨a, Metric.mem_closure_range_iff_nat.2 fun n => ⟨n, h n⟩⟩
  choose a m using near
  obtain ⟨θ, -, -, o, h⟩ := exists_integral_swap c f fun p : ℕ × Σ n, ι n × ι n => a (A p.2.1 p.2.2.1 p.2.2.2) p.1
  have u := θ.isUnit.map asOp
  refine ⟨_, trivial, by rwa [graph_asOp], Op.isPacking_graph.2 u, fun n => ?_⟩
  rw [← e]
  refine Op.null_mem (P := .equalizer (Op.turnEmb u).toHom (perm g).toHom) fun i j =>
    closure_minimal (Set.range_subset_iff.2 fun k => ?_) ((closed_equalizer _ _ _).preimage Op.continuous_graph) (m (A n i j))
  exact ((Op.turn_graph u).2 (by simpa using congrArg asOp (h (k, ⟨n, i, j⟩)))).trans (Op.graph_smul g)

end SteinbergRankThree.Bundles
