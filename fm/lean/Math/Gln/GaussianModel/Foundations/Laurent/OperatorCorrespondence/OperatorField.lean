import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.OperatorField
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Filter Topology
open Galois (SubField SitedFieldEmbedding turn)

theorem exists_isCompl_of_near {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α]
    (h : ∀ (a : α), ∀ ε > 0, ∃ c, rk (a ⊓ c) ≤ ε ∧ exc ⊤ (a ⊔ c) ≤ ε) (a : α) : ∃ c, IsCompl a c := by
  let D (c : α) := rk (a ⊓ c) + exc ⊤ (a ⊔ c)
  have step (n : ℕ) (c : α) : ∃ c', D c' ≤ 2⁻¹ ^ n ∧ dist c c' ≤ D c + 2⁻¹ ^ n := by
    obtain ⟨b, b1, b2⟩ := h (a ⊓ c) (2⁻¹ ^ n / 4) (by positivity)
    obtain ⟨d, d1, d2⟩ := h (a ⊔ c ⊓ b) (2⁻¹ ^ n / 4) (by positivity)
    have t := dist_triangle_left c (c ⊓ b ⊔ d) (c ⊓ b)
    rw [dist_of_le (inf_le_left : c ⊓ b ≤ c), dist_of_le (le_sup_left : c ⊓ b ≤ c ⊓ b ⊔ d)] at t
    have p := rk_sup_add_inf (a ⊔ c ⊓ b) d
    have top (x : α) := rk_mono (le_top (a := x))
    refine ⟨c ⊓ b ⊔ d, ?_⟩
    simp only [D, exc, top_sup_eq, sup_assoc, inf_assoc] at b1 b2 d2 p ⊢
    constructor <;> linarith [rk_sup_le (a ⊓ c) b, rk_sup_add_inf c b, top (c ⊔ b), rk_sup_add_inf a c, rk_sup_add_inf a (c ⊓ b),
      rk_sup_add_inf a (c ⊓ b ⊔ d), rk_sup_le (c ⊓ b) d, top (a ⊔ (c ⊓ b ⊔ d))]
  choose f small near using step
  let c (n : ℕ) : α := n.rec (f 0 a) fun n => f (n + 1)
  have s n : D (c n) ≤ 2⁻¹ ^ n := by cases n <;> apply small
  obtain ⟨x, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := c) 2⁻¹ (3 / 2) (by norm_num) fun n =>
    (near (n + 1) (c n)).trans (by linear_combination s n)
  have z : D x ≤ 0 := le_of_tendsto_of_tendsto' (((by fun_prop : Continuous D).tendsto x).comp l)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) s
  have := (add_eq_zero_iff_of_nonneg (rk_nonneg _) (exc_nonneg ..)).1 (z.antisymm (add_nonneg (by simp) (by simp)))
  exact ⟨x, .of_eq (by simpa using this.1) (by simpa using this.2)⟩

variable {L : Lin} {ι : Type} [Finite ι]

theorem HasProducts.rich [Sited L] {F : SubField L} (h : HasProducts F) : F.Rich :=
  ⟨h.packings, fun g R c f _ _ X x _ p => (h.swaps g R (fun _ => X) c f fun _ => x).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, by simpa [d 0]⟩⟩

variable [Tensor L] [Complete L]

theorem exists_isCompl_of_richOperatorField (r : (⊤ : SubField L).Rich) (X : L.Sub ι) : ∃ Y, IsCompl X Y :=
  exists_isCompl_of_near (fun X _ p => (SubField.complement (X := X) le_rfl r.1 r.2 trivial p).imp fun _ h => h.2) X

instance [Products L] : ComplementedLattice (L.Sub ι) := ⟨exists_isCompl_of_richOperatorField Products.out.rich⟩

namespace Op
variable {x y : Op L}

theorem regular [Products L] (x : Op L) : ∃ y, x * y * x = x := by
  obtain ⟨e, i, r, -⟩ := exists_proj (exists_isCompl x.range).choose_spec
  obtain ⟨f, j, -, k⟩ := exists_proj (exists_isCompl x.ker).choose_spec.symm
  replace k a : f a = 0 ↔ x a = 0 := by simpa using SetLike.ext_iff.1 k fun _ => a
  have R v w : (f.graph.relComp (x.graph.relSymm.relComp e.graph)).Rel v w ↔ ∃ a, e (v ()) = x a ∧ f a = w () := by
    simp [exists_unit_fun, eq_comm]
  obtain ⟨y, g⟩ := exists_graph.2 ⟨top_unique fun v _ => mem_map_fst.2 <|
      let ⟨a, h⟩ := mem_range.1 (r.le (x := e ∘ v) (by simp)); ⟨fun _ => f a, (R ..).2 ⟨a, h.symm, rfl⟩⟩,
    bot_unique fun w h => by
      obtain ⟨a, p, q⟩ := (R 0 w).1 (by simpa only [← relImage_bot, mem_relImage, Lin.Sub.mem_bot, exists_eq_left] using h)
      exact unit_fun_eq.2 (q ▸ (k a).2 (by simp [← p]))⟩
  refine ⟨y, ext fun a => ?_⟩
  have p := (R (fun _ => x a) fun _ => f a).2 ⟨a, (mem_range_idem (v := fun _ => x a) i).1 (by simp [r]), rfl⟩
  rw [← g, rel_graph] at p
  simpa [p, idem_apply j, sub_eq_zero] using k (f a - a)

abbrev normed : NormedAddCommGroup (Op L) := AddGroupNorm.toNormedAddCommGroup {
  toFun x := ‖x‖
  map_zero' := by simp [← rk_range]
  add_le' _ _ := (rk_mono range_add_le).trans (rk_sup_le ..)
  neg' x := congrArg rk (le_antisymm (by simpa using range_mul_le (x := x) (y := -1)) (by simpa using range_mul_le (x := -x) (y := -1)))
  eq_zero_of_map_eq_zero' x h := ext fun a => congrFun ((rk_eq_zero.1 h).le (x := fun _ => x a) (by simp)) () }

instance instMetricSpace : MetricSpace (Op L) := normed.toMetricSpace

omit [Complete L] in
theorem dist_graph_eq : dist x.graph y.graph = 2 * dist x y := by let _ := normed (L := L); rw [dist_graph, dist_eq_norm]

omit [Complete L] in
theorem isUniformEmbedding_graph : IsUniformEmbedding (graph (L := L)) :=
  (AntilipschitzWith.of_le_mul_dist (K := 2⁻¹) (by simp [dist_graph_eq])).isUniformEmbedding
    (LipschitzWith.of_dist_le_mul (K := 2) (by simp [dist_graph_eq])).uniformContinuous

omit [Complete L] in
@[fun_prop] theorem continuous_graph : Continuous (graph (L := L)) := isUniformEmbedding_graph.uniformContinuous.continuous

instance [Products L] : OpField (Op L) where
  dist_eq _ _ := rfl
  norm_one := by simp [← rk_range]
  rank_mul_le_left _ _ := rk_mono range_mul_le
  rank_mul_le_right x y := by simpa only [rk_ker, sub_le_sub_iff_left] using rk_mono (show y.ker ≤ (x * y).ker from fun _ => by simp +contextual)
  rank_add {e f} i j p q := by
    have : e.range ⊓ f.range = ⊥ := bot_unique fun v ⟨a, b⟩ => unit_fun_eq.2 <| by
      rw [← (mem_range_idem i).1 a, ← (mem_range_idem j).1 b, ← mul_apply, p]; rfl
    simpa [this, ← range_add i j p q] using rk_sup_add_inf e.range f.range
  regular := regular
  complete := isUniformEmbedding_graph.completeSpace <| IsClosed.isComplete <| by
    simp only [Set.range, exists_graph]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  lies := Nominal.lies
  tensor := tensor
  exists_fraction := by
    obtain ⟨Φ, p, -⟩ := (Products.out (L := L)).packings Bool
    obtain ⟨e, -, r, -⟩ := exists_proj (exists_isCompl (packBase Φ)).choose_spec
    exact ⟨e, by rw [← rk_range, r, p.rk_base]; norm_num⟩
  swaps g T x c f := by
    obtain ⟨_, -, o, p, e⟩ := Products.out.swaps g T (fun n => (x n).graph) c f fun _ => trivial
    obtain ⟨θ, u, rfl⟩ := exists_unit p
    exact ⟨θ, u, lies_iff.2 o, fun n => (turn_graph u).1 (by simp [e])⟩

end Op
end GaussianFoundations.Laurent
