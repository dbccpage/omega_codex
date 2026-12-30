import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.LocalEquations
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] (B : Banded k Z G) {r ε : ℝ} {m : ℕ} {s t δ : ℝ≥0}

def Below (r : ℝ) (m : ℕ) (N : B.ring → ℝ) : Prop := ∀ x, N x ≤ r * B.depth m x ∧ 1 - N x ≤ r * (1 - B.depth m x)

theorem below_box (m) : B.Below 1 m (B.depth m) := by simp [Below]

variable {B} (ρ : B.ring →+* Op L)

def tail (t : ℝ≥0) : L.Sub Unit := limUnder (B.eqs t) (ρ · |>.range)

def rankAt (s t : ℝ≥0) (x : B.ring) : ℝ := exc (img (ρ x) (tail ρ s)) (tail ρ (s + t))

def corankAt (s t : ℝ≥0) (x : B.ring) : ℝ := exc (tail ρ s) (img (ρ x) (tail ρ s) ⊔ tail ρ (s + t))

variable {ρ}

theorem tendsto_excess₂ {α : Type} {l : Filter α} {X Y : α → L.Sub Unit} {U V} (a : Tendsto X l (𝓝 U)) (b : Tendsto Y l (𝓝 V)) :
    Tendsto (fun i => exc (X i) (Y i)) l (𝓝 (exc U V)) := by
  simp only [excess_eq_rank_sub_rank_inf₂]; exact ((continuous_rk.tendsto U).comp a).sub ((continuous_rk.tendsto (U ⊓ V)).comp (a.inf_nhds b))

theorem dist_img_le (a : Op L) (X Y) : dist (img a X) (img a Y) ≤ dist X Y := by grw [dist_eq_excess_add_excess, Stable.exc_img_img_le, Stable.exc_img_img_le, ← dist_eq_excess_add_excess]

theorem Below.one_le {N} (h : B.Below r m N) : 1 ≤ r := by linarith [h 1]

namespace Below
variable (h : B.Below r m (‖ρ ·‖))
include h

theorem corank_le (x) : 1 - ‖ρ x‖ ≤ r * lack B.μ x := (h x).2.trans (mul_le_mul_of_nonneg_left ((B.box m).corank_le (by positivity) x) (by linarith [h.one_le]))

theorem eventually_excess_range_le (t) (p : 0 < ε) : ∀ᶠ u in B.eqs t ×ˢ B.eqs t, ∀ a, exc (ρ (a * u.1)).range (ρ u.2).range ≤ ε := by
  have r0 := zero_le_one.trans h.one_le
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (3 * r)
  lift δ to ℝ≥0 using q.le
  obtain ⟨w, gen, near⟩ := ((eventually_generates (t := δ) m q).and (((tendsto_localEquations_mul (tendsto_fst.comp tendsto_snd) tendsto_fst).prodMk (tendsto_snd.comp tendsto_snd)).eventually
    (eventually_miss (B := B) (δ := δ) t q q)).curry).exists
  filter_upwards [near, eventually_unit.prod_inr _] with ⟨u, v⟩ near unit a
  obtain ⟨j, e, -⟩ := exists_solution (a * (u * w)) unit
  have x : _ ≤ r * δ := (h.corank_le (colon (a * (u * w)) v)).trans (mul_le_mul_of_nonneg_left (near a) r0)
  have y : _ ≤ r * (2 * δ) := (h w).2.trans (by gcongr; linarith [(Box.generates_one.1 gen).2, div_le_self δ.coe_nonneg (show 1 ≤ (m + 1 : ℝ) by simp)])
  have := Stable.exc_img_img_le (ρ (a * u)) ⊤ (ρ w * ρ (colon (a * (u * w)) v)).range
  rw [excess_of_ge₂ (a := ⊤) le_top, Op.rk_range, img_top, img_range, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc a, e, map_mul ρ v] at this
  exact (excess_mono₃ le_rfl Op.range_mul_le).trans (this.trans (by linarith [rank_sylvester (ρ w) (ρ (colon (a * (u * w)) v)), rk_le_one (⊤ : L.Sub Unit)]))

theorem tendsto (t) : Tendsto (ρ · |>.range) (B.eqs t) (𝓝 (tail ρ t)) := tendsto_nhds_limUnder <| cauchy_map_iff_exists_tendsto.1 <| cauchy_map_iff'.2 <|
  Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => by
    have := h.eventually_excess_range_le t (half_pos p)
    filter_upwards [this, tendsto_prod_swap.eventually this] with u a b
    simpa [dist_eq_excess_add_excess] using add_le_add (a 1) (b 1)

theorem tendsto_img (a t) : Tendsto (fun u => img a (ρ u).range) (B.eqs t) (𝓝 (img a (tail ρ t))) :=
  ((LipschitzWith.mk_one (dist_img_le a)).continuous.tendsto _).comp (h.tendsto t)

theorem keeps (a t) : Keeps (ρ a) (tail ρ t) := excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| le_of_forall_gt_imp_ge_of_dense fun _ p =>
  le_of_tendsto (tendsto_excess₂ ((h.tendsto_img _ t).comp tendsto_fst) ((h.tendsto t).comp tendsto_snd)) <| (h.eventually_excess_range_le t p).mono fun _ l => by simpa [img_range] using l a

theorem tendsto_shift (s t) : Tendsto (fun u => img (ρ u) (tail ρ s)) (B.eqs t) (𝓝 (tail ρ (s + t))) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p =>
  (((h.tendsto _).comp (tendsto_localEquations_mul (s := t) (t := s) tendsto_fst tendsto_snd)).eventually (Metric.closedBall_mem_nhds _ p)).curry.mono fun u l =>
    Metric.isClosed_closedBall.mem_of_tendsto (h.tendsto_img _ s) (by simpa [img_range, add_comm] using l)

theorem anti : Antitone (tail ρ) := fun s _ l => let ⟨t, e⟩ := exists_add_of_le l
  e ▸ excess_eq_zero₂.1 (tendsto_nhds_unique (tendsto_excess₂ (h.tendsto_shift s t) tendsto_const_nhds) (tendsto_const_nhds.congr fun _ => (excess_eq_zero₂.2 (h.keeps ..)).symm))

theorem tail_zero : tail ρ 0 = ⊤ := by
  simpa [eq_comm] using (h.tendsto 0).comp (f := fun _ : ℕ => 1) (x := atTop) (tendsto_localEquations_iff.2 ⟨by simp, fun m ε p => .of_forall fun _ => Box.generates_one.2 (by simp [p.le])⟩)
    |>.congr fun _ => (congrArg Op.range (map_one ρ))

theorem tail_last (l : m + 1 ≤ t) : tail ρ t = ⊥ := by
  refine bot_unique ((h.anti l).trans_eq (rk_eq_zero.1 ((rk_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))))
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p r
  refine le_of_tendsto ((continuous_rk.tendsto _).comp (h.tendsto _)) ((eventually_generates m q).mono fun u g => (h u).1.trans ?_)
  have := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ((Box.generates_one.1 g).1 0 le_rfl))
  rw [Box.K_zero _ (by positivity), img_top, zero_add, Box.rk_K _ ⟨by positivity, by simp⟩] at this
  nlinarith [h.one_le, show B.depth m u ≤ δ by simpa [div_self (Nat.cast_add_one_ne_zero (R := ℝ) m)] using this]

theorem rank_add_corank (s t x) : rankAt ρ s t x + corankAt ρ s t x = rk (tail ρ s) - rk (tail ρ (s + t)) := by
  rw [corankAt, excess_of_ge₂ (sup_le (h.keeps ..) (h.anti le_self_add)), rankAt, excess_eq_rank_sub_rank_inf₂]
  linarith [rk_sup_add_inf (img (ρ x) (tail ρ s)) (tail ρ (s + t))]

theorem corank_anti (δ x) : Antitone (corankAt ρ · δ x) := fun s _ l => by
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  have lim := h.tendsto_shift s t
  simp only [corankAt, add_right_comm s t]
  refine isClosed_Iic.mem_of_frequently_of_tendsto ((frequently_commute x).mono fun u c => ?_)
    (tendsto_excess₂ lim ((((LipschitzWith.mk_one (dist_img_le (ρ x))).continuous.tendsto _).comp lim).sup_nhds (h.tendsto_shift (s + δ) t)))
  rw [Function.comp, ← img_mul, ← (c.map ρ).eq, img_mul, ← img_sup]
  exact Stable.exc_img_img_le ..

theorem corankAt_le (s x) (l : δ ≤ m + 1) : corankAt ρ s δ x ≤ r * δ / (m + 1) * lack B.μ x := by
  have r0 := zero_le_one.trans h.one_le
  refine (h.corank_anti δ x zero_le).trans (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (2 * r)
  simp only [corankAt, h.tail_zero, img_top, zero_add]
  refine le_of_tendsto (tendsto_excess₂ tendsto_const_nhds (tendsto_const_nhds.sup_nhds (h.tendsto δ))) ?_
  filter_upwards [eventually_unit, eventually_generates m q] with u unit g
  obtain ⟨c, e⟩ := (isColon x unit).solves
  have sub {L : Lin} (a b c : Op L) : (a * b - c).range ≤ c.range ⊔ a.range := by
    grw [sub_eq_neg_add, ← mul_neg_one, Op.range_add_le, Op.range_mul_le, Op.range_mul_le]
  set J := B.box m
  have a : (J.ρ u).range ≤ (J.ρ (u * c - x)).range := by nth_rw 1 [← e]; grw [map_mul, Op.range_mul_le]
  have b : (J.ρ x).range ≤ (J.ρ (u * c - x)).range := le_trans (by simp) ((sub (J.ρ u) (J.ρ c) _).trans (sup_le le_rfl a))
  obtain ⟨into, onto⟩ := Box.generates_one.1 g
  specialize into 0 le_rfl
  have layer := J.layer x le_rfl δ.coe_nonneg l
  rw [J.K_zero (by positivity), img_top] at layer into
  grw [b, excess_triangle₄ _ (J.ρ u).range, excess_of_ge₂ a, sub_zero, Op.rk_range, Op.rk_range] at layer
  rw [zero_add] at into
  grw [← sub (ρ u) (ρ c), excess_of_ge₂ le_top, rk_le_one, Op.rk_range, ← map_mul, ← map_sub, (h _).2, ← small,
    show 1 - B.depth m (u * c - x) ≤ δ / (m + 1) * lack B.μ x + 2 * η by rw [lack_eq, probReal_univ]; linarith]
  exact le_of_eq (by ring)

end Below
end FormsAsCovers.Summit.Prime.Banded
