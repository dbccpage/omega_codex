import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.CountableFactors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.RelativeRank
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c]
  {θ φ ψ : Y → ℝ} {a b s ε : ℝ} {i n : ℕ}

structure Nice (φ : Y → ℝ) : Prop where
  profile : IsProfile φ
  continuous : Continuous φ

namespace Nice
variable (h : Nice φ)
include h

theorem isOpen : IsOpenProfile φ := .of_continuous h.1 h.2
theorem smul (p : 0 ≤ s) : Nice (s • φ) := ⟨h.1.smul p, h.2.const_smul s⟩
theorem shift (u) : Nice (Y.shift u φ) := ⟨h.1.shift u, h.2.comp (continuous_mul_const _)⟩

theorem exists_near (p : 0 < ε) : ∃ ψ, Nice ψ ∧ Within φ ψ ∧ ∀ σ, ψ σ ≤ φ σ + ε := by
  obtain ⟨f, one, -, c, l⟩ := exists_continuous_one_zero_of_isCompact h.1.3 isClosed_empty (Set.disjoint_empty _)
  have q := Nice.smul ⟨⟨(l · |>.1), f.continuous.integrable_of_hasCompactSupport c, c⟩, f.continuous⟩ p.le
  exact ⟨_, ⟨h.1.add q.1, h.2.add q.2⟩, ⟨h.1, h.2, fun σ m => by simpa [one m]⟩, fun σ => add_le_add le_rfl (mul_le_of_le_one_right p.le (l σ).2)⟩

theorem within (p : 0 < ε) : Within (fun σ => max (φ σ - ε) 0) φ := by
  have k := h.2
  have sub : tsupport (fun σ => max (φ σ - ε) 0) ⊆ {σ | ε ≤ φ σ} := closure_minimal (fun σ n => le_of_lt (by simpa using n)) (isClosed_le continuous_const k)
  have c : HasCompactSupport fun σ => max (φ σ - ε) 0 := h.1.3.mono fun σ n => (p.trans_le (sub (subset_tsupport _ n))).ne'
  exact ⟨⟨fun _ => le_max_right .., Continuous.integrable_of_hasCompactSupport (by fun_prop) c, c⟩, by fun_prop, fun σ m => max_lt (sub_lt_self _ p) (p.trans_le (sub m))⟩
end Nice

structure Onto (Z Y : GaussianFoundations.Flow) extends Z →ₜ* Y where
  onto : Function.Surjective toFun
  pos (u) : Y.pos (toFun u) = Z.pos u

namespace Onto
instance : FunLike (Onto Z Y) Z Y := ⟨(·.1), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact DFunLike.coe_injective h⟩
instance : MonoidHomClass (Onto Z Y) Z Y := { map_mul q := map_mul q.1, map_one q := _root_.map_one q.1 }
instance : ContinuousMapClass (Onto Z Y) Z Y := ⟨(·.1.continuous)⟩
variable (q : Onto Z Y)

theorem surjective : Function.Surjective q := q.onto
@[simp] theorem pos_map (u) : Y.pos (q u) = Z.pos u := q.pos u

open MeasureTheory in
theorem measurePreserving : MeasurePreserving q := by
  have m := (map_continuous q).measurable
  have : (volume.map q).IsMulLeftInvariant := isMulLeftInvariant_map ⟨q, map_mul q⟩ m q.surjective
  exact ⟨m, Y.eq_volume _ ⟨Y.measurePreserving_pos.1, by rw [Measure.map_map Y.measurePreserving_pos.1 m]; simpa [Function.comp_def] using Z.measurePreserving_pos.2⟩⟩
end Onto

structure CurveEmbeddingData (k : FactorDiagonalFamily e) (c : GaussianFoundations.Curve L' Z) where
  dom : SubField L
  emb : PartialFieldEmb dom L'
  q : Onto Z Y
  mem_K (n : ℕ) {φ : Y → ℝ} : IsProfile φ → dom ((k.F n).K φ)
  mem_alg {ι : Type} [Finite ι] {X : L.Sub ι} : dom X → c.Alg (emb X)
  tr (n : ℕ) (u) {φ : Y → ℝ} : IsProfile φ → c.tr u (emb ((k.F n).K φ)) = emb ((k.F n).K (Y.shift (q u) φ))
  ht_le {X : L.Sub Unit} : dom X → Bdl X → Bdl (emb X) ∧ ht (emb X) ≤ ht X
  mem_Γ (m n i : ℕ) (t : ℚ) : letI D := (k.F m).Γ ((k.F n).K (Y.shift (Y.real t) (k.γ i))); dom D ∧ c.C (emb D)
  mem_T (n : ℕ) {w} : w ∈ insert 1 (Set.range (mass ∘ Sum.elim k.α k.γ)) → dom ((k.F n).T w) ∧ c.C (emb ((k.F n).T w))

namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c)

theorem alg (n) (p : IsProfile φ) : c.Alg (g.emb ((k.F n).K φ)) := g.mem_alg (g.mem_K n p)

def K (n : ℕ) (φ : Y → ℝ) := g.emb ((k.F n).K φ)

theorem auxProperty_equation (f : e.square.Fin φ) : Bdl (g.K n φ) := (g.ht_le (g.mem_K n f.profile) ((k.F n).bundle_kernel_of_finite f)).1

theorem anti (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : g.K n ψ ≤ g.K n φ := g.emb.mono (g.mem_K n q) (g.mem_K n p) ((k.F n).K_anti p q l)

theorem rk_K (p : IsProfile φ) : (n + 1) * (1 - rk (g.K n φ)) = min (mass φ) (n + 1) := by
  rw [K, g.emb.rk_eq (g.mem_K n p), ← k.width, mul_sub, (k.F n).rk_K p]; grind

def low (φ : Y → ℝ) (a : ℝ) (i n : ℕ) : ℝ := (n + 1) * reach c (g.K n (k.α i)) (g.K n φ) a

theorem low_mem (p : IsProfile φ) : g.low φ a i n ∈ Set.Icc 0 (mass (k.α i)) :=
  have d := k.diagonal i; have h := reach_mem (g.alg n d.thin.1) (g.auxProperty_equation d.fin) (g.alg n p) a
  ⟨mul_nonneg (by positivity) h.1, (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans ((g.rk_K d.thin.1).trans_le (min_le_left ..))⟩

theorem low_le (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) (h : b ≤ a) : g.low ψ b i n ≤ g.low φ a i n := mul_le_mul_of_nonneg_left
  ((reach_le (g.alg n (k.diagonal i).thin.1) (g.alg n q) (g.alg n p) h).trans_eq (add_eq_left.2 (excess_eq_zero₂.2 (g.anti p q l)))) (by positivity)

def Deep (φ : Y → ℝ) (a : ℝ) : Prop := ∀ᶠ i in atTop, Tendsto (g.low φ a i) atTop (𝓝 0)

variable {g} in
theorem Deep.mono (d : g.Deep φ a) (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) (h : b ≤ a) : g.Deep ψ b :=
  Eventually.mono d fun _ => squeeze_zero (fun _ => (g.low_mem q).1) fun _ => g.low_le p q l h

theorem eventually_deep (t : ℚ) (w : Within θ ψ) (o : IsOpenProfile ψ) (pos : 0 < mass θ) : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i a, k.α i ≤ Real.exp t • k.α j →
    reach c (g.K n (k.α i)) (g.K n (Real.exp t • θ)) (Real.exp t * a) < 1 - rk (g.K n (k.α i)) → g.Deep ψ a := by
  obtain ⟨u, eq⟩ := g.q.surjective (Y.real t)
  obtain ⟨δ, tri, d⟩ := ((eventually_triangle e (w.shift (Y.real t)) (o.shift _)).and self_mem_nhdsWithin).exists
  filter_upwards [FactorDiagonalFamily.eventually_le (half_pos d)] with j small
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (Real.exp t • θ) + comass (Y.shift (Y.real t) (k.γ j)))] with n wide i a le some
  obtain ⟨η, z, lead⟩ := Factor.leading_shift e.square (k.within j) (k.fin j).1
  filter_upwards [FactorDiagonalFamily.eventually_le z] with l thin
  have nice := Nice.smul ⟨w.profile, w.continuous⟩ (Real.exp_nonneg t); have x := k.diagonal l; have y := k.diagonal i; have zero := (IsOpenProfile.zero (Z := Y)).profile
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (g.low_mem o.profile).1, fun ε p => ?_⟩
  have ex := (k.triangle n).exchange tri nice.1 nice.2 (fun σ => by simp [Flow.pullback, Flow.shift, Flow.exp, Y.real_comm, Flow.pos_real]) (by rw [mass_smul]; positivity)
    (((k.thin j).mono (by linarith)).shift (Y.real t)) ((k.fin j).shift _).1 (by linarith [k.width n]) (mul_pos (sub_pos.2 some) (half_pos p))
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).eventually ex, eventually_ne_atTop n] with m ex ne
  replace ex := (ex _ (k.width m) (k.disjoint ne)).1
  obtain ⟨mem, const⟩ := g.mem_Γ n m j t
  have A := g.mem_K m (x.thin.1.shift (Y.real t)); have B := g.mem_K n y.thin.1
  have out (φ) (p : IsProfile φ) := g.emb.on (g.mem_K n p) (On.mono ((k.F n).on_K φ) (k.disjoint ne).subset_compl_left)
  have key := reach_mul_le (g.alg m (x.thin.1.shift (Y.real t))) (g.auxProperty_equation (x.fin.shift _).1) (g.alg m (o.profile.shift (Y.real t))) (g.alg n y.thin.1) (g.auxProperty_equation y.fin) (g.alg n nice.1) const
    ((g.emb.mono mem (Class.sup _ A B) (by
      have := lead (k.disjoint ne) (Y.real t) ((x.thin.mono thin).shift (Y.real t)) zero zero
      rw [one_mul, adj_shift, (k.diagonal j).adj, show Y.shift (Y.real t) (Y.pullback (Y.real t) (k.α j)) = Real.exp t • k.α j by
        ext; simp [Flow.pullback, Flow.shift, Flow.exp, Y.real_comm, Flow.pos_real]] at this
      grw [← (k.F n).K_anti y.thin.1 ((k.diagonal j).thin.1.smul (Real.exp_nonneg t)) le]; simpa using this)).trans_eq (g.emb.map_sup A B))
    (g.emb.on A ((k.F m).on_K _)) (g.emb.on (g.mem_K m (o.profile.shift _)) ((k.F m).on_K _)) (out _ y.thin.1) (out _ nice.1) (Real.exp t * a)
  have same : g.low ψ a l m = (m + 1) * reach c (g.K m (Y.shift (Y.real t) (k.α l))) (g.K m (Y.shift (Y.real t) ψ)) (Real.exp t * a) := by
    rw [low, reach, reach, K, K, K, K, ← eq, ← g.tr m u x.thin.1, ← g.tr m u o.profile, show Real.exp t = Z.exp u by simp [Flow.exp, ← g.q.pos_map, eq, Flow.pos_real],
      c.drift_tr (g.alg m x.thin.1) (g.alg m o.profile), (c.tr u).rk_eq (g.alg m x.thin.1), (c.tr u).rk_eq (g.alg m o.profile)]
  rw [← g.emb.map_sup mem (g.mem_K n nice.1), g.emb.exc_apply_apply (g.mem_K m (o.profile.shift _)) (Class.sup _ mem (g.mem_K n nice.1))] at key
  rw [same]; unfold K at some ex ⊢
  exact (le_of_mul_le_mul_left (by linear_combination (m + 1 : ℝ) * key + ex) (sub_pos.2 some)).trans_lt (half_lt_self p)

theorem exists_deep (h : Nice ψ) (pos : 0 < ψ 1) : ∃ a > 0, g.Deep ψ a := by
  have w := h.within (half_pos pos); have one : 0 < max (ψ 1 - ψ 1 / 2) 0 := by simpa
  obtain ⟨i, deep, le⟩ := ((g.eventually_deep 0 w h.isOpen (mass_pos w.profile w.continuous one)).and (k.eventually_below w.profile w.continuous one)).exists
  obtain ⟨n, deep⟩ := deep.exists
  have d := k.diagonal i; have x := g.alg n d.thin.1; have y := g.alg n w.profile
  have r := pos_of_mul_pos_right ((lt_min d.mass_pos n.cast_add_one_pos).trans_eq (g.rk_K d.thin.1).symm) n.cast_add_one_pos.le
  obtain ⟨a, l, p⟩ := ((((c.continuousWithinAt_drift x y 0).mono Set.Ioi_subset_Ici_self).eventually_lt_const
    (((c.drift_zero x y).trans (excess_of_ge₂ (g.anti d.thin.1 w.profile le))).trans_lt (sub_lt_sub_right (sub_pos.1 r) _))).and self_mem_nhdsWithin).exists
  exact ⟨a, p, deep i a (by simp) (by simp only [Rat.cast_zero, Real.exp_zero, one_smul, one_mul, reach, K] at l ⊢; linarith)⟩

variable {g}

theorem Deep.scale (d : g.Deep φ a) (t : ℚ) (w : Within (Real.exp t • φ) ψ) (o : IsOpenProfile ψ) (pos : 0 < mass φ) : g.Deep ψ (Real.exp t * a) := by
  obtain ⟨j, deep⟩ := (g.eventually_deep (-t) w o (by rw [mass_smul]; positivity)).exists
  have x := k.diagonal j; have nice := Nice.smul ⟨x.thin.1, x.continuous⟩ (Real.exp_nonneg (-t : ℚ))
  obtain ⟨i, lim, le⟩ := (Eventually.and d (k.eventually_below nice.1 nice.2 (mul_pos (Real.exp_pos _) x.pos))).exists
  obtain ⟨n, deep, l⟩ := (deep.and (lim.eventually_lt_const (lt_min (k.diagonal i).mass_pos one_pos))).exists
  refine deep i _ le (lt_of_mul_lt_mul_left ?_ n.cast_add_one_pos.le)
  rw [g.rk_K (k.diagonal i).thin.1, Rat.cast_neg, Real.exp_neg, inv_smul_smul₀ (Real.exp_ne_zero _), inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  exact l.trans_le (min_le_min_left _ (by simp))

theorem Deep.inf (d : g.Deep φ a) (d' : g.Deep ψ a) (p : IsProfile φ) (q : IsProfile ψ) (z : 0 ≤ b) (l : b < a) : g.Deep (φ ⊓ ψ) b := by
  filter_upwards [d, d'] with i x y
  refine squeeze_zero' (.of_forall fun _ => (g.low_mem (p.inf q)).1) ?_ (by simpa using ((x.add y).const_mul a).div_const (a - b))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (φ ⊔ ψ))] with n wide
  simp only [low, K]
  rw [le_div_iff₀ (sub_pos.2 l), (k.F n).K_inf p q (by linarith [k.width n]), g.emb.map_sup (g.mem_K n p) (g.mem_K n q)]
  linear_combination (n + 1 : ℝ) * reach_sup (g.alg n (k.diagonal i).thin.1) (g.auxProperty_equation (k.diagonal i).fin) (g.alg n p) (g.alg n q) z l.le

theorem Deep.of_lt (d : g.Deep φ a) (x : Nice φ) (y : Nice ψ) (p : 0 < φ 1) (q : 0 < ψ 1) (z : 0 ≤ b) (l : b * φ 1 < ψ 1 * a) : g.Deep ψ b := by
  have a0 : 0 < a := pos_of_mul_pos_right ((mul_nonneg z p.le).trans_lt l) q.le
  obtain ⟨t, lo, hi⟩ : ∃ t : ℚ, b / a < Real.exp t ∧ Real.exp t < ψ 1 / φ 1 := by
    obtain ⟨s, h⟩ := exists_between ((div_lt_div_iff₀ a0 p).2 l)
    exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.preimage Real.continuous_exp) ⟨s.log, by simpa [Real.exp_log ((div_nonneg z a0.le).trans_lt h.1)]⟩
  rw [div_lt_iff₀ a0] at lo; rw [lt_div_iff₀ p] at hi
  obtain ⟨χ, nice, w, near⟩ := (x.smul (Real.exp_nonneg t)).exists_near (half_pos (sub_pos.2 hi))
  obtain ⟨δ, pos, below⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((nice.2.tendsto 1).eventually_lt (y.2.tendsto 1) (by have := near 1; dsimp at this; linarith))
  obtain ⟨i, thin⟩ := (FactorDiagonalFamily.eventually_le (half_pos pos)).exists
  have h := k.diagonal i
  obtain ⟨r, r0, deep⟩ := g.exists_deep ⟨h.thin.1, h.continuous⟩ h.pos
  obtain ⟨u, big⟩ := exists_rat_gt (Real.exp t * a / r)
  have o := (k.fin i).1.smul (Real.exp_nonneg u)
  replace deep := deep.scale u ⟨h.thin.1.smul (Real.exp_nonneg u), h.continuous.const_smul _, fun σ m =>
    mul_lt_mul_of_pos_left ((k.within i).3 σ (tsupport_mul_subset_right (f := fun _ => Real.exp u) m)) (Real.exp_pos u)⟩ o h.mass_pos
  refine ((d.scale t w nice.isOpen (mass_pos x.1 x.2 p)).inf (deep.mono o.profile o.profile le_rfl ((div_le_iff₀ r0).1 (by linarith [Real.add_one_le_exp u])))
    nice.1 o.profile z lo).mono (nice.1.inf o.profile) y.1 (fun σ => ?_) le_rfl
  obtain e | n := eq_or_ne (k.γ i σ) 0
  exacts [inf_le_of_right_le (by simpa [e] using y.1.1 σ), inf_le_of_left_le (below (((k.thin i).3 n).trans (by linarith))).le]

variable (g)

def scales : Set ℝ := {s | 0 < s ∧ ∀ φ, Nice φ → ∀ a ≥ 0, a < s * φ 1 → g.Deep φ a}

theorem Deep.mem_scales (d : g.Deep φ a) (x : Nice φ) (p : 0 < φ 1) (z : 0 < a) : a / φ 1 ∈ g.scales := ⟨div_pos z p, fun ψ y b h l =>
  d.of_lt x y p (pos_of_mul_pos_right (h.trans_lt l) (div_pos z p).le) h ((lt_div_iff₀ p).1 (l.trans_eq (by ring)))⟩

theorem nonempty_scales : g.scales.Nonempty :=
  have h := k.diagonal 0; let ⟨_, z, d⟩ := g.exists_deep ⟨h.thin.1, h.continuous⟩ h.pos; ⟨_, d.mem_scales g ⟨h.thin.1, h.continuous⟩ h.pos z⟩

def scale : ℝ := sSup g.scales

theorem scale_mem (h : BddAbove g.scales) : g.scale ∈ g.scales := ⟨g.nonempty_scales.elim fun _ m => m.1.trans_le (le_csSup h m), fun φ x a z l => by
  obtain ⟨s, l, m⟩ := mem_closure_iff.1 (csSup_mem_closure g.nonempty_scales h) {s | a < s * φ 1} (isOpen_lt continuous_const (by fun_prop)) l
  exact m.2 φ x a z l⟩

theorem shallow (h : BddAbove g.scales) (x : Nice φ) (p : 0 < mass φ) (l : g.scale * φ 1 < a) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, 1 - rk (g.K n (k.α i)) ≤ reach c (g.K n (k.α i)) (g.K n φ) a := by
  have s := (g.scale_mem h).1; have d := k.diagonal 0
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (g.scale * (1 + k.α 0 1))
  obtain ⟨ψ, y, w, near⟩ := x.exists_near z
  have b := Nice.smul ⟨d.thin.1, d.continuous⟩ z.le
  have nice : Nice (ψ + ε • k.α 0) := ⟨y.1.add b.1, y.2.add b.2⟩
  have pos : 0 < (ψ + ε • k.α 0) 1 := add_pos_of_nonneg_of_pos (y.1.1 1) (mul_pos z d.pos)
  refine (g.eventually_deep 0 (w.mono (le_add_of_nonneg_right b.1.1)) nice.isOpen p).mono fun i k => k.mono fun n deep => not_lt.1 fun lt => ?_
  have := (div_le_iff₀ pos).1 (show _ ≤ g.scale from le_csSup h ((deep i a (by simp) (by simpa)).mem_scales g nice pos ((mul_nonneg s.le (x.1.1 1)).trans_lt l)))
  dsimp at this; nlinarith [near 1]

end CurveEmbeddingData
end FormsAsCovers.Summit.Prime
