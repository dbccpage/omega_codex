import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.Defs
import Gln.GaussianModel.TensorProducts.Base.Primitive

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Real Theory Base Polar

variable {I P ι A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ρ : ℝ} {R L Q ω c K β : ι → ℝ} {𝒮 : Theory R P} {α : ι → A → ℝ} {S : ι → Finset ℕ}
  {q : ι → ℕ} {H Y Z u e : ι → P → ℝ} {X : ι → Loc P} {y : ι → Cls P} {T : A → ι → Set P} {tube : ι → Set P}

variable (𝒮 ρ L α T) in
structure Theory.Banded : Prop where
  roofed : 𝒮.HasVerticalGraphs L
  five (i) : 𝒮.good i ⊆ placesOver {q | 5 ≤ q}
  range (i a) : |α i a| + ρ ≤ L i
  near (a i) : ∀ p ∈ 𝒮.good i, p ∈ T a i → p ∈ near ρ (α i a)
  inside (i a) : ∀ p ∈ 𝒮.good i, p ∈ T a i → |𝒮.roof i p| ≤ ceiling (L i) p
  outside (i) : ∀ p ∈ 𝒮.good i, (∀ a, p ∉ T a i) → majorant p ≤ 𝒮.roof i p

variable (𝒮 ρ β) in
structure Theory.IsUpright (tube : ι → Set P) (X : ι → Loc P) : Prop where
  lives : 𝒮.full.Lives tube X
  cut_eq (i) : cut (fun p => strip ρ (β i) p / 2) * X i = X i
  cycle : ∃ B X', 𝒮.IsCycle (fun i p => strip ρ (β i) p / 2) B tube X' ∧
    𝒮.full.Null fun i => cut (fun p => strip ρ (β i) p / 2) * (X i - X' i)

namespace Theory

theorem IsUpright.carried (h : 𝒮.IsUpright ρ β tube X) : Carried 𝒮 (fun i => strip ρ (β i)) tube X :=
  let ⟨_, _, c, e⟩ := h.cycle; ⟨c.test.full.congr_null (e.neg.congr fun _ => by ring) h.lives.tame.step, h.lives⟩

theorem IsUpright.isStump (h : 𝒮.IsUpright ρ β tube X) (s : 𝒮.Shallow Y (fun i p => strip ρ (β i) p / 2) tube e) (u : GaussianTensorProducts.Under R e Z)
    (o : Over R 𝒮.good Z) (ev : Evals R 𝒮.good Z X e y) : 𝒮.IsDivisorClassCombination Y y := by
  obtain ⟨B, X', c, null⟩ := h.cycle
  have st := c.lives.tame.step
  refine IsCycle.isStump (B := B) ⟨c.test.congr_null (Null.zero.congr (by simp [mul_sub, ← mul_assoc])) st, fun i => by simpa using (Homog.cut _).mul (c.homog i),
    by simpa only [← mul_assoc, cut_mul_self] using c.lives, by simpa only [← mul_assoc, cut_mul_self] using c.hodge, c.actual, c.nonneg, c.near, c.le⟩ c.lives.full s u o ?_
  have k := slim_abs_of_good s.actual.good.full
  exact Evals.null (𝒯 := 𝒮.full) ev k ((null.mul_left (.cut k)).congr fun i => by rw [mul_sub _ (X i), h.cut_eq]) (Below.refl.of_le fun _ _ _ => le_rfl) st

theorem HasVerticalGraphs.actual_of_linear (r : 𝒮.HasVerticalGraphs L) (c : ∀ i, IsConvex (H i)) (s : BoundedSize R H) (l : IsLinear R u) (v : 𝒮.Vertical fun i p => u i p - H i p) :
    𝒮.Actual H := by
  obtain ⟨_, _, a, b, m⟩ := l.unit
  have size := (l.size.sub (size_z.mul a)).sub (size_z'.mul b)
  exact ((Actual.of_convex (fun i => (c i).sub_unit (m i)) (s.sub size) (((r.vertical_z'.const_mul b).sub v).congr fun i p k => by
    rw [r.sharp i p k]; ring)).add (.unit m size)).congr fun _ _ => sub_add_cancel ..

theorem Banded.vertical (h : 𝒮.Banded ρ L α T) (s : BoundedSize R u) (k : Bounded R K) (l : ∀ i a p σ, OnGraph ρ (α i a) p σ → |u i p| ≤ K i * tau p σ) :
    𝒮.Vertical u := by
  obtain ⟨M, m, s⟩ := s
  refine ((h.roofed.vertical_ceiling.const_mul k.abs).max (Below.refl.const_mul m)).of_le fun i p g => ?_
  by_cases! out : ∀ a, p ∉ T a i
  · exact le_max_of_le_right ((s i p).trans (mul_le_mul_of_nonneg_left (h.outside i p g out) (s i).nonneg))
  obtain ⟨a, σ, le, ne⟩ := out.imp (h.near · i p g)
  refine le_max_of_le_left ((l i a p σ ⟨by linarith [abs_nonneg (σ - α i a)], ne⟩).trans (mul_le_mul (le_abs_self _) (tau_le_ceiling ?_ p) (tau_nonneg ..) (abs_nonneg _)))
  linarith [h.range i a, abs_sub_abs_le_abs_sub σ (α i a)]

end Theory

namespace Ready
variable {s : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)} {a : A}

section
variable {B : ι → P → ℝ} (h : Ready 𝒮 s q c a B)
include h

theorem isBase_outer : IsBase R fun i => outer (P := P) (q i) (c i) :=
  ⟨fun i => (outer_dominates (by linarith [h.four_le i])).convex, h.normed_outer.size, _, h.fibre_outer.linear, fun i p => sub_le_self _ (curve_nonneg (h.pos i).le p)⟩

theorem linear_polar : IsLinear R fun i p => (s i).polar (q i) (c i) p + ((s i).total p + curve (q i) (c i) p + curve (q i) (c i / 2) p) := by
  convert (((h.fibre.const_mul ((Bounded.const 2).mul h.bQ)).add h.fibre_outer).add h.fibre_outer).linear using 3
  simp only [Stumps.polar, outer]; ring

theorem isBase_polar : IsBase R fun i => (s i).polar (q i) (c i) :=
  ⟨fun i => ((s i).polarisation_dominates_component (by linarith [h.four_le i]) a).convex, h.normed_polar.size, _, h.linear_polar, fun i p => by
    linarith [(s i).total_nonneg p, curve_nonneg (q := q i) (h.pos i).le p, curve_nonneg (q := q i) (half_pos (h.pos i)).le p]⟩

theorem dominates_fibres (i) : Dominates (fun p : P => 2 * outer (q i) (c i) p) z ∧ Dominates (fun p : P => 2 * outer (q i) (c i) p) z' := by
  have pr := h.site.prime (h.mem i)
  have one : 1 ≤ c i := by linarith [h.four_le i]
  have l : 2⁻¹ ≤ log (q i) := by linarith [log_two_gt_d9, log_le_log two_pos (Nat.ofNat_le_cast.2 pr.two_le)]
  have pos : 0 < log (q i) := by linarith
  have key {u v : P → ℝ} (d : Dominates (outer (q i) (c i)) u) (m : (fun p => u p - log (q i) * v p) ∈ units P) : Dominates (fun p => 2 * outer (q i) (c i) p) v :=
    ((d.add_unit (neg_mem m)).mul ((abs_of_pos (inv_pos.2 pos)).trans_le (inv_le_of_inv_le₀ two_pos l))).congr (fun _ => rfl) fun p => by
      simp [inv_mul_cancel_left₀ pos.ne']
  exact ⟨key (outer_dominates_fibreAt one) (zp_sub_log_mul_z_mem_units pr.ne_zero), key (outer_dominates_zp' one) (zp'_unit pr.ne_zero)⟩

theorem under_positionTest : GaussianTensorProducts.Under R (fun i => (s i).own a) fun i => zs (S i) :=
  .of_le_mul h.bω fun i p => (abs_of_nonneg ((s i).localWeight_nonneg a p)).trans_le ((s i).auxiliary_le a p)

theorem boundedSize_own : BoundedSize R fun i => (s i).own a :=
  (h.site.fibre_fibreSum.normed.size.mul h.bω).of_le fun i p => abs_le_abs_of_nonneg ((s i).localWeight_nonneg a p) ((s i).auxiliary_le a p)

end

variable {B : A → ι → P → ℝ} (h : ∀ a, Ready 𝒮 s q c a (B a)) (b : 𝒮.Banded ρ L α T) (a)
include h b

include a in
theorem actual_polar : 𝒮.Actual fun i => (s i).polar (q i) (c i) := by
  have curve {c : ι → ℝ} (l : ∀ a i, exp (|α i a| + 1) ≤ c i) : 𝒮.Vertical fun i => curve (q i) (c i) :=
    b.vertical ((h a).site.normed_curve (h a).mem (Site.one_le (l a))).size (.const 1) fun i a p σ k => by
      rw [abs_of_nonneg (curve_nonneg ((exp_nonneg _).trans (l a i)) p), one_mul]
      exact curve_le_tau ((h a).site.prime ((h a).mem i)) k.ne (((h a).site.exp_le k).trans (l a i))
  have total := b.vertical (h a).normed_total.size ((h a).bQ.mul (h a).bω) fun i _ p _ k => (abs_of_nonneg ((s i).total_nonneg p)).trans_le ((s i).total_le_tau k)
  exact b.roofed.actual_of_linear (h a).isBase_polar.convex (h a).normed_polar.size (h a).linear_polar
    (((total.add (curve (h · |>.first))).add (curve (h · |>.second))).congr (by simp))

theorem shallow (size : BoundedSize R e) {M} (d : ∀ i, Dominates (fun p => M * (s i).polar (q i) (c i) p) (e i)) (k : Bounded R K)
    (l : ∀ i a p σ, OnGraph ρ (α i a) p σ → |e i p| ≤ K i * tau p σ) (sub : ∀ i p, e i p ≠ 0 → (s i).stump (q i) (c i) a p ≠ 0 ∨ bridge (q i) (c i) p ≠ 0) :
    𝒮.Shallow (fun i => (s i).polar (q i) (c i)) (fun i p => strip ρ (α i a) p / 2) (T a) e := by
  refine ⟨.of_dominates ((actual_polar a h b).const_mul (.const M)).good ((h a).normed_polar.size.mul (.const M)) d size, (b.vertical size k l).min .zero,
    ⟨_, .const M, d⟩, _, (k.max (((Bounded.const 4).mul (h a).bQ).mul (h a).bω)).mul (.const 2), fun i p g m ne => ?_⟩
  obtain ⟨σ, o, eq, -⟩ := (h a).site.on_near (b.near a i p g m)
  rw [eq, mul_assoc _ 2, mul_div_cancel₀ _ two_ne_zero, max_mul_of_nonneg _ _ (tau_nonneg p σ)]
  exact ⟨le_max_of_le_left (l i a p σ o), le_max_of_le_right ((b.inside i a p g m).trans ((h a).ceiling_le o (sub i p ne)))⟩

variable {a} {d o o' r r' : ι → Cls P}

theorem piece (x : 𝒮.IsUpright ρ (α · a) (T a) X) (x' : 𝒮.IsUpright ρ (α · a) (T a) fun i => lab (fun p => tilt (c i) (α i a) p) * X i)
    (kd : Evals R 𝒮.good (fun i => deep (S i) (ω i) (B a i)) X (fun i => deep (S i) (ω i) (B a i)) d)
    (ko : Evals R 𝒮.good (fun i => zs (S i)) X (fun i p => min (B a i p) (ω i * zs (S i) p)) o)
    (ko' : Evals R 𝒮.good (fun i => zs (S i)) X (fun i p => min (strip ρ (α i a) p) (ω i * zs (S i) p)) o')
    (k : Evals R 𝒮.good (fun i => zs (S i)) X (fun i => (s i).stump (q i) (c i) a) r)
    (k' : Evals R 𝒮.good (fun i => zs (S i)) (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) (fun i => bridge (q i) (c i)) r') :
    𝒮.IsDivisorClassCombination (fun i => (s i).polar (q i) (c i)) (fun i => o i - o' i + r i + r' i) ∧ IsNegligibleClass R (fun i => cl (outer (q i) (c i)) * (d i + (o i - o' i + r i) + r' i)) ∧
      ∃ u, Fibre R u ∧ IsNegligibleClass R fun i => cl ((s i).polar (q i) (c i)) * (d i + (o i - o' i + r i) + r' i) - cl (u i) * d i := by
  have site := (h a).site
  have bω := (h a).bω
  have bQ := (h a).bQ
  have last (i e p σ) (o : OnGraph ρ (α i e) p σ) : |(s i).rest a p - (s i).shift a (q i) * bridge (q i) (c i) p| ≤ (Q i + 1) * tau p σ := by
    grw [abs_sub, (s i).rest_le_tau o, abs_mul, (h a).shift_le i, (h e).bridge_le_tau o, add_mul]
  have ev := k.err (y' := fun i => o i - o' i + r i) ((ko'.unique (ko.congr (fun _ => rfl) (fun i p g => by rw [site.eq i p g]) fun _ => rfl)).congr fun _ => by ring)
  refine ⟨.add (x.isStump (shallow a h b (h a).normed_stump.size (h a).dominates_stump ((bQ.mul bω).add (bQ.add (.const 1))) (fun i e p σ o => ?_) fun _ _ => .inl)
    (.of_le_mul (by bounded) (h a).stump_le) site.over_fibreSum ev) (x'.isStump (shallow a h b (h a).normed_bridge.size
    (fun i => (s i).dominates_bridge (by linarith [(h a).four_le i]) a) (.const 1) (fun i e p σ o => ((h e).bridge_le_tau o).trans (one_mul _).ge) fun _ _ => .inr)
    (.of_le (h a).bridge_le) site.over_fibreSum k'), (h a).primitive' ⟨x.carried.test, x.lives.mono (b.near a)⟩ site.over_fibreSum .refl kd b.five x.cut_eq ev k'⟩
  grw [Stumps.stump, ← add_sub, abs_add_le, last i e p σ o, abs_of_nonneg ((s i).localWeight_nonneg a p), (s i).localWeight_le_tau o, ← add_mul]

end Ready
end GaussianTensorProducts
