import Gln.GaussianModel.TensorProducts.Hodge.LatticeGaussians
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules
import Gln.GaussianModel.TensorProducts.Base.GoodBands
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q Q' B w t a b : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : P → Chain n} {u : ι → P → ℝ}

variable (R w) in
structure Width : Prop where
  pos (i) : 0 < w i
  bounded : Bounded R w
  inv : Bounded R fun i => (w i)⁻¹

theorem bounded_scale (h : Bounded R B) : Bounded R fun i => scale n (B i) := by unfold scale; bounded

theorem bounded_crowd (h : Bounded R Q) (k : Bounded R w) : Bounded R fun i => crowd n (Q i)⁻¹ (w i) := by simp only [crowd, inv_inv]; bounded

theorem negligible_exp (l : ∀ i, a i ≤ -big (R i)) : Negligible R fun i => exp (a i) :=
  (negligible_exp_neg (T := fun i => big (R i)) (Bounded.self.of_le fun _ => abs_le_big _) (fun _ => (big_pos _).le) one_pos).of_le (by simpa)

theorem negligible_bell (l : ∀ i, big (R i) ≤ a i) : Negligible R fun i => exp (-a i ^ 2) :=
  negligible_exp fun i => by nlinarith [l i, one_le_big (R i)]

namespace Width

theorem of_one_le (h : Bounded R w) (l : ∀ i, 1 ≤ w i) : Width R w := ⟨fun i => one_pos.trans_le (l i), h, .inv_of_le one_pos l⟩
theorem symm (h : Width R w) : Width R fun i => (w i)⁻¹ := ⟨fun i => inv_pos.2 (h.pos i), h.inv, by simpa using h.bounded⟩

protected theorem mul (h : Width R w) (k : Width R a) : Width R fun i => w i * a i :=
  ⟨fun i => mul_pos (h.pos i) (k.pos i), h.bounded.mul k.bounded, by simpa using k.inv.mul h.inv⟩

protected theorem exp (h : Bounded R fun i => exp |t i|) (l : ∀ i, |a i| ≤ |t i|) : Width R fun i => exp (a i) :=
  ⟨fun _ => exp_pos _, h.of_le fun i => by simpa using le_of_abs_le (l i), h.of_le fun i => by simpa [← exp_neg] using (neg_le_abs _).trans (l i)⟩

variable [NeZero n] (h : Width R w)
include h

theorem gauge (k) : Bounded R fun i => (bell n (w i)).gauge k := by
  refine (((h.bounded.add h.inv).pow (2 * k * n)).mul (.const (Schwartz.size k ((bell n 1).slice 0)))).of_nonneg (fun _ => Test.gauge_nonneg ..) fun i => ?_
  have p := h.pos i
  have e : (bell n (w i)).slice 0 = FormsAsCovers.Graph.GraphBandOrders.moved ((bell n 1).slice 0) (-log (w i) * n) (.refl ..) := by
    ext u; simp [bell_apply p, bell_apply one_pos, neg_div, NeZero.ne, exp_neg, exp_log p, norm_smul, abs_of_pos p, inv_mul_eq_div]
  have : exp |log (w i)| ≤ w i + (w i)⁻¹ := by simpa [exp_neg, exp_log p] using exp_abs_le (log (w i))
  have z := Schwartz.size_nonneg k ((bell n 1).slice 0)
  grw [bell_eq_cell p, e, FormsAsCovers.Graph.GraphBandOrders.gauge_moved, ← this, ← exp_nat_mul]
  simp [mul_assoc, mul_comm (n : ℝ)]

theorem seminorm (k) : Bounded R fun i => (bell n (w i)).seminorm k :=
  (h.gauge (n := n) k).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun _ => Test.seminorm_le_gauge ..

theorem size (k : Chains R fun _ => c) : BoundedSize R fun i p => (c p).G (bell n (w i)) := k.size h.gauge

omit [NeZero n] in
theorem tail_le (i) {v} (l : big (R i) * w i ≤ ‖real v‖) : bell n (w i) v ≤ exp (-big (R i) ^ 2) := by
  have : big (R i) ≤ ‖real v‖ / w i := (le_div_iff₀ (h.pos i)).2 l
  rw [bell_apply (h.pos i)]
  split_ifs
  · exact exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ (big_pos _).le this 2, two_le_pi, sq_nonneg (‖real v‖ / w i)])
  positivity

omit [NeZero n] in
theorem tail : ∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → bell n (w i) v ≤ δ i :=
  ⟨_, _, Bounded.self.big.mul h.bounded, negligible_bell fun _ => le_rfl, fun i _ => h.tail_le i⟩

theorem isBoundedTestFamily_bell (l : ∀ i, big (R i) * w i + 1 ≤ Q i) : 𝒯.Probes (fun _ => c) Q fun i => bell n (w i) := by
  refine ⟨⟨by simpa [level_bell (h.pos _)] using Bounded.const (1 : ℝ), fun i => by simp [level_bell (h.pos i), Theory.levels]⟩, h.seminorm, _,
    negligible_bell fun _ => le_rfl, fun i v k => ?_⟩
  rw [level_bell (h.pos i), Nat.cast_one, one_mul] at k
  exact (abs_of_nonneg (bell_nonneg (h.pos i) _)).trans_le (h.tail_le i (by linarith [l i]))

end Width

theorem size_flow (h : BoundedSize R u) (b : Bounded R fun i => exp |t i|) : BoundedSize R fun i p => u i (flow (t i) p) := by
  obtain ⟨M, m, l⟩ := h
  obtain ⟨C, k⟩ := majorant_flow P
  refine ⟨_, m.mul ((Bounded.const |C|).mul (b.rpow (abs_nonneg C))), fun i p => ?_⟩
  have := (l i).nonneg; have := majorant_pos p
  beta_reduce
  grw [l i _, k, ← exp_mul, mul_comm |t i|, mul_assoc (M i)]
  gcongr <;> exact le_abs_self C

variable (ι P) in
structure Datum where
  (F x : ι → P → ℝ)
  (Λ W K : ι → ℝ)

namespace Datum
variable (D : Datum P ι)

def value (c : P → Chain n) (i : ι) (p : P) : ℝ := D.F i p + D.Λ i * (D.x i p + early (c p) (D.x i p) (D.W i)) - D.K i * D.x i p

def unit (c : P → Chain n) (i : ι) (p : P) : ℝ := D.F i p + D.Λ i * (c p).G (bell n (D.W i))
def mass (n : ℕ) (i : ι) : ℝ := D.Λ i * D.W i ^ n

@[simps] def scale (a b : ι → ℝ) : Datum P ι := ⟨fun i p => a i * D.F i p, D.x, fun i => a i * D.Λ i, D.W, fun i => a i * D.K i + b i⟩

@[simps] protected def flow (c : P → Chain n) (t : ι → ℝ) : Datum P ι :=
  ⟨fun i p => D.F i (flow (t i) p) + (D.K i - D.Λ i) * lag (c p) (t i), fun i p => D.x i (flow (t i) p) + lag (c p) (t i), D.Λ,
    fun i => (exp (t i / n))⁻¹ * D.W i, D.K⟩

end Datum

structure IsDatum (R : ι → ℝ) (c : P → Chain n) (Q : ι → ℝ) (D : Datum P ι) : Prop where
  stop : IsStop R (fun _ => c) Q D.x
  one (i) : 1 ≤ Q i
  wide (i) : Q i ≤ D.W i
  bW : Bounded R D.W
  bK : Bounded R D.K
  nonneg (i) : 0 ≤ D.K i
  height : Width R D.Λ
  mem (i) : D.F i ∈ units P
  size : BoundedSize R D.F
  convex (𝒯 : Theory R P) : 𝒯.Sharp (fun _ => c) → 𝒯.Cvx fun i p => D.value c i p + D.x i p

variable [NeZero n] {D : Datum P ι}

theorem exists_datum (h : IsChains c) (b : Bounded R Q) (one : ∀ i, 1 ≤ Q i) : ∃ D, IsDatum R c Q D := by
  have w := Width.of_one_le b one
  obtain ⟨x, s⟩ := (h.family R).exists_stop b w.pos
  obtain ⟨K, k, z, v⟩ := s.exists_hodge (fun i => level_bell (w.pos i)) w.seminorm (fun i => bell_nonneg (w.pos i)) w.tail
  refine ⟨⟨fun _ _ => 0, x, fun _ => 1, Q, fun i => K i + 1⟩, s, one, fun _ => le_rfl, b, k.add (.const _), fun i => add_nonneg (z i) zero_le_one,
    .of_one_le (.const _) fun _ => le_rfl, fun _ => zero_mem _, NegligibleSize.zero.boundedSize, fun 𝒯 h => ?_⟩
  convert v 𝒯 h using 3; simp only [Datum.value, early]; ring

namespace IsDatum
variable (h : IsDatum R c Q D)
include h

theorem width : Width R D.W := .of_one_le h.bW fun i => (h.one i).trans (h.wide i)
theorem level : Width R Q := .of_one_le (h.bW.of_nonneg (fun i => zero_le_one.trans (h.one i)) h.wide) h.one

theorem mono (one : ∀ i, 1 ≤ Q' i) (l : ∀ i, Q' i ≤ Q i) : IsDatum R c Q' D := { h with
  stop := { h.stop with dirty i p z := (h.stop.dirty i p z).mono (inv_anti₀ (one_pos.trans_le (one i)) (l i)) le_rfl }
  one, wide i := (l i).trans (h.wide i) }

theorem unit_mem (i) : D.unit c i ∈ units P := add_mem (h.mem i) (Submodule.smul_mem _ (D.Λ i) (h.stop.chains.unit i _))
theorem unit_size : BoundedSize R (D.unit c) := h.size.add ((h.width.size h.stop.chains).mul h.height.bounded)
theorem cvx (s : 𝒯.Sharp fun _ => c) : 𝒯.Cvx (D.value c) := by simpa using (h.convex 𝒯 s).add (h.stop.cvx 𝒯)

theorem scale (ba : Bounded R a) (bb : Bounded R b) (one : ∀ i, 1 ≤ a i) (z : ∀ i, 0 ≤ b i) : IsDatum R c Q (D.scale a b) := by
  have w := Width.of_one_le ba one
  refine ⟨h.stop, h.one, h.wide, h.bW, (ba.mul h.bK).add bb, fun i => add_nonneg (mul_nonneg (w.pos i).le (h.nonneg i)) (z i), w.mul h.height,
    fun i => Submodule.smul_mem _ (a i) (h.mem i), h.size.mul ba, fun 𝒯 s => ?_⟩
  convert ((h.convex 𝒯 s).const_mul ba fun i => (w.pos i).le).add
    ((h.stop.cvx 𝒯).const_mul ((ba.sub (.const 1)).add bb) fun i => by linarith [one i, z i]) using 3
  simp only [Datum.value, Datum.scale]; ring

variable (s : 𝒯.Sharp fun _ => c) (g : 𝒯.Good (D.value c))
include s g

theorem good : 𝒯.Good D.x := by simpa using ((h.stop.cvx 𝒯).good_of_add (h.convex 𝒯 s) (by simpa)).neg

theorem good_before : 𝒯.Good fun i p => (c p).before 1 (D.x i p) (bell n (D.W i)) :=
  (((g.add ((h.good s g).const_mul h.bK)).sub (Theory.Actual.unit h.mem h.size).good).div_const h.height.inv).congr fun i p _ => by
    simp [Datum.value, early, (h.height.pos i).ne']

theorem isCut (b : Bounded R Q') (l : ∀ i, Q' i + 1 ≤ Q i) : 𝒯.IsCut (fun _ => c) Q' D.x :=
  h.stop.isCut s (fun i => level_bell (h.width.pos i)) h.width.seminorm (fun i => bell_nonneg (h.width.pos i)) h.width.tail (h.good s g) (h.good_before s g) b
    (.const (exp π)) fun i v m k => by
      rw [← inv_le_iff_one_le_mul₀' (exp_pos _), ← exp_neg]
      exact FormsAsCovers.Blur.Hodge.le_widen_bell (h.width.pos i) ⟨k.trans ((l i).trans (h.wide i)), m⟩

end IsDatum

theorem abs_div_le (x : ℝ) : |x / n| ≤ |x| := by rw [abs_div, Nat.abs_cast]; exact div_le_self (abs_nonneg _) (mod_cast NeZero.one_le)

theorem boundedSize_lag (h : Chains R fun _ => c) (b : Bounded R fun i => exp |t i|) : BoundedSize R fun i p => lag (c p) (t i) := h.size fun k => by
  refine ((b.pow (2 * k)).mul (.const (Schwartz.size k ((Chain.origin n).slice 0)))).of_nonneg (fun _ => Test.gauge_nonneg ..) fun i => ?_
  convert FormsAsCovers.Graph.GraphBandOrders.gauge_moved (F := (Chain.origin n).slice 0) (t i) (.refl ..) k using 2
  · ext v
    rw [Test.act_apply, inv_inv, dilation, FormsAsCovers.Graph.Horoball.join_apply, Test.cell_apply _ _ one_ne_zero, sub_zero]
    conv_lhs => rw [eq_cell Chain.level_origin, Test.cell_apply _ _ one_ne_zero, sub_zero]
    simp [stretch]; rfl
  simp [← exp_nat_mul]

theorem mass_flow (D : Datum P ι) (i) : (D.flow c t).mass n i = exp (-t i) * D.mass n i := by
  simp only [Datum.mass, Datum.flow, mul_pow, inv_pow, ← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne (n : ℝ)), exp_neg]; ring

variable (e : ∀ t p, c (flow t p) = dilation n t • c p) (h : IsDatum R c Q D)
include e h

theorem IsDatum.value_flow {p} (z : (c p).z = 0) (i) : (D.flow c t).value c i p = D.value c i (flow (t i) p) := by
  obtain ⟨K, -, -, k⟩ := h.stop.clean
  have a : Tidy _ _ _ := k i (flow (t i) p) (by simpa [e])
  rw [e] at a
  simp only [Datum.value, Datum.flow, e, a.early_dilation z (h.width.pos i)]; ring

protected theorem IsDatum.flow (b : Bounded R fun i => exp |t i|) (one : ∀ i, 1 ≤ Q' i) (l : ∀ i, exp |t i| * Q' i ≤ Q i) : IsDatum R c Q' (D.flow c t) := by
  have w : Width R fun i => exp (t i / n) := .exp b fun _ => abs_div_le _
  have up (i) : exp (t i / n) ≤ exp |t i| := exp_le_exp.2 (le_of_abs_le (abs_div_le _))
  have down (i) : (exp |t i|)⁻¹ ≤ exp (t i / n) := exp_neg _ ▸ exp_le_exp.2 (neg_le_of_abs_le (abs_div_le _))
  have mem (i) : (fun p => lag (c p) (t i)) ∈ units P := h.stop.chains.unit i _
  have size := boundedSize_lag h.stop.chains b
  obtain ⟨K, bK, k1, k⟩ := h.stop.clean
  refine ⟨⟨h.stop.chains, fun i => (((isMap_flow P _).convex (h.stop.convex i)).sub_unit (mem i)).congr fun _ => (neg_add' ..).symm,
      (size_flow h.stop.size b).add size, ⟨_, b.mul bK, fun i => one_le_mul_of_one_le_of_one_le (by simp) (k1 i), fun i p z => ?_⟩, fun i p z => ?_⟩,
    one, fun i => ?_, w.inv.mul h.bW, h.bK, h.nonneg, h.height,
    fun i => add_mem ((isMap_flow P _).unit (h.mem i)) (Submodule.smul_mem _ (D.K i - D.Λ i) (mem i)),
    (size_flow h.size b).add (size.mul (h.bK.sub h.height.bounded)), fun 𝒯 s => ?_⟩
  · refine Tidy.tidy_of_dilation (Tidy.mono (e _ p ▸ k i (flow (t i) p) (by simpa [e])) ?_ le_rfl)
    have := k1 i
    grw [up, mul_inv, mul_inv_cancel_left₀ (exp_ne_zero _)]
  · refine dirty_of_dirty_dilation_smul (Dirty.mono (e _ p ▸ h.stop.dirty i (flow (t i) p) (by simpa [e])) ?_ le_rfl)
    have := one i
    grw [← down, ← l, mul_inv]
  · have := one i
    exact (le_inv_mul_iff₀ (exp_pos _)).2 (by grw [up, l, h.wide])
  obtain ⟨H, cv, sz, near⟩ := h.convex (𝒯.flow fun i => -t i) ⟨fun i p m => by simpa [e] using s.pos i _ m, fun i p m => by simpa [e] using s.six i _ m⟩
  refine ⟨fun i p => H i (flow (t i) p) + lag (c p) (t i), fun i => ((isMap_flow P _).convex (cv i)).add (.of_unit (mem i)), (size_flow sz b).add size, ?_⟩
  refine NegligibleOn.congr (NegligibleOn.mono (Theory.IsNegligibleAtGoodPlaces.flow b near) fun i p m => by simpa [flow_flow, flow_zero]) fun i p m => ?_
  simp [h.value_flow e (z_eq_zero_of_zp_pos (s.pos i p m).choose_spec), ← add_assoc]

end GaussianTensorProducts.Hodge
