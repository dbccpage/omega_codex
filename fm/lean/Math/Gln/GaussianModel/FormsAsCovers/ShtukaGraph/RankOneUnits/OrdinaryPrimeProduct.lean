import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.FarGraphBandDivisor
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.OrdinaryPrimesClosedOrbits
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Places Grand MeasureTheory Filter Topology Real Powers.Bands
open GaussianFoundations.Motives.GaloisCurveConstruction (divisible_order colength_order)
open scoped Classical
noncomputable section

variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {ε δ : ℝ}

section
variable [Sheaves L] [Places L] {V V' : L.Div} {D D' : L.Place → ℝ}

def HasOrders (V : L.Div) (D : L.Place → ℝ) : Prop := ∃ E E' : L.Div, 0 ≤ E ∧ 0 ≤ E' ∧ E - E' = V ∧ ∀ᵐ v, D v = order E v - order E' v

namespace HasOrders

theorem add : HasOrders V D → HasOrders V' D' → HasOrders (V + V') fun v => D v + D' v := by
  rintro ⟨E, E', p, q, rfl, h⟩ ⟨F, F', p', q', rfl, k⟩
  refine ⟨E + F, E' + F', add_nonneg p p', add_nonneg q q', by abel, ?_⟩
  filter_upwards [h, k, order_add p p', order_add q q'] with v a b c d; linarith

theorem smul (t : ℝ) : HasOrders V D → HasOrders (t • V) fun v => t * D v := by
  rintro ⟨E, E', p, q, rfl, h⟩
  obtain z | z := le_total 0 t
  · refine ⟨_, _, smul_div_nonneg z p, smul_div_nonneg z q, (smul_sub ..).symm, ?_⟩
    filter_upwards [h, order_smul p z, order_smul q z] with v a b c; rw [a, b, c]; ring
  rw [← neg_nonneg] at z
  refine ⟨_, _, smul_div_nonneg z q, smul_div_nonneg z p, by module, ?_⟩
  filter_upwards [h, order_smul p z, order_smul q z] with v a b c; rw [a, b, c]; ring

theorem sum {α : Type} (S : Finset α) {V : α → L.Div} {D : α → L.Place → ℝ} (h : ∀ a, HasOrders (V a) (D a)) :
    HasOrders (∑ a ∈ S, V a) fun v => ∑ a ∈ S, D a v := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  | cons a S _ k => simpa only [Finset.sum_cons] using (h a).add k

theorem hasDiv {R : L.Sub (Unit ⊕ Unit)} (h : HasOrders V D) (z : ddeg V = 0) (b : Bdl R) : HasDiv D R (Grand.Theta.twistHt V R) := by
  obtain ⟨E, E', p, q, rfl, h⟩ := h
  refine ⟨b, ((integrable_order E).sub (integrable_order E')).congr (h.mono fun _ => Eq.symm), _, _, divisible_order p, divisible_order q,
    by rwa [integral_order p, integral_order q, ← sub_eq_zero, ← map_sub], ?_⟩
  have c := colength_order (V := Sum.elim (fun _ : Unit => E') fun _ : Unit => E) (by simp [p, q]) R
  have d := Grand.Theta.deg_elim (-E') (-E) R
  rw [show (fun i => order (Sum.elim (fun _ : Unit => E') (fun _ : Unit => E) i)) = Sum.elim (fun _ => order E') fun _ => order E by ext1 (_ | _) <;> rfl,
    show (fun i => -Sum.elim (fun _ : Unit => E') (fun _ : Unit => E) i) = Sum.elim (fun _ => -E') fun _ => -E by ext1 (_ | _) <;> rfl] at c
  rw [GaussianFoundations.deg, neg_sub_neg, map_neg] at d
  rw [integral_eq_zero_of_ae (h.mono fun v e => by simp [e]), Powers.Bands.twist, integral_order q]; linarith

end HasOrders
end

variable [Arith L] {N : Cover (thetaCode L) Z} (R : Realisation N L')

theorem hasSize_primeProd {w : Nat.Primes →₀ ℝ} {S : Finset Nat.Primes} (s : w.support ⊆ S) {X : L'.Sub (Unit ⊕ Unit)}
    (h : HasDiv (fun v => ∑ p ∈ S, w p * log p * order ((primes R).div p) v) X ε) :
    HasSize ((R.ext (primeProd (matrices L) w).1.graph).relSymm.relComp X) (2 * ε) 0 := by
  let E := R.ext.div (matrices L).infty
  have pos : 0 ≤ E := R.ext.div_nonneg (matrices L).infty_nonneg
  have one : ddeg E = 1 := (R.ext.divisorDegree_div _).trans (matrices L).degree_infty
  have b := bdl_graph_primeProd (matrices L) w
  have k := (HasOrders.sum S fun p => HasOrders.smul (w p * log p) ⟨_, E, (primes R).div_nonneg p, pos, rfl, .of_forall fun _ => rfl⟩).hasDiv
    (by simp only [map_sum, map_smul, map_sub, one, PrimeDivisors.divisorDegree_div]; simp) (R.ext.bdl_iff.2 b)
  have t V : Grand.Theta.twistHt (R.ext.div V) (R.ext (primeProd (matrices L) w).1.graph) = Grand.Theta.twistHt V (primeProd (matrices L) w).1.graph := by
    simp only [Grand.Theta.twistHt, GaussianFoundations.deg, R.ext.ht_eq b, ← R.ext.vol_eq]; congr 3; ext1 (_ | _) <;> simp
  replace k := k.mono (le_of_eq (Eq.trans (by
    rw [w.sum_of_support_subset s _ (by simp)]; simp only [map_sum, map_smul, map_sub, primes, thetaCode, Arith.primes_eq]; rfl)
    ((t _).trans (twistHt_primeProd (matrices L) w))))
  have small : |∑ p ∈ S, w p * log p| ≤ ε := by
    obtain ⟨x, i, J, J', j, j', e, l⟩ := h
    have := twist_nonneg j j' e x
    obtain ⟨_, a, -⟩ := j.regular; obtain ⟨_, a', -⟩ := j'.regular
    have m := abs_integral_le_integral_abs (μ := volume) (f := fun v => ∑ p ∈ S, w p * log p * order ((primes R).div p) v - (J v - J' v))
    rw [integral_sub i (by fun_prop), integral_sub a a', e, sub_self, sub_zero, integral_finsetSum _ fun _ _ => (integrable_order _).const_mul _] at m
    simp only [integral_const_mul, integral_order ((primes R).div_nonneg _), PrimeDivisors.divisorDegree_div, mul_one] at m; linarith
  have z := (k.relSymm.relComp h).change (integrable_zero ..)
  refine .of_height_le₂ z.1 (z.ht_le.trans ?_)
  simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, mul_sub, Finset.sum_sub_distrib, neg_sub, sub_add_cancel, zero_sub, abs_neg, ← Finset.sum_mul, abs_mul,
    abs_of_nonneg (order_nonneg E _), integral_const_mul, integral_order pos, one]
  linarith

variable {Q : Z → Prop} {P : Nat.Primes → Prop} (lie : Z.Lie)
include lie

theorem eventually_node (h : ∀ᶠ x in likely (primes R), ∀ u ∈ R.curve.stab x.2, Z.pos u = log x.1 → (Q u ↔ P x.1)) (e : 0 < ε) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (f : Z → ℝ) a, (∀ y, Z.pos y = log p → f y = if Q y then a else 0) →
      ∫ v, |(if P p then a else 0) * log p * order ((primes R).div p) v - node R.curve p f v| ≤ |a| * log p * ε := by
  filter_upwards [(likely_iff.1 h).eventually_le_const (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity)),
    (tendsto_ord R lie).eventually_le_const (half_pos e)] with p small near f a eq
  obtain ⟨B, sub, m, vol⟩ := exists_measurable_superset (placesOver (primes R) p) {v | ¬∀ u ∈ R.curve.stab v, Z.pos u = log p → (Q u ↔ P p)}
  have i : Integrable (order ((primes R).div p)) := integrable_order _
  have j := (i.sub (Crossings.integrable_ord R.curve p)).abs; have k := i.indicator m; have lp := log_prime_pos p
  replace small : ∫ v, B.indicator (order ((primes R).div p)) v ≤ ε / 4 := by
    rw [integral_indicator m, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal i.restrict (.of_forall (order_nonneg _)),
      ← withDensity_apply _ m]
    exact vol.trans_le small
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((j.add (k.const_mul 2)).const_mul (|a| * log p)) (R.curve.isLocal.mono fun v loc => ?_)).trans ?_
  swap; rw [integral_const_mul, integral_add' j (k.const_mul 2), integral_const_mul]; gcongr; exact (add_le_add near (mul_le_mul_of_nonneg_left small two_pos.le)).trans (by linarith)
  have o : 0 ≤ order ((primes R).div p) v := order_nonneg ..
  have le : |if P p then a else 0| ≤ |a| := by split <;> simp
  dsimp only [Pi.add_apply, Pi.sub_apply]
  by_cases mem : v ∈ B
  · grw [Set.indicator_of_mem mem, abs_sub _ (node ..), abs_node_le (a := |a|) fun y l => by rw [eq y l]; split <;> simp, abs_mul, abs_mul, le, abs_of_pos lp, abs_of_nonneg o,
      ← neg_le_abs (_ - _)]
    linarith
  rw [Set.indicator_of_notMem mem, node_eq (a := if P p then a else 0) loc fun y s l => by simp only [eq y l, not_not.1 (mt (sub ·) mem) y s l], ← mul_assoc, ← mul_sub]
  grw [abs_mul, abs_mul, le, abs_of_pos lp]; simp

theorem CutsFar.eventually_size {e : Eqn R.curve} {θ f : Z → ℝ} (far : CutsFar e θ ε) {S : Subgroup Z}
    (h : ∀ᶠ x in likely (primes R), ∀ u ∈ R.curve.stab x.2, Z.pos u = log x.1 → (u ∈ S ↔ P x.1)) (all : ∀ t, ∃ u ∈ S, Z.pos u = t) (b : IsBump f) {g : ℝ → ℝ}
    (eq : ∀ y, f y = if y ∈ S then g (Z.pos y) else 0) {z} (mem : z ∈ S) (d : 0 < δ) : ∀ᶠ u in comap Z.pos atTop, u ∈ S → ∃ w : Nat.Primes →₀ ℝ,
      (∀ p, w p = if P p then Z.exp u / p * g (Z.pos u - log p - Z.pos z) else 0) ∧
      HasSize ((R.ext (primeProd (matrices L) w).1.graph).relSymm.relComp (onGraph e u z)) (2 * (Z.exp u * (ε + (∫ σ, |f σ - θ σ|) + δ))) 0 := by
  obtain ⟨r, l⟩ := b.exists_le
  obtain ⟨M, bound⟩ := b.1.bounded_above_of_compact_support b.2
  have lift t : |g t| ≤ M ∧ (g t ≠ 0 → |t| ≤ r) := by obtain ⟨u, m, rfl⟩ := all t; simpa [eq, m] using And.intro (bound u) (l u)
  have M0 := (abs_nonneg _).trans (lift 0).1
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d (M * (log 4 * exp (2 * r + 1)))
  filter_upwards [far f b z, (tendsto_atTop_add_const_right _ (-Z.pos z - r) tendsto_comap).eventually (eventually_primesIn (eventually_node R lie h η0) (2 * r + 1))]
    with u div near m
  have sum := sum_primesIn_le (2 * r + 1) (Z.pos u + (-Z.pos z - r))
  have zero (p) (n : p ∉ primesIn (2 * r + 1) (Z.pos u + (-Z.pos z - r))) : g (Z.pos u - log p - Z.pos z) = 0 :=
    by_contra fun k => n (have := abs_le.1 ((lift _).2 k); mem_primesIn.2 ⟨by linarith, by linarith⟩)
  generalize primesIn (2 * r + 1) (Z.pos u + (-Z.pos z - r)) = T at near sum zero
  have value (p : Nat.Primes) y (k : Z.pos y = log p) : seen z u f y = if y ∈ S then Z.exp u / p * g (Z.pos u - log p - Z.pos z) else 0 := by
    simp [seen, eq, S.mul_mem_cancel_right (inv_mem mem), S.mul_mem_cancel_left m, show Z.exp y = p from (congrArg exp k).trans (Crossings.exp_log p), k, sub_eq_add_neg]
  refine ⟨.onFinset T (fun p => if P p then Z.exp u / p * g (Z.pos u - log p - Z.pos z) else 0) fun p => not_imp_comm.1 fun n => by simp [zero p n], fun _ => rfl,
    hasSize_primeProd R Finsupp.support_onFinset_subset ?_⟩
  have i a p : Integrable fun v => a * order ((primes R).div p) v := (integrable_order _).const_mul a
  have j a p := ((i a p).sub ((b.seen z u).integral_node R.curve p).1).abs
  have ez := Z.exp_pos u
  refine (div.change (integrable_finsetSum _ fun _ _ => i ..)).mono ?_
  rw [mul_add _ _ δ]; gcongr
  simp only [nodes_eq (P := seen z u f) (S := T) fun p n y k => by simp [value p y k, zero p n], ← Finset.sum_sub_distrib, Finsupp.onFinset_apply]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_finsetSum T fun p _ => j _ p) (.of_forall fun _ => Finset.abs_sum_le_sum_abs ..)).trans ?_
  rw [integral_finsetSum T fun p _ => j _ p]
  calc _ ≤ ∑ p ∈ T, Z.exp u * η * M * (log p / p) := Finset.sum_le_sum fun p t => (near p t _ _ (value p)).trans (by
        have := prime_pos p; have := log_prime_pos p
        grw [abs_mul, (lift _).1, abs_of_pos (by positivity)]; exact le_of_eq (by ring))
    _ ≤ _ := by grw [← Finset.mul_sum, sum, ← small]; linarith

end
end FormsAsCovers.Graph.Base
