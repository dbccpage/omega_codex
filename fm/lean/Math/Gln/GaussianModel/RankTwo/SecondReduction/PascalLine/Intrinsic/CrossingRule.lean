import Gln.GaussianModel.RankTwo.BaseField.Codes
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow
import Gln.GaussianModel.Foundations.Orbits.Congruence
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Lin.Sub Filter Topology Real MeasureTheory
variable {L : Lin} [World L] {ε h : ℝ} {X Y : Posn → L.Sub Unit}

def heavy : Filter RayPrime := .comk (fun S => ∃ C, ∀ s : Finset RayPrime, ↑s ⊆ S → ∑ p ∈ s, log p / p ≤ C) ⟨0, by simp⟩
  (fun _ h _ l => h.imp fun _ h s m => h s (m.trans l)) fun S ⟨C, h⟩ T ⟨D, k⟩ => ⟨C + D, fun s m => by
    classical exact (s.sum_filter_add_sum_filter_not (· ∈ S) _).ge.trans (add_le_add (h _ (by grind)) (k _ fun _ h => (m (Finset.mem_filter.1 h).1).resolve_left (Finset.mem_filter.1 h).2))⟩

theorem cofiniteWeightFilter_le_cofinite : heavy ≤ cofinite := fun _ f => ⟨_, fun _ m =>
  Finset.sum_le_sum_of_subset_of_nonneg (t := (mem_cofinite.1 f).toFinset) (by simpa using m) fun p _ _ => (weight_pos p).le⟩

theorem eventually_sum_log_div_le_of_eventually {P : RayPrime → Prop} [DecidablePred P] (h : ∀ᶠ p in heavy, P p) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∑ p ∈ primesIn 1 t, (if ¬P p then log p / p else 0) ≤ ε := by
  obtain ⟨C, h⟩ := h
  obtain ⟨s, k⟩ := (summable_of_sum_le (f := fun p : RayPrime => if ¬P p then log p / p else 0) (fun p => by positivity)
    fun s => (s.sum_filter ..).ge.trans (h _ fun _ m => (Finset.mem_filter.1 m).2)).vanishing (Iic_mem_nhds e)
  exact (eventually_primesIn s.eventually_cofinite_notMem 1).mono fun _ h => k _ (Finset.disjoint_left.2 h)

variable (Θ : Integers.Theta L)

def depth (h : ℝ) (t : Posn) (p : RayPrime) : L.Div := (h * exp t.1 * (log p / p)) • Θ.primes.div p

structure Crosses (X : Posn → L.Sub Unit) : Prop where
  existsBundleApprox : ∀ ε > 0, ∃ C, ∀ t, ∃ B, Bdl B ∧ dist B (X t) ≤ ε ∧ ht B ≤ C * exp t.1
  rule : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ t, ∀ᶠ p in heavy, distAt (depth Θ h t p) (X t) (X (t - p.frob)) ≤ ε

variable {Θ}

theorem ddeg_depth_eq_mul_exp_mul_log_div (t p) : ddeg (depth Θ h t p) = h * exp t.1 * (log p / p) := by simp [depth, Θ.primes.divisorDegree_div]

theorem posDiv_depth (o : 0 < h) (t p) : PosDiv (depth Θ h t p) := have := weight_pos p
  ⟨smul_nonneg (by positivity) (Θ.primes.div_nonneg p), by rw [ddeg_depth_eq_mul_exp_mul_log_div]; positivity⟩

theorem exp_sub_frob (t : Posn) (p : RayPrime) : exp (t - p.frob).1 = exp t.1 / p := by simp [exp_sub, exp_log (prime_pos p)]

namespace Crosses
variable [Sheaves L]

theorem of_near (H : ∀ ε > 0, ∃ Y, Crosses Θ Y ∧ ∀ t, dist (Y t) (X t) ≤ ε) : Crosses Θ X := by
  refine ⟨fun ε e => ?_, fun ε e => ?_⟩ <;> obtain ⟨Y, c, d⟩ := H (ε / 4) (by positivity)
  · exact (c.existsBundleApprox _ (half_pos e)).imp fun C H t => (H t).imp fun B ⟨b, l, k⟩ => ⟨b, by linarith [d t, dist_triangle B (Y t) (X t)], k⟩
  filter_upwards [c.rule _ (half_pos e), self_mem_nhdsWithin] with h k o t
  refine (k t).mono fun p k => ?_
  rw [distAt_eq (posDiv_depth o t p)] at k ⊢
  replace d s := ((red (depth Θ h t p)).dist_le ..).trans (d s)
  linarith [(abs_le.1 ((dist_dist_dist_le ..).trans (add_le_add (d t) (d (t - p.frob))))).1]

theorem of_bounds {C D} (b : ∀ t, Bdl (X t)) (l : ∀ t, ht (X t) ≤ C * exp t.1)
    (k : ∀ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ t, distAt ((h * exp t.1 * log p) • Θ.primes.div p) (X (t + p.frob)) (X t) ≤ D * h) : Crosses Θ X := by
  refine ⟨fun ε e => ⟨C, fun t => ⟨_, b t, by simp [e.le], l t⟩⟩, fun ε e => ?_⟩
  filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul D).tendsto' 0 0 (by simp)).eventually_le_const e), self_mem_nhdsWithin] with h (s : D * h ≤ ε) o t
  refine cofiniteWeightFilter_le_cofinite ((k h o).mono fun p k => le_trans (le_of_eq ?_) ((k (t - p.frob)).trans s))
  rw [exp_sub_frob, sub_add_cancel, depth]; congr 2; ring

theorem const {A : L.Sub Unit} (n : Neutral A) : Crosses Θ fun _ => A :=
  ⟨fun ε e => ⟨0, fun _ => ⟨A, n.1, by simp [e.le, n.2]⟩⟩, fun ε e => eventually_nhdsWithin_of_forall fun h o t => by simp [distAt_self (posDiv_depth o t _), e.le]⟩

theorem loss (x : Crosses Θ X) (y : Crosses Θ Y) (e : 0 < ε) (o : 0 < h) (t) :
    ∀ᶠ p in heavy, ∀ s ∈ [t, t - p.frob], dist (X s) (Y s) - distAt (depth Θ h t p) (X s) (Y s) ≤ 5 * ε := by
  choose C A a near le using x.existsBundleApprox ε e
  choose D B b near' le' using y.existsBundleApprox ε e
  have up : ∀ᶠ p in heavy, dist (A t) (B t) - distAt (depth Θ h t p) (A t) (B t) ≤ ε := ⟨(2 * ht (A t) + 2 * ht (B t)) / (h * exp t.1 * ε), fun s m => by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun p k => ?_) (Reduction.liouville Θ.primes (s := s) (Δ := fun p => h * exp t.1 * (log p / p)) (fun _ _ => by positivity) (a t) (b t))
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (le_of_not_ge (a := _ - _) (b := ε) (m k)) (by positivity))⟩
  filter_upwards [up, cofiniteWeightFilter_le_cofinite (tendsto_log_prime.eventually_ge_atTop (2 * (C + D) / (h * ε)))] with p up (large : _ ≤ log p) s m
  have v := posDiv_depth (Θ := Θ) o t p
  have : dist (A s) (B s) - distAt (depth Θ h t p) (A s) (B s) ≤ ε := by
    obtain rfl | rfl := List.mem_pair.1 m
    · exact up
    refine le_of_mul_le_mul_left ((distAt_liouville v.1 (a _) (b _)).trans ?_) v.2
    rw [div_le_iff₀ (by positivity)] at large
    grw [le, le', ddeg_depth_eq_mul_exp_mul_log_div, exp_sub_frob]; linear_combination exp t.1 / p * large
  rw [distAt_eq v] at this ⊢
  have r {X Y : L.Sub Unit} (h' : dist X Y ≤ ε) := ((red (depth Θ h t p)).dist_le ..).trans h'
  linarith [(abs_le.1 ((dist_dist_dist_le ..).trans (add_le_add (near s) (near' s)))).1,
    (abs_le.1 ((dist_dist_dist_le ..).trans (add_le_add (r (near s)) (r (near' s))))).2]

theorem op (x : Crosses Θ X) (y : Crosses Θ Y) (f : ∀ {K : Lin}, K.Sub Unit → K.Sub Unit → K.Sub Unit)
    (d : ∀ {K : Lin} [Ranked K] (A B A' B' : K.Sub Unit), dist (f A B) (f A' B') ≤ dist A A' + dist B B')
    (b : ∀ {A B : L.Sub Unit}, Bdl A → Bdl B → Bdl (f A B) ∧ ht (f A B) ≤ ht A + ht B)
    (l : ∀ {K : Lin} [Ranked K] (φ : Spec L K) (A B), dist (φ (f A B)) (f (φ A) (φ B)) ≤ (dist A B - dist (φ A) (φ B)) / 2) : Crosses Θ fun t => f (X t) (Y t) := by
  refine ⟨fun ε e => ?_, fun ε e => ?_⟩
  · choose C A a near le using x.existsBundleApprox _ (half_pos e)
    choose D B b' near' le' using y.existsBundleApprox _ (half_pos e)
    exact ⟨C + D, fun t => ⟨_, (b (a t) (b' t)).1, by grw [d, near, near', add_halves], by grw [(b (a t) (b' t)).2, le, le', add_mul]⟩⟩
  replace e : 0 < ε / 7 := by positivity
  filter_upwards [x.rule _ e, y.rule _ e, self_mem_nhdsWithin] with h u w o t
  filter_upwards [u t, w t, x.loss y e o t] with p u w k
  simp only [distAt_eq (posDiv_depth o t p), List.forall_mem_cons] at u w k ⊢
  exact (dist_triangle4_right ..).trans ((add_le_add_three (l ..) (l ..) (d ..)).trans (by linarith [k.1, k.2.1]))

theorem inf (x : Crosses Θ X) (y : Crosses Θ Y) : Crosses Θ fun t => X t ⊓ Y t :=
  x.op y (· ⊓ ·) (fun _ _ _ _ => dist_inf_inf ..) (fun a b => ⟨Bdl.inf a b, ht_inf_le a b⟩) fun φ A B => by
    rw [dist_of_le (φ.inf_le A B)]; simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, φ.rk_eq]; linarith

theorem sup (x : Crosses Θ X) (y : Crosses Θ Y) : Crosses Θ fun t => X t ⊔ Y t :=
  x.op y (· ⊔ ·) (fun _ _ _ _ => dist_sup_sup ..) (fun a b => ⟨Bdl.sup a b, ht_sup_le a b⟩) fun φ A B => by
    rw [dist_comm, dist_of_le (sup_le (φ.mono (le_sup_left (b := B))) (φ.mono le_sup_right))]; simp only [dist_eq_two_mul_excess, exc, φ.rk_eq]; linarith

theorem of_mem {A : L.Sub Unit} (m : Θ.field A) : Crosses Θ (Θ.tr · A) := .of_near fun ε e => by
  let Good {ι : Type} [Finite ι] (X : L.Sub ι) := Orbits.Lipschitz («π» := rayPrimes) Θ.primes fun z => Θ.tr (posFlow.out z) X
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : Good X := by simpa only [Good, Θ.tr_neutral _ n] using .const n
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X : L.Sub ι) (x : Θ.field X) (g : Good X) : Good (X.comap f) := by
    have r t := (Θ.tr t).rk_eq (Θ.field.comap (f := f) x)
    simp only [Good, (Θ.tr _).map_comap f x] at r ⊢; exact g.comap f fun _ => r _
  let K := Θ.field.toClass.sep Good (const (Class.top _)) (fun {ι} _ X Y x y a b => by
      convert comap (.pair (.pull id : Mat ι ι) (.pull id)) _ (Θ.field.prod x y) (by simpa only [Good, (Θ.tr _).map_prod x y] using a.prod b) using 1; ext; simp)
    (fun f X x g => by
      have r t := (Θ.tr t).rk_eq (Θ.field.map (f := f) x)
      simp only [Good, (Θ.tr _).map_map f x] at r ⊢; exact g.map f fun _ => r _) comap
  obtain ⟨n, g, t, R, r, d⟩ := (GaussianFoundations.Integers.constants L).exists_expr_pi (A := Θ.A) m e
  obtain ⟨m', b, ⟨C, l⟩, D, k⟩ := K.relImage (R := R) ⟨Θ.neutral_mem r, const r⟩ (K.pi fun a => ⟨Θ.field.perm_mem (g a) (Θ.mem (t a)), by
    simp only [Good, (Θ.tr _).map_perm _ (Θ.mem _), Θ.tr_code]
    obtain ⟨⟨C, h⟩, D, k⟩ := And.intro Θ.ht_le Θ.congruent
    refine .perm ⟨fun _ => (h _).1, ⟨C * exp (t a).1, fun z => (h _).2.trans_eq (by rw [Prod.fst_add, exp_add, mul_assoc]; rfl)⟩, D / exp (t a).1, fun h o =>
      (k (h / exp (t a).1) (by positivity)).mono fun p k z j l => ?_⟩ _
    replace k := k (t a + posFlow.out z) j l
    rw [Prod.fst_add, exp_add, ← mul_assoc, div_mul_cancel₀ _ (exp_ne_zero _), add_assoc] at k
    exact le_of_le_of_eq k (by ring)⟩)
  refine ⟨_, of_bounds (D := D) (fun t => b (posFlow.of t)) (fun t => l (posFlow.of t)) fun h o => (k h o).mono fun p k t => ?_,
    fun t => ((Θ.tr t).dist_eq m' m).trans_le ((dist_comm ..).trans_le d.le)⟩
  have := k (posFlow.of t) 1 le_rfl
  rwa [pow_one] at this

theorem mem [Places L] [HasCopies L] (x : Crosses Θ X) (O : Θ.Over) (u : UniformContinuous X) : ∃ A, Θ.field A ∧ ∀ t, Θ.tr t A = X t := by
  refine ⟨X 0, (O.mem_of_crosses u x.existsBundleApprox (fun ε e => ?_) 0).imp_right (by simp)⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (classDeg * log 4 * exp 1)
  obtain ⟨h, k, o : 0 < h⟩ := ((x.rule _ (mul_pos d e)).and self_mem_nhdsWithin).exists
  refine ⟨h, o, fun t => (eventually_sum_log_div_le_of_eventually (k t) (half_pos e)).mono fun P k => ?_⟩
  replace k := add_le_add k ((mul_le_mul_of_nonneg_right (sum_primesIn_le 1 P) d.le).trans small.le)
  rw [add_halves, Finset.sum_mul, ← Finset.sum_add_distrib] at k
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal k)
  rw [window_apply, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_le_sum fun p _ => ?_
  have w := weight_pos p
  split_ifs with l
  swap; exact (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
  rw [zero_add, ENNReal.ofReal_mul w.le]; gcongr
  let F (v : L.Place) := GaussianFoundations.Integers.locDist v (h * exp t.1 * (log p / p) * order (Θ.primes.div p) v) (X t) (X (t - p.frob))
  have i : Integrable F (placesOver Θ.primes p) := open GaussianFoundations.Integers in
    .of_bound (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable _
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
  refine (measure_mono fun v m => ?_).trans ((placesOver_lt_le i (fun _ => GaussianFoundations.Integers.locDist_nonneg ..) e).trans (ENNReal.ofReal_le_ofReal ?_))
  · simpa [F, thickenedDistance, mul_assoc] using le_of_lt (α := ℝ) m
  rwa [integral_placesOver, GaussianFoundations.Integers.integral_locDist_mul _ _ (Θ.primes.div_nonneg p) (by positivity), Θ.primes.divisorDegree_div, one_mul, div_le_iff₀ e]

end Crosses
end RankTwoForms.Integers.Pascal.Intrinsic
