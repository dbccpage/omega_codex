import Gln.GaussianModel.SteinbergForms.Legs.Places.TwistedPlaces
import Gln.GaussianModel.SteinbergForms.Legs.Models.TensorProducts

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology MeasureTheory
open SteinbergForms.Theta (Config)
open SteinbergRankThree (Origin)

section
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Finite α] {B B' A A' : Type*}

variable [Sheaves L] [Places L]

theorem Specialises.exists_agrees {G : RayClassTheory.Ground W} {P Δ a ε x} {c : Config L α} {I} (h : Specialises W P Δ c I ε) (s : P.Selects G x) (p : 0 < a) (l : a ≤ Δ) :
    ∃ J : Model L α, c.Below J.config ε ∧ J.Agrees I x.2 (a * order (G.Θ.primes.div x.1) x.2) :=
  h.imp fun _ => And.imp_right fun k j => (k j).redAt_eq s p l

theorem eq_of_periods [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {f : Z → ℝ} (c : UniformContinuous f)
    (h : ∀ z, ∀ ε > 0, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 →
      f (z * u⁻¹) ≤ f z + ε ∧ f (z * Z.phase u) ≤ f (z * Z.real (-Z.pos u)) + ε) (z) : f z = f 1 := by
  have lim z : Tendsto (fun s => f (z * Z.real (-s))) atTop (𝓝 (f z)) := Metric.tendsto_nhds.2 fun ε e => by
    replace e : 0 < ε / 3 := by positivity
    obtain ⟨r, p, near⟩ := Metric.uniformContinuous_iff.1 c _ e
    refine ((tendsto_real_remote Z).eventually (dense_most N (Q := fun u => ∀ s, dist u (Z.real s) < r / 2 → dist (f (z * Z.real (-s))) (f z) < ε) ?_
      (half_pos p))).mono fun s ⟨u, q, d⟩ => q s d
    filter_upwards [h z _ e] with x h u a b g s d
    rw [← mul_inv_cancel_right (Z.real s) g, dist_mul_right, Z.real_comm, dist_mul_left] at d
    have l : dist (Z.real (Z.pos u)) (Z.real s) ≤ dist u (Z.real s) := by simpa [Z.dist_real] using Z.abs_pos_sub_le u (Z.real s)
    replace near a b (d : dist a b < r) := abs_lt.1 (near ((dist_mul_left z a b).trans_lt d))
    have h₁ := near u⁻¹ (Z.real (-s)) (by rw [Z.real_neg, dist_inv_inv]; linarith)
    have h₂ := near (Z.real (-Z.pos u)) (Z.real (-s)) (by rw [Z.real_neg, Z.real_neg, dist_inv_inv]; linarith)
    have h₃ := near (Z.phase u) 1 (by
      rw [← dist_mul_left (Z.real (Z.pos u)), Z.real_mul_phase, mul_one]; linarith [dist_triangle_right u (Z.real (Z.pos u)) (Z.real s)])
    rw [mul_one] at h₃
    exact abs_lt.2 ⟨by linarith [h u a b], by linarith [h u a b]⟩
  have flow z t : f (z * Z.real t) = f z :=
    tendsto_nhds_unique (lim _) (((lim z).comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr (by simp [mul_assoc, ← Z.real_add]))
  let S : Subgroup Z := ⟨⟨⟨{g | ∀ w, f (w * g) = f w}, fun a b w => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a w => by rw [← a, inv_mul_cancel_right]⟩
  have := c.continuous
  suffices S = ⊤ by simpa using (this.ge (Subgroup.mem_top z)) 1
  have closed : IsClosed {g | ∀ w, f (w * g) = f w} := by rw [Set.ofPred_forall]; exact isClosed_iInter fun w => isClosed_eq (by fun_prop) continuous_const
  refine N.eq_top_of_periods closed (fun t => ⟨_, (flow · t), Z.pos_real t⟩) fun ε e => most_iff.2 ?_
  obtain ⟨I, δ, p, k⟩ := Maass.Legs.Square.exists_finset_forall_le_imp_mem Z.isCompact_ker (Metric.isOpen_thickening (δ := ε) (E := (S : Set Z)))
    (fun w g => max (f (w * g⁻¹)) (f (w * g)) - f w) (by fun_prop) fun g _ k => Metric.self_subset_thickening e _ fun w => by
      have a := k w; have b := k (w * g); simp at a b; exact a.2.antisymm b.1
  filter_upwards [I.eventually_all.2 fun w _ => h w δ p, most_le_likely N.exists_period] with x h ⟨u, a, b⟩
  obtain ⟨g, m, d⟩ := Metric.mem_thickening_iff.1 <| k _ (Z.pos_phase u) fun w i => by
    have := h w i u a b
    rw [Z.phase_apply, mul_inv_rev, ← mul_assoc, ← Z.real_neg, flow, ← Z.phase_apply]; rw [flow] at this; grind
  exact ⟨u, a, b, Z.real (Z.pos u) * g, mul_mem (flow · _) m, by nth_rw 2 [← Z.real_mul_phase u]; rw [dist_mul_left, dist_comm]; exact d.le⟩
end

variable {O : Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {α : Type} [Fintype α] {x : GalQ → ℝ → Config O.L α} {Y : α → O.L.Sub Unit}
  {S : Set Site} {ε : ℝ}

theorem exists_loss_act (y : ∀ j, C.N.field (Y j)) (s : S.Countable) (e : 0 < ε) (H : ℝ) : ∃ K, ∀ z (I : Model O.L α), I.HeightLe (H * C.Z.exp z) →
    ∃ f, HasTotalLengthLeCost (K * C.Z.exp z) f ∧ ∀ {v a} {J : Model O.L α} {Y' : α → O.L.Sub Unit}, J.Agrees I v a → (∀ j, On S (Y' j)) → J.config.count Y' ≤
      I.config.count (fun j => C.N.act z (Y j)) + ∑ j, dist (redAt v a (Y' j)) (redAt v a (C.N.act z (Y j))) + f v a + ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (2 * Fintype.card α)
  choose K X b d h using fun j => controlled_act_of_mem_field C.N (y j) δ p
  obtain ⟨M, m, k⟩ := ((eventually_ge_atTop H).and (eventually_all.2 fun j => eventually_ge_atTop (K j))).exists
  refine ⟨Fintype.card α * (M + M), fun z I i => ?_⟩
  have := C.Z.exp_pos z
  obtain ⟨f, c, le⟩ := Model.exists_loss (i.mono (K := M * C.Z.exp z) (by gcongr)) (fun j => ⟨b j z, by grw [h, k]⟩) s
  refine ⟨f, c.le (by linarith), fun {v a J Y'} g o => (le g o).trans ?_⟩
  have h₁ := (I.config.count_le_add (X · z) _).trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => (excess_le_dist₂ ..).trans (d j z)))
  have h₂ := Finset.sum_le_sum (s := .univ) fun j _ => (dist_triangle_right (redAt v a (Y' j)) ..).trans (add_le_add le_rfl (((redAt v a).dist_le ..).trans (d j z)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  linarith

theorem cost_eventually_twisted_le_of_height_small {f : C.Z → O.L.Place → ℝ → ℝ} {K} (c : ∀ z, HasTotalLengthLeCost (K * C.Z.exp z) (f z)) (e : 0 < ε) : ∀ᶠ t in twisted C, f t.low t.x.2 t.ord ≤ ε := by
  refine twisted_fix fun γ => (twisted_of_most (Q := fun h x => f (γ * C.Z.real (-Real.log x.1)) x.2 (h * Symmetry.depth O.codes.Θ.primes x) ≤ ε)
    (eventually_nhdsWithin_of_forall fun h (q : 0 < h) => most_le_likely (likely_iff.2 ?_))).mono fun t h k => by rwa [Twist.low, k, ← t.p_eq]
  refine tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (tendsto_log_prime.const_div_atTop (K * C.Z.exp γ / ε / h))) fun p => ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun v n => ?_).trans
    (((c (γ * C.Z.real (-Real.log p))).measure_le _ e p (mul_pos q (weight_pos p))).trans_eq ?_))
  · exact ⟨_, le_rfl, by rw [mul_assoc]; exact not_le.1 n⟩
  · have := prime_pos p; simp [Real.exp_neg, Real.exp_log this]; field_simp

theorem Reduces.twisted {B : Type*} {x' : B → Config O.L α} {R} (r : Reduces O.W x.uncurry x' (Real.exp ·.2) R) (y : ∀ j, C.N.field (Y j)) (s : S.Countable)
    (e : 0 < ε) : ∀ᶠ t in twisted C, ∀ b (Y' : α → O.L.Sub Unit), R ((C.W.gal t.γ)⁻¹, C.Z.pos t.low) b ((C.W.gal t.γ)⁻¹ • t.P) (C.Z.exp t.low) →
      (∀ j, On S (Y' j)) → (x' b).count Y' ≤ (x (C.W.gal t.γ)⁻¹ (C.Z.pos t.low)).count (fun j => C.N.act t.low (Y j)) +
        ∑ j, dist (redAt t.x.2 t.ord (Y' j)) (redAt t.x.2 t.ord (C.N.act t.low (Y j))) + ε := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨H, h, pos, r⟩ := r _ e
  obtain ⟨K, loss⟩ := exists_loss_act y s e H
  choose I lo _ ht spec using fun z => r ((C.W.gal z)⁻¹, C.Z.pos z)
  choose f c le using fun z => loss z (I z) (ht z)
  filter_upwards [cost_eventually_twisted_le_of_height_small c e, twisted_small pos, Twist.eventually_le H] with t small thin large b Y' k o
  obtain ⟨J, hi, g⟩ := (spec t.low b ((C.W.gal t.γ)⁻¹ • t.P) (C.Z.exp t.low) (by rwa [t.gal_low]) large).exists_agrees t.selects
    (mul_pos t.h_pos (weight_pos t.x.1)) (by rw [t.exp_low, t.p_eq, mul_assoc, inv_mul_eq_div]; exact mul_le_mul_of_nonneg_right thin (weight_pos _).le)
  rw [mul_assoc] at g
  have : _ ≤ (x _ _).count _ + _ := lo t.low fun j => C.N.act t.low (Y j)
  rw [t.gal_low] at this
  linarith [hi Y', le t.low (a := t.ord) g o]

variable [C.Usual]

theorem Twist.tendsto_gal' : Tendsto (fun t : Twist C => t.σ * (C.W.gal t.u)⁻¹) (twisted C) (𝓝 1) := fun U h => by
  obtain ⟨E, _, _, s⟩ := GalQ.exists_field h
  refine (Twist.tendsto_gal.eventually_mem (E.fixingSubgroup_isOpen.mem_nhds (one_mem _))).mono fun t m => s ((GalQ.res_eq_one E).1 ?_)
  have := (GalQ.res_eq_one E).2 m
  rw [map_mul] at this ⊢; exact mul_eq_one_comm.1 this

theorem IsPoint.count_up (h : IsPoint O.W x) (y : ∀ j, C.N.field (Y j)) (e : 0 < ε) : ∀ᶠ t in twisted C,
    (x (C.W.gal (t.u * t.low))⁻¹ 0).count (fun j => C.N.act (t.u * t.low) (Y j)) ≤ (x (C.W.gal t.γ)⁻¹ (C.Z.pos t.low)).count (fun j => C.N.act t.low (Y j)) + ε := by
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card α + 1)
  filter_upwards [h.up.twisted y s p, eventually_all.2 fun j => Twist.crossing (y j) p, Twist.tendsto_gal'.eventually h.level] with t k c level
  have := k ((C.W.gal t.γ)⁻¹ * t.σ⁻¹, 0) (fun j => C.N.act (t.u * t.low) (Y j))
    ⟨by simpa [div_eq_mul_inv, mul_assoc] using t.isFrob.conj (C.W.gal t.γ)⁻¹, by simp, rfl⟩ fun j => C.N.act.on _ (y j) (o j)
  grw [Finset.sum_le_sum fun j _ => c j] at this
  replace level := level ((C.W.gal t.γ)⁻¹ * t.σ⁻¹) 0 fun j => C.N.act (t.u * t.low) (Y j)
  simp [mul_assoc] at this level ⊢; linarith

theorem IsPoint.count_down (h : IsPoint O.W x) (y : ∀ j, C.N.field (Y j)) (e : 0 < ε) : ∀ᶠ t in twisted C, t.γ = 1 →
    (x (C.W.gal t.u) (-Real.log t.P.p)).count (fun j => C.N.act t.u⁻¹ (Y j)) ≤ (x 1 0).count Y + ε := by
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card α + 4)
  obtain ⟨H, η, pos, r⟩ := h.down δ p
  obtain ⟨I, lo, -, ht, spec⟩ := r (1, 0)
  obtain ⟨K, loss⟩ := exists_loss_act y s p H
  obtain ⟨f, c, le⟩ := loss 1 I (by simpa using ht)
  have small : ∀ᶠ t in twisted C, f t.x.2 t.ord ≤ δ := twisted_of_most (Q := fun h x => f x.2 (h * Symmetry.depth O.codes.Θ.primes x) ≤ δ)
    (eventually_nhdsWithin_of_forall fun h q => (c.typical.most _ p q).mono fun _ k => k _ le_rfl)
  filter_upwards [small, twisted_small pos, Twist.eventually_le H, twisted_of_thin (eventually_all.2 fun j => crossing C.N (y j) p),
    Twist.tendsto_gal.inv.eventually (inv_one (G := GalQ).symm ▸ h.level)] with t small thin large cross level one
  obtain ⟨J, hi, g⟩ := (spec (t.σ, -Real.log t.P.p) t.P _ ⟨by simpa using t.isFrob, by simp, rfl⟩ large).exists_agrees (G := O.codes) (x := t.x)
    (by simpa [one] using t.selects) (mul_pos t.h_pos (weight_pos t.x.1)) (by
      rw [Real.exp_neg, Real.exp_log (prime_pos _), t.p_eq, mul_assoc, inv_mul_eq_div]; exact mul_le_mul_of_nonneg_right thin (weight_pos _).le)
  rw [mul_assoc] at g
  have := le (a := t.ord) g fun j => C.N.act.on t.u⁻¹ (y j) (o j)
  grw [Finset.sum_le_sum (g := fun _ => δ) fun j _ => by
    rw [dist_comm, ← t.selects.regular.locDist_eq t.ord_pos, ← one_mul t.u⁻¹]
    exact cross j 1 (by simp) t.u (by simpa [one] using t.period) (by simp [t.p_eq])] at this
  have h₁ := level t.σ (-Real.log t.P.p) fun j => C.N.act t.u⁻¹ (Y j)
  have h₂ := hi fun j => C.N.act t.u⁻¹ (Y j)
  have h₃ := lo Y
  simp [y] at this h₁ h₂ h₃; linarith

theorem IsPoint.count_act (h : IsPoint O.W x) (y : ∀ j, C.N.field (Y j)) (γ t z) :
    (x ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z)).count (fun j => C.N.act z (Y j)) = (x γ t).count Y := by
  let f z := (x ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z)).count fun j => C.N.act z (Y j)
  refine (eq_of_periods C.N (f := f) (Metric.uniformContinuous_iff.2 fun ε e => ?_) (fun w ε e => ?_) z).trans (by simp [f, y])
  · obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card α + 1)
    replace h := h.translate γ t
    obtain ⟨r, q, k⟩ := Metric.eventually_nhds_iff.1 <| (((map_continuous C.W.gal).inv.tendsto' 1 1 (by simp)).eventually h.level).and <|
      ((C.Z.continuous_pos.tendsto' 1 0 (by simp)).eventually (h.continuous δ p)).and <|
      eventually_all.2 fun j => Metric.tendsto_nhds.1 (C.N.act.tendsto_one (y j)) δ p
    have key a b (d : dist a b < r) : f a - f b < ε := by
      obtain ⟨u, rfl⟩ := mul_right_surjective b a
      obtain ⟨level, scale, marks⟩ := @k u (by rwa [← dist_mul_right _ _ b, one_mul])
      have := (level (C.W.gal b)⁻¹ _).trans (scale _ (C.Z.pos b)) fun j => C.N.act (u * b) (Y j)
      nth_grw 2 [Theta.Config.count_le_add _ _ fun j => C.N.act b (Y j)] at this
      grw [Finset.sum_le_sum (g := fun _ => δ) fun j _ => by
        grw [excess_le_dist₂, C.N.act.mul_apply _ _ (y j), (C.N.act b).dist_eq (C.N.act.mem _ (y j)) (y j), marks]] at this
      simp [f, add_comm (C.Z.pos u)] at this ⊢; linarith
    exact ⟨r, q, fun a b d => abs_sub_lt_iff.2 ⟨key a b d, key b a (dist_comm a b ▸ d)⟩⟩
  replace h := h.translate ((C.W.gal w)⁻¹ * γ) (t + C.Z.pos w)
  have m j := C.N.act.mem w (y j)
  filter_upwards [most_of_twisted ((h.count_up m e).and (h.count_down m e)) C.Z.pos_one] with v k u a b
  obtain ⟨s, ⟨up, down⟩, one, eq, -⟩ := k u a b
  obtain rfl : s.u = u := by simpa using eq
  exact ⟨by simpa [f, y, mul_assoc, add_assoc] using down one, by simpa [f, y, mul_assoc, add_assoc, Twist.low, one, C.Z.phase_apply, C.Z.real_comm] using up⟩

end SteinbergForms.Legs
