import Gln.GaussianModel.Foundations.CurveSquare.Defs

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory Set GaussianFoundations.Flow
variable {Z : Flow} {φ ψ χ α : Z → ℝ} {δ ε t : ℝ} {z : Z}

@[simp] theorem adj_adj : Z.adj (Z.adj φ) = φ := by ext σ; simp [adj, (Z.exp_pos σ).ne']
@[simp] theorem adj_zero : Z.adj 0 = 0 := by ext; simp [adj]
theorem adj_add : Z.adj (φ + ψ) = Z.adj φ + Z.adj ψ := by ext; simp [adj, mul_add]
theorem adj_smul : Z.adj (t • φ) = t • Z.adj φ := by ext; simp [adj, mul_left_comm]
theorem adj_sup : Z.adj (φ ⊔ ψ) = Z.adj φ ⊔ Z.adj ψ := funext fun σ => mul_max_of_nonneg _ _ (inv_pos.2 (Z.exp_pos σ)).le
theorem adj_shift (u : Z) : Z.adj (Z.shift u φ) = Z.pullback u (Z.adj φ) := by
  ext; simp only [adj, shift, pullback, exp_mul, mul_inv_rev]; have := Z.exp_pos u; field_simp
theorem adj_mono (h : φ ≤ ψ) : Z.adj φ ≤ Z.adj ψ := fun σ => mul_le_mul_of_nonneg_left (h _) (inv_pos.2 (Z.exp_pos σ)).le

@[simp] theorem mass_zero : mass (0 : Z → ℝ) = 0 := by simp [mass]
@[simp] theorem comass_zero : comass (0 : Z → ℝ) = 0 := by simp [comass]
@[simp] theorem mass_smul : mass (t • φ) = t * mass φ := integral_const_mul ..
@[simp] theorem mass_shift (u : Z) : mass (Z.shift u φ) = mass φ := integral_shift u
@[simp] theorem mass_pullback (u : Z) : mass (Z.pullback u φ) = Z.exp u * mass φ := integral_pullback u
@[simp] theorem mass_adj : mass (Z.adj φ) = comass φ := by rw [mass, ← integral_inv_eq_self]; simp [adj, comass]
@[simp] theorem comass_adj : comass (Z.adj φ) = mass φ := by rw [← mass_adj, adj_adj]
@[simp] theorem comass_smul : comass (t • φ) = t * comass φ := by rw [← mass_adj, adj_smul, mass_smul, mass_adj]
@[simp] theorem comass_shift (u : Z) : comass (Z.shift u φ) = Z.exp u * comass φ := by rw [← mass_adj, adj_shift, mass_pullback, mass_adj]
theorem mass_add (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ + ψ) = mass φ + mass ψ := integral_add h.2 h'.2
theorem mass_sub (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ - ψ) = mass φ - mass ψ := integral_sub h.2 h'.2
theorem comass_add (h : IsProfile φ) (h' : IsProfile ψ) : comass (φ + ψ) = comass φ + comass ψ := by simpa [← adj_add] using mass_add h.adj h'.adj
theorem mass_nonneg (h : IsProfile φ) : 0 ≤ mass φ := h.integral_nonneg
theorem comass_nonneg (h : IsProfile φ) : 0 ≤ comass φ := mass_adj ▸ mass_nonneg h.adj
theorem mass_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : mass φ ≤ mass ψ := integral_mono h.2 h'.2 l
theorem comass_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : comass φ ≤ comass ψ := by simpa using mass_mono h.adj h'.adj (adj_mono l)

theorem mass_sup_add_inf (h : IsProfile φ) (h' : IsProfile ψ) : mass (φ ⊔ ψ) + mass (φ ⊓ ψ) = mass φ + mass ψ := by
  rw [← mass_add h h', ← mass_add (h.sup h') (h.inf h'), add_comm, inf_add_sup]

theorem comass_sup_add_inf (h : IsProfile φ) (h' : IsProfile ψ) : comass (φ ⊔ ψ) + comass (φ ⊓ ψ) = comass φ + comass ψ := by
  rw [← comass_add h h', ← comass_add (h.sup h') (h.inf h'), add_comm, inf_add_sup]

theorem mass_pos (h : IsProfile φ) (c : Continuous φ) (p : 0 < φ z) : 0 < mass φ := c.integral_pos_of_hasCompactSupport_nonneg_nonzero h.3 h.1 p.ne'

namespace IsOpenProfile

theorem profile (h : IsOpenProfile ψ) : IsProfile ψ := by
  obtain ⟨c, hc⟩ := h.bdd
  refine ⟨h.1, (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1 ?_, h.4⟩
  exact Measure.integrableOn_of_bounded h.4.measure_lt_top.ne h.2.measurable.aestronglyMeasurable
    (.of_forall fun σ => (abs_of_nonneg (h.1 σ)).trans_le (hc ⟨σ, rfl⟩))

theorem of_continuous (h : IsProfile ψ) (c : Continuous ψ) : IsOpenProfile ψ := ⟨h.1, c.lowerSemicontinuous, c.bddAbove_range_of_hasCompactSupport h.3, h.3⟩
theorem zero : IsOpenProfile (0 : Z → ℝ) := of_continuous .zero continuous_const

private theorem of (p : IsProfile ψ) (l : LowerSemicontinuous ψ) (b : BddAbove (range ψ)) : IsOpenProfile ψ := ⟨p.1, l, b, p.3⟩

theorem add (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ + ψ) := of (h.profile.add h'.profile) (h.2.add h'.2) (h.3.range_add h'.3)
theorem sup (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ ⊔ ψ) := of (h.profile.sup h'.profile) (h.2.sup h'.2) (bbdAbove_range_sup h.3 h'.3)
theorem inf (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) : IsOpenProfile (φ ⊓ ψ) :=
  of (h.profile.inf h'.profile) (h.2.inf h'.2) (h.3.range_mono _ fun _ => inf_le_left)

theorem comp (h : IsOpenProfile ψ) (e : Z ≃ₜ Z) : IsOpenProfile (ψ ∘ e) :=
  ⟨fun σ => h.1 (e σ), h.2.comp e.continuous, h.3.mono (range_comp_subset_range ..), h.4.comp_homeomorph e⟩

theorem mul (h : IsOpenProfile ψ) {f : Z → ℝ} (c : Continuous f) (p : ∀ σ, 0 < f σ) : IsOpenProfile fun σ => f σ * ψ σ := by
  refine ⟨fun σ => mul_nonneg (p σ).le (h.1 σ), fun σ y (l : y < _) => ?_, ?_, h.4.mul_left⟩
  · obtain ⟨m, l, l'⟩ := exists_between ((div_lt_iff₀' (p σ)).2 l)
    filter_upwards [h.2 σ m l', ((c.tendsto σ).mul_const m).eventually_const_lt ((div_lt_iff₀' (p σ)).1 l)] with τ a b
    exact b.trans (mul_lt_mul_of_pos_left a (p τ))
  · obtain ⟨a, ha⟩ := h.4.bddAbove_image c.continuousOn
    obtain ⟨b, hb⟩ := h.3
    refine ⟨max 0 (a * b), forall_mem_range.2 fun σ => ?_⟩
    by_cases z : ψ σ = 0
    · simp [z]
    have := ha ⟨σ, subset_tsupport _ z, rfl⟩
    exact le_max_of_le_right (mul_le_mul this (hb ⟨σ, rfl⟩) (h.1 σ) ((p σ).le.trans this))

theorem smul (h : IsOpenProfile ψ) (p : 0 ≤ t) : IsOpenProfile (t • ψ) :=
  p.eq_or_lt.elim (fun e => by simpa [← e] using zero) fun p => h.mul continuous_const fun _ => p

theorem shift (h : IsOpenProfile ψ) (u : Z) : IsOpenProfile (Z.shift u ψ) := h.comp (.mulRight u⁻¹)
theorem adj (h : IsOpenProfile ψ) : IsOpenProfile (Z.adj ψ) :=
  (h.comp (.inv Z)).mul (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne') fun σ => inv_pos.2 (Z.exp_pos σ)

theorem exists_seq (h : IsOpenProfile ψ) : ∃ f : ℕ → Z → ℝ, Monotone f ∧ (∀ n, Within (f n) ψ) ∧ ∀ σ, Tendsto (f · σ) atTop (𝓝 (ψ σ)) := by
  let g (n : ℕ) σ := ⨅ τ, ψ τ + n * dist τ σ
  have le n σ τ : g n σ ≤ ψ τ + n * dist τ σ := ciInf_le ⟨0, forall_mem_range.2 fun τ => add_nonneg (h.1 τ) (by positivity)⟩ τ
  have le' n σ : g n σ - 1 / (n + 1) < ψ σ := (sub_lt_self _ (by positivity)).trans_le (by simpa using le n σ σ)
  have c n : Continuous (g n) := (LipschitzWith.of_le_add_mul' n fun σ σ' => sub_le_iff_le_add.1 <| le_ciInf fun τ => by
    nlinarith [le n σ τ, dist_triangle_right τ σ σ', n.cast_nonneg (α := ℝ)]).continuous
  refine ⟨fun n σ => max (g n σ - 1 / (n + 1)) 0, fun m n l σ => ?_, fun n => ⟨?_, by fun_prop, fun σ m => ?_⟩, fun σ => ?_⟩
  · dsimp only; gcongr; exact le_ciInf fun τ => (le m σ τ).trans (by gcongr)
  · exact .of_continuous (by fun_prop) (h.4.mono fun σ => mt fun z => max_eq_right (z ▸ (le' n σ).le)) fun _ => le_max_right ..
  · refine max_lt (le' n σ) (lt_of_le_of_lt ?_ (le' n σ))
    exact closure_minimal (t := {σ | 0 ≤ g n σ - 1 / (n + 1)}) (fun σ z => le_of_not_ge (mt max_eq_right z)) (isClosed_le (by fun_prop) (by fun_prop)) m
  · suffices Tendsto (g · σ) atTop (𝓝 (ψ σ)) by
      simpa [show 0 ≤ ψ σ from h.1 σ] using (this.sub tendsto_one_div_add_atTop_nhds_zero_nat).max (tendsto_const_nhds (x := 0))
    refine tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun n => (le n σ σ).trans_lt (by simpa)⟩
    obtain ⟨m, l, l'⟩ := exists_between l
    obtain ⟨r, p, hr⟩ := Metric.eventually_nhds_iff.1 (h.2 σ m l')
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop m] with n hn
    refine l.trans_le (le_ciInf fun τ => ?_)
    obtain d | d := lt_or_ge (dist τ σ) r
    · exact le_add_of_le_of_nonneg (hr d).le (by positivity)
    · exact le_add_of_nonneg_of_le (h.1 τ) (hn.trans (by gcongr))

end IsOpenProfile

namespace Within

theorem isOpen (h : Within φ ψ) : IsOpenProfile φ := .of_continuous h.1 h.2

theorem le (h : Within φ ψ) (p : IsOpenProfile ψ) : φ ≤ ψ := fun σ => by
  by_cases z : φ σ = 0
  exacts [z ▸ p.1 σ, (h.3 σ (subset_tsupport _ z)).le]

theorem zero : Within 0 ψ := ⟨.zero, continuous_const, by simp⟩
theorem mono (h : Within φ ψ) (l : ψ ≤ χ) : Within φ χ := ⟨h.1, h.2, fun σ m => (h.3 σ m).trans_le (l σ)⟩

theorem sup (h : Within φ ψ) (h' : Within χ ψ) : Within (φ ⊔ χ) ψ := by
  have k {φ χ σ} (h : Within φ ψ) (h' : Within χ ψ) (m : σ ∈ tsupport φ) : χ σ < ψ σ := by
    by_cases z : χ σ = 0
    exacts [z ▸ (h.1.1 σ).trans_lt (h.3 σ m), h'.3 σ (subset_tsupport _ z)]
  refine ⟨h.1.sup h'.1, h.2.sup h'.2, fun σ m => ?_⟩
  obtain m | m := closure_union (X := Z) ▸ closure_mono (Function.support_sup φ χ) m
  exacts [max_lt (k h h m) (k h h' m), max_lt (k h' h m) (k h' h' m)]

theorem shift (h : Within φ ψ) (u : Z) : Within (Z.shift u φ) (Z.shift u ψ) :=
  ⟨h.1.shift u, h.2.comp (by fun_prop), fun _ m => h.3 _ (tsupport_comp_subset_preimage φ (continuous_mul_const u⁻¹) m)⟩

theorem _root_.GaussianFoundations.Rules.continuous_adj (c : Continuous φ) : Continuous (Z.adj φ) :=
  (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne').mul (c.comp continuous_inv)

theorem adj (h : Within φ ψ) : Within (Z.adj φ) (Z.adj ψ) :=
  ⟨h.1.adj, continuous_adj h.2, fun σ m => mul_lt_mul_of_pos_left
    (h.3 _ (tsupport_comp_subset_preimage φ continuous_inv (tsupport_mul_subset_right m))) (inv_pos.2 (Z.exp_pos σ))⟩

end Within

theorem IsOpenProfile.exists_within (h : IsOpenProfile ψ) (hε : 0 < ε) : ∃ φ, Within φ ψ ∧ mass ψ - ε < mass φ ∧ comass ψ - ε < comass φ := by
  obtain ⟨f, m, w, t⟩ := h.exists_seq
  have t₁ := integral_tendsto_of_tendsto_of_monotone (fun n => (w n).1.2) h.profile.2 (.of_forall fun σ _ _ l => m l σ) (.of_forall t)
  have t₂ := integral_tendsto_of_tendsto_of_monotone (fun n => (w n).1.adj.2) h.profile.adj.2 (.of_forall fun σ _ _ l => adj_mono (m l) σ)
    (.of_forall fun σ => (t _).const_mul _)
  obtain ⟨n, hn⟩ := ((t₁.eventually_const_lt (sub_lt_self _ hε)).and (t₂.eventually_const_lt (sub_lt_self _ hε))).exists
  exact ⟨f n, w n, by simp only [← mass_adj]; exact hn⟩

namespace Thin

theorem mono (h : Thin δ z α) (l : δ ≤ ε) : Thin ε z α := ⟨h.1, fun σ => (h.2 σ).trans l, fun n => (h.3 n).trans l⟩

theorem shift (h : Thin δ z α) (u : Z) : Thin δ (z * u) (Z.shift u α) :=
  ⟨h.1.shift u, fun _ => h.2 _, fun n => by rw [← dist_mul_right _ _ u⁻¹, mul_inv_cancel_right]; exact h.3 n⟩

theorem of_le (h : Thin δ z α) (p : IsProfile φ) (l : φ ≤ α) : Thin δ z φ :=
  ⟨p, fun σ => (l σ).trans (h.2 σ), fun {σ} n => h.3 fun z => n ((z ▸ l σ).antisymm (p.1 σ))⟩

theorem mass_le (Z : Flow) (hε : 0 < ε) : ∃ δ > 0, ∀ (z : Z) α, Thin δ z α → mass α ≤ ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt hε (volume.real (Metric.closedBall (1 : Z) 1))
  refine ⟨min δ 1, by positivity, fun z α h => ?_⟩
  replace h := mul_inv_cancel z ▸ h.shift z⁻¹
  rw [← mass_shift z⁻¹]
  refine (mass_mono h.1 (.const (S := Metric.closedBall 1 1) measurableSet_closedBall Metric.isBounded_closedBall p.le) fun σ => ?_).trans ?_
  · exact le_indicator_apply (fun _ => (h.2 σ).trans (min_le_left ..)) fun n => (not_not.1 fun z => n ((h.3 z).trans (min_le_right ..))).le
  · rw [mass, integral_indicator_const _ measurableSet_closedBall]; exact l.le

end Thin

namespace Square
variable {L : Lin} [World L] (C : Square L Z)

theorem box_le {c a b c' a' b' : ℝ} (hc : c' ≤ c) (ha : a ≤ a') (hb : b ≤ b') (z : C.box c' a' b' = 0) : C.box c a b = 0 := by
  have F := C.isEven
  rw [F.clamp] at z ⊢
  refine le_antisymm (le_trans (le_trans ?_ (F.mono ?_ ?_ ?_ (max_le_max_right 0 ha) (max_le_max_right 0 hb))) z.le) (F.nonneg ?_ ?_ ?_)
  · refine F.anti ?_ ?_ ?_ (max_le_max_right 0 hc) <;> simp
  all_goals simp

@[simp] theorem box_zero_right (c a : ℝ) : C.box c a 0 = 0 := by
  rw [C.isEven.clamp]; exact C.box_le (le_max_right ..) le_rfl le_rfl (by rw [C.isEven.zero] <;> simp)

@[simp] theorem box_zero_left (c b : ℝ) : C.box c 0 b = 0 := by rw [C.isEven.symm, box_zero_right]

theorem exists_fits (w : Within χ ψ) (h : IsOpenProfile ψ) :
    ∃ δ > 0, ∀ t z α, Thin δ z α → Fits C.box (Z.shift t ψ) α (Z.shift z (Z.adj (Z.shift t χ))) := by
  have : ∀ᶠ p : Z × ℝ in 𝓝 (1, 0), ∀ τ ∈ tsupport χ, C.box (ψ (p.1 * τ)) p.2 (Z.exp p.1⁻¹ * χ τ) = 0 := by
    refine w.1.3.eventually_forall_of_forall_eventually fun τ m => ?_
    obtain ⟨c, l, hc⟩ := exists_between (w.3 τ m)
    have p := (w.1.1 τ).trans_lt l
    obtain ⟨a, ha, l⟩ := exists_between ((div_lt_one p).2 l)
    obtain ⟨b, hb, z⟩ := C.box_eq_zero l
    have t₁ : Tendsto (fun p : (Z × ℝ) × Z => p.1.1 * p.2) (𝓝 ((1, 0), τ)) (𝓝 τ) := Continuous.tendsto' (by fun_prop) _ _ (one_mul τ)
    have t₂ : Tendsto (fun p : (Z × ℝ) × Z => p.1.2) (𝓝 ((1, 0), τ)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have t₃ : Tendsto (fun p : (Z × ℝ) × Z => Z.exp p.1.1⁻¹ * χ p.2) (𝓝 ((1, 0), τ)) (𝓝 (χ τ)) :=
      Continuous.tendsto' (by have := w.2; fun_prop) _ _ (by simp)
    filter_upwards [t₁.eventually (h.2 τ c hc), t₂.eventually_le_const (mul_pos p hb), t₃.eventually_le_const ((div_lt_iff₀' p).1 ha)] with q h₁ h₂ h₃
    exact C.box_le h₁.le h₂ h₃ (by simpa [z, C.isEven.symm _ (c * b)] using C.isEven.smul p zero_le_one ((div_nonneg (w.1.1 τ) p.le).trans ha.le) hb.le)
  obtain ⟨δ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨δ, p, fun t z α thin σ ϑ => ?_⟩
  by_cases a : α (σ * ϑ) = 0
  · simp [a]
  by_cases b : χ (z * ϑ⁻¹ * t⁻¹) = 0
  · simp [shift, adj, b]
  convert k (x := (σ * ϑ * z⁻¹, α (σ * ϑ))) (Metric.mem_closedBall.2 (Prod.dist_eq.trans_le (max_le ?_ ?_))) _ (subset_tsupport _ b) using 2
  · simp [shift, mul_assoc]
  · simp [shift, adj]; ring
  · rw [← dist_mul_right _ _ z]; simpa using thin.3 a
  · simpa [abs_of_nonneg (thin.1.1 _)] using thin.2 _

inductive Elementary : (Z → ℝ) → Prop
  | zero : Elementary 0
  | bump {ψ : Z → ℝ} {h : ℝ} (u) : C.Bump ψ → IsProfile ψ → Continuous ψ → Z.adj ψ = ψ → 0 < h → Elementary (h • Z.shift u ψ)
  | sup {φ ψ : Z → ℝ} : Elementary φ → Elementary ψ → Elementary (φ ⊔ ψ)

theorem Elementary.isOpen {C : Square L Z} (h : C.Elementary ψ) : IsOpenProfile ψ := by
  induction h with
  | zero => exact .zero
  | bump u _ p c _ h => exact ((IsOpenProfile.of_continuous p c).shift u).smul h.le
  | sup _ _ h h' => exact h.sup h'

theorem exists_elementary (w : Within φ ψ) (h : IsOpenProfile ψ) : ∃ χ, C.Elementary χ ∧ Within φ χ ∧ Within χ ψ := by
  suffices ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ ∀ σ ∈ tsupport φ, φ σ < χ σ from this.imp fun _ k => ⟨k.1, ⟨w.1, w.2, k.2.2⟩, k.2.1⟩
  refine w.1.3.induction_on (p := fun s => ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ ∀ σ ∈ s, φ σ < χ σ) ⟨0, .zero, .zero, by simp⟩
    (fun _ _ l ⟨χ, e, w, k⟩ => ⟨χ, e, w, fun σ m => k σ (l m)⟩) (fun _ _ ⟨_, e, w, k⟩ ⟨_, e', w', k'⟩ =>
      ⟨_, e.sup e', w.sup w', fun σ m => lt_max_iff.2 (m.imp (k σ) (k' σ))⟩) fun σ m => ?_
  obtain ⟨c, l, hc⟩ := exists_between (w.3 σ m)
  obtain ⟨δ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h.2 σ c hc)
  obtain ⟨b, bump, pr, co, sym, one, near⟩ := C.exists_bump (half_pos p)
  obtain ⟨x, hx⟩ := co.exists_forall_ge_of_hasCompactSupport pr.3
  have px := one.trans_le (hx 1)
  have pc := div_pos ((w.1.1 σ).trans_lt l) px
  have co' : Continuous ((c / b x) • Z.shift (x⁻¹ * σ) b) := by unfold shift; fun_prop
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt w.2 co').mem_nhds (by simpa [shift, px.ne'])), _, .bump _ bump pr co sym pc,
    ⟨(pr.shift _).smul pc.le, co', fun τ m => lt_of_le_of_lt ?_ (k (closure_minimal (fun τ n => ?_) Metric.isClosed_closedBall m))⟩, fun _ => id⟩
  · exact (mul_le_mul_of_nonneg_left (hx _) pc.le).trans_eq (div_mul_cancel₀ _ px.ne')
  · have := dist_triangle_right (τ * (x⁻¹ * σ)⁻¹) x 1
    rw [← dist_mul_right _ x (x⁻¹ * σ), inv_mul_cancel_right, mul_inv_cancel_left] at this
    rw [Metric.mem_closedBall]; linarith [near _ (right_ne_zero_of_mul n), near _ px.ne']

end Square
end GaussianFoundations.Rules
