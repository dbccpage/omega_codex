import Gln.GaussianModel.TensorProducts.Hodge.Defs
import Gln.GaussianModel.TensorProducts.Hodge.Tube
import Gln.GaussianModel.TensorProducts.Cycles.Rules
import Gln.GaussianModel.TensorProducts.CuspForms.TruncatedWeights

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Filter Hodge
open scoped ContDiff

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α t : ι → ℝ} {𝒯 𝒮 : Theory R P} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ : ℝ}
  {X Y : ι → Loc P} {N : ℕ} {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {p : P}

@[fun_prop] theorem contDiff_factorCutoff : ContDiff ℝ ∞ (factorCutoff ρ) := Complex.ofRealCLM.contDiff.comp contDiff_plateau

theorem abs_le_of_factorCutoff (r : 0 < ρ) {σ} (h : factorCutoff ρ σ ≠ 0) : |σ| ≤ ρ := by
  have := plateau_ne_zero (neg_le_self (half_pos r).le) (half_pos r) (Complex.ofReal_ne_zero.1 h)
  exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

namespace Hodge

theorem fibreWeight_eq_zero : p ∈ placesOver {q | ¬q ∣ N} → zp N p = 0
  | ⟨_, m, pr, pos⟩ => Chain.fibreWeight_eq_zero _ (leg_eq_of_zp_pos pr pos ▸ m)

theorem obeying (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) (k : I) : Obeying 𝒯 (chain k) :=
  ⟨⟨fun i p m => (g i m).imp fun _ h => by simpa using h.2.2, fun i p m => by simpa using fibreWeight_eq_zero (over_mono (fun _ => mt (·.mul_right N)) (g i m))⟩,
    fun i _ m => Factors.obeys k (g i m).choose_spec.2.2⟩

theorem mem_levels (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) (ne : N ≠ 0) (k : I) (i) : N ∈ 𝒯.levels (fun _ => chain k) i :=
  ⟨ne, fun p m => by simpa using fibreWeight_eq_zero (over_mono (fun _ => mt (·.mul_left 6)) (g i m))⟩

theorem tau_ne_zero {k : I} {B σ} (o : Obeys (chain k p) (tau p)) : Reaches B (chain k p) σ → tau p σ ≠ 0
  | ⟨_, _, s, e⟩ => e ▸ (s.duration_pos.trans_le (duration_le o s)).ne'

theorem under (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (s : 𝒯.Slim fun i => strip ρ (α i)) : 𝒯.Under α fun i p => strip ρ (α i) p / 2 := by
  refine ⟨s.div_const (.const _) fun _ => zero_le_two, fun i p _ σ l ne => ?_⟩
  obtain e | e := eq_or_ne (strip ρ (α i) p) 0
  · simpa [e] using tau_nonneg p σ
  obtain ⟨s, a, b, c⟩ := exists_of_strip r r' e
  obtain rfl := eq_of_dwell ne b (by grind)
  linarith

section
variable {m : ℕ} [NeZero m] {G : GL (Fin m) 𝔸 → ℂ} {γ} {χ : ℝ → ℂ} {S : ι → Set ℕ} {W : ι → GL (Fin m) 𝔸 → ℂ} {c : Chain m} {q : ℕ}

omit [NeZero m] in
theorem wide_height (h : Weights R S α W) : ∀ᶠ B in wide R, ∀ i, HeightLE (B i) (W i) := by
  obtain ⟨Q, b, k⟩ := h.out
  refine (wide_ge b).mono fun B l i _ ne => ?_
  obtain ⟨g, k, γ, s, e⟩ := (k i).choose_spec.2.2.support ne
  exact ⟨g, k, γ, fun a b => (s a b).imp (·.trans (l i)) (·.trans (l i)), e⟩

theorem weights (v : IsVector N γ G) (d : ContDiff ℝ ∞ χ) (short : ∀ t, χ t ≠ 0 → |t| ≤ 1 / 4) (b : Bounded R fun i => exp |α i|) (mem : ∀ i, N ∈ S i) :
    Weights R S α fun i => cuspWeight G χ (R i) (α i) :=
  let ⟨L, l⟩ := d.lipschitzWith_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc fun t h => abs_le.1 (short t h)) (by simp)
  v.weights b mem (.const L.1) (fun _ => l.norm_sub_le) fun _ => short

theorem factorCutoff_short (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (t) (h : factorCutoff ρ t ≠ 0) : |t| ≤ 1 / 4 := by linarith [abs_le_of_factorCutoff r h]

theorem framed_dilation (t) : HasDen 1 (dilation m t) ∧ position (dilation m t) = -t :=
  ⟨Cycle.Tube.den_join, by rw [position, absDet_dilation (NeZero.ne m), log_exp]⟩

theorem weight_dilation (v : IsVector N γ G) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) {τ : ℝ} (e : ∀ t h, G (dilation m t * h) = Complex.exp (τ * t * .I) * G h)
    (pos : 0 < c.zp q) (mem : N ∈ away c) (R a t) :
    weight (cuspWeight G (factorCutoff ρ) R a) (dilation m t • c) = Complex.exp (τ * t * .I) * weight (cuspWeight G (factorCutoff ρ) R (a + t)) c := by
  obtain ⟨_, -, k⟩ := (weights (R := fun _ : Unit => R) (α := fun _ => a) (S := fun _ => {N}) v contDiff_factorCutoff (factorCutoff_short r r') (.const _) fun _ => rfl).out
  obtain ⟨_, rfl, -, k⟩ := k ()
  have iff (h) : At (dilation m t • c) (dilation m t * h) ↔ At c h := by
    simpa [dilation_neg] using (framed_dilation (-t)).1.at_iff (h := dilation m t * h) pos (Cycle.Tube.one_away pos)
  have at' (h) : position (dilation m t * h) = position h - t := by rw [position_mul, (framed_dilation t).2]; ring
  rw [weight, weight, mul_finsum, ← finsum_comp_equiv (Equiv.subRight t)]
  refine finsum_congr fun σ => ?_
  rw [Equiv.subRight_apply]
  conv_rhs => rw [valueAt]
  split_ifs with h
  · obtain ⟨a, b⟩ := h.choose_spec
    generalize h.choose = g at a b
    rw [← b, ← at', ((iff g).2 a).valueAt_eq (q := q) (by simpa) k.right k.level (by simpa), cuspWeight, cuspWeight, trunc, trunc,
      cutoff_congr (v.norm_dilation t g), e, at']
    ring_nf
  rw [mul_zero]
  by_contra ne
  obtain ⟨g, a, b, -⟩ := exists_of_valueAt_ne_zero ne
  rw [← mul_inv_cancel_left (dilation m t) g] at a b
  exact h ⟨_, (iff _).1 a, sub_left_inj.1 ((at' _).symm.trans b)⟩

end

theorem exists_site {k : I} {B x E} (r : 0 < ρ) (r' : ρ ≤ 1 / 8)
    (h : 𝒯.Weighs (fun _ => chain k) B α x E fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)) {i} (m : p ∈ 𝒯.good i) (ne : cuspLabel F ρ (R i) (α i) k p ≠ 0) :
    ∃ σ, |σ - α i| ≤ ρ ∧ Reaches (B i) (chain k p) σ ∧ x i p = finish (chain k p) σ ∧ E i p = densityTime (chain k p) σ := by
  obtain ⟨g, a, z⟩ := exists_of_weight_ne_zero ne
  have l := abs_le_of_factorCutoff r (left_ne_zero_of_mul z)
  have s := (h.height i).reaches (h.isCut.sharp.pos i p m).choose_spec a z
  exact ⟨_, l, s, h.eq i p m _ (by linarith) s⟩

theorem core_near [Nonempty I] (r : 0 < ρ) {q a b} (pos : 0 < zp q p) (m : p ∈ core F ρ a b) : p ∈ near ρ b := by
  have k := Classical.arbitrary I
  obtain ⟨g, a, z⟩ := exists_of_weight_ne_zero (m k)
  exact ⟨_, abs_le_of_factorCutoff r (left_ne_zero_of_mul z), (a.stays.duration_pos.trans_le (duration_le (Factors.obeys k pos) a.stays)).ne'⟩

theorem weighs_le {m} {c : ι → P → Chain m} {B x E W} (h : 𝒯.Weighs c B α x E W) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Weighs c B α x E W :=
  ⟨⟨h.bounded, h.isCut.mono l, h.slim.le l, fun i p m => h.eq i p (l.good i m)⟩, ⟨h.weights.out.imp fun _ => .imp_right fun k i =>
    (k i).imp fun _ => .imp_left fun a => ⟨a.1, fun p m => a.2 p (l.good i m)⟩, h.weights.short⟩, h.height⟩

theorem bounded_phase (τ : ℝ) : Bounded R fun i => Complex.exp (τ * t i * .I) := .of_le_const 1 fun _ => by simp [Complex.norm_exp]

end Hodge

namespace Theory.IsProduct
variable (h : 𝒯.IsProduct F ρ α X)
include h

theorem homog (i) : Homog (half n - 1) (X i) := by
  obtain ⟨_, _, _, -, rfl⟩ := h
  exact (Homog.prod fun k => homog_test (n k) _ _ _).cast (by simp [half])

theorem le (l : 𝒯.TheoryLe 𝒮) : 𝒮.IsProduct F ρ α X := let ⟨B, x, E, w, e⟩ := h; ⟨B, x, E, fun k => weighs_le (w k) l, e⟩

theorem comp (e : κ → ι) : (𝒯.comp e).IsProduct F ρ (fun k => α (e k)) fun k => X (e k) := by
  obtain ⟨B, x, E, w, rfl⟩ := h
  refine ⟨fun k i => B k (e i), fun k i => x k (e i), fun k i => E k (e i), fun k => ?_, rfl⟩
  obtain ⟨⟨b, cut, s, eq⟩, ⟨⟨Q, bQ, l⟩, short⟩, height⟩ := w k
  exact ⟨⟨b.comp e, cut.comp e, s.comp e, fun _ => eq _⟩, ⟨⟨_, bQ.comp e, fun _ => l _⟩, short⟩, fun _ => height _⟩

theorem lives : 𝒯.Lives (fun i => core F ρ (R i) (α i)) X := by
  obtain ⟨B, x, E, w, rfl⟩ := h
  exact (Lives.prod fun k _ => (w k).label.lives_test (w k).isCut.good (n k)).mono fun _ _ _ h k => (h k (Finset.mem_univ k)).1

theorem lives_near [Nonempty I] (r : 0 < ρ) : 𝒯.Lives (fun i => near ρ (α i)) X := h.lives.mono fun i p m => by
  obtain ⟨_, _, _, w, -⟩ := h
  obtain ⟨q, pos⟩ := (w (Classical.arbitrary I)).isCut.sharp.pos i p m
  exact core_near r (q := q) (by simpa using pos)

theorem isTest (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (s : 𝒯.Slim fun i => strip ρ (α i)) : 𝒯.IsTest (fun i p => strip ρ (α i) p / 2) X := by
  obtain ⟨B, x, E, w, rfl⟩ := h
  refine .prod (under r r' s).slim fun k _ => (w k).isTest (under r r' s) fun i p m => ?_
  obtain ⟨q, pos⟩ := (w k).isCut.sharp.pos i p m
  exact Factors.obeys k (q := q) (by simpa using pos)

omit h in
theorem unique (a : 𝒯.full.IsProduct F ρ α X) (b : 𝒯.full.IsProduct F ρ α Y) : 𝒯.full.Null fun i => X i - Y i := by
  obtain ⟨B, x, E, a, rfl⟩ := a
  obtain ⟨B', x', E', b, rfl⟩ := b
  refine (Cong.prod (C := fun _ => 1) fun k _ => ⟨((a k).label.lives_test (a k).isCut.good (n k)).tame, ((b k).label.lives_test (b k).isCut.good (n k)).tame,
    (a k).label.test_congr (S := fun _ => .univ) (b k).label (a k).isCut.good (b k).isCut.good ((a k).isCut.good.sub (b k).isCut.good).size
      (.of_tame .one (by simp)) (fun i p m _ => ?_) _⟩).null.congr fun _ => one_mul _
  obtain e | ne := eq_or_ne (cuspLabel F ρ (R i) (α i) k p) 0
  · exact .inl ⟨mul_eq_zero_of_left e _, mul_eq_zero_of_left e _⟩
  obtain ⟨σ, l, s⟩ := (a k).mem_tube m ne
  obtain ⟨σ', l', s'⟩ := (b k).mem_tube m ne
  obtain rfl := eq_of_dwell s.dwell_pos.ne' s'.dwell_pos.ne' (by clear * - l l'; grind)
  simp [(a k).eq i p m σ l s, (b k).eq i p m σ l s']

end Theory.IsProduct

variable (v : ∀ k, IsVector N (β k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 8)
include v r r'

theorem exists_product (b : Bounded R fun i => exp |α i|) (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) : ∃ X, 𝒯.full.IsProduct F ρ α X := by
  suffices ∀ k, ∃ B x E, 𝒯.full.Weighs (fun _ => chain k) B α x E fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i) by
    choose B x E h using this
    exact ⟨_, B, x, E, h, rfl⟩
  intro k
  have := Factors.neZero P k
  have o := obeying (𝒯 := 𝒯.full) g k
  have w := weights (v k) contDiff_factorCutoff (factorCutoff_short r r') b (mem_levels (𝒯 := 𝒯.full) g (v k).level_ne k)
  obtain ⟨B, bB, -, height⟩ := exists_wide (wide_height w)
  obtain ⟨Q, bQ, one, ends⟩ := exists_wide (Theory.exists_ends (P := P) (n k) bB)
  obtain ⟨D, d⟩ := exists_datum (chains P k) (bQ.add (.const 1)) fun i => by linarith [one i]
  obtain ⟨L, bL, -, ready⟩ := exists_wide (d.ready o)
  obtain ⟨H, cv, size, near⟩ := d.cvx o.sharp
  obtain ⟨u, E, -, e⟩ := ends 𝒯.full _ _ α (ready rfl (Theory.hasVerticalGraphs_full (fun i _ m => z_of_over (g i m)) (fun _ => log_big_nonneg _)
    (by simpa [exp_log (big_pos _)] using bL.big)) ((Theory.Actual.of_convex cv size (.of_size size)).good.near near) bQ fun i => ⟨one_pos.trans_le (one i), le_rfl⟩)
  exact ⟨B, _, E, e, w, height⟩

theorem flow_mem_core (m : p ∈ placesOver {q | ¬q ∣ 6 * N}) (R a t) : flow t p ∈ core F ρ R a ↔ p ∈ core F ρ R (a + t) := forall_congr' fun k => by
  have := Factors.neZero P k
  obtain ⟨τ, e⟩ := (v k).exists_frequency
  rw [cuspLabel, chain_flow, weight_dilation (q := m.choose) (v k) r r' e (by simpa using m.choose_spec.2.2)
    ⟨(v k).level_ne, by simpa using fibreWeight_eq_zero (over_mono (fun _ => mt (·.mul_left 6)) m)⟩]
  simp

variable (P) in
theorem exists_phase : ∃ τ : ℝ, ∀ {ι : Type} {R α t : ι → ℝ} {𝒯 : Theory R P} {X Y}, (Bounded R fun i => exp |t i|) →
    (∀ i, ∀ p ∈ 𝒯.good i, flow (t i) p ∈ 𝒯.good i) → 𝒯.full.IsProduct F ρ α X → 𝒯.full.IsProduct F ρ (fun i => α i + t i) Y →
      (∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) → 𝒯.full.Null fun i => Loc.pull (flow (t i)) (X i) - Complex.exp (τ * t i * .I) • Y i := by
  have := Factors.neZero P
  choose τ freq using fun k => (v k).exists_frequency
  refine ⟨∑ k, τ k, ?_⟩
  rintro ι R α t 𝒯 _ _ bt inv ⟨B, x, E, a, rfl⟩ ⟨B', x', E', b, rfl⟩ g
  have le : (𝒯.full.flow t).TheoryLe 𝒯.full := ⟨inv, .of_size (size_flow ⟨_, .const 1, fun _ => sizeLE_majorant⟩ bt), .zero⟩
  suffices ∀ k ∈ Finset.univ, 𝒯.full.Cong (fun _ => 1) (fun i => Loc.pull (flow (t i)) (test (n k) (cuspLabel F ρ (R i) (α i) k) (x k i) (E k i)))
      fun i => test (n k) (fun p => Complex.exp (τ k * t i * .I) * cuspLabel F ρ (R i) (α i + t i) k p) (x' k i) (E' k i) from
    (Theory.Cong.prod this).null.congr fun i => by simp [test_const_mul, Finset.prod_smul, Finset.sum_mul, Complex.exp_sum]
  intro k _
  have l := ((a k).label.flow bt).le le
  have l' := (Theory.Label.const (b k).slim (bounded_phase (t := t) (τ k))).mul (b k).label
  have gx := ((a k).isCut.good.flow bt).le le
  have size := boundedSize_lag ((chains P k).family R) bt
  have gy := gx.add (Theory.Actual.unit (fun _ => (chains P k).unit _) size).good
  have cx : 𝒯.full.Cong (fun _ => 1) _ _ := ⟨.dv gx, .dv gy, (Theory.Null.unit (fun _ => (chains P k).unit _) size).neg.congr fun _ => by simp [divisor_add₂]⟩
  have cy := cx.sub (.refl (.dv l.slim.good))
  simp only [pull_test]
  refine (((Theory.Cong.refl l.tame).mul (cx.theta cy (n k))).add ((Theory.Cong.refl (.divisorCondition (l.good l.slim.good (.const 1) fun i p m => by
    simp [abs_of_nonneg (l.slim.nonneg i p m)]))).mul (cx.rest cy (n k)))).trans ⟨(l.lives_test gy _).tame, (l'.lives_test (b k).isCut.good _).tame,
      l.test_congr (S := fun _ => .univ) l' gy (b k).isCut.good (gy.sub (b k).isCut.good).size (.of_tame .one (by simp)) (fun i p m _ => ?_) _⟩
  obtain ⟨q, pos⟩ := (a k).isCut.sharp.pos i p m
  have e := weight_dilation (v k) r r' (freq k) pos ⟨(v k).level_ne, (mem_levels g (v k).level_ne k i).2 p m⟩ (R i) (α i) (t i)
  rw [← chain_flow] at e
  obtain z | ne := eq_or_ne (weight (cuspWeight (F k) (factorCutoff ρ) (R i) (α i + t i)) (chain k p)) 0
  · simp [e, z]
  obtain ⟨σ, near, s, e₁, e₂⟩ := exists_site r r' (a k) (inv i p m) (e.trans_ne (mul_ne_zero (Complex.exp_ne_zero _) ne))
  obtain ⟨σ', near', s', e₃, e₄⟩ := exists_site r r' (b k) m ne
  rw [chain_flow] at s e₁ e₂
  obtain rfl := eq_of_dwell (dwell_dilation σ ▸ s.dwell_pos.ne') s'.dwell_pos.ne' (by clear * - near near' r'; grind)
  have := (framed_dilation (-t i)).1.finish (σ := σ) pos (Cycle.Tube.one_away pos)
  rw [(framed_dilation _).2, dilation_neg, inv_inv, neg_neg] at this
  exact .inr ⟨e, by rw [e₁, e₃, this s.dwell_pos.ne']; exact sub_add_cancel .., by rw [e₂, e₄, dwell_dilation]⟩

end GaussianTensorProducts
