import Gln.GaussianModel.Foundations.Motives.Limits.Sheaves
import Gln.GaussianModel.Foundations.Motives.Limits.Moments
import Gln.GaussianModel.Foundations.Motives.Reductions.Order
import Gln.GaussianModel.Foundations.Integers.LocalDistance

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Sheaf Places
open Integers (locDist)
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}
  {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {V' : L'.Div} {μ : Measure L.Place} {μ' : Measure L'.Place} {Δ : ℝ}

def placesOf (V : L.Div) : Measure L.Place := volume.withDensity fun v => .ofReal (order V v)

instance : IsFiniteMeasure (placesOf V) := isFiniteMeasure_withDensity_ofReal (integrable_order V).2

theorem ae_placesOf {P : L.Place → Prop} : (∀ᵐ v ∂placesOf V, P v) ↔ ∀ᵐ v, 0 < order V v → P v := by
  simp [placesOf, ae_withDensity_iff (measurable_order V).ennreal_ofReal]

theorem mul_integral_tail (F : L.Sheaf ι) (v) {c : ℝ} (p : 0 ≤ Δ) (q : 0 ≤ c) :
    c * ∫ a in 0..Δ, tail F v (a * c) = Nat.card ι * (Δ * c) - lenTo F v (Δ * c) := by
  rw [intervalIntegral.mul_integral_comp_mul_right, lenTo_eq _ _ (mul_nonneg p q), zero_mul, intervalIntegral.integral_of_le (mul_nonneg p q)]; ring

theorem integrable_integral_tail (F : L.Sheaf ι) (p : 0 ≤ Δ) : Integrable (fun v => ∫ a in 0..Δ, tail F v (a * order V v)) (placesOf V) := by
  rw [placesOf, integrable_withDensity_iff_integrable_smul' (measurable_order V).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (order_nonneg ..), smul_eq_mul, mul_integral_tail F _ p (order_nonneg ..)]
  have i := (integrable_order V).const_mul Δ
  exact (i.const_mul _).sub (integrable_lenTo F i)

theorem integral_integral_tail (F : L.Sheaf ι) (h : 0 ≤ V) (p : 0 ≤ Δ) :
    ∫ v, (∫ a in 0..Δ, tail F v (a * order V v)) ∂placesOf V = Nat.card ι * (Δ * ddeg V) - len F ((ideal (Δ • V)).pow ι) := by
  rw [placesOf, integral_withDensity_eq_integral_toReal_smul (measurable_order V).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (order_nonneg ..), smul_eq_mul, mul_integral_tail F _ p (order_nonneg ..)]
  have i := (integrable_order V).const_mul Δ
  rw [integral_sub (i.const_mul _) (integrable_lenTo F i), integral_const_mul, integral_const_mul, integral_order h,
    ← lenMod_order (smul_div_nonneg p h), lenMod_congr (order_smul h p), lenMod]

structure Over (Λ : SubspaceLimitRule 𝒰 L L') (V : L.Div) (V' : L'.Div) (μ : Measure L.Place) (μ' : Measure L'.Place) : Prop where
  nonneg : 0 ≤ V
  nonneg' : 0 ≤ V'
  mem : (V, V') ∈ Λ.divs
  eq : μ = placesOf V
  eq' : μ' = placesOf V'

variable (Λ V V') in
def tailMonoid : Submonoid (ℕ × (L.Place ⊕ L'.Place) → ℝ → ℝ) where
  carrier := {M | ∃ (ι : Type) (_ : Finite ι) (F F' : _), Λ.Matched (ι := ι) F F' ∧
    M = fun x => x.2.elim (fun v a => tail (F x.1) v (a * order V v)) fun v a => tail (F' x.1) v (a * order V' v)}
  one_mem' := ⟨Unit, inferInstance, _, _, matched_bot, by ext ⟨_, _ | _⟩ <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, F, F', h, rfl⟩ ⟨κ, _, G, G', k, rfl⟩
    obtain ⟨S, c, l⟩ := Site.exists_large (eventually_countable_forall.2 fun n =>
      ((eventually_lies (F n)).and (eventually_lies (G n))).and ((eventually_lies (F' n)).and (eventually_lies (G' n))))
    obtain ⟨g, d⟩ := Site.exists_disjoint c c
    refine ⟨ι × κ, inferInstance, _, _, h.left.sup (k.move g).right, ?_⟩
    ext ⟨n, v | v⟩ a <;> dsimp only [Pi.mul_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [tail_left_sup_right (Lies.apart (l n).1.1 (Lies.image (l n).1.2 g) d), tail_move]
    · rw [tail_left_sup_right (Lies.apart (l n).2.1 (Lies.image (l n).2.2 g) d), tail_move]

theorem To.exists_bundle_approx {X : ℕ → L.Sub ι} {Y} (t : Λ.To X Y) : ∃ (B : ℕ → L.Sub ι) (B' : ℕ → L'.Sub ι),
    Λ.Matched (fun n => sheaf (B n)) (fun n => sheaf (B' n)) ∧ ∀ ε > 0, ∀ᶠ n in 𝒰, Bdl (B n) ∧ Bdl (B' n) ∧ dist (B n) (X n) ≤ ε ∧ dist (B' n) Y ≤ ε := by
  obtain ⟨B, b, d⟩ := exists_bdl_tendsto_dist X
  obtain ⟨B', b', d'⟩ := exists_subbundle_seq_tendsto Y
  refine ⟨B, B', matched_sheaf (t.congr_dist (d.mono_left Λ.le_atTop)) (d'.mono_left Λ.le_atTop) b b', fun ε e => Λ.le_atTop ?_⟩
  filter_upwards [d.eventually_le_const e, Metric.tendsto_nhds.1 d' ε e] with n x y using ⟨b n, b' n, by rwa [dist_comm], y.le⟩

namespace Over
variable (h : Λ.Over V V' μ μ') {X X' : ℕ → L.Sub ι} {Y Y' : L'.Sub ι}

include h in
theorem exists_joint : ∃ J : Joint 𝒰 μ μ', ∀ M ∈ Λ.tailMonoid V V', ∀ Δ > 0, (fun x => ∫ a in 0..Δ, M x a) ∈ J.alg := by
  obtain ⟨p, p', m, rfl, rfl⟩ := h
  apply Joint.exists_of_tails <;> rintro _ ⟨ι, _, F, F', k, rfl⟩
  · rintro ⟨n, v | v⟩ <;> exact (antitone_tail ..).comp_monotone (monotone_mul_right_of_nonneg (order_nonneg ..))
  · exact ⟨Nat.card ι, by rintro ⟨n, v | v⟩ <;> simp [abs_of_nonneg]⟩
  · refine fun c q => ⟨_, ⟨ι, _, _, _, k.twist (smul_div_nonneg q p) (smul_div_nonneg q p') (smul_mem_divisors m c), rfl⟩, ?_⟩
    have H {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (p : 0 ≤ V) (F : L.Sheaf ι) :
        ∀ᵐ v ∂placesOf V, ∀ a ≥ 0, tail (ideal (c • V) • F) v ((a + c) * order V v) = tail F v (a * order V v) :=
      ae_placesOf.2 <| (ae_hasOrder p).mono fun v o _ a l => by
        rw [(o.smul q).tail_smul F (by positivity), ite_eq_right (by nlinarith)]; ring_nf
    exact Joint.eventually_most.2 (.of_forall fun n => ⟨H p (F n), H p' (F' n)⟩)
  · refine fun c q => ⟨fun n => ⟨integrable_integral_tail (F n) q, integrable_integral_tail (F' n) q⟩, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, integral_integral_tail _ p q, integral_integral_tail _ p' q]
    simpa [degree_eq₂ m] using (k.tendsto_len (smul_div_nonneg q p) (smul_div_nonneg q p') (smul_mem_divisors m c)).neg

def joint : Joint 𝒰 μ μ' := h.exists_joint.choose

include h in
theorem ae_left {P : L.Place → Prop} : (∀ᵐ v ∂μ, P v) ↔ ∀ᵐ v, 0 < order V v → P v := h.eq ▸ ae_placesOf

include h in
theorem ae_right {P : L'.Place → Prop} : (∀ᵐ v ∂μ', P v) ↔ ∀ᵐ v, 0 < order V' v → P v := h.eq' ▸ ae_placesOf

theorem law_of_near (p : 0 < Δ) {g : ℕ → L.Place → ℝ} {g'} (H : ∀ ε > 0, ∃ F F', Λ.Matched (ι := ι) F F' ∧ ∀ᶠ n in 𝒰,
    (∀ᵐ v ∂μ, |lenTo (F n) v (Δ * order V v) / (Δ * order V v) - g n v| ≤ ε) ∧
      ∀ᵐ v ∂μ', |lenTo (F' n) v (Δ * order V' v) / (Δ * order V' v) - g' v| ≤ ε) : h.joint.Law g g' := .of_mem <| h.joint.closed fun ε e => by
  obtain ⟨F, F', k, d⟩ := H ε e
  refine ⟨_, sub_mem (h.joint.alg.algebraMap_mem (Nat.card ι)) (h.joint.alg.smul_mem (h.exists_joint.choose_spec _ ⟨ι, _, F, F', k, rfl⟩ Δ p) Δ⁻¹),
    Joint.eventually_most.2 (d.mono fun n => ?_)⟩
  have K {L : Lin} [World L] [Sheaves L] [Places L] (F : L.Sheaf ι) (v) {c : ℝ} (q : 0 < c) :
      lenTo F v (Δ * c) / (Δ * c) = Nat.card ι - Δ⁻¹ * ∫ a in 0..Δ, tail F v (a * c) := by
    have := mul_integral_tail F v p.le q.le; grind
  simp only [h.ae_left, h.ae_right]
  exact .imp (.mono · fun v a q => by simpa [K _ _ q] using a q) (.mono · fun v a q => by simpa [K _ _ q] using a q)

theorem law_tailOf (t : Λ.To X Y) (f : Mat ι κ) (p : 0 < Δ) : h.joint.Law (fun n v => ∫ t in 0..1, (Nat.card κ - tailOf f (X n) v (t * (Δ * order V v))))
    fun v => ∫ t in 0..1, (Nat.card κ - tailOf f Y v (t * (Δ * order V' v))) := h.law_of_near (ι := κ) p fun ε e => by
  obtain ⟨B, B', m, d⟩ := t.exists_bundle_approx
  have K {L : Lin} [World L] [Sheaves L] [Places L] {B X : L.Sub ι} (b : Bdl B) (d : dist B X ≤ ε) (v) {a : ℝ} (q : 0 < a) :
      |lenTo ((sheaf B).map f) v a / a - ∫ t in 0..1, (Nat.card κ - tailOf f X v (t * a))| ≤ ε := by
    have i X : IntervalIntegrable (fun t => Nat.card κ - tailOf f X v (t * a)) volume 0 1 :=
      intervalIntegrable_const.sub ((antitone_tailOf ..).comp_monotone (monotone_mul_right_of_nonneg q.le)).intervalIntegrable
    have e := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) (fun t => Nat.card κ - tailOf f B v t) q.ne'
    rw [zero_mul, one_mul, intervalIntegral.integral_of_le q.le, smul_eq_mul, ← div_eq_inv_mul] at e
    rw [lenTo, ← tailOf_eq f b, ← e, ← intervalIntegral.integral_sub (i _) (i _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun t _ => ?_).trans (by simp)
    simpa [abs_sub_comm] using (abs_tailOf_sub_le f B X v _).trans d
  exact ⟨_, _, m.map f, (d ε e).mono fun n ⟨b, b', d, d'⟩ => ⟨h.ae_left.2 (.of_forall fun v q => K b d v (mul_pos p q)),
    h.ae_right.2 (.of_forall fun v q => K b' d' v (mul_pos p q))⟩⟩

theorem law_locDist (t : Λ.To X Y) (t' : Λ.To X' Y') (p : 0 < Δ) :
    h.joint.Law (fun n v => locDist v (Δ * order V v) (X n) (X' n)) fun v => locDist v (Δ * order V' v) Y Y' := by
  simp only [Integers.locDist_eq, Integers.locRk, Integers.sumRk]
  refine .sub (.sub (.const_mul ?_ 2) (.of_tendsto t.tendsto_rk)) (.of_tendsto t'.tendsto_rk)
  exact h.law_tailOf (κ := ι) (t.prod t') _ p

theorem law_order {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) (q : 0 < Δ) :
    h.joint.Law (fun _ v => min (order U v / order V v) Δ) fun v => min (order U' v / order V' v) Δ := by
  have K {L : Lin} [World L] [Sheaves L] [Places L] (V) {U : L.Div} (p : 0 ≤ U) : ∀ᵐ v, 0 < order V v →
      lenTo (ideal U) v (Δ * order V v) / (Δ * order V v) = 1 - min (order U v / order V v) Δ / Δ := (ae_hasOrder p).mono fun v o r => by
    rw [← mul_top (ideal U), mul_def, o.lenTo_smul]
    obtain l | l := le_total (order U v) (Δ * order V v)
    · rw [lenTo_top _ (sub_nonneg.2 l), min_eq_left ((div_le_iff₀ r).2 l)]; simp; field_simp
    · rw [lenTo_of_nonpos (sub_nonpos.2 l), min_eq_right ((le_div_iff₀ r).2 l)]; simp [q.ne']
  have := h.law_of_near (g := fun _ v => 1 - min (order U v / order V v) Δ / Δ) (g' := fun v => 1 - min (order U' v / order V' v) Δ / Δ) q
    fun ε e => ⟨_, _, matched_ideal p p' m, .of_forall fun _ => ⟨(h.ae_left.2 (K V p)).mono fun _ k => by simpa [k] using e.le,
      (h.ae_right.2 (K V' p')).mono fun _ k => by simpa [k] using e.le⟩⟩
  simpa [q.ne'] using this.comp (Φ := fun x => (1 - x) * Δ) (by fun_prop)

end Over
end GaussianFoundations.Motives.SubspaceLimitRule
