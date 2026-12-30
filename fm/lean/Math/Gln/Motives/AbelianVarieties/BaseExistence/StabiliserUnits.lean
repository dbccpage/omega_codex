import Gln.Motives.AbelianVarieties.BaseExistence.Distance
import Gln.GaussianModel.Arakelov.Places.Main

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianVarieties.Pascal GaussianVarieties.Setting GaussianVarieties.Ground

theorem ae_not_of_small {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : α → ℝ} {B : α → Prop}
    (h : ∀ η > 0, ∃ g : α → ℝ, Integrable g μ ∧ (∀ v, 0 ≤ g v) ∧ ∫ v, g v ∂μ ≤ η ∧ ∀ v, B v → J v ≤ g v) : ∀ᵐ v ∂μ, 0 < J v → ¬B v := by
  have key (n : ℕ) : ∀ᵐ v ∂μ, ¬(1 ≤ n * J v ∧ B v) := by
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_) zero_le
    have pos' : (0 : ℝ) < ε := pos
    obtain ⟨g, i, z, l, b⟩ := h (ε / (n + 1)) (by positivity)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ((i.const_mul n).measure_le_integral (.of_forall fun v => mul_nonneg n0 (z v)) fun v m => ?_).trans ?_
    · have m := not_not.1 m
      exact m.1.trans (mul_le_mul_of_nonneg_left (b v m.2) n0)
    rw [zero_add, integral_const_mul, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left l n0).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [ae_all_iff.2 key] with v k pos b
  obtain ⟨n, l⟩ := exists_nat_ge (1 / J v)
  exact k n ⟨(div_le_iff₀ pos).1 l, b⟩

theorem abs_integral_locDist_sub_le {L : Lin} [World L] [Sheaves L] [Places L] {u : L.Map Unit Unit} (b : Function.Bijective u) (g : Bdl u.graph) {h : ℝ}
    (l : ht u.graph ≤ h) {V : L.Div} (p : PosDiv V) {c : ℝ} (pos : 0 < c) (X Y : L.Sub Unit) :
    |(∫ v, order V v * Integers.locDist v (c * order V v) (u.image X) (u.image Y)) - ddeg V * distAt (c • V) X Y| ≤ 6 * h / c := by
  have k := abs_distAt_image_sub_le b g l (p.smul pos) X Y
  have d := p.pos
  rw [map_smul, smul_eq_mul] at k
  rw [Integers.integral_locDist_mul _ _ p.nonneg pos, ← mul_sub, abs_mul, abs_of_pos d]
  refine (mul_le_mul_of_nonneg_left k d.le).trans_eq ?_
  field_simp

section
variable [GaussianVarieties.Ground] {p : Nat.Primes} {V : L.Div} {O : Subring Qbar}

def ScalesAt (v : L.Place) : Prop := ∀ ⦃X Y : L.Sub Unit⦄, Kbar X → Kbar Y → ∀ z, Fixes z v → ∀ a,
  Integers.locDist v (modulus z * a) (GaussianVarieties.Setting.act z X) (GaussianVarieties.Setting.act z Y) = Integers.locDist v a X Y

theorem ae_scalesAt (h : Part matrices p V O) : ∀ᵐ v, 0 < order V v → ScalesAt v := by
  filter_upwards [Arakelov.Places.ae_scales (some p), order_inf h.nonneg (h.nonneg.trans h.le)] with v s e pos X Y x y z fix a
  rw [inf_eq_left.2 h.le] at e
  have pos' : 0 < order (Arakelov.Places.spot (some p)) v := pos.trans_le (e.trans_le (min_le_right ..))
  have k (t : ℝ) : tailOf (.fst + .snd) ((GaussianVarieties.Setting.act z X).prod (GaussianVarieties.Setting.act z Y)) v (t * (modulus z * a)) = tailOf (.fst + .snd) (X.prod Y) v (t * a) := by
    have m : GaussianVarieties.Setting.act z (X.prod Y) = (GaussianVarieties.Setting.act z X).prod (GaussianVarieties.Setting.act z Y) := PHom.map_prod _ x y
    rw [mul_left_comm, ← m]
    exact s pos' _ (Class.prod _ x y) z fix _
  have rx : rk (GaussianVarieties.Setting.act z X) = rk X := (GaussianVarieties.Setting.act z).rk_eq x
  have ry : rk (GaussianVarieties.Setting.act z Y) = rk Y := (GaussianVarieties.Setting.act z).rk_eq y
  simp only [Integers.locDist, k, rx, ry]

theorem exists_pair (p : Nat.Primes) (x : Qbar) {ε : ℝ} (pos : 0 < ε) : ∃ (A A' : L.Sub Unit) (u w : L.Map Unit Unit), Kbar A ∧ Kbar A' ∧
    (Function.Bijective u ∧ Bdl u.graph ∧ ht u.graph ≤ ε) ∧ (Function.Bijective w ∧ Bdl w.graph ∧ ht w.graph ≤ ε * p) ∧
    dist (u.image (line matrices 0 (some 0, 1 / 2))) A ≤ ε ∧ dist (u.image (line matrices 0 (some x, 1 / 2))) A' ≤ ε ∧
    ∀ z, modulus z = p → dist (w.image (line matrices (Real.log p) (some 0, 1 / 2))) (GaussianVarieties.Setting.act z A) ≤ ε ∧
      dist (w.image (line matrices (Real.log p) (some (galOf z x), 1 / 2))) (GaussianVarieties.Setting.act z A') ≤ ε := by
  obtain ⟨A, num, h⟩ := Arakelov.Places.exists_translates (fun b : Bool => (some (cond b x 0), 1 / 2)) one_pos pos
  have k (t : ℝ) := h t ((levels matrices).frame (Real.exp t)) (((levels matrices).scale_width (Real.exp_pos t)).trans (one_mul _).symm)
  obtain ⟨u, bu, gu, hu, du⟩ := k 0
  obtain ⟨w, bw, gw, hw, dw⟩ := k (Real.log p)
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  rw [Real.exp_zero, mul_one] at hu
  rw [Real.exp_log p0] at hw
  refine ⟨A false, A true, u, w, GaussianVarieties.Pascal.field_le (num _).field, GaussianVarieties.Pascal.field_le (num _).field, ⟨bu, gu, hu⟩, ⟨bw, gw, hw⟩, ?_, ?_, fun z e => ?_⟩
  · have := du (1, false)
    simp only [conj_one, translate_zero (num false).field] at this
    exact this
  · have := du (1, true)
    simp only [conj_one, translate_zero (num true).field] at this
    exact this
  have time : z.1.toAdd = Real.log p := by rw [← e, modulus_apply, Real.log_exp]
  rw [GaussianVarieties.Pascal.act_eq z (num false).field, GaussianVarieties.Pascal.act_eq z (num true).field, time]
  refine ⟨?_, dw (galOf z, true)⟩
  have := dw (galOf z, false)
  simp only [GaussianVarieties.Pascal.conj, Bool.cond_false, Option.map_some, map_zero] at this
  exact this

theorem ae_not_unit_pair (h : Part matrices p V O) {a ρ : Qbar} (m : a ∈ O) (ne : ρ ≠ 0) (r : ρ ∈ O) (r' : ρ⁻¹ ∈ O) :
    ∀ᵐ v, 0 < order V v → ¬(ScalesAt v ∧ ∃ z, Fixes z v ∧ modulus z = p ∧ galOf z (p.1 * a) = ρ) := by
  refine ae_not_of_small fun η η0 => ?_
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have l0 : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
  have d0 := h.pos
  obtain ⟨θ, θ0, θ1⟩ := exists_pos_mul_lt (half_pos η0) (4 * ddeg V)
  have c0 : 0 < θ * Real.log p := mul_pos θ0 l0
  have c1 : 0 < p * (θ * Real.log p) := mul_pos p0 c0
  have near := distAt_line_le h m θ0
  have far := distAt_line_unit h ne r r' c1 (Real.log p)
  generalize θ * Real.log p = c at c0 c1 near far
  obtain ⟨A, A', u, w, x, x', ⟨bu, gu, hu⟩, ⟨bw, gw, hw⟩, d, d', dz⟩ := exists_pair p (p.1 * a) (ε := min (1 / 8) (η / 48 * c)) (by positivity)
  have e₁ := min_le_left (1 / 8) (η / 48 * c)
  have e₂ := min_le_right (1 / 8) (η / 48 * c)
  generalize min (1 / 8) (η / 48 * c) = ε at *
  have i₁ := (abs_le.1 (abs_integral_locDist_sub_le bu gu hu h.toPosDiv c0 (line matrices 0 (some 0, 1 / 2)) (line matrices 0 (some (p.1 * a), 1 / 2)))).2
  have i₂ := (abs_le.1 (abs_integral_locDist_sub_le bw gw hw h.toPosDiv c1 (line matrices (Real.log p) (some 0, 1 / 2)) (line matrices (Real.log p) (some ρ, 1 / 2)))).1
  have b₁ : 6 * ε / c ≤ η / 8 := by rw [div_le_iff₀ c0]; linarith
  have b₂ : 6 * (ε * p) / (p * c) = 6 * ε / c := by field_simp
  have b₃ := mul_le_mul_of_nonneg_left near d0.le
  rw [far, b₂] at i₂
  replace dz z (e : modulus z = p) (e' : galOf z (p.1 * a) = ρ) := And.intro (dz z e).1 (e' ▸ (dz z e).2 :
    dist (w.image (line matrices (Real.log p) (some ρ, 1 / 2))) (GaussianVarieties.Setting.act z A') ≤ ε)
  generalize u.image (line matrices 0 (some 0, 1 / 2)) = X₁, u.image (line matrices 0 (some (p.1 * a), 1 / 2)) = Y₁ at d d' i₁
  generalize w.image (line matrices (Real.log p) (some 0, 1 / 2)) = X₂, w.image (line matrices (Real.log p) (some ρ, 1 / 2)) = Y₂ at dz i₂
  have j := integrable_order V
  have j₁ := Integers.integrable_locDist X₁ Y₁ j ((measurable_order V).const_mul c)
  have j₂ := Integers.integrable_locDist X₂ Y₂ j ((measurable_order V).const_mul (p * c))
  refine ⟨fun v => 2 * (order V v * Integers.locDist v (c * order V v) X₁ Y₁ + (order V v - order V v * Integers.locDist v (p * c * order V v) X₂ Y₂)),
    (j₁.add (j.sub j₂)).const_mul 2, fun v => ?_, ?_, ?_⟩
  · have a₁ := Integers.locDist_nonneg v (c * order V v) X₁ Y₁
    have a₂ : Integers.locDist v (p * c * order V v) X₂ Y₂ ≤ 1 := (Integers.locDist_le_card ..).trans_eq (by simp)
    have a₃ := order_nonneg V v
    nlinarith [mul_nonneg a₃ a₁, mul_le_mul_of_nonneg_left a₂ a₃]
  · have s := integral_add j₁ (j.sub j₂)
    have s' := integral_sub j j₂
    simp only [Pi.sub_apply] at s
    rw [integral_const_mul, s, s', integral_order h.nonneg]
    linarith
  rintro v ⟨s, z, fix, e, e'⟩
  obtain ⟨k, k'⟩ := dz z e e'
  have a₁ := s x x' z fix (c * order V v)
  rw [e, ← mul_assoc] at a₁
  have a₂ := Integers.locDist_le_add v (p * c * order V v) X₂ Y₂ (GaussianVarieties.Setting.act z A) (GaussianVarieties.Setting.act z A')
  have a₃ := Integers.locDist_le_add v (c * order V v) A A' X₁ Y₁
  rw [dist_comm A, dist_comm A'] at a₃
  have a₄ : Integers.locDist v (p * c * order V v) X₂ Y₂ ≤ Integers.locDist v (c * order V v) X₁ Y₁ + 1 / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a₄ (order_nonneg V v)]

end

theorem ae_not_unit [GaussianVarieties.Ground] {p : Nat.Primes} {V : L.Div} {O : Subring Qbar} (h : Part matrices p V O) :
    ∀ᵐ v, 0 < order V v → ∀ z, Fixes z v → modulus z = p → ∀ a ∈ O, galOf z (p.1 * a) ∈ O → galOf z (p.1 * a) ≠ 0 → (galOf z (p.1 * a))⁻¹ ∉ O := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  have key : ∀ᵐ v, ∀ a ρ : Qbar, a ∈ O → ρ ≠ 0 → ρ ∈ O → ρ⁻¹ ∈ O →
      0 < order V v → ¬(ScalesAt v ∧ ∃ z, Fixes z v ∧ modulus z = p ∧ galOf z (p.1 * a) = ρ) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    simp only [eventually_imp_distrib_left]
    exact ae_not_unit_pair h
  filter_upwards [key, ae_scalesAt h] with v k s pos z fix e a m r ne r'
  exact k a _ m ne r r' pos ⟨s pos, z, fix, e, rfl⟩

end AbelianMotives.BaseExistence₄
