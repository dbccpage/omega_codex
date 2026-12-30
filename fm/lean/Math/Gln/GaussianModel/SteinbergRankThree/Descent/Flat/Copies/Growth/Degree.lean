import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.MinkowskiBound
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Growth Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y Z : Sys Ω} {H : V.Cl} {c d : ℝ}

namespace Polarised.OftenGrowthLe
variable (h : V.OftenGrowthLe X d)
include h

theorem nonneg (x : X.Over V.const V.field) : 0 ≤ d := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨K, k, h⟩ := h _ (half_pos e)
  obtain ⟨w, h, p⟩ := (h.and (eventually_gt_atTop 0)).exists
  obtain ⟨q, h, f, o, z⟩ := (h.and_eventually ((V.full p (mul_pos p e)).and (V.pad_over p))).exists
  grw [← Sys.hull_le_mul V.polarised_const_rich o.source x (by positivity), ← k.lt, one_mul] at h
  exact le_of_mul_le_mul_left (by linarith) (mul_pos z p)

theorem finite (x : X.Over V.const V.field) : V.Finite X := ⟨x, fun ε e => by
  have d0 := h.nonneg x
  obtain ⟨K, k, h⟩ := h 1 one_pos
  obtain ⟨δ, p, cov⟩ := exists_covers_pow V.polarised_const_rich k e
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨η, w, rfl⟩ : ∃ η > 0, 2 * (d + 1) / η = δ := ⟨2 * (d + 1) / δ, by positivity, by field⟩
  refine ⟨C * η, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop w).eventually h, eventually_gt_atTop 0] with n h n0
  have w0 : 0 < η * n := by positivity
  obtain ⟨q, h, f, o, z⟩ := (h.and_eventually ((V.full (δ := 2 * (η * n) * (d + 1)) w0 (by positivity)).and (c _ w0))).exists
  rw [mul_left_comm] at h
  exact ⟨_, mul_assoc C .. ▸ o, cov (V.width_over o).top x.top (by positivity) n0 (f.trans_eq' (by field)) (h.trans_eq (by field))⟩⟩

theorem mix (h' : V.GrowthLe Y c) (x : X.Over V.const V.field) (y : Y.Over V.const V.field) (z : Z.IsMix V.const ![1 / 2, 1 / 2] ![X, Y]) :
    V.OftenGrowthLe Z ((d + c) / 2) := fun ε e => by
  obtain ⟨K, k, h⟩ := h ε e
  obtain ⟨K', k', h'⟩ := h' ε e
  obtain ⟨L, l, a, b⟩ : ∃ L > 1, L ≤ K ∧ L ≤ K' := ⟨_, lt_min k k', min_le_left .., min_le_right ..⟩
  refine ⟨L, l, ?_⟩
  filter_upwards [h, h', eventually_gt_atTop 0] with w h h' p
  refine (h.and_eventually (h'.and (V.pad_over p))).mono fun q ⟨h, h', o, p⟩ => ?_
  grw [← a] at h; grw [← b] at h'
  rw [mul_comm, z.hull_mul (F := V.field) V.polarised_const_rich (by simp [x, y]) o (by positivity)]
  simp only [Fin.sum_univ_two, Matrix.cons_val, mul_comm _ q.1]
  linarith

end Polarised.OftenGrowthLe

variable (sharp : V.IsSharp) (add : V.IsAdditive) (nef : Nef H) (one : H ⬝ H = 1)
  (lim : ∀ η > (0 : ℝ), Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)))
include nef one

theorem Growth.sq_add_le (w : ℝ) (a : V.Cl) : (w • H + a) ⬝ (w • H + a) ≤ (w + H ⬝ a) ^ 2 := by
  have := (nef.timelike (one ▸ one_pos)).index a
  simp only [add_dot, dot_add, smul_dot, dot_smul, one, dot_comm a H] at this ⊢
  linarith

include lim

include sharp in
theorem Polarised.Finite.growthLe (x : V.Finite X) (le : H ⬝ V.cls X ≤ d) : V.GrowthLe X d := fun ε e => by
  have d0 := nef.dot_nonneg (nef_cls X)
  obtain ⟨L, l, small⟩ := ((Continuous.tendsto' (f := fun L : ℝ => (L + 1) * (d + ε / 2)) (by fun_prop) 1 _ rfl).eventually_le_const
    (u := 2 * (d + ε)) (by linarith)).exists_gt
  refine ⟨L ^ 2, one_lt_pow₀ l two_ne_zero, (eventually_gt_atTop 0).mono fun w p => ?_⟩
  have t := (((continuous_id.hodgeDot continuous_id).tendsto _).comp ((lim w p).add_const (V.cls X))).sqrt.eventually_le_const
    (u := w + d + ε / 8) ((Real.sqrt_le_iff.2 ⟨by positivity, sq_add_le nef one ..⟩).trans_lt (by linarith))
  have l0 := one_pos.trans l
  filter_upwards [t, V.full p (δ := (L + 1) * w * (ε / 4) / L) (by positivity), V.pad_width.choose_spec w p,
    sharp.sum_hull_le (ε := ε / 8) (s := .univ) (c := ![L / ((L + 1) * w), 1 / ((L + 1) * w)]) (Λ := ![w ^ 2, L ^ 2 * w ^ 2]) x p (by positivity)
      (by simp only [Fin.forall_fin_two, Matrix.cons_val]; constructor <;> intro <;> positivity)
      (by simp only [Fin.forall_fin_two, Matrix.cons_val]; constructor <;> intro <;> positivity) fun u u0 => by
        obtain ⟨r, r0, rfl⟩ : ∃ r ≥ 0, r ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt u0⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val, Real.sqrt_sq r0]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (by positivity)]
        obtain a | a := le_total r w
        · grw [min_le_left, min_le_left, ← a]; linarith
        obtain b | b := le_total r (L * w)
        · grw [min_le_right (r ^ 2) (w ^ 2), min_le_left]; linarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
        · grw [min_le_right, min_le_right, ← b]; linarith] with q t f ⟨o, z⟩ h
  simp only [Fin.sum_univ_two, Matrix.cons_val, cls_mul (.of_width o) x, Function.comp_apply, id] at h t
  replace f := f.trans (Sys.hull_le_mul V.polarised_const_rich (V.width_over o).source x.over (by positivity))
  linear_combination (norm := (apply le_of_eq; field)) q.2 * ((L + 1) * w) * (h + t) + L * f + q.2 * w * small

include add in
theorem Polarised.OftenGrowthLe.slow (h : V.OftenGrowthLe X d) (x : V.Finite X) (lt : d < c) : ∃ η > 0, ∃ σ > 0, Slow V X η σ (1 + c / η) := by
  have d0 := h.nonneg x.over
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, d + 4 * ε = c := ⟨(c - d) / 4, by linarith, by ring⟩
  obtain ⟨K, k, h⟩ := h ε e
  have k0 := one_pos.trans k
  obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t > 0, (d + 3 * ε) * t < 1 ∧ (d + 3 * ε) ^ 2 * t < ε ∧ (1 + t * (H ⬝ V.cls X)) ^ 2 < K := by
    refine Eventually.exists_gt (.and ?_ (.and ?_ ?_)) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [e, k])
  obtain ⟨θ, θ0, gap⟩ : ∃ θ > 0, (2 * ((d + 3 * ε) * t)).exp = (1 - θ) * (1 + (d + 4 * ε) / t⁻¹) ^ 2 := by
    refine ⟨1 - (2 * ((d + 3 * ε) * t)).exp / (1 + (d + 4 * ε) * t) ^ 2, sub_pos.2 ((div_lt_one (by positivity)).2 ?_), by field⟩
    rw [two_mul, Real.exp_add, ← sq]; gcongr
    linear_combination le_of_abs_le (Real.abs_exp_sub_one_sub_id_le (x := (d + 3 * ε) * t) (by rw [abs_of_pos (by positivity)]; exact t1.le)) + t * t2
  obtain ⟨a, ea⟩ : ∃ a, a * K = (1 + t * (H ⬝ V.cls X)) ^ 2 := ⟨_, div_mul_cancel₀ _ k0.ne'⟩
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left (ea ▸ sq_nonneg _) k0
  have a1 : 0 < 1 - a := by nlinarith
  have vol : (t⁻¹ • H + V.cls X) ⬝ (t⁻¹ • H + V.cls X) ≤ a * K * t⁻¹ ^ 2 := (sq_add_le nef one ..).trans_eq (by rw [ea]; field)
  have w := inv_pos.2 t0
  refine ⟨_, w, θ * (ε / ((d + 3 * ε) * K)), by positivity, fun ζ z => ?_⟩
  refine (frequently_hull_pads (ε := ζ * (θ * (ε / ((d + 3 * ε) * K)) * (1 - a)) * (K * t⁻¹ ^ 2) / 2) (Λ := ![K * t⁻¹ ^ 2, a * K * t⁻¹ ^ 2])
    add one lim (fun _ => x) w (by simp only [Fin.forall_fin_two, Matrix.cons_val]; constructor <;> positivity) (by positivity)).mp ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop w).eventually h, eventually_gt_atTop 0] with m h m0 pure
  have w0 : 0 < t⁻¹ * m := by positivity
  refine h.mp ?_
  filter_upwards [pure 0, pure 1, V.pad_over w0, V.full w0 (δ := 2 * (t⁻¹ * m) * ε / (1 + 2 * ((d + 3 * ε) * t) / m)) (by positivity)]
    with p hi lo ⟨o, κ⟩ full few
  replace full := full.trans (Sys.hull_mono (Λ' := p.2 * (K * (t⁻¹ * m) ^ 2)) (by positivity) (by grw [← k.lt, one_mul]))
  obtain ⟨B, sub, large, g⟩ := exists_grows (L := m) (Λ := p.2 * (K * (t⁻¹ * m) ^ 2)) (s := ε / ((d + 3 * ε) * K)) V.polarised_const_rich o.top x.over.top
    (by positivity) (lt_add_of_pos_right _ (by positivity)) a0 (sub_pos.1 a1) (by positivity) θ0 (by positivity)
    ((pow_le_exp (by positivity) m).trans gap.le) (by grw [few, ← full]; apply le_of_eq; field)
  refine ⟨B, sub, large, g ζ z.le ?_⟩
  simp only [Matrix.cons_val, abs_le, min_eq_left vol] at hi lo
  rw [show p.2 * (K * (t⁻¹ * m) ^ 2) = p.2 * m ^ 2 * (K * t⁻¹ ^ 2) by ring, mul_left_comm a, ← mul_assoc a]
  replace hi := hi.2
  grw [min_le_left] at hi
  linear_combination (norm := (apply le_of_eq; field)) p.2 * m ^ 2 * (hi + lo.1)

include add in
theorem Polarised.OftenGrowthLe.sq_le (h : V.OftenGrowthLe X d) (bm : ∀ 𝓕 : Family V, AddsRadii 𝓕) (x : V.Finite X) : V.cls X ⬝ V.cls X ≤ d ^ 2 := by
  refine ge_of_tendsto (x := 𝓝[>] d) (((continuous_pow 2).tendsto d).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun c lt => ?_)
  obtain ⟨η, w, σ, s, slow⟩ := h.slow add nef one lim x lt
  exact (slow.sq_le bm add x w s (lt_add_of_pos_right _ (div_pos ((h.nonneg x.over).trans_lt lt) w))).trans_eq (by field)

include sharp add in
theorem Polarised.OftenGrowthLe.sq_add_le (h : V.OftenGrowthLe X d) (bm : ∀ 𝓕 : Family V, AddsRadii 𝓕) (x : V.Finite X) (p : 0 < c) :
    (V.cls X + c • H) ⬝ (V.cls X + c • H) ≤ (d + c) ^ 2 := by
  have := V.pads_neBot p
  have := (isClosed_le (f := fun a => (V.cls X + a) ⬝ (V.cls X + a)) (g := fun a => (d + H ⬝ a) ^ 2) (by fun_prop) (by fun_prop)).mem_of_tendsto (lim c p) (by
    filter_upwards [V.pad_width.choose_spec c p] with q ⟨o, _⟩
    have y := Polarised.Finite.of_width o
    have f : ∀ i, V.Finite (![X, q.1] i) := by simp [x, y]
    obtain ⟨Z, z⟩ := Sys.exists_isMix (p := ![1 / 2, 1 / 2]) V.packings (fun i => (f i).over.pos) (by simp) (by norm_num)
    have := (h.mix (y.growthLe sharp nef one lim le_rfl) x.over y.over z).sq_le add nef one lim bm (.mix z f)
    simp only [cls_mix z f, Fin.sum_univ_two, Matrix.cons_val, add_dot, dot_add, smul_dot, dot_smul] at this ⊢
    linarith)
  simpa only [Set.mem_ofPred, dot_smul, one, mul_one] using this

end SteinbergRankThree.Hodge
