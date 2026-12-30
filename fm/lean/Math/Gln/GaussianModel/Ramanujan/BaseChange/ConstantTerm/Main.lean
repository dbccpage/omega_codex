import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.MeanNormBound
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.BlockExpansion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {e : E} {F φ : GA (a + b) E → ℂ}

theorem integral_box (m : Measurable φ) (g) : ∫ x, φ (unipotent a x * g) ∂box (a + b) E = const φ g := by
  let f (x : Fin (a + b) → Fin (a + b) → Adele E) : Rad a b E := fun p => x (.castAdd b p.1) (.natAdd a p.2)
  have mf : Measurable f := by fun_prop
  have : cell E _ = (box (a + b) E).map f := Measure.pi_eq fun s m => by
    rw [Measure.map_apply mf (.univ_pi m), show f ⁻¹' _ = Set.univ.pi fun i => Set.univ.pi
      (Fin.append (fun i => Fin.append (fun _ => .univ) fun j => s (i, j)) (fun _ _ => .univ) i) by ext; simp [f, Fin.forall_fin_add]]
    simp [Measure.pi_pi, Fin.prod_univ_add, Fintype.prod_prod_type]
  rw [const, this, integral_map mf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun x => congr(φ ($(Units.ext (Matrix.ext fun i j => ?_)) * g)))
  rw [unipotent_apply, ← one_apply, ← blocks_one]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [f, -not_lt, not_le_of_gt]

theorem const_hecke (k : Continuous φ) (h m) : const (hecke v h m φ) = hecke v h m (const φ) := by
  obtain ⟨s, c, e, -⟩ := exists_sum h m (LocalIntegers₂ v) (Loc v)
  ext g
  simp only [const, hecke, e, mul_assoc, ← integral_const_mul]
  refine integral_finsetSum s fun y _ => ?_
  exact (integrable_cell (f := fun x : Rad a b E => φ (radical x * (g * matrixAt v y))) (k.comp (continuous_radical.mul_const _))).const_mul (c y)

theorem measurable_hecke {φ : GA n E → ℂ} (c : Measurable φ) (h m) : Measurable (hecke v h m φ) := by
  obtain ⟨s, c, e, -⟩ := exists_sum h m (LocalIntegers₂ v) (Loc v)
  unfold hecke; simp only [e]; fun_prop

theorem hecke_translate {φ : GA n E → ℂ} (u : IsUnramified v φ) {g} (k : comp v g ∈ maximalCompact n v) (h m) :
    hecke v h m (fun x => φ (x * g)) = fun x => hecke v h m φ (x * g) := by
  ext x
  rw [← away_mul v g]
  simp only [← mul_assoc, u _ k, unramified_hecke u _ k]
  simp only [hecke, mul_assoc, (commute_matrixAt (comp_away g) _).eq]

theorem const_global (ne : e ≠ 0) (k : IsCompactSeed e F) (γ δ g) : const (series F) (levi (global γ, global δ) * g) = const (series F) g := by
  have := infinite_places E
  obtain ⟨p, u, m⟩ := (k.unramified.and (eventually_compact (isCompact_singleton (x := g)))).exists
  have G := isGeneric_term ne (seed_translate k.isSeed g) (unramified_translate u (m g rfl))
  have left {n φ} (m : φ ∈ generic n p e) (γ) : φ (global γ) = φ 1 := by obtain ⟨F, s, -, rfl⟩ := m; simpa using s.series_global γ 1
  simpa [term, res, const, series_mul_right F _ g, ← mul_assoc, Prod.mk_one_one, rho, show detPos (1 : GA _ E) = 0 by simp [detPos]] using
    (left (G.fst (global δ)) γ).trans (left (G.snd 1) δ)

theorem exists_saturated {O : Set (GA n E)} (h : O ∈ 𝓝 1) : ∃ S, MeasurableSet S ∧ vol n E S ≠ 0 ∧ ∀ g ∈ S, ∃ γ, global γ * g ∈ O := by
  obtain ⟨γ, ne⟩ := not_forall.1 (ENNReal.tsum_eq_zero.not.1 (((tsum_lintegral_vol _).trans (lintegral_indicator_one measurableSet_interior)).trans_ne
    (Measure.measure_pos_of_mem_nhds .haar (interior_mem_nhds.2 h)).ne'))
  have m := measurable_const_mul (global γ) (measurableSet_interior (s := O))
  exact ⟨_, m, (lintegral_indicator_one m).symm.trans_ne ne, fun g m => ⟨γ, interior_subset m⟩⟩

theorem exists_lower {V : Set (GA (a + b) E)} (h : V ∈ 𝓝 1) : ∃ W ∈ 𝓝 1, IsCompact W ∧ ∀ s ≥ 0, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ Z : GA (a + b) E → ℂ, Measurable Z →
    (∀ γ δ g, Z (levi (global γ, global δ) * g) = Z g) → c * ∫⁻ g in W, ‖Z g‖ₑ ^ 2 ∂.haar ≤ ∫⁻ g in V, mass s 1 (res fun x => Z (x * g)) ^ 2 ∂.haar := by
  obtain ⟨U, nu, mul⟩ := exists_nhds_one_split h
  obtain ⟨W, nw, sub, w⟩ := local_compact_nhds nu
  have : ∀ᶠ m : Levi a b E in 𝓝 1, (levi m)⁻¹ ∈ U ∧ detPos m.1 ≤ 1 ∧ rho m ≤ 1 := .and (continuous_levi.inv.tendsto' _ 1 (by simp) nu)
    (.and (continuous_detPos.fst'.tendsto' _ 0 (by simp [detPos]) (Iic_mem_nhds one_pos)) (continuous_rho.tendsto' _ 0 (by simp [rho, detPos]) (Iic_mem_nhds one_pos)))
  obtain ⟨O, no, O', no', small⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨⟨S, ms, ne, ex⟩, S', ms', ne', ex'⟩ := exists_saturated no, exists_saturated no'
  refine ⟨W, nw, w, fun s pos => ⟨vol₂ a b E (S ×ˢ S') * (.ofReal (-s * 1).exp ^ 2 * .ofReal (-2 * 1 : ℝ).exp), by simp [ne, ne', Real.exp_pos], fun Z mZ left => ?_⟩⟩
  have mr : Measurable fun q : GA (a + b) E × Levi a b E => weight s 1 (detPos q.2.1) * res (fun x => Z (x * q.1)) q.2 := by
    have := (continuous_detPos (n := a) (E := E)).measurable
    unfold res; fun_prop
  refine .trans ?_ ((lintegral_congr fun g => eLpNorm_sq (mr.comp measurable_prodMk_left)).trans (lintegral_lintegral_swap (by exact (mr.enorm.pow_const 2).aemeasurable))).ge
  rw [mul_assoc, mul_comm, ← setLIntegral_const]
  refine (setLIntegral_mono' (ms.prod ms') fun m k => ?_).trans (setLIntegral_le_lintegral ..)
  obtain ⟨⟨γ, p⟩, δ, q⟩ := ex _ k.1, ex' _ k.2
  obtain ⟨p, q, r⟩ := @small ((global γ, global δ) * m) ⟨p, q⟩
  simp only [rho_mul, rho_global, Prod.fst_mul, detPos_mul, detPos_global, zero_add] at q r
  simp only [Function.comp, enorm_mul, mul_pow, enorm_res, weight, q, ite_true, ← mul_assoc (G := ℝ≥0∞)]
  refine .trans (mul_le_mul' ?_ ?_) (lintegral_const_mul_le ..)
  · rw [← ofReal_norm, Complex.norm_of_nonneg (Real.exp_nonneg _)]; simp only [neg_mul]; gcongr
  rw [← (measurePreserving_mul_left .haar (levi ((global γ, global δ) * m))).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft _)]
  refine (lintegral_mono_set (t := V) fun g k => by simpa only [inv_mul_cancel_left] using mul _ p _ (sub k)).trans ?_
  simp only [map_mul, mul_assoc, left, le_rfl]

theorem exists_rate (a D : ℕ) (c : ℝ) {r : ℝ≥0} (l : 1 < r) : ∃ s > 0, ∃ C : ℝ≥0, ∀ k : ℕ, (((D * k : ℕ) + 1) ^ a * ENNReal.ofReal (s * ((D * k : ℕ) * c)).exp) ^ 2 ≤ C * r ^ k := by
  obtain ⟨s, p, lt⟩ := exists_pos_mul_lt (Real.log_pos (x := r) l) (2 * D * (a + c))
  refine ⟨s, p, (((s⁻¹ + 1) ^ a) ^ 2).toNNReal, fun k => ?_⟩
  have : ((D * k + 1 : ℕ) : ℝ) ≤ (s⁻¹ + 1) * (s * (D * k)).exp := by
    grw [← Real.add_one_le_exp, add_mul, mul_add, inv_mul_cancel_left₀ p.ne']
    push_cast; linarith [show 0 ≤ s⁻¹ + s * (D * k) by positivity]
  replace : (((D * k + 1 : ℕ) : ℝ) ^ a * (s * ((D * k : ℕ) * c)).exp) ^ 2 ≤ ((s⁻¹ + 1) ^ a) ^ 2 * r ^ k := by
    grw [this, ← Real.exp_log (x := r) (one_pos.trans l), ← lt, mul_pow _ _ a, mul_assoc, mul_pow]
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    gcongr _ * Real.exp ?_; push_cast; linarith
  replace := ENNReal.ofReal_le_ofReal this
  rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Nat.cast_succ,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this

end Constant

open Constant NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Cusp Filter
open scoped ENNReal in
theorem slowConstant {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} (ih : ∀ m, 0 < m → m < n → ∀ p : Place E, Tempered m p) : SlowConstant n v := by
  intro e F ne seed u m h small a pa lt
  obtain ⟨b, rfl⟩ := exists_add_of_le lt.le
  have pb : 0 < b := by omega
  have t := ih a pa lt
  have t' := ih b pb (by omega)
  obtain ⟨V, nv, bound⟩ := Constant.exists_bound pa pb t t' ne seed
  obtain ⟨U, nu, sub, cu⟩ := local_compact_nhds (inter_mem nv (Bounded.eventually_away v))
  obtain ⟨W, nw, w, low⟩ := Constant.exists_lower nu
  refine ⟨W, nw, fun r l => ?_⟩
  obtain ⟨s, pos, A, rate⟩ := Constant.exists_rate a ((a + b) * m) (gap v) l
  obtain ⟨⟨C, fin, bound⟩, c, pc, low⟩ := bound s pos, low s pos.le
  have := w.measure_ne_top (μ := .haar)
  refine ⟨(Measure.haar W + A * C / c).toNNReal, fun k => ?_⟩
  have ms := seed.isSeed.measurable_series
  have unram {F : GA (a + b) E → ℂ} (u : Statement.IsUnramified v F) : Statement.IsUnramified v (const (series F)) := fun k m g => by
    simp only [const, ← mul_assoc, unramified_series u k m]
  simp only [integral_box (Constant.measurable_hecke ms _ _), const_hecke seed.continuous_series]
  set Z := hecke v (h ^ k) (m * k) (const (series F))
  have key : c * ∫⁻ g in W, ‖Z g‖ₑ ^ 2 ∂.haar ≤ A * r ^ k * C := by
    grw [low Z (Constant.measurable_hecke (measurable_const' ms) _ _) (by simp only [Z, hecke, mul_assoc, const_global ne seed, implies_true]),
      ← bound (1 + ((a + b) * m * k : ℕ) * gap v), ← lintegral_const_mul' _ _ (by finiteness)]
    refine (setLIntegral_mono' cu.measurableSet fun g mem => ?_).trans (lintegral_mono_set fun _ m => (sub m).1)
    have u' := unramified_translate u (sub mem).2
    have s' := seed_translate seed.isSeed g
    grw [← rate k, ← mul_pow, term, ← mass_hecke (t v) (t' v) ne (isGeneric_term ne s' u') (unram u') (const_radical s'.series_global) (small.pow k) (m * k) pos.le,
      ← Constant.hecke_translate (unram u) (sub mem).2]
    simp only [← const_translate, series_mul_right F _ g, Nat.cast_mul, le_rfl]
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl pc) (.inr (by finiteness))] at key
  rw [ENNReal.coe_toNNReal (by finiteness), add_mul]
  refine (lintegral_mono fun g => show _ ≤ 1 + ‖Z g‖ₑ ^ 2 from (le_total _ 1).elim le_add_right fun l => le_add_left (le_self_pow₀ l two_ne_zero)).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_one]
  exact add_le_add (le_mul_of_one_le_right' (one_le_pow₀ (mod_cast l.le))) (key.trans_eq (by simp only [div_eq_mul_inv]; ring))

end RamanujanBound.Change
