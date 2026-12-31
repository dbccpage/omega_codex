import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {E E' E'' K : Type} [VField E] [VField E'] [VField E''] [OpField K] {s s' t : ℝ}

theorem Valued.Depth.rank_idem (φ : 𝒪 E →+* K) {e : 𝒪 E} (i : e * e = e) : ‖φ e‖ = ‖(e : E)‖ := by
  obtain ⟨u, c, -, r, k⟩ := 𝒪.exists_conj_const i
  rw [← rank_mul_unit (u.isUnit.map φ), ← map_mul, k, map_mul, rank_unit_mul (u.isUnit.map φ), ← r]
  exact rank_ringHom (φ.comp (𝒪.ofConst E).toRingHom) c

theorem 𝒪.rank_map_le (φ : 𝒪 E →+* K) (a : 𝒪 E) : ‖φ a‖ ≤ ‖(a : E)‖ := by
  obtain ⟨e, p, i, k, -, r⟩ := exists_idem_image (a : E)
  lift e to 𝒪 E using p
  norm_cast at i k
  grw [← r, ← k, map_mul, rank_mul_le_left, Valued.Depth.rank_idem φ i]

theorem 𝒪.le_rank_map (φ : 𝒪 E →+* K) (a : 𝒪 E) : rks 0 (a : E) ≤ ‖φ a‖ := by
  obtain ⟨b, h⟩ := exists_splits 0 (a : E)
  lift b to 𝒪 E using by simpa using h.inv
  grw [← h.rank_left, ← 𝒪.coe_mul, ← Valued.Depth.rank_idem φ (e := a * b) (𝒪.ext h.idem_left), map_mul, rank_mul_le_left]

theorem NHom.rank_le (x : 𝒪 E →ᵣ 𝒪 E') (a : 𝒪 E) : ‖(x a : E')‖ ≤ ‖(a : E)‖ := 𝒪.rank_map_le ((𝒪.incl E').comp x).toRingHom a

namespace Valued.Depth
variable (x : 𝒪 E →ᵣ 𝒪 E') {a b : 𝒪 E} {r u : ℝ} {T : ℝ≥0∞}

variable (E) in
theorem exists_int (p : 0 ≤ s) (l : s < s') : ∃ a : 𝒪 E, Within s s' (a : E) :=
  let ⟨a, w⟩ := exists_within E l; ⟨.mk a (le_v_of_le w.le p), w⟩

theorem divides (w : Within s s' (a : E)) (h : s' ≤ v (b : E)) : (x a : E') ∣ᵥ x b := 𝒪.coe_divides.2 (map_dvd x (𝒪.coe_divides.1 (w.divides h)))

theorem separated (w : Within s s' (a : E)) (h : s' ≤ v (b : E)) (u : ℝ) : rks u (x a : E') = 1 ∨ rks u (x b : E') = 0 := by
  obtain ⟨g, p⟩ := exists_apart_copy b a
  have e := (IsRow.of_divides (divides x (b := g • b) w (by simpa))).rks_eq (by apart) u
  simp only [map_smul, 𝒪.coe_smul, rks_smul] at e
  grind

theorem len_mul_le (w : Within s s' (a : E)) (p : 0 < s') (h : r ≤ v (b : E)) : len (x a : E') * .ofReal r ≤ len (x b : E') * .ofReal s' := by
  rcases le_or_gt r 0 with q | q
  · simp [ENNReal.ofReal_of_nonpos q]
  have k (n : ℕ) : n * len (x a : E') ≤ ⌈n * s' / r⌉₊ * len (x b : E') := by
    simpa [len_pow] using (divides x (a := a ^ n) (b := b ^ ⌈n * s' / r⌉₊) (w.pow n)
      (le_v_of_le (le_v_pow h _) ((div_le_iff₀ q).1 (Nat.le_ceil _)))).len_le
  generalize len (x a : E') = A, len (x b : E') = B at k
  induction B with
  | top => simp [p]
  | coe B =>
  lift A to NNReal using ne_top_of_le_ne_top (by finiteness) (le_of_eq_of_le (by simp) (k 1))
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal, p.le, q.le]
  by_contra! c
  obtain ⟨n, m⟩ := exists_lt_nsmul (sub_pos.2 c) (B * r)
  have k : (n * A : ℝ) ≤ ⌈n * s' / r⌉₊ * B := mod_cast k n
  grw [(Nat.ceil_lt_add_one (by positivity)).le] at k
  rw [nsmul_eq_mul] at m
  field_simp at k
  linarith

structure Ratio (T : ℝ≥0∞) : Prop where
  upper {a : 𝒪 E} {s s'} : Within s s' (a : E) → 0 < s' → len (x a : E') ≤ T * .ofReal s'
  lower {b : 𝒪 E} {r : ℝ} : r ≤ v (b : E) → T * .ofReal r ≤ len (x b : E')

theorem exists_ratio : ∃ T, Ratio x T := by
  refine ⟨sSup {T | ∀ (b : 𝒪 E) (r : ℝ), r ≤ v (b : E) → T * .ofReal r ≤ len (x b : E')}, fun w p => ?_, fun h => ?_⟩
  · refine (ENNReal.div_le_iff (by simpa) (by simp)).1 (le_sSup fun b r h => ?_)
    rw [← ENNReal.mul_div_right_comm]
    exact ENNReal.div_le_of_le_mul (len_mul_le x w p h)
  · rw [ENNReal.sSup_mul]
    exact iSup₂_le fun T k => k _ _ h

theorem tendsto_mul (T : ℝ≥0∞) (p : 0 < r) : Tendsto (fun s => T * .ofReal s) (𝓝 r) (𝓝 (T * .ofReal r)) :=
  ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto r) (.inl (by simpa))

theorem le_rks_of_gt {a : E} (h : ∀ u, s < u → r ≤ rks u a) : r ≤ rks s a :=
  ge_of_tendsto ((tendsto_rks_right s a).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall h)

namespace Ratio
variable {x}

theorem rks_le (h : Ratio x T) (l : .ofReal u < T * .ofReal r) (a : 𝒪 E) : rks u (x a : E') ≤ rks r (a : E) := by
  have p : 0 < r := ENNReal.ofReal_pos.1 (ENNReal.mul_pos_iff.1 l.pos).2
  obtain ⟨s, k, l, q⟩ := (((tendsto_mul T p).eventually_const_lt l).and (eventually_ge_nhds p)).exists_lt
  obtain ⟨τ, w⟩ := exists_int E q k
  obtain ⟨b, m, -, e⟩ := exists_le_v_rank r (a : E)
  lift b to 𝒪 E using le_v_of_le m p.le
  have z := (separated x w m (max u 0)).resolve_left fun o => l.not_ge <| by
    grw [h.lower w.le, len_eq_lenTo o, lenTo_le (le_max_right ..)]
    simp
  grw [rks_mono _ (le_max_left u 0), ← e, ← 𝒪.coe_sub, ← x.rank_le, ← rks_le_rank (max u 0), ← rks_add_of_rks_eq_zero z (x (a - b))]
  simp

theorem le_rks (h : Ratio x T) (p : 0 < r) (l : T * .ofReal r < .ofReal u) (a : 𝒪 E) : rks r (a : E) ≤ rks u (x a : E') := by
  obtain ⟨s, k, l⟩ := ((tendsto_mul T p).eventually_lt_const l).exists_gt
  obtain ⟨q, i, j⟩ := exists_between k
  obtain ⟨τ, w⟩ := exists_int E p.le i
  obtain ⟨σ, w'⟩ := exists_int E (p.trans i).le j
  have o := (separated x w w'.le u).resolve_right fun z => l.not_ge ((le_len (le_v_of_rks z)).trans (h.upper w' (p.trans k)))
  obtain ⟨b, m⟩ := exists_splits r (a : E)
  let e : 𝒪 E := .mk _ m.left
  have i : e * e = e := 𝒪.ext m.idem_left
  have d : a ∣ e * τ := ⟨.mk (b * τ) (le_v_mul_of_le (r := 0) m.inv w.le (by simp)), 𝒪.ext (mul_assoc ..)⟩
  have n : rks 0 (x e : E') = rks r (a : E) := (rks_idem (by rw [← 𝒪.coe_mul, ← map_mul, i]) le_rfl).trans
    ((rank_idem ((𝒪.incl E').comp x).toRingHom i).trans m.rank_left)
  grw [← (𝒪.coe_divides.2 (map_dvd x d)).rks_le]
  simpa [n, o, add_comm] using rks_sylvester 0 u (x e : E') (x τ)

theorem rks_eq (h : Ratio x (.ofReal t)) (p : 0 < t) (s : ℝ) (a : 𝒪 E) : rks s (x a : E') = rks (s / t) (a : E) := by
  rcases lt_or_ge s 0 with q | q
  · rw [rks_eq_zero_of_le (r := 0) (by simp) q, rks_eq_zero_of_le (r := 0) (by simp) (div_neg_of_neg_of_pos q p)]
  refine le_antisymm (le_rks_of_gt fun r l => h.rks_le ?_ a) (le_rks_of_gt fun u l => ?_)
  · rwa [← ENNReal.ofReal_mul p.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg q, ← div_lt_iff₀' p]
  · obtain ⟨r, i, j⟩ := exists_between l
    refine le_trans (by gcongr) (h.le_rks (div_pos (q.trans_lt i) p) ?_ a)
    rwa [← ENNReal.ofReal_mul p.le, mul_div_cancel₀ _ p.ne', ENNReal.ofReal_lt_ofReal_iff (q.trans_lt l)]

theorem rks_top (h : Ratio x ∞) (p : 0 ≤ s) (a : 𝒪 E) : rks s (x a : E') = rks 0 (a : E) :=
  le_antisymm (le_rks_of_gt fun r l => h.rks_le (by simp [l]) a)
    ((𝒪.le_rank_map (red.comp x).toRingHom a).trans ((rank_red _).trans_le (rks_mono _ p)))

theorem rks_zero (h : Ratio x 0) (p : 0 ≤ s) (a : 𝒪 E) : rks s (x a : E') = ‖(a : E)‖ :=
  ((rks_le_rank ..).trans (x.rank_le a)).antisymm <| le_rks_of_gt fun u l =>
    le_of_tendsto (tendsto_rks_atTop _) ((eventually_gt_atTop 0).mono fun r q => h.le_rks q (by simpa using p.trans_lt l) a)

open MeasureTheory in
theorem lenTo_eq (h : Ratio x (.ofReal t)) (p : 0 < t) (s : ℝ) (a : 𝒪 E) : lenTo s (x a : E') = t * lenTo (s / t) (a : E) := by
  rcases le_total s 0 with q | q
  · simp [lenTo_of_nonpos q, lenTo_of_nonpos (div_nonpos_of_nonpos_of_nonneg q p.le)]
  simp only [lenTo, h.rks_eq p, ← intervalIntegral.integral_of_le q, ← intervalIntegral.integral_of_le (div_nonneg q p.le)]
  rw [intervalIntegral.integral_comp_div (fun r => 1 - rks r (a : E)) p.ne', zero_div, smul_eq_mul]

theorem _root_.QuaternionForms.Valued.Depth.three (T : ℝ≥0∞) : T = 0 ∨ T = ∞ ∨ ∃ t, 0 < t ∧ T = .ofReal t :=
  T.trichotomy.imp_right (.imp_right fun p => ⟨_, p, (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 p).2.ne).symm⟩)

open MeasureTheory in
theorem len_eq (h : Ratio x T) (k : T ≠ 0 ∨ IsUnit (a : E)) : len (x a : E') = T * len (a : E) := by
  obtain rfl | rfl | ⟨t, p, rfl⟩ := three T
  · simpa [len_eq_zero_iff, h.rks_zero, isUnit_iff_rank] using k
  · rw [len, setLIntegral_congr_fun measurableSet_Ioi fun s p => by rw [h.rks_top (le_of_lt p)]]
    simp [ENNReal.mul_top', ENNReal.top_mul', len_eq_zero_iff, (rks_le_one 0 (a : E)).ge_iff_eq]
  · refine tendsto_nhds_unique (tendsto_lenTo _) ?_
    simp only [h.lenTo_eq p, ENNReal.ofReal_mul p.le]
    exact ENNReal.Tendsto.const_mul ((tendsto_lenTo _).comp (tendsto_id.atTop_div_const p)) (by simp)

end Ratio

variable (E) in
theorem exists_len_one : ∃ a : 𝒪 E, len (a : E) = 1 ∧ IsUnit (a : E) ∧ rks 0 (a : E) = 0 := by
  obtain ⟨a, w, e⟩ := exists_within_mean E two_inv_lt_one one_lt_two
  lift a to 𝒪 E using le_v_of_le (r := 0) w.le (by simp)
  exact ⟨a, by simpa [mean_eq_len, ENNReal.toReal_eq_one_iff] using e, w.unit, w.rks_eq_zero (by simp)⟩

theorem ratio : Ratio x x.depth := by
  obtain ⟨T, h⟩ := exists_ratio x
  obtain ⟨a, e, u, -⟩ := exists_len_one E
  convert h
  refine le_antisymm (iSup₂_le fun b l => ?_) (le_iSup₂_of_le a e.le (by simp [h.len_eq (.inr u), e]))
  grw [h.len_eq (.inr (isUnit_of_len (ne_top_of_le_ne_top (by simp) l))), l, mul_one]

end Valued.Depth
end QuaternionForms
