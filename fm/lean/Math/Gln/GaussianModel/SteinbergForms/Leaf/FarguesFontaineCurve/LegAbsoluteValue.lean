import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.AnnulusFamilies
import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.FrobeniusEigenvectors

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {S : Type} {ρ r r' : ℝ} {ε C : ℝ≥0}
namespace Curve
open Roots (fn size_pos)
variable {x y : Roots ℂ_[ℓ]} {w w' : Valuation Curve ℝ≥0}

theorem eventually_gauss_lt (p : 0 < ρ) {f} (h : gauss ρ f < C) : ∀ᶠ r in 𝓝 ρ, gauss r f < C := by
  obtain ⟨c, a, b⟩ := exists_between h
  obtain ⟨I, d, x, y⟩ := exists_digits (f := f) (((under (half_pos p)).eventually f a.pos).and ((under (add_pos p p)).eventually f a.pos))
  have l := Eventually.mono (Icc_mem_nhds (half_lt_self p) (lt_add_of_pos_left ρ p)) fun _ m => (maximum (half_pos p) m.1 m.2 _).trans (max_le x y)
  have k := (digits_le p).1 (sub_sub_cancel f _ ▸ Valuation.map_sub_le _ a.le l.self_of_nhds)
  have t (i : ℤ) : Continuous fun r : ℝ => pw (i * r) * ‖d i‖₊ :=
    .mul (continuous_iff_continuousAt.2 fun r => tendsto_const_nhds.nnrpow ((continuous_const_mul _).tendsto r) (.inl (by simp [prime.ne_zero]))) continuous_const
  filter_upwards [l, eventually_gt_nhds p, I.eventually_all.2 fun i m => ((t i).tendsto ρ).eventually_lt_const ((k i m).trans_lt b)] with r l q t
  rw [← sub_add_cancel f (digits I d)]
  exact Valuation.map_add_lt _ (l.trans_lt b) (Valuation.map_sum_lt _ b.pos.ne' (by simpa only [(under q).zpow, gauss_teich] using t))
theorem le_gauss_sub (o : y ≠ 0) (a h) : ‖a‖₊ ≤ gauss y.size (xi y * h - teich a) := not_lt.1 fun l => by
  have p := size_pos o
  have e : ∀ᶠ r in 𝓝 y.size, 0 < r ∧ gauss r h = ‖a‖₊ / max (pw r) (pw y.size) := by
    filter_upwards [eventually_gauss_lt p l, eventually_gt_nhds p] with r l q
    rw [eq_div_iff (by simp [← pos_iff_ne_zero]), ← gauss_xi o q, ← map_mul, mul_comm, Valuation.map_eq_of_sub_lt _ (l.trans_eq (gauss_teich a).symm)]; simpa
  obtain ⟨r, x, q, u⟩ := e.exists_lt
  obtain ⟨R, z, -, v⟩ := e.exists_gt
  have := l.pos
  refine (schwarz q x.le z.le 0 h).not_gt ?_
  rw [u, v, e.self_of_nhds.2, max_self, max_eq_left (negPower_anti x.le), max_eq_right (negPower_anti z.le)]
  exact max_lt (by simpa using div_lt_div_of_pos_left this (negPower_pos _) (powNeg_lt_powNeg_iff.2 x)) (mul_lt_of_lt_one_left (div_pos this (negPower_pos _)) (by simpa))
theorem base_point (m : y.size ∈ Set.Icc r r') : Nice.point.Base r r' fun _ => y := ⟨fun _ => m, trivial, trivial⟩

theorem exists_under (o : y ≠ 0) : ∃ w, Under y.size w ∧ w (xi y) = 0 := by
  have p := size_pos o
  obtain ⟨q, le, ge⟩ : ∃ q : Curve → ℝ≥0, (∀ f h, q f ≤ gauss y.size (f - xi y * h)) ∧ ∀ f C, q f < C → ∃ h, gauss y.size (f - xi y * h) < C :=
    ⟨fun f => ⨅ h, gauss y.size (f - xi y * h), fun _ => ciInf_le' _, fun _ _ => exists_lt_of_ciInf_lt⟩
  have eq {f} (h b) (l : gauss y.size (f - xi y * h - teich b) < ‖b‖₊) : q f = ‖b‖₊ := by
    refine ((le f h).trans (val_le _ _ l.le (by simp))).antisymm (not_lt.1 fun k => ?_)
    obtain ⟨g, k⟩ := ge _ _ k
    exact (le_gauss_sub o b (g - h)).not_gt (by convert Valuation.map_sub_lt _ l k using 2; ring)
  have ex (f : Curve) (z : 0 < q f) : ∃ h b, gauss y.size (f - xi y * h - teich b) < ‖b‖₊ := by
    obtain ⟨b, -, l⟩ := (base_point ⟨le_rfl, le_rfl⟩).reduce (p := p) (algebraMap_mem _ f) (mul_pos (negPower_pos y.size) z)
    obtain ⟨h, l⟩ : ∃ h, gauss y.size (f - xi y * h - teich (b ())) ≤ _ := l ()
    have k : q f ≤ ‖b ()‖₊ := le_of_le_max_negPower_mul p ((le f h).trans (val_le _ _
      (l.trans (max_le (le_max_of_le_right (mul_le_of_le_one_left' (negPower_le_one.2 p.le))) (le_max_left ..))) (by simp)))
    exact ⟨h, b (), by grw [l, k, max_self]; exact mul_lt_of_lt_one_left (z.trans_le k) (powNeg_lt_one_iff.2 p)⟩
  have null (f g : Curve) (z : q f = 0) : q (f * g) = 0 := le_zero_iff.1 <| le_of_forall_gt fun ε e => by
    obtain ⟨δ, d, k⟩ := exists_pos_mul_lt e (gauss y.size g)
    obtain ⟨h, l⟩ := ge f δ (z ▸ d)
    grw [le _ (h * g), ← mul_assoc, ← sub_mul, map_mul, l.le, mul_comm]; exact k
  refine ⟨⟨⟨⟨q, by simpa using le 0 0⟩, by simpa using @eq 1 0 1, fun f g => ?_⟩, fun f g => le_of_forall_gt fun C l => ?_⟩,
    ⟨p, fun f => (le f 0).trans (by simp)⟩, show q _ = 0 by simpa using le (xi y) 1⟩
  · show q _ = q _ * q _
    rcases eq_zero_or_pos (q f) with a | a
    · rw [null f g a, a, zero_mul]
    rcases eq_zero_or_pos (q g) with b | b
    · rw [mul_comm, null g f b, b, mul_zero]
    obtain ⟨h, a, x⟩ := ex f a
    obtain ⟨k, b, z⟩ := ex g b
    rw [eq _ _ x, eq _ _ z, ← nnnorm_mul]; refine eq (h * g + f * k - xi y * h * k) _ ?_
    rw [show _ - teich _ = (f - xi y * h - teich a) * (g - xi y * k) + teich a * (g - xi y * k - teich b) by rw [map_mul]; ring, nnnorm_mul]
    refine Valuation.map_add_lt _ ?_ (by rw [map_mul, gauss_teich]; exact mul_lt_mul_of_pos_left z x.pos)
    grw [map_mul, val_le _ _ z.le (by simp)]; exact mul_lt_mul_of_pos_right x z.pos
  obtain ⟨h, a⟩ := ge f C (max_lt_iff.1 l).1
  obtain ⟨k, b⟩ := ge g C (max_lt_iff.1 l).2
  exact (le _ (h + k)).trans_lt (by convert Valuation.map_add_lt _ a b using 2; ring)

theorem Under.fn_eq (h : Under y.size w) (l : ‖x‖₊ ≤ ‖y‖₊) : w (fn x) = w (Curve.ex x - 1) := by
  obtain ⟨u, o, e, s⟩ := exists_size (ne_of_size h.pos)
  have k := h.lg (negPower_le_one.2 o.le) ((h.le _).trans ((ex_sub_le h.pos (e ▸ l) o.le s.ge).trans (by rw [← pw_add]; exact negPower_anti (by linarith))))
  rw [Curve.fn_eq]
  exact (val_le w _ (k.trans (mul_le_of_le_one_left' (negPower_le_one.2 o.le))) le_rfl).antisymm
    (le_of_le_max_negPower_mul o (val_le w _ (le_max_of_le_left (w.map_sub_swap .. ▸ k)) (le_max_right ..)))
theorem Under.ex_root (h : Under y.size w) (l : ‖x‖₊ = ‖y‖₊) : w (Curve.ex ((ℓ : ℚ_[ℓ])⁻¹ • x) - 1) ^ ℓ = ‖y‖₊ := by
  obtain ⟨u, o, e, s⟩ := exists_size (ne_of_size h.pos)
  obtain ⟨u, rfl⟩ := exists_ell_mul u
  have n := nnnorm_root (l.trans e)
  have := two_le
  have o : 0 < u := by nlinarith
  have : (ℓ - 1) * u < y.size := by rw [s]; exact mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  rw [e, pow_eq_negPower_iff, w.map_eq_of_sub_lt (((h.le _).trans (ex_sub_teich h.pos n.le o.le this.le)).trans_lt ?_)] <;> rw [h.teich, nnnorm_tilt_sub, n]
  exact powNeg_lt_powNeg_iff.2 (by linarith)
theorem Under.xi_iff (h : Under y.size w) : w (xi y) = 0 ↔ w (fn y) = 0 := by
  rw [h.fn_eq le_rfl, ← xi_mul, map_mul, mul_eq_zero_iff_right (ne_zero_pow prime.ne_zero (by simpa [h.ex_root rfl] using ne_of_size h.pos))]

structure IsLeg (y : Roots ℂ_[ℓ]) (w : Valuation Curve ℝ≥0) : Prop extends Under y.size w where
  zero : w (fn y) = 0
theorem IsLeg.sub_xi (h : IsLeg y w) (f g) : w (f - xi y * g) = w f := by rw [sub_eq_add_neg]; exact w.map_add_supp _ (by simp [h.xi_iff, h.zero])
theorem Nice.Base.approx {R : Nice S} {y f} (B : R.Base r r' y) {p : 0 < r} (m : f ∈ R.near p r') (e : 0 < ε) :
    ∃ b ∈ R.alg, ∀ s w, IsLeg (y s) w → w (f s - teich (b s)) ≤ max (pw (y s).size * w (f s)) ε ∧ max ‖b s‖₊ ε = max (w (f s)) ε := by
  obtain ⟨b, m, l⟩ := B.reduce m e
  refine ⟨b, m, fun s w h => ?_⟩
  obtain ⟨g, l⟩ := l s
  have l := (h.le _).trans l
  rw [sub_right_comm, h.sub_xi] at l
  have o (c : ℝ≥0) : pw (y s).size * c ≤ c := mul_le_of_le_one_left' (negPower_le_one.2 h.pos.le)
  have k : ‖b s‖₊ ≤ max (w (f s)) ε := le_of_le_max_negPower_mul h.pos (by have := w.map_sub (f s) (f s - teich (b s)); rw [sub_sub_cancel, h.teich] at this; order)
  refine ⟨by grw [l, k, mul_max, o ε, max_assoc, max_self], le_antisymm (by order) (max_le (val_le w _ (l.trans (by grw [o])) (by simp [h.teich])) (by simp))⟩
theorem IsLeg.unique (h : IsLeg y w) (k : IsLeg y w') : w = w' := Valuation.ext fun f => by
  have l {w w'} (h : IsLeg y w) (k : IsLeg y w') : w f ≤ w' f := le_of_eps fun ε e =>
    have ⟨_, _, l⟩ := (base_point ⟨le_rfl, le_rfl⟩).approx (p := h.pos) (algebraMap_mem _ f) e
    (le_max_left ..).trans ((l () w h).2.symm.trans (l () w' k).2).le
  exact (l h k).antisymm (l k h)
theorem IsLeg.exists_lead (h : IsLeg y w) (f) : ∃ b, ‖b‖₊ = w f ∧ w (f - Leaf.teich b) ≤ pw y.size * w f := by
  rcases eq_zero_or_pos (w f) with z | z
  · exact ⟨0, by simp [z]⟩
  obtain ⟨b, -, l⟩ := (base_point ⟨le_rfl, le_rfl⟩).approx (p := h.pos) (algebraMap_mem _ f) (mul_pos (negPower_pos y.size) z)
  have l : w (f - Leaf.teich (b ())) ≤ _ := (l () w h).1.trans (max_self _).le
  exact ⟨_, (h.teich _).symm.trans (w.map_eq_of_sub_lt (w.map_sub_swap .. ▸ l.trans_lt (mul_lt_of_lt_one_left z (powNeg_lt_one_iff.2 h.pos)))), l⟩
theorem exists_isLeg (y : Roots ℂ_[ℓ]) : ∃ w z, IsLeg z w ∧ (y ≠ 0 → z = y) ∧ (y = 0 → z = Roots.unity) := by
  have k {y} (o : y ≠ 0) : ∃ w, IsLeg y w := (exists_under o).imp fun _ h => ⟨h.1, h.1.xi_iff.1 h.2⟩
  by_cases o : y = 0
  · exact (k Roots.unity_ne_zero).imp fun _ h => ⟨_, h, by simp [o]⟩
  · exact (k o).imp fun _ h => ⟨_, h, by simp [o]⟩

theorem IsLeg.shortest (h : IsLeg y w) (a : x.size ≤ y.size) (b : y.size < ℓ * x.size) (m : ∀ c : ℚ_[ℓ], ‖x‖ ≤ ‖x - c • y‖) : w (fn x) = ‖x‖₊ := by
  have o : x ≠ 0 := by rintro rfl; simpa using h.pos.trans b
  have n := ne_of_size h.pos
  rcases a.lt_or_eq with l | l
  · obtain ⟨c, e, t⟩ := exists_dominant o l b
    rw [← h.teich] at e t; exact e ▸ w.map_eq_of_sub_lt ((h.le _).trans_lt t)
  have e : ‖x‖₊ = ‖y‖₊ := le_antisymm ((Roots.size_le_size n o).1 l.ge) ((Roots.size_le_size o n).1 a)
  let j := Ideal.Quotient.mk w.supp
  have J (f : Curve) : j f = 1 ↔ w (f - 1) = 0 := Ideal.Quotient.mk_eq_one_iff_sub_mem f
  have z : IsPrimitiveRoot (j (Curve.ex ((ℓ : ℚ_[ℓ])⁻¹ • y))) ℓ := IsPrimitiveRoot.iff_orderOf.2 <| orderOf_eq_prime
    (by rw [← map_pow, J, ← ex_nsmul, smul_inv_smul₀ ell_ne, ← h.fn_eq le_rfl, h.zero]) (mt (J _).1 (ne_zero_pow prime.ne_zero (by simpa [h.ex_root rfl])))
  have P := congr(w.onQuot le_rfl (Polynomial.eval (j (Curve.ex ((ℓ : ℚ_[ℓ])⁻¹ • x))) $(X_pow_sub_C_eq_prod z prime.pos (one_pow _))))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_one, map_prod] at P
  change w (Curve.ex _ ^ ℓ - 1) = ∏ i ∈ _, w (Curve.ex _ - Curve.ex _ ^ i) at P
  rw [← ex_nsmul, smul_inv_smul₀ ell_ne] at P
  rw [h.fn_eq e.le, P, e, ← pow_left_inj₀ zero_le zero_le prime.ne_zero, ← Finset.prod_pow, Finset.prod_eq_pow_card fun i _ => ?_, Finset.card_range]
  rw [← h.ex_root (x := x - (i : ℚ_[ℓ]) • y) (le_antisymm ?_ (e ▸ m i)), ← mul_one (w (_ - 1)), ← h.ex ((i : ℚ_[ℓ]) • (ℓ : ℚ_[ℓ])⁻¹ • y), ← map_mul, sub_one_mul,
    ← ex_add, ← ex_nsmul, smul_sub, smul_comm, sub_add_cancel]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le e.le (by simpa using Curve.nnnorm_smul_le (IsUltrametricDist.nnnorm_natCast_le_one _ i) y))
end Curve

namespace Roots
open SteinbergForms.Leaf.Curve
variable {y : Roots ℂ_[ℓ]} (f g : Curve)

def leg (y : Roots ℂ_[ℓ]) : Valuation Curve ℝ≥0 := (exists_isLeg y).choose
private theorem leg_spec (y : Roots ℂ_[ℓ]) : ∃ z, IsLeg z y.leg ∧ (y ≠ 0 → z = y) ∧ (y = 0 → z = unity) := (exists_isLeg y).choose_spec
attribute [irreducible] leg
theorem isLeg (h : y ≠ 0) : IsLeg y y.leg := by obtain ⟨z, a, b⟩ := y.leg_spec; rwa [b.1 h] at a
theorem leg_at_zero : leg 0 = leg unity := by obtain ⟨z, a, b⟩ := leg_spec 0; exact (b.2 rfl ▸ a).unique (isLeg unity_ne_zero)

theorem leg_unity_eq : leg unity f = ‖f.theta‖₊ :=
  congr($((isLeg unity_ne_zero).unique (w' := NormedField.valuation.comap theta.toRingHom) ⟨⟨by simp, by simpa using theta_le⟩, by simp⟩) f)
theorem leg_unity (x : Roots K) : leg unity (fn x) = ‖log x‖₊ := by ext; simp [leg_unity_eq]
@[simp] theorem leg_teich (a) : y.leg (teich a) = ‖a‖₊ := y.leg_spec.choose_spec.1.teich a
theorem leg_algebraMap (h : y ≠ 0) (c : ℚ_[ℓ]) : y.leg (algebraMap _ _ c) = ‖c‖₊ ^ y.size := (isLeg h).scalar c
theorem leg_le_gauss (h : y ≠ 0) : y.leg f ≤ gauss y.size f := (isLeg h).le f
theorem leg_unit_smul {c : ℚ_[ℓ]} (h : ‖c‖ = 1) : (c • y).leg = y.leg := by
  rcases eq_or_ne y 0 with rfl | o
  · simp
  have k := isLeg o
  exact (isLeg (smul_ne_zero (by rintro rfl; simp at h) o)).unique ⟨by simpa [size_smul, h] using k.1, by simp [k.smul, k.zero]⟩
theorem leg_frob (h : y ≠ 0) : ((ℓ : ℚ_[ℓ]) • y).leg f.frob = y.leg f ^ ℓ := by
  have k := isLeg (smul_ne_zero Curve.ell_ne h)
  obtain ⟨w, e⟩ := exists_rpow (((ℓ : ℚ_[ℓ]) • y).leg.comap frob.toRingEquiv.toRingHom) (inv_pos.2 (two_pos.trans_le two_le))
  have e (f : Curve) : w f ^ ℓ = ((ℓ : ℚ_[ℓ]) • y).leg f.frob := by rw [e]; exact NNReal.rpow_inv_natCast_pow _ prime.ne_zero
  rw [(isLeg h).unique (w' := w) ⟨⟨size_pos h, fun f => le_of_pow_le_pow_left₀ prime.ne_zero (by simp) ?_⟩, eq_zero_of_pow_eq_zero (n := ℓ) ?_⟩, e] <;> rw [e]
  · simpa only [frob_fn, map_smul, Algebra.smul_def, map_natCast] using k.zero
  · simpa [size_smul, gauss_frob (size_pos h)] using k.le f.frob

theorem exists_leg_eq (h : y ≠ 0) (x : Roots ℂ_[ℓ]) : ∃ c : ℚ_[ℓ], y.leg (fn x) = gauss y.size (fn (x - c • y)) := by
  have k := isLeg h
  have p := k.pos
  obtain ⟨c, m⟩ : ∃ c : ℚ_[ℓ], ∀ d : ℚ_[ℓ], ‖x - c • y‖ ≤ ‖x - d • y‖ := by
    refine Continuous.exists_forall_le' (by fun_prop) 0 ?_
    have : (0 : ℝ) < gauss y.size (fn y) := by simpa [pos_iff_ne_zero, gauss_eq_zero p, map_eq_zero_iff _ fn_injective]
    filter_upwards [(((tendsto_rpow_atTop p).comp tendsto_norm_cocompact_atTop).atTop_mul_const this).eventually_gt_atTop (gauss y.size (fn x) : ℝ)] with c l
    have l : gauss y.size (fn x) < gauss y.size (fn (c • y)) := by rwa [fn.map_smul, (under p).smul]
    rw [← gauss_fn_le_iff p, zero_smul, sub_zero, map_sub, Valuation.map_sub_eq_of_lt_right _ l]; exact l.le
  refine ⟨c, ?_⟩
  rw [← y.leg.map_add_supp _ (s := -fn (c • y)) (by simp [k.smul, k.zero]), ← sub_eq_add_neg, ← map_sub]
  have m (d) := m (c + d)
  simp only [add_smul, ← sub_sub, ← gauss_fn_le_iff p] at m
  generalize x - c • y = x at m
  rcases eq_or_ne x 0 with rfl | o
  · simp
  obtain ⟨c, n, a, b⟩ := exists_scale p o
  simpa [k.smul, (under p).smul, n] using (k.shortest a b fun d => by
    rw [← gauss_fn_le_iff p, ← mul_inv_cancel_left₀ n d, mul_smul, ← smul_sub, fn.map_smul, fn.map_smul, (under p).smul, (under p).smul]
    exact mul_le_mul' le_rfl (m _)).trans (gauss_fn a b.le).symm
theorem leg_eq_zero (h : y ≠ 0) {x : Roots ℂ_[ℓ]} : y.leg (fn x) = 0 ↔ ∃ c : ℚ_[ℓ], x = c • y :=
  ⟨fun z => (exists_leg_eq h x).imp fun c e => by rwa [e, gauss_eq_zero (size_pos h), map_eq_zero_iff _ fn_injective, sub_eq_zero] at z,
    fun ⟨c, e⟩ => by simp [e, (isLeg h).smul, (isLeg h).zero]⟩
private theorem gauss_size (h : y ≠ 0) : gauss y.size (fn y) = ‖y‖₊ := gauss_fn le_rfl (by nlinarith [size_pos h, two_le])
theorem leg_le (h : y ≠ 0) {x : Roots K} (l : ‖x‖ ≤ ‖y‖) : y.leg (fn x) ≤ ‖y‖₊ :=
  (leg_le_gauss _ h).trans (by rwa [← gauss_size h, ← fn_up, gauss_fn_le_iff (size_pos h), norm_up])
theorem exists_of_leg_le (h : y ≠ 0) {x : Roots ℂ_[ℓ]} (l : y.leg (fn x) ≤ ‖y‖₊) : ∃ c : ℚ_[ℓ], ‖x - c • y‖ ≤ ‖y‖ :=
  (exists_leg_eq h x).imp fun c e => by rwa [e, ← gauss_size h, gauss_fn_le_iff (size_pos h)] at l

private theorem lead_spec (y : Roots ℂ_[ℓ]) : ∃ b, ‖b‖₊ = y.leg f ∧ y.leg (f - teich b) ≤ pw y.size * y.leg f := by
  rcases eq_or_ne y 0 with rfl | o
  · exact ((leg_spec 0).choose_spec.1.exists_lead f).imp fun b h => ⟨h.1, Valuation.map_sub_le _ (by simp) (by simp [h.1])⟩
  · exact (isLeg o).exists_lead f
def lead (y : Roots ℂ_[ℓ]) (f : Curve) : Tilted := (lead_spec f y).choose
@[simp] theorem nnnorm_lead : ‖y.lead f‖₊ = y.leg f := (lead_spec f y).choose_spec.1
private theorem sub_lead : y.leg (f - teich (y.lead f)) ≤ pw y.size * y.leg f := (lead_spec f y).choose_spec.2
attribute [irreducible] lead
theorem leg_sub_lead (_ : y ≠ 0) : y.leg (f - teich (y.lead f)) ≤ pw y.size * y.leg f := sub_lead f

def sharp (y : Roots ℂ_[ℓ]) (f : Curve) : ℂ_[ℓ] := untilt (y.lead f)
def blur (y : Roots ℂ_[ℓ]) : ℝ≥0 := pw (min 1 y.size)
@[simp] theorem nnnorm_sharp : ‖y.sharp f‖₊ = y.leg f := by simp [sharp]
theorem _root_.SteinbergForms.Leaf.Curve.sharp_sub {f b} (a : y.leg f ≤ C) (l : y.leg (f - teich b) ≤ y.blur * C) : ‖y.sharp f - untilt b‖₊ ≤ y.blur * C := by
  have p : pw y.size ≤ y.blur := negPower_anti (min_le_right ..)
  have l : y.leg (teich (y.lead f) - teich b) ≤ y.blur * C := val_trans _ f (by grw [Valuation.map_sub_swap, sub_lead, a, p]) l
  rw [← nnnorm_lead] at a; rw [sharp]; generalize y.lead f = c at a l
  have n : ‖b‖₊ ≤ C := by
    have : 0 ≤ y.size := (eq_or_ne y 0).elim (by simp [·]) (size_pos · |>.le)
    simpa using y.leg.map_sub_le (x := teich c) (by simpa) (l.trans (mul_le_of_le_one_left' (by simpa [blur])))
  rcases eq_or_ne y 0 with rfl | o
  · exact NormedField.valuation.map_sub_le (by simpa [blur]) (by simpa [blur])
  have m : max ‖b‖₊ ‖c - b‖₊ ≤ C := max_le n (NormedField.valuation.map_sub_le a n)
  refine val_le NormedField.valuation (untilt (c - b)) ?_ ?_
  · simpa [sub_sub] using (untilt_add ..).trans (mul_le_mul' (show pw 1 ≤ y.blur from negPower_anti (min_le_left ..)) m)
  · simpa using y.leg.map_sub_le l ((leg_le_gauss _ o).trans ((teich_add (size_pos o) ..).trans (mul_le_mul' p m)))
theorem sharp_add : ‖y.sharp (f + g) - (y.sharp f + y.sharp g)‖₊ ≤ y.blur * max (y.leg f) (y.leg g) := by
  refine val_trans NormedField.valuation _ (sharp_sub (Valuation.map_add ..) (le_trans ?_ (mul_le_mul' (negPower_anti (min_le_right ..)) le_rfl)))
    ((untilt_add ..).trans (mul_le_mul' (negPower_anti (min_le_left ..)) (by simp)))
  refine val_trans _ (teich (y.lead f) + teich (y.lead g)) (by grw [add_sub_add_comm, Valuation.map_add, sub_lead, sub_lead, mul_max]) ?_
  rcases eq_or_ne y 0 with rfl | o
  · grw [Valuation.map_sub, Valuation.map_add, leg_teich (_ + _), IsUltrametricDist.nnnorm_add_le_max]; simp
  · grw [Valuation.map_sub_swap, leg_le_gauss (_ - _) o, teich_add (size_pos o)]; simp
theorem sharp_mul : ‖y.sharp (f * g) - y.sharp f * y.sharp g‖₊ ≤ y.blur * y.leg (f * g) := by
  rw [show y.sharp f * y.sharp g = _ from (map_mul untilt ..).symm]
  refine sharp_sub le_rfl (le_trans (val_trans _ (teich (y.lead f) * g) ?_ ?_) (mul_le_mul' (negPower_anti (min_le_right ..)) le_rfl))
  · grw [← sub_mul, map_mul, sub_lead, map_mul, mul_assoc]
  · grw [map_mul teich, ← mul_sub, map_mul, sub_lead]; simp [mul_left_comm]

end Roots
end SteinbergForms.Leaf
