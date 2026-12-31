import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Defs
import Gln.GaussianModel.QuaternionForms.Specialisation.Main

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open scoped ENNReal
variable {L E R : Type} [CField L] [VField E] [NRing R] {r s : ℝ}

section
variable [HasConst R] {x y : Pt R}

theorem lenTo_le_of_len (h : ∀ a, y.len a ≤ x.len a) (s a) : y.lenTo s a ≤ x.lenTo s a := by
  obtain p | p := le_total s 0
  · simp [← Pt.lenTo_hom, lenTo, p]
  obtain ⟨b, e⟩ := Pt.exists_lowest a (rks_nonneg s (x a)) (rks_le_one ..)
  rw [← ENNReal.ofReal_le_ofReal_iff (by simp), ← Pt.lenTo_hom, ← Pt.lenTo_hom, Valued.LengthLaw.ofReal_lenTo, Valued.LengthLaw.ofReal_lenTo]
  have k := (lenTo_le_len s (y b)).trans (by simpa using h b : len (y b) ≤ len (x b))
  rw [len_eq_lenTo (s := s) (by simp [e x s p]), Valued.LengthLaw.ofReal_lenTo, Valued.LengthLaw.ofReal_lenTo] at k
  calc _ ≤ ∫⁻ t in Ioc 0 s, (.ofReal (1 - rks t (y b)) + .ofReal (1 - rks s (x a))) := setLIntegral_mono' measurableSet_Ioc fun t m =>
        le_trans (ENNReal.ofReal_le_ofReal (by rw [e y t m.1.le]; grind)) ENNReal.ofReal_add_le
    _ ≤ ∫⁻ t in Ioc 0 s, (.ofReal (1 - rks t (x b)) + .ofReal (1 - rks s (x a))) := by simp only [lintegral_add_right _ measurable_const]; gcongr ?_ + _
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t m => by
        rw [← ENNReal.ofReal_add (by simp) (by simp), e x t m.1.le, min_eq_right (rks_mono _ m.2)]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem ext_len (h : ∀ a, y.len a = x.len a) : y = x :=
  Pt.ext (funext₂ fun s a => (lenTo_le_of_len (fun a => (h a).le) s a).antisymm (lenTo_le_of_len (fun a => (h a).ge) s a))

end

theorem exists_len_le {t : E} (h : len t ≠ ∞) {δ : ℝ≥0∞} (p : 0 < δ) :
    ∃ ε > 0, ∀ a b d : E, ‖a - b‖ ≤ ε → d ∣ᵥ b → d ∣ᵥ t → len d ≤ len a + δ := by
  have : Tendsto (fun ε : ℝ => ∫⁻ s in Ioi 0, min (.ofReal (1 - rks s t)) (ENNReal.ofReal ε)) (𝓝 0) (𝓝 (∫⁻ _ in Ioi (0 : ℝ), 0)) :=
    tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop) (.of_forall fun _ => .of_forall fun _ => min_le_left ..) h
      (.of_forall fun _ => (continuous_const.min ENNReal.continuous_ofReal).tendsto' _ _ (by simp))
  obtain ⟨ε, q, l⟩ := (this.eventually_lt_const (u := δ) (by simpa)).exists_gt
  refine ⟨ε, q, fun a b d n db dt => le_trans ?_ (add_le_add le_rfl l.le)⟩
  rw [len, len, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_min]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have := db.rks_le s; have := dt.rks_le s; have := rks_le_one s a
  have := (abs_le.1 ((abs_rks_sub_le s a b).trans (rks_le_rank ..))).2
  grind

def Above (x : Pt R) (τ : RankType R) : Prop := ∀ a, τ.rank a ≤ rks 0 (x a)

theorem Above.comap {x : Pt R} {τ} (h : Above x τ) (φ : R →ᵣ R) : Above (x.comap φ) (τ.comap φ) := fun a => by simpa using h (φ a)

theorem eventually_cofactor (x : Pt R) {a b : R} (l : x.len b < x.len a) :
    ∀ᶠ n in atTop, ∀ d p q, standardTensorPower default n a = d * p → standardTensorPower default n b = d * q → rks 0 (x p) < 1 / 2 := by
  obtain ⟨s, o, u, w⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  have pow (a n) : IsPow (x a) n (x (standardTensorPower default n a)) := (isPow_tensorPower default n a).map ((𝒪.incl _).comp x.hom)
  have h := tendsto_rks_isPow_zero (pow a) (s := s) (by simp) (by
    simpa [ell_eq_len, EReal.coe_ennreal_ofReal, o] using EReal.coe_ennreal_lt_coe_ennreal_iff.2 w)
  have k := tendsto_rks_isPow_one (pow b) (s := s) ⟨by simpa using l.ne_top, by simp⟩ (by simpa [mean_eq_len] using ENNReal.toReal_lt_of_lt_ofReal u)
  filter_upwards [(h.sub k).eventually_lt_const (u := -1 / 2) (by norm_num)] with n m d p q e f
  simp only [e, f, map_mul, 𝒪.coe_mul] at m
  have := rks_sylvester (n * s) 0 (x d) (x p)
  rw [add_zero] at this
  linarith [rks_mul_int_le (x.hom q).v_nonneg (n * s) (x d)]

variable {x y : Pt (Entire L)} {τ : RankType (Entire L)} {a b : Entire L}

theorem exists_gcd (a b : Entire L) : ∃ u w p q : Entire L, a = (a * u + b * w) * p ∧ b = (a * u + b * w) * q ∧ p * u + q * w = 1 :=
  let ⟨u, w, p, q, e, f, g⟩ := Special.Place.exists_row (a : L) b
  ⟨(entire L).ofConst u, (entire L).ofConst w, p, q, CSubring.Ty.ext e, CSubring.Ty.ext f, CSubring.Ty.ext g⟩

theorem Above.len_le (h : Above x τ) (k : Above y τ) (l : x.len b < x.len a) : y.len b ≤ y.len a := by
  by_contra! m
  obtain ⟨n, f, g⟩ := ((eventually_cofactor x l).and (eventually_cofactor y m)).exists
  obtain ⟨u, w, p, q, e, e', o⟩ := exists_gcd (standardTensorPower default n a) (standardTensorPower default n b)
  have : 1 ≤ τ.rank p + τ.rank q := by
    obtain ⟨E, _, z, rfl⟩ := τ.exists_eq_type
    simpa [-map_mul, -map_add, ← map_mul, ← map_add, o] using norm_add_le_of_le (rank_mul_le_left (z p) (z u)) (rank_mul_le_left (z q) (z w))
  linarith [h p, k q, f _ p q e e', g _ q p e' e]

theorem Above.len_le_len (h : Above x τ) (k : Above y τ) (e : x.len b = 1) (f : y.len b = 1) (a) : y.len a ≤ x.len a := by
  by_contra! l
  obtain ⟨q, p, u, w⟩ := ENNReal.lt_iff_exists_rat_btwn.1 l
  lift q to ℚ≥0 using p
  have eq : ((q : ℚ) : ℝ).toNNReal = (q.num / q.den : ℝ≥0∞) := by
    rw [ENNReal.ofNNReal_toNNReal, Rat.cast_nnratCast, NNRat.cast_def, ENNReal.ofReal_div_of_pos (by simp)]; simp
  rw [eq] at u w
  have := h.len_le k (b := standardTensorPower default q.den a) (a := standardTensorPower default q.num b)
  simp only [Pt.len_isPow _ (isPow_tensorPower ..), e, f, mul_one] at this
  exact (ENNReal.div_lt_iff (by simp) (by simp)).1 w |>.not_ge (mul_comm (y.len a) _ ▸ this (ENNReal.mul_lt_of_lt_div' u))

theorem Above.scale (h : Above x τ) (p : 0 < r) : Above (x.scale r) τ := fun a => by simpa [Pt.rks_scale p] using h a

def HasFiniteNonzeroLength (x : Pt R) (a : R) : Prop := x.len a ≠ 0 ∧ x.len a ≠ ∞

theorem len_eq_zero {x : Pt R} {a} : x.len a = 0 ↔ rks 0 (x a) = 1 := by rw [← Pt.len_hom, len_eq_zero_iff]

theorem len_le_of_dvd (x : Pt R) {a b : R} : a ∣ b → x.len a ≤ x.len b := by rintro ⟨c, rfl⟩; simp

theorem exists_meet (a b : Entire L) :
    ∃ d, ∀ x : Pt (Entire L), x.len d ≤ x.len a ∧ x.len d ≤ x.len b ∧ (x.len a ≠ 0 → x.len b ≠ 0 → x.len d ≠ 0) := by
  obtain ⟨g, p⟩ := exists_apart_copy b a
  obtain ⟨γ, -, -, row⟩ := (entire L).serves.exists_row (a := a) (b := g • b) (z := ()) apart_unit apart_unit
  generalize a + g • b * (entire L).ofConst γ = d at row
  refine ⟨d, fun x => ?_⟩
  have r := row _ x.hom
  rw [← x.len_smul g (a := b)]
  refine ⟨by simpa only [Pt.len_hom] using r.left.len_le, by simpa only [Pt.len_hom] using r.right.len_le, ?_⟩
  have := r.rks_eq (𝒪.coe_apart (x.hom.apart (𝒪.coe_apart (x.hom.apart p)).symm)) 0
  simp only [Ne, len_eq_zero]; grind

theorem Above.eq_scale (h : Above x τ) (k : Above y τ) (xa : HasFiniteNonzeroLength x a) (yb : HasFiniteNonzeroLength y b) (ya : y.len a ≠ 0) (xb : x.len b ≠ 0) :
    ∃ c > 0, y = x.scale c := by
  obtain ⟨d, r⟩ := exists_meet a b
  have one (x : Pt (Entire L)) (u : x.len a ≠ 0) (w : x.len b ≠ 0) (f : x.len a ≠ ∞ ∨ x.len b ≠ ∞) : ∃ c > 0, (x.scale c).len d = 1 := by
    have n := (r x).2.2 u w
    have t : x.len d ≠ ∞ := f.elim (ne_top_of_le_ne_top · (r x).1) (ne_top_of_le_ne_top · (r x).2.1)
    have p : 0 < (x.len d)⁻¹.toReal := ENNReal.toReal_pos (by simpa) (by simpa)
    exact ⟨_, p, by rw [Pt.len_scale p, ENNReal.ofReal_toReal (by simpa), ENNReal.inv_mul_cancel n t]⟩
  obtain ⟨c, p, e⟩ := one x xa.1 xb (.inl xa.2)
  obtain ⟨c', p', e'⟩ := one y ya yb.1 (.inr yb.2)
  have := ext_len fun a => ((h.scale p).len_le_len (k.scale p') e e' a).antisymm ((k.scale p').len_le_len (h.scale p) e' e a)
  exact ⟨c'⁻¹ * c, by positivity, by simpa [Pt.scale_scale (inv_pos.2 p'), p, p', p'.ne'] using congrArg (Pt.scale c'⁻¹) this⟩

end QuaternionForms.Global.Orders
