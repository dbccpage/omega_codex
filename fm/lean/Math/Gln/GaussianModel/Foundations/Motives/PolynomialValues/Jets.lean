import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Sections
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.DegreeBounds
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Defs

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι]
  {α : ι → Z → ℝ} {φ ψ : Z → ℝ} {ξ ε η : ℝ} {X V : L.Sub Unit}

theorem Values.mass_constIndicatorProfile_preimage (h : ℝ) {s : Set ℝ} (m : MeasurableSet s) : mass (constIndicatorProfile h (Z.pos ⁻¹' s)) = volume.real s * h := by
  rw [mass, constIndicatorProfile, integral_indicator_const _ (Z.measurable_pos m), Measure.real, Z.volume_preimage_pos m]; rfl

namespace Curve

theorem K_add (C : Curve D Z) (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → ¬0 < ψ z) (m : mass φ + mass ψ < w) :
    C.K w (φ + ψ) = C.K w φ ⊓ C.K w ψ ∧ C.K w φ ⊔ C.K w ψ = ⊤ := by
  have k z : φ z = 0 ∨ ψ z = 0 := (o.1 z).eq_or_lt.imp Eq.symm fun h => le_antisymm (not_lt.1 (d z h)) (o'.1 z)
  have p z : 0 ≤ φ z ∧ 0 ≤ ψ z := ⟨o.1 z, o'.1 z⟩
  have e : φ + ψ = φ ⊔ ψ ∧ φ ⊓ ψ = 0 := by constructor <;> ext z <;> rcases k z with k | k <;> simp [k, p z]
  have n : (0 : ℝ) < w := by linarith [Rules.mass_nonneg o.profile, Rules.mass_nonneg o'.profile]
  rw [← Rules.mass_add o.profile o'.profile, e.1] at m
  rw [← C.K_inf o o' m, e.1, e.2]
  exact ⟨C.K_sup o o' m, C.K_zero (mod_cast n)⟩

namespace Profiles
variable (h : C.Profiles α)
include h
omit [Fintype ι]

theorem mass_nonneg (g) : 0 ≤ mass (α g) := Rules.mass_nonneg (h.1 g).profile
theorem isOpen_sum (s : Finset ι) : IsOpenProfile (∑ g ∈ s, α g) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun g _ => h.1 g

theorem mass_sum (s : Finset ι) : mass (∑ g ∈ s, α g) = ∑ g ∈ s, mass (α g) := by
  simpa [mass] using integral_finsetSum s fun g _ => (h.1 g).profile.2

theorem sum_apply {s : Finset ι} {z} (p : 0 < (∑ g ∈ s, α g) z) : ∃ g ∈ s, 0 < α g z ∧ (∑ g ∈ s, α g) z = α g z := by
  rw [Finset.sum_apply] at p ⊢
  obtain ⟨g, m, k⟩ := (Finset.sum_pos_iff_of_nonneg fun g _ => (h.1 g).1 z).1 p
  exact ⟨g, m, k, Finset.sum_eq_single_of_mem g m fun i _ n => le_antisymm (not_lt.1 fun q => n (h.3 q k)) ((h.1 i).1 z)⟩

theorem K_sum {s : Finset ι} (m : ∑ g ∈ s, mass (α g) < w) : C.K w (∑ g ∈ s, α g) = s.inf fun g => C.K w (α g) := by
  induction s using Finset.cons_induction with
  | empty => exact C.K_zero (by simpa using m)
  | cons g s n ih =>
    rw [Finset.sum_cons] at m ⊢
    rw [Finset.inf_cons, ← ih (by linarith [h.mass_nonneg g])]
    refine (C.K_add (h.1 g) (h.isOpen_sum s) (fun z p q => ?_) (by rwa [h.mass_sum])).1
    obtain ⟨i, m, k, -⟩ := h.sum_apply q
    exact n (h.3 p k ▸ m)

variable [Fintype ι]

theorem mass_le (g) : mass (α g) ≤ ∑ g, mass (α g) := Finset.single_le_sum (fun g _ => h.mass_nonneg g) (Finset.mem_univ g)

variable (m : ∑ g, mass (α g) < w)
include m

theorem bundle_kernel_jets (g) : Bdl (C.K w (α g)) := (C.bdl_K (h.1 g) ((h.mass_le g).trans_lt m)).2 (h.2 g)
theorem one_sub_rank_eq_mass_div (g) : 1 - rk (C.K w (α g)) = mass (α g) / w := by rw [C.rk_K (h.1 g) ((h.mass_le g).trans_lt m), sub_sub_cancel]

theorem sum_ht_le : ∑ g, ht (C.K w (α g)) ≤ ∑ g, comass (α g) + (∑ g, (C.energy (α g)).toReal) / w := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => C.ht_K_le (h.1 g) ((h.mass_le g).trans_lt m) (h.2 g)

end Profiles

namespace IsLocalizedTestProfile
variable (h : C.IsLocalizedTestProfile ξ ε α)
include h

theorem sum_le (z) : (∑ g, α g) z ≤ constIndicatorProfile ε (Z.pos ⁻¹' Icc ξ (ξ + ε)) z := by
  rcases le_or_gt ((∑ g, α g) z) 0 with l | l
  · exact l.trans (indicator_nonneg (fun z m => by linarith [m.1, m.2]) z)
  obtain ⟨g, -, p, e⟩ := h.sum_apply l
  rw [e, constIndicatorProfile, indicator_of_mem (by exact h.pos_mem p)]; exact h.thin g z

theorem error_pos : 0 < ε := by
  by_contra! n
  exact h.mass_pos.not_ge (Finset.sum_nonpos fun g _ => integral_nonpos fun z => (h.thin g z).trans n)

theorem mass_le_sq : ∑ g, mass (α g) ≤ ε ^ 2 := by
  have := Rules.mass_mono (h.isOpen_sum .univ).profile
    (ψ := constIndicatorProfile ε _) (.const (Z.measurable_pos measurableSet_Icc) (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ε)).isBounded h.error_pos.le) h.sum_le
  simpa [h.mass_sum, mass_constIndicatorProfile_preimage, h.error_pos.le, sq] using this

theorem mass_lt (n : 0 < w) : ∑ g, mass (α g) < w := by
  have : (1 : ℝ) ≤ w := mod_cast n
  nlinarith [h.mass_le_sq, h.small, h.error_pos]

theorem comass_mem (g) : comass (α g) ∈ Icc (Real.exp ξ * mass (α g)) (Real.exp (ξ + ε) * mass (α g)) := by
  have o := (h.isOpen g).profile
  simp only [mass, ← integral_const_mul]
  refine ⟨integral_mono (o.2.const_mul _) (o.integrable_mul Z.continuous_exp) fun z => ?_,
    integral_mono (o.integrable_mul Z.continuous_exp) (o.2.const_mul _) fun z => ?_⟩ <;> obtain e | p := (o.1 z).eq_or_lt
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h.pos_mem p).1) p.le
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h.pos_mem p).2) p.le

theorem shift (u : Z) : C.IsLocalizedTestProfile (ξ + Z.pos u) ε fun g => Z.shift u (α g) where
  isOpen g := (h.isOpen g).shift u
  finite g := by have := h.finite g; rw [C.energy_shift (h.isOpen g)]; finiteness
  disjoint := h.disjoint
  small := h.small
  mass_pos := by simpa using h.mass_pos
  pos_mem p := by have := h.pos_mem p; simp only [Z.pos_mul, Z.pos_inv, mem_Icc] at *; constructor <;> linarith
  thin _ _ := h.thin ..
  energy_le := by
    simp only [C.energy_shift (h.isOpen _), ENNReal.toReal_ofReal_mul _ _ (Z.exp_pos u).le, ← Finset.mul_sum, Rules.mass_shift, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h.energy_le (Z.exp_pos u).le
    unfold Flow.exp at *; linarith

end IsLocalizedTestProfile

theorem IsLocalizedTestProfile.isShort {C : Curve D Z} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε : ℝ} (h : C.IsLocalizedTestProfile ξ ε α) (g) : IsShort (α g) :=
  ⟨ξ, fun _ p => ⟨(h.pos_mem p).1, by linarith [(h.pos_mem p).2, h.small]⟩⟩

theorem crossing_above (C : Curve D Z) {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ {w : ℕ} {ψ α : Z → ℝ} {h ξ : ℝ}, IsOpenProfile ψ →
    IsOpenProfile α → IsShort α → mass ψ < w → 0 < h → (∀ z, 0 < α z → ξ ≤ Z.pos z ∧ α z + h ≤ ψ (z * (C.frob (p, v))⁻¹)) →
      ReductionLE v (h * Real.exp ξ * (Real.log p / p) * D.ord p v) (C.K w ψ) (C.K w α) :=
  (C.crossing p good).mono fun v k w ψ α h ξ o o' s m a l => by
    rw [← mul_div_assoc]
    refine k w ψ α o o' s m _ (by positivity) fun z p => le_trans ?_ (l z p).2
    rw [add_le_add_iff_left, div_le_iff₀ (Z.exp_pos z), Flow.exp]; gcongr; exact (l z p).1

variable [PrimeWeights]

theorem exists_band_profile_vanishes (C : Curve D Z) (c : ℝ) (n : 0 < w) (hη : 0 < η) : ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧
    ∀ a ∈ Ico (0 : ℝ) w, Bdl (C.K w (a • ϑ)) ∧ ht (C.K w (a • ϑ)) ≤ η ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
      Vanishes D {p | ξ + c < Real.log p} (((a - ε) * (1 - ε) - η) * Real.exp ξ) (C.K w (a • ϑ)) (C.K w (α g)) := by
  have hw : (0 : ℝ) < w := mod_cast n
  let ϑ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1) 0)
  have o : IsOpenProfile ϑ := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have m : mass ϑ = 1 := by simp [ϑ, mass_constIndicatorProfile_preimage]
  have e : C.energy ϑ ≠ ∞ := C.energy_band (-1) 0 one_pos
  obtain ⟨A, hA, pnt⟩ := PrimeWeights.out
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  have t1 := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (w * comass ϑ + w ^ 2 * (C.energy ϑ).toReal / w)).eventually_le_const
    (u := η) (by simpa)
  have t2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ (-c) tendsto_id).atTop_div_const four_pos)).const_mul
    A).eventually_le_const (u := η / w) (by rw [mul_zero]; positivity)
  obtain ⟨t, ⟨t1, t2⟩, t3, t4⟩ := ((t1.and t2).and ((eventually_gt_atTop c).and (eventually_gt_atTop (G + c)))).exists
  have val z : Z.shift (Z.real (-t)) ϑ z = if Z.pos z + t ∈ Ioo (-1) 0 then 1 else 0 := by simp [Flow.shift, ϑ, constIndicatorProfile, indicator, Z.pos_mul, Z.pos_real]
  refine ⟨_, o.shift (Z.real (-t)), by simpa, fun z p => ?_, fun a ha => ?_⟩
  · rw [val] at p; split_ifs at p with k; exacts [by linarith [k.2], p.false.elim]
  obtain ⟨b, hb, -⟩ := C.K_smul (w := w) o e ⟨ha.1, le_rfl⟩ (by simpa [m] using ha.2)
  have ma : mass (a • ϑ) < w := by simpa [m] using ha.2
  obtain ⟨b, eb⟩ := C.ht_K_shift (o.smul ha.1) ma ((C.bdl_K (o.smul ha.1) ma).1 b) (Z.real (-t))
  refine ⟨b, eb.trans_le (le_trans ?_ t1), fun ι _ α ξ ε g h l => ?_⟩
  · have ⟨⟨_, _⟩, _⟩ := And.intro ha (Rules.comass_nonneg o.profile)
    rw [Z.exp_real]; grw [hb]; gcongr
  have ⟨ε0, ε1⟩ := And.intro h.error_pos h.small
  have bK := h.bundle_kernel_jets (h.mass_lt n) g
  rcases le_or_gt a ε with k | k
  · exact .zero b bK (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)
  let P := (Integers.primesIn 1 (ξ + t)).filter fun p : Nat.Primes => ξ + t + ε < Real.log p
  have mem p : p ∈ P ↔ Real.log p ∈ Ioo (ξ + t + ε) (ξ + t + 1) := by simp [P, Integers.mem_primesIn]; grind
  have wt := pnt _ _ P (by linarith) (fun p => (mem p).2) fun p m => Ioo_subset_Icc_self ((mem p).1 m)
  replace wt := (abs_le.1 (wt.trans (le_trans (by dsimp; gcongr; linarith) t2))).1
  refine (Vanishes.of_primes b bK P (fun p => (a - ε) * Real.exp ξ * (Real.log p / p)) fun p hp _ => ?_).mono
    (fun p m => show ξ + c < Real.log p by linarith [((mem p).1 m).1]) ?_
  · rw [mem] at hp
    refine (C.crossing_above (by_contra fun n => by linarith [good ⟨p, n, rfl⟩, hp.1])).mono fun v r =>
      r ((o.smul ha.1).shift _) (h.isOpen g) (h.isShort g) (by simpa using ma) (sub_pos.2 k) fun z q => ⟨(h.pos_mem q).1, ?_⟩
    rw [Flow.shift_smul, Pi.smul_apply, val, ite_eq_left, smul_eq_mul]
    · linarith [h.thin g z]
    · rw [Z.pos_mul, Z.pos_inv, C.pos_frob]; constructor <;> linarith [hp.1, hp.2, (h.pos_mem q).1, (h.pos_mem q).2]
  · rw [← Finset.mul_sum, mul_right_comm]; gcongr
    have : (a - ε) * (η / w) ≤ η := by rw [← mul_div_assoc, div_le_iff₀ hw]; nlinarith [ha.2]
    linarith [mul_le_mul_of_nonneg_left wt (sub_pos.2 k).le]

theorem exists_zeros (C : Curve D Z) (c : ℝ) (n : 0 < w) (hη : 0 < η) : ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧
    (∀ a, Bdl (Q a) ∧ ht (Q a) ≤ η ∧ On C.sites (Q a)) ∧
    (∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = C.K w (a • ϑ)) ∧
    ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a) ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
      Vanishes D {p | ξ + c < Real.log p} ((a - 2 * ε * w - η) * Real.exp ξ) (Q a) (C.K w (α g)) := by
  obtain ⟨ϑ, o, m, low, k⟩ := C.exists_band_profile_vanishes c n hη
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have mem {a : ℝ} (l : a < w) : max a 0 ∈ Ico (0 : ℝ) w := ⟨le_max_right .., max_lt l (by linarith)⟩
  refine ⟨fun a => if a < w then C.K w (max a 0 • ϑ) else ⊥, fun a b l => ?_, fun a => ?_, ⟨ϑ, o, m, low, fun a h => by simp [h.2, h.1.le]⟩,
    fun a ha => ?_⟩ <;> dsimp only
  · by_cases h : b < w
    · rw [ite_eq_left h, ite_eq_left (l.trans_lt h)]
      exact C.K_anti (o.smul (le_max_right ..)) (o.smul (le_max_right ..)) (by simpa [m] using (mem h).2) (smul_le_smul_of_nonneg_right (by gcongr) o.1)
    · simp [h]
  · split_ifs with h
    exacts [⟨(k _ (mem h)).1, (k _ (mem h)).2.1, C.on_K ..⟩, by simp [hη.le]]
  split_ifs with l
  · rw [max_eq_left ha.1]
    refine ⟨?_, fun ι _ α ξ ε g h c => ((k a ⟨ha.1, l⟩).2.2 ι α ξ ε g h c).mono le_rfl ?_⟩
    · rw [C.rk_K (o.smul ha.1) (by simpa [m]), Rules.mass_smul, m]; apply le_of_eq; field_simp
    · gcongr ?_ * _; nlinarith [h.error_pos]
  · refine ⟨by simpa [rk_bot] using l, fun ι _ α ξ ε g h _ => .bot (h.bundle_kernel_jets (h.mass_lt n) g) ?_⟩
    obtain ⟨p, l, pr⟩ := Nat.exists_infinite_primes (⌊Real.exp (ξ + c)⌋₊ + 1)
    exact ⟨⟨p, pr⟩, (Real.lt_log_iff_exp_lt (mod_cast pr.pos)).2 (Nat.lt_of_floor_lt l)⟩

namespace IsLocalizedTestProfile
variable (h : C.IsLocalizedTestProfile ξ ε α) (n : 0 < w)
include h n

theorem le_slopes {g} (b : Bdl V) (l : C.K w (α g) ≤ V) : (1 - 2 * ε) * (w * Real.exp ξ) * (1 - rk V) ≤ ht V := by
  have ⟨ε0, ε1⟩ := And.intro h.error_pos h.small
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have ha : w - ε ^ 2 - ε ^ 3 ∈ Ico (0 : ℝ) w := ⟨by linarith [pow_le_pow_left₀ ε0.le ε1 2, pow_le_pow_left₀ ε0.le ε1 3], by linarith [pow_pos ε0 2, pow_pos ε0 3]⟩
  have k : ∀ η > 0, ((1 - 2 * ε) * w - η) * Real.exp ξ * (1 - rk V) - η ≤ ht V := fun η p => by
    obtain ⟨ϑ, o, m, low, k⟩ := C.exists_band_profile_vanishes (-ξ) n p
    obtain ⟨bQ, hQ, z⟩ := k _ ha
    have e := (C.K_add (w := w) (o.smul ha.1) (h.isOpen g) (fun z p q => by linarith [low z (pos_of_mul_pos_right p ha.1), (h.pos_mem q).1])
      (by rw [Rules.mass_smul, m]; linarith [h.mass_le g, h.mass_le_sq, pow_pos ε0 3])).2
    replace e := top_unique (e.ge.trans (sup_le_sup_left l _))
    have := ((z ι α ξ ε g h (by simp)).mono le_rfl (d' := ((1 - 2 * ε) * w - η) * Real.exp ξ) (by
      gcongr ?_ * _; nlinarith [pow_pos ε0 4])).liouville .zero (disjoint_empty _) b l
    simp only [exc, e, rk_top, Nat.card_unique, Nat.cast_one, integral_zero, lenMod, lenTo_zero, ht_top] at this
    linarith [ht_nonneg (Bdl.inf bQ b)]
  simpa [mul_assoc] using le_of_tendsto (x := 𝓝[>] 0) (ContinuousAt.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall k)

theorem jets : Jets (fun g => C.K w (α g)) (w * Real.exp ξ) ((∑ g, mass (α g)) / w) (3 * ε) := by
  have ⟨ε0, ε1, μ⟩ := And.intro h.error_pos (And.intro h.small h.mass_pos)
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have m := h.mass_lt n
  have e : w * Real.exp ξ * ((∑ g, mass (α g)) / w) = Real.exp ξ * ∑ g, mass (α g) := by field_simp
  refine ⟨h.bundle_kernel_jets m, by positivity, by positivity, by simp only [h.one_sub_rank_eq_mass_div m, Finset.sum_div], (div_le_self μ.le hw).trans (by nlinarith [h.mass_le_sq]),
    by linarith, fun b l => le_trans ?_ (C.slopes_K (w := w) (h.isOpen_sum .univ) (by rwa [h.mass_sum]) b (by simpa [h.K_sum m])), ?_,
    fun g V b l => le_trans (by have := sub_nonneg.2 (rk_le_one V); gcongr; norm_num) (h.le_slopes n b l)⟩
  · rw [e, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun g _ => (h.comass_mem g).1).trans ?_) (rk_nonneg _)
    simp only [comass, Finset.sum_apply, Finset.mul_sum]
    exact (integral_finsetSum _ fun g _ => (h.isOpen g).profile.integrable_mul Z.continuous_exp).ge
  · have x : Real.exp ε ≤ 1 + 2 * ε := (Real.exp_bound_div_one_sub_of_interval ε0.le (by linarith)).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
    grw [mul_assoc, e, h.sum_ht_le m, div_le_self (by positivity) hw, h.energy_le, Finset.sum_le_sum fun g _ => (h.comass_mem g).2, ← Finset.mul_sum,
      Real.exp_add, x]
    linarith

end IsLocalizedTestProfile
end Curve
end GaussianFoundations.Motives
