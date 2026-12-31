import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.WeightedNorms
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.JacquetTwoBlocks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {e : E} {F : GA (a + b) E → ℂ} {T : Finset (Place E)}

def away (p : Place E) : GA n E →* GA n E := .mk' (fun g => g * (matrixAt p (comp p g))⁻¹) fun g h =>
  GA.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w p <;> simp [*, mul_assoc]

@[simp] theorem comp_away (g : GA n E) : comp p (away p g) = 1 := by simp [away]

@[simp] theorem away_matrixAt (x : GL (Fin n) (Loc p)) : away p (matrixAt p x) = 1 := by simp [away]

theorem away_mul (p) (g : GA n E) : away p g * matrixAt p (comp p g) = g := by simp [away]

structure Basic (p : Place E) (F : GA n E → ℂ) : Prop where
  unramified : IsUnramified p F
  mem (g) : F g ≠ 0 → ∃ y, upper y * comp p g ∈ maximalCompact n p

theorem Basic.exists_factor {F : GA n E → ℂ} (k : Basic p F) (s : IsSeed e F) (ne : F ≠ 0) : ∃ W, IsWhittaker (localAdditiveCharacter₂ e p) W ∧ W 1 = 1 ∧
    (∀ g, W g ≠ 0 → ∃ y, upper y * g ∈ maximalCompact n p) ∧ ∀ g, F g = W (comp p g) * F (away p g) := by
  have left (g y x) : F (away p g * matrixAt p (upper y * x)) = localAdditiveCharacter₂ e p (simple y) * F (away p g * matrixAt p x) := by
    rw [map_mul, (commute_matrixAt (comp_away g) _).left_comm, upper_at, s.left, waveAt_apply, simple, simple, map_sum (adeleAt p)]
  have key (g h x) : F (away p g * matrixAt p x) * F (away p h) = F (away p h * matrixAt p x) * F (away p g) := by
    by_cases! m : ∃ y, upper y * x ∈ maximalCompact n p
    · obtain ⟨y, m⟩ := m
      rw [← k.1 _ m (away p g), ← k.1 _ m (away p h), left, left]; ring
    · have {g} : F (away p g * matrixAt p x) = 0 := by_contra fun h => by simpa [m] using k.2 _ h
      simp [this]
  obtain ⟨h, ne⟩ := Function.ne_iff.1 ne
  replace ne : F (away p h) ≠ 0 := by
    obtain ⟨y, m⟩ := k.2 h ne
    rw [← k.1 _ m, left, away_mul]
    exact mul_ne_zero (AddChar.val_isUnit ..).ne_zero ne
  refine ⟨fun x => F (away p h * matrixAt p x) / F (away p h), ⟨fun y x => by rw [left, mul_div_assoc], fun x m y => congr($(spherical_iff.1 k.1 _ x m y) / _)⟩,
    by simpa, fun x m => by simpa using k.2 _ (div_ne_zero_iff.1 m).1, fun g => ?_⟩
  rw [div_mul_eq_mul_div, key, away_mul, mul_div_cancel_right₀ _ ne]

def times (χ : Adele E → ℂ) (F : GA (a + b) E → ℂ) (g : GA (a + b) E) : ℂ := χ (minor g) * F g

theorem res_times (χ) (m : Levi a b E) : res (along (times χ F)) m = χ m.1.1.det * res (along F) m := by
  simp [res, along, times, integral_const_mul, mul_left_comm]

theorem seed_times {χ : Adele E → ℂ} (s : IsSeed e F) (m : Measurable χ) (l : ∀ x, ‖χ x‖ ≤ 1) : IsSeed e (times χ F) :=
  seed_mul s (m.comp continuous_minor.measurable) (by simp) fun _ _ => l _

theorem ev_minor (g : GA (a + b) E) : ev p (minor g) = minor (comp p g) := map_minor ..

theorem Basic.times (k : Basic p F) {χ : Adele E → ℂ} (h : ∀ x y, (∀ w ≠ p, ev w x = ev w y) → χ x = χ y) : Basic p (times χ F) :=
  ⟨fun x m g => congr($(h _ _ fun w ne => by simp [ev_minor, ne]) * $(k.1 x m g)), fun g ne => k.2 g (right_ne_zero_of_mul ne)⟩

def units (T : Finset (Place E)) (x : Adele E) : ℂ := if ∀ p ∈ T, ‖ev p x‖ = 1 then 1 else 0

theorem seed_units (s : IsSeed e F) (T) : IsSeed e (times (units T) F) :=
  seed_times s (.ite (by simp only [Set.ofPred_forall]; exact T.measurableSet_biInter fun _ _ => (isClosed_eq (by fun_prop) continuous_const).measurableSet)
    measurable_const measurable_const) fun x => by unfold units; split_ifs <;> simp

theorem Basic.units (k : Basic p F) (m : p ∉ T) : Basic p (Constant.times (units T) F) := k.times fun x y h => 
  if_congr (forall₂_congr fun w k => by rw [h w (ne_of_mem_of_not_mem k m)]) rfl rfl

theorem isDouble_units (s : IsSeed e F) (u : IsUnramified p F) : IsDouble p e (res (along (times (units {p}) F))) := by
  refine isDouble_along (seed_units s _) fun k m k' m' g => ?_
  rw [times, u _ (levi_mem m m')]
  simp [times, units, ev_minor, norm_det m]

theorem exists_slice {W} (h : ∀ g, F g = W (comp p g) * F (away p g)) (g g') :
    ∃ z, ∀ x y, res (along F) (away p g * matrixAt p x, away p g' * matrixAt p y) = z * jacquet W x y := by
  obtain ⟨z, k⟩ := exists_factor (v := p) (G := fun x => F (away p (weyl a b _ * radical x * levi (away p g, away p g')))) fun x y => by
    rw [← Pi.add_def, radical_add, ← radical_at]; simp only [map_mul, away_matrixAt, one_mul]
  refine ⟨(-rho (away p g, away p g')).exp * z, fun x y => ?_⟩
  rw [← Prod.mk_mul_mk, ← leviAt_apply (x, y), res, rho_mul, neg_add, Real.exp_add, rho_at, jacquet, mul_mul_mul_comm, mul_comm z, ← k, Complex.ofReal_mul, along]
  congr! 3 with t
  rw [h, map_mul levi, levi_at]
  simp [comp_levi, comp_radical, ← Prod.one_eq_mk, show comp p (weyl a b _) = _ from map_weyl _]

variable (a b E) in
theorem one_prime (pa : 0 < a) (pb : 0 < b) : ∃ C ≥ (0 : ℝ), ∀ (p : Place E) (e : E) (F : GA (a + b) E → ℂ) (s X : ℝ), Tempered a p → Tempered b p → e ≠ 0 →
    SelfDual (localAdditiveCharacter₂ e p) → IsSeed e F → Basic p F → 0 ≤ s →
    mass s X (term F - term (times (units {p}) F)) ≤ .ofReal (C * ((pnorm p : ℝ) ^ (1 + s))⁻¹) * mass s X (term (times (units {p}) F)) := by
  obtain ⟨C, H⟩ := exists_jacquet E pa pb
  refine ⟨|C|, abs_nonneg _, fun p e F s X t t' ne dual seed k pos => ?_⟩
  obtain rfl | z := eq_or_ne F 0
  · simp [show times (units {p}) (0 : GA (a + b) E → ℂ) = 0 from funext fun _ => mul_zero _, mass]
  obtain ⟨W, w, one, supp, fac⟩ := k.exists_factor seed z
  obtain ⟨ι, _, c, h, h', m, m', le, small, eq⟩ := H p _ W dual w one supp
  have D := isDouble_units seed k.1
  rw [term, term, res_const seed ne, res_const (seed_units seed _) ne]
  set Φ := res (along (times (units {p}) F))
  have pt (g) : res (along F) g = Φ g + ∑ i, c i * hecke₂ p (h i) (h' i) (m i) (m' i) Φ g := by
    obtain ⟨g, g'⟩ := g
    obtain ⟨z, q⟩ := exists_slice fac g g'
    have {x y} : Φ (away p g * matrixAt p x, away p g' * matrixAt p y) = z * jacquetZero W x y := by
      simp only [Φ, res_times, units, Finset.mem_singleton, forall_eq, ev_det]
      simp [q, jacquetZero]
    rw [← away_mul p g, ← away_mul p g', q, this, eq, mul_add, Finset.mul_sum]
    have lin {n} (h : Hecke n) (m) (f : GL _ (Loc p) → ℂ) : atOne (LocalIntegers₂ p) h m (fun x => z * f x) = z * atOne (LocalIntegers₂ p) h m f := (atOne _ h m).map_smul z f
    simp only [hecke₂, hecke, mul_assoc, ← map_mul, this, lin, mul_left_comm z]
  have : double (res (along F)) - double Φ = ∑ i, c i • hecke₂ p (h i) (h' i) (m i) (m' i) (double Φ) := by
    have sum (g) : HasSum (fun c => Φ (rep c * g)) (double Φ g) :=
      (Summable.of_enorm (ne_top_of_le_ne_top ENNReal.coe_ne_top (D.bounded.choose_spec.2 g))).hasSum
    refine sub_eq_of_eq_add' (funext fun g => HasSum.tsum_eq ?_)
    simp only [pt, Pi.add_apply, Finset.sum_apply]
    refine (sum g).add (hasSum_sum fun i _ => .mul_left _ ?_)
    obtain ⟨_, _, q⟩ := exists_sum₂ p (h i) (h' i) (m i) (m' i)
    simp only [q, mul_assoc]
    exact hasSum_sum fun _ _ => (sum _).mul_left _
  have q : (0 : ℝ) < pnorm p := one_pos.trans (one_lt_pnorm' p)
  have each (i) : mass s X (hecke₂ p (h i) (h' i) (m i) (m' i) (double Φ)) ≤ .ofReal (s * -Real.log (pnorm p)).exp * mass s X (double Φ) := by
    obtain ⟨d, d', l, l', lt⟩ := small i
    have : (d + 1 : ℝ) ≤ a * m i := mod_cast lt
    exact D.isGeneric.mass_le t t' ne l l' pos (by nlinarith [gap_pos (p := p), log_le_gap (p := p)]) (by simpa using Real.log_natCast_nonneg _)
  grw [this, mass_sum]
  simp only [mass_smul, ← ofReal_norm]
  grw [each, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (by simp), le, ← mul_assoc, ← ENNReal.ofReal_mul' (by positivity)]
  rw [Real.rpow_add q, Real.rpow_one, mul_inv, ← mul_assoc, Real.rpow_def_of_pos q, mul_neg, Real.exp_neg, mul_comm s, div_eq_mul_inv]
  gcongr; exact le_abs_self C

end RamanujanBound.Change.Constant
