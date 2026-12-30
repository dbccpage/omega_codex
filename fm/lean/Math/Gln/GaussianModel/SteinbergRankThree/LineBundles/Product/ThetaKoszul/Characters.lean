import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.WeightLimits
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.HalfSpacesTori

noncomputable section
namespace SteinbergRankThree.Bundles
open Maass Half Lam Filter MeasureTheory Torus
open scoped NNReal Pointwise

@[simp] theorem Period.int_pow (a : Period) (n : ℕ) : (a ^ n).int = n * a.int := by induction n <;> simp [pow_succ, add_mul, *]

variable [Datum]

theorem Torus.sq_le_parabola (v : ℝ) : v ^ 2 ≤ parabola v := by
  unfold parabola chord; nlinarith [Int.floor_le v, Int.lt_floor_add_one v]

theorem Torus.parabola_le (v : ℝ) : parabola v ≤ v ^ 2 + 1 / 4 := by unfold parabola chord; nlinarith [sq_nonneg (v - ⌊v⌋ - 1 / 2)]

@[simp] theorem Torus.logNorm_coe (y : Clˣ) : lg y = -val y := by simp [lg, val]

namespace Character

variable [TatePeriod] {σ : Scale} {P Γ H A B : Type} [Leaf P] [Group Γ] [MulAction Γ P] (u u' : Character P Γ) {t v w : ℝ} (z : P) (γ : Γ)

instance instOne : One (Character P Γ) := ⟨⟨fun _ => 1, 1, isFn_units.2 (by simp [isFn_one]), by simp⟩⟩

instance instMul : Mul (Character P Γ) := ⟨fun a b => ⟨fun z => a z * b z, a.hom * b.hom,
  have ⟨h, h'⟩ := isFn_units.1 a.isFn
  have ⟨k, k'⟩ := isFn_units.1 b.isFn
  isFn_units.2 ⟨h.mul k, by simpa using k'.mul h'⟩, fun _ _ => by simp [a.smul, b.smul, smul_def, zpow_add, mul_mul_mul_comm]⟩⟩

instance instInv : Inv (Character P Γ) := ⟨fun a => ⟨fun z => (a z)⁻¹, a.hom⁻¹, isFn_units.2 (by simpa using (isFn_units.1 a.isFn).symm),
  fun _ _ => by simp [a.smul, smul_def, mul_comm]⟩⟩

@[simp] theorem one_apply : (1 : Character P Γ) z = 1 := rfl
@[simp] theorem mul_apply : (u * u') z = u z * u' z := rfl
@[simp] theorem inv_apply : u⁻¹ z = (u z)⁻¹ := rfl
@[simp] theorem hom_one : (1 : Character P Γ).hom = 1 := rfl
@[simp] theorem hom_mul : (u * u').hom = u.hom * u'.hom := rfl
@[simp] theorem hom_inv : u⁻¹.hom = u.hom⁻¹ := rfl

instance : CommGroup (Character P Γ) where
  mul_assoc _ _ _ := by ext : 2 <;> simp [mul_assoc]
  mul_comm _ _ := by ext : 2 <;> simp [mul_comm]
  one_mul _ := by ext : 2 <;> simp
  mul_one _ := by ext : 2 <;> simp
  inv_mul_cancel _ := by ext : 2 <;> simp

@[simp] theorem pow_apply (n : ℕ) : (u ^ n) z = u z ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem hom_pow (n : ℕ) : (u ^ n).hom γ = u.hom γ ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem div_apply : (u / u') z = u z / u' z := by simp [div_eq_mul_inv]
@[simp] theorem zpow_apply (n : ℤ) : (u ^ n) z = u z ^ n := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

@[simps] def y [Fintype A] [Fintype B] (b : B) : Character (Pt A B) (ProductGroup A B) := ⟨(·.y b), ⟨⟨(·.y b), rfl⟩, fun _ _ => rfl⟩, Pt.isFn_y b, fun _ _ => rfl⟩

theorem cocycle_apply (t) (i : σ) :
    u.cocycle t γ i z = ((tatePeriodUnit ^ (u.hom γ).int ^ 2 * u z ^ (-(2 * (u.hom γ).int))) ^ expo t i : Clˣ) := by rw [Units.val_pow_eq_pow_val]; rfl

@[simp] theorem cocycle_zero : u.cocycle (σ := σ) 0 = 1 := by ext; simp [cocycle_apply]
@[simp] theorem weight_zero : u.weight (σ := σ) (H := H) 0 = 1 := by ext : 3; simp [weight]

theorem cocycle_add (a : 0 ≤ v) (b : 0 ≤ w) : (u.cocycle (σ := σ) (v + w)).Same (u.cocycle v * u.cocycle w) :=
  fun _ => (scaledExponent_add a b).mono fun _ e => by ext; simp only [Cocycle.mul_apply, cocycle_apply, e, pow_add, Units.val_mul]

theorem weight_add (a : 0 ≤ v) (b : 0 ≤ w) : Akin (u.weight (σ := σ) (H := H) (v + w)) (u.weight v * u.weight w) :=
  .of_eq <| (scaledExponent_add a b).mono fun _ e => by simp [weight, e, add_mul, NNReal.rpow_add ell_ne]

theorem cocycle_nat_mul (n : ℕ) (t) : (u.cocycle (σ := σ) (n * t)).Same (u.cocycle t ^ n) :=
  fun _ => (eventually_exponent_nat_mul n t).mono fun _ e => by ext; simp only [Cocycle.pow_apply, cocycle_apply, e, pow_mul', Units.val_pow_eq_pow_val]

theorem weight_nat_mul (n : ℕ) (t) : Akin (u.weight (σ := σ) (H := H) (n * t)) (u.weight t ^ n) :=
  .of_eq <| (eventually_exponent_nat_mul n t).mono fun _ e _ _ => by simp only [Pi.pow_apply, weight, e, ← NNReal.rpow_mul_natCast]; push_cast; ring_nf

theorem cocycle_pow (n : ℕ) (t) : (u.cocycle (σ := σ) ((n ^ 2 : ℕ) * t)).Same ((u ^ n).cocycle t) :=
  fun _ => (eventually_exponent_nat_mul (n ^ 2) t).mono fun _ e => funext fun z => by
    simp only [cocycle_apply, e, pow_apply, hom_pow, Period.int_pow]
    refine congrArg Units.val (Additive.ofMul.injective ?_)
    simp only [ofMul_mul, ofMul_zpow, ofMul_pow]; module

theorem weight_pow (n : ℕ) (t) : Akin (u.weight (σ := σ) (H := H) ((n ^ 2 : ℕ) * t)) ((u ^ n).weight t) :=
  .of_eq <| (eventually_exponent_nat_mul (n ^ 2) t).mono fun _ e _ _ => by simp only [weight, e, pow_apply, val_pow]; push_cast; ring_nf

theorem close (h : 0 < t) : Close t (u.weight (σ := σ) (H := H) t) fun i _ z => Torus.theta (u z) ^ expo t i := by
  simp only [theta, ← NNReal.rpow_mul_natCast]
  refine .of_log ((eventually_exponent_lt_mul (s := t) (t := 2 * t) (by linarith) (by linarith)).mono fun i l _ z => abs_le.2 ?_)
  have := Nat.cast_nonneg (α := ℝ) (expo t i)
  constructor <;> nlinarith [sq_le_parabola (val (u z)), parabola_le (val (u z))]

theorem exists_val_le (R) : ∃ C : ℕ, ∀ z ∈ region P R, |val (u z)| ≤ C := (u.isFn.exists_mapsTo R).imp fun _ h _ m => Torus.mem_region.1 (h m)

theorem isUnitFn (a b : ℤ) : IsUnitFn fun z => (tatePeriodUnit ^ a * u z ^ b : Clˣ).1 :=
  have h := isFn_units.1 ((isFn_monomial a b).comp u.isFn)
  ⟨h.1, h.2, fun _ => Units.ne_zero _⟩

theorem eventually_far (R) (T : ℝ) : ∀ᶠ a : ℤ in cofinite, ∀ z ∈ region P R, T ≤ (val (u z) - a) ^ 2 := by
  obtain ⟨C, l⟩ := u.exists_val_le R
  filter_upwards [(tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).eventually_ge_atTop (C + |T| + 1)] with a h z m
  have : |T| + 1 ≤ |val (u z) - a| := by
    change _ ≤ |(a : ℝ)| at h
    linarith [abs_sub_abs_le_abs_sub (a : ℝ) (val (u z)), abs_sub_comm (a : ℝ) (val (u z)), l z m]
  nlinarith [sq_abs (val (u z) - a), le_abs_self T, abs_nonneg T]

theorem peak_add (a : ℤ) : (peak ((u.hom γ).int + a) (u z)).1 = Torus.polarisation.factor (u.hom γ) (u z) * peak a (u (γ⁻¹ • z)) := by
  simp only [Torus.polarisation, ← Units.val_mul, Units.val_inj]
  apply Additive.ofMul.injective
  simp only [Torus.peak, u.smul, smul_def, map_inv, Period.int_inv, ofMul_mul, ofMul_zpow]; module

variable [TopologicalSpace H] [MeasureSpace H]

theorem isMetric (t) : IsMetric (u.weight (σ := σ) (H := H) t) := by
  have : IsMetric fun (_ : σ) (_ : H) z => (ℓ : ℝ≥0) ^ (val (u z) ^ 2) :=
    IsWeight.isMetric (.of_bounded fun R => (u.exists_val_le R).elim fun C l => ⟨_, fun z m => rpow_le_iff.2 (sq_le_sq' (abs_le.1 (l z m)).1 (abs_le.1 (l z m)).2)⟩)
      fun _ _ => ⟨1, one_pos, fun _ _ _ => NNReal.one_le_rpow one_lt'.le (sq_nonneg _)⟩
  unfold weight
  simpa only [← NNReal.rpow_mul_natCast, mul_comm] using this.power (.expo t)

variable [MulAction Γ H]

theorem isFair_character (t) : IsNefApproximable (u.cocycle (σ := σ) t) (u.weight (H := H) t) := by
  obtain l | l := le_or_gt t 0
  · convert IsNefApproximable.one (σ := σ) (P := P) (Γ := Γ) (H := H) <;> ext <;> simp [cocycle_apply, weight, exponent_eq_zero_of_nonpos l]
  refine .of_close fun δ p => ?_
  obtain ⟨n, k, o⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_pow_atTop two_ne_zero)).eventually_le_const (half_pos p)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨s, q, k, rfl⟩ : ∃ s > 0, s ≤ δ / 2 ∧ t = (n ^ 2 : ℕ) * s := ⟨t / (n ^ 2 : ℕ), by positivity, k, by field_simp⟩
  refine ⟨_, .congr (IsNef.isNefApproximable_of_isNef ?_ fun γ => ?_) (u.cocycle_pow n s).symm (.refl _), ((u.weight_pow n s _ (half_pos p)).trans ((u ^ n).close q)).mono (by linarith)⟩
  · exact ((ample.nef ⊥).comp (u ^ n).isFn).isNef.power (.expo s)
  · exact (Torus.polarisation.keeps_weight (H := Unit) s).comap (H' := H) (u ^ n).isFn (u ^ n).smul (v := fun _ => ()) (fun _ _ => rfl) γ

variable (H)

def line : Line P Γ H where
  factor γ z := Torus.polarisation.factor (u.hom γ) (u z)
  log _ z := parabola (val (u z))
  unit _ := u.isUnitFn _ _
  mul := by simp [Polarisation.mul, u.smul]
  keeps γ _ z := by
    simp only [Torus.polarisation, logNorm_coe, u.smul, val_smul, parabola_add, val_mul, val_zpow, val_nome_eq_one, map_inv, Period.int_inv]; push_cast; ring
  step _ := .const _
  trop _ := by simpa [theta, Real.logb_rpow (one_pos.trans one_lt) one_lt.ne'] using ample.isTrop.comp u.isFn

@[reducible] def sect (h : ∀ γ, 4 ∣ (u.hom γ).int) (c : ℤ) : Sect P Γ H where
  line := u.line H
  α := ℤ
  Z _ := .univ
  θ a z := peak (4 * a + c) (u z)
  measurable _ := .univ
  unit _ := u.isUnitFn _ _
  le _ z := ell_rpow_strictMono.le_iff_le.1 ((rpow_logNorm (Units.ne_zero _)).trans_le ((isPeak _).le (u z)))
  permutes γ := (h γ).elim fun k e => ⟨.addLeft k, fun a => ⟨by simp, fun z => by simpa [e, mul_add, add_assoc, line] using u.peak_add z γ (4 * a + c)⟩⟩
  small R T _ _ := by
    have i : Function.Injective fun a : ℤ => 4 * a + c := fun _ _ => by simp
    obtain ⟨C, b⟩ := u.exists_val_le R
    refine (eventually_cofinite.1 (i.tendsto_cofinite.eventually (u.eventually_far R (2 * (C ^ 2 - T) + 2)))).subset fun a ⟨_, z, m, l⟩ k => ?_
    have b := abs_le.1 (b z m)
    have k := k z m
    generalize 4 * a + c = a at k l
    simp only [logNorm_coe, Torus.peak, val_mul, val_zpow, val_nome_eq_one] at l; push_cast at l
    nlinarith [sq_le_sq' b.1 b.2, sq_nonneg (val (u z) - a - 1)]
  apart {a b _ z} _ _ k l := by
    have f (a : ℤ) (l : parabola (val (u z)) - 1 < lg (peak a (u z))) : a - 1 < val (u z) ∧ val (u z) < a + 2 := by
      simp only [logNorm_coe, Torus.peak, val_mul, val_zpow, val_nome_eq_one] at l; push_cast at l
      constructor <;> nlinarith [sq_le_parabola (val (u z)), sq_nonneg (val (u z) - a + 1), sq_nonneg (val (u z) - a - 2)]
    have k := f _ k
    have l := f _ l
    push_cast at k l
    have : a < b + 1 ∧ b < a + 1 := by rify; constructor <;> linarith
    omega

@[reducible] def sectionSystem (h : ∀ γ, 4 ∣ (u.hom γ).int) : BasePointFreeSections P Γ H where
  line := u.line H
  m := 4
  sect c := u.sect H h c.1
  line_sect _ := rfl
  cover x := ⟨⟨(⌊val (u x.2)⌋ % 4).toNat, by omega⟩, (Sect.mem_supp _).2 ⟨⌊val (u x.2)⌋ / 4, trivial, (nnnorm_peak _ _).trans <|
    congrArg (fun a => (ℓ : ℝ≥0) ^ chord a (val (u x.2))) (by dsimp only; omega : _ = ⌊val (u x.2)⌋)⟩⟩

end Character
end SteinbergRankThree.Bundles
