import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField Filter MeasureTheory Real
open scoped Pointwise ENNReal

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {X Y : ℝ} {g h : G k r}

theorem heightLE_mono (le : X ≤ Y) : heightLE k r X ⊆ heightLE k r Y := fun _ ⟨M, p, l, H⟩ =>
  ⟨M, p, l.trans le, fun i j => ⟨(H i j).1, (H i j).2.1, (H i j).2.2.1.trans le, (H i j).2.2.2.trans le⟩⟩

theorem inv_mem_heightLE (hg : g ∈ heightLE k r X) : g⁻¹ ∈ heightLE k r X := by
  obtain ⟨M, p, l, H⟩ := hg
  exact ⟨M, p, l, fun i j => ⟨(H i j).2.1, (H i j).1, (H i j).2.2.2, (H i j).2.2.1⟩⟩

theorem invTranspose_mem_heightLE (hg : g ∈ heightLE k r X) : invTranspose₃ g ∈ heightLE k r X := by
  obtain ⟨M, p, l, H⟩ := inv_mem_heightLE hg
  exact ⟨M, p, l, fun i j => by rw [invTranspose_eq, ← transp_inv]; simpa only [transp_apply] using H j i⟩

theorem norm_mul_apply_le {a b : Matrix (Fin r) (Fin r) (Adele k)} (ha : ∀ i j, ‖(a i j).1‖ ≤ X)
    (hb : ∀ i j, ‖(b i j).1‖ ≤ Y) (i j) : ‖((a * b) i j).1‖ ≤ r * (X * Y) := by
  rw [Matrix.mul_apply, Prod.fst_sum]
  exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (ha i l) (hb l j)).trans (by simp)

theorem mul_mem_heightLE (hr : 1 ≤ r) (hg : g ∈ heightLE k r X) (hh : h ∈ heightLE k r X) :
    g * h ∈ heightLE k r (r * (X * X)) := by
  obtain ⟨M, p, l, H⟩ := hg
  obtain ⟨M', p', l', H'⟩ := hh
  have int {a b : Matrix (Fin r) (Fin r) (Adele k)} {M M' : ℕ} (ha : ∀ i j, IsInt ((M : Adele k) * a i j))
      (hb : ∀ i j, IsInt ((M' : Adele k) * b i j)) (i j) : IsInt (((M * M' : ℕ) : Adele k) * (a * b) i j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact IsInt.sum fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (ha i l).mul (hb l j)
  have X0 : 0 ≤ X := le_trans (by positivity) l
  refine ⟨M * M', by positivity, ?_, fun i j => ⟨int (fun i j => (H i j).1) (fun i j => (H' i j).1) i j,
    mul_comm M M' ▸ int (fun i j => (H' i j).2.1) (fun i j => (H i j).2.1) i j,
    norm_mul_apply_le (fun i j => (H i j).2.2.1) (fun i j => (H' i j).2.2.1) i j,
    norm_mul_apply_le (fun i j => (H' i j).2.2.2) (fun i j => (H i j).2.2.2) i j⟩⟩
  exact le_trans (by push_cast; gcongr) (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))

variable (k r) in
def low (X : ℝ) : Set (G k r) := {g | ∃ γ ∈ global k r, γ * g ∈ heightLE k r X}

theorem low_mono (le : X ≤ Y) : low k r X ⊆ low k r Y := fun _ ⟨γ, h, H⟩ => ⟨γ, h, heightLE_mono le H⟩

theorem invTranspose_mem_global (h : g ∈ global k r) : invTranspose₃ g ∈ global k r := invTranspose_eq g ▸ transp_mem_global (inv_mem h)

theorem invTranspose_mem_low : g ∈ low k r X → invTranspose₃ g ∈ low k r X := fun ⟨γ, h, H⟩ =>
  ⟨invTranspose₃ γ, invTranspose_mem_global h, map_mul invTranspose₃ γ g ▸ invTranspose_mem_heightLE H⟩

def Near (q : ℕ) (δ : ℝ) (a : G k r) : Prop := ∀ i j, IsMul q ((a.1 - 1) i j) ∧ ‖((a.1 - 1) i j).1‖ ≤ δ

theorem Near.isInt {q δ} (H : Near q δ g) (i j) : IsInt (g i j) := by
  simpa using (H i j).1.isInt.add (y := (1 : Matrix _ _ _) i j) (by rw [Matrix.one_apply]; split_ifs <;> simp)

theorem Near.apply_mul {q δ} (H : Near q δ g) (H' : Near q δ g⁻¹) {φ : G k r → ℂ} (hφ : Fixed (PrincipalCongruenceAdelic k r q) φ) (h) :
    φ (h * g) = φ (h * atInfinity (infPart g)) := by
  have ag (v : Place k) : Agree (part {none}ᶜ g) g (some v) := agree_part (by simp) g
  conv_lhs => rw [← part_mul_part_compl {none} g, ← mul_assoc, part_none]
  refine hφ _ ⟨mem_At_finite_iff.1 (part_mem_At _ _), fun v => (forall_hasOrder_iff.2 ⟨H.isInt, H'.isInt⟩ v).of_agree (ag v),
    fun i j v => le_of_eq_of_le (congrArg _ ?_) ((H i j).1 v)⟩ _
  exact congrArg (· - ((1 : Matrix _ _ (Adele k)) i j).2 v) (ag v i j)

variable [IsImaginaryQuadratic k]

theorem isClosed_low (X : ℝ) : IsClosed (low k r X) := by
  convert isClosed_global.mul_right_of_isCompact (isCompact_heightLE k r X)
  ext g
  exact ⟨fun ⟨γ, h, H⟩ => ⟨γ⁻¹, inv_mem h, _, H, by simp⟩, fun ⟨γ, h, x, H, e⟩ => ⟨γ⁻¹, inv_mem h, by simpa [← e]⟩⟩

theorem exists_label {q : ℕ} (hq : q ≠ 0) {x : Adele k} (hx : IsInt x) {z : ℂ} {B : ℕ} (hB : q ≤ B) (hz : ‖z‖ ≤ B) :
    ∃ l : Fin 4 → ℤ, (∀ i, l i ∈ Finset.Icc (-B : ℤ) B) ∧ IsMul (k := k) q (x - (l 0 + l 1 * principal k (intGen k))) ∧
      ‖z - ⟨l 2, l 3⟩‖ ≤ 2 := by
  obtain ⟨a, ha⟩ := hx.exists_sub_isMul hq
  obtain ⟨m, n, rfl⟩ := exists_int_coords a
  have md (m : ℤ) : m % q ∈ Finset.Icc (-B : ℤ) B := by
    have := Int.emod_nonneg m (b := q) (by omega)
    have := Int.emod_lt_of_pos m (b := q) (by omega)
    rw [Finset.mem_Icc]; omega
  have fl {t : ℝ} (h : |t| ≤ B) : ⌊t⌋ ∈ Finset.Icc (-B : ℤ) B :=
    Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using (abs_le.1 h).1), by simpa using Int.floor_mono (abs_le.1 h).2⟩
  refine ⟨![m % q, n % q, ⌊z.re⌋, ⌊z.im⌋], fun i => ?_, ?_, ?_⟩
  · fin_cases i
    exacts [md m, md n, fl (z.abs_re_le_norm.trans hz), fl (z.abs_im_le_norm.trans hz)]
  · convert ha.add ((isMul_self q).mul_right ((isInt_intCast (m / q)).add
      ((isInt_intCast (n / q)).mul (isInt_principal_iff.2 ⟨intGen k, rfl⟩)))) using 1
    simp [Int.emod_def]; ring
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [Int.abs_fract]
    linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]

variable (k r) in
theorem exists_cover : ∃ C : ℕ, ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, q ≠ 0 → q ≤ X → ∃ s : Finset (G k r), s.card ≤ X ^ C ∧
    ∀ g ∈ heightLE k r X, ∃ x ∈ s, Near q X⁻¹ (g * x⁻¹) ∧ Near q X⁻¹ (x * g⁻¹) := by
  classical
  refine ⟨1 + 5 * 4 * r * r, ?_⟩
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (4 * r : ℝ)] with X h5 hr q hq le
  have X0 : 0 < X := by linarith
  have X1 : 1 ≤ X := by linarith
  let R (g : G k r) (b : ℕ × (Fin r → Fin r → Fin 4 → ℤ)) := b.1 ≠ 0 ∧ ∀ i j, IsInt ((b.1 : Adele k) * (g⁻¹ : G k r) i j) ∧
    ‖((g⁻¹ : G k r) i j).1‖ ≤ X ∧ IsMul (k := k) (b.1 * b.1 * q) (b.1 * g i j - (b.2 i j 0 + b.2 i j 1 * principal k (intGen k))) ∧
    ‖(X ^ 3 : ℝ) * (g i j).1 - ⟨b.2 i j 2, b.2 i j 3⟩‖ ≤ 2
  have near {g x b} (hg : R g b) (hx : R x b) : Near q X⁻¹ (g * x⁻¹) := by
    intro i j
    rw [show (g * x⁻¹).1 - 1 = (g.1 - x.1) * x⁻¹.1 by rw [sub_mul, Units.mul_inv, Units.val_mul]]
    constructor
    · refine IsMul.sum fun l _ => ?_
      obtain ⟨y, hy, e⟩ := (isMul_iff_exists (by simp [hg.1, hq])).1
        (((hg.2 i l).2.2.1.sub (hx.2 i l).2.2.1).mul_right (hx.2 l j).1)
      have u : IsUnit (b.1 : Adele k) := by
        simpa only [map_natCast] using (IsUnit.mk0 (b.1 : k) (by simpa using hg.1)).map (principal k)
      refine (isMul_iff_exists hq).2 ⟨y, hy, (u.mul u).mul_left_cancel ?_⟩
      simp only [Nat.cast_mul, Matrix.sub_apply] at e ⊢
      linear_combination e
    · refine (norm_mul_apply_le (X := 4 / X ^ 3) (fun i j => ?_) (fun i j => (hx.2 i j).2.1) i j).trans ?_
      · have := norm_sub_le_of_le (hg.2 i j).2.2.2 (hx.2 i j).2.2.2
        rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)] at this
        rw [le_div_iff₀' (by positivity)]
        exact this.trans (by norm_num)
      · field_simp; linarith
  let B := ⌈X ^ 4⌉₊
  let t := Finset.Icc 1 ⌊X⌋₊ ×ˢ Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin r =>
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-B : ℤ) B
  refine ⟨t.image fun b => Classical.epsilon (R · b), le_trans (Nat.cast_le.2 Finset.card_image_le) ?_, ?_⟩
  · have c : (Finset.Icc (-B : ℤ) B).card = 2 * B + 1 := by rw [Int.card_Icc]; omega
    simp only [t, Finset.card_product, Fintype.card_piFinset_const, c, Nat.card_Icc, Nat.add_sub_cancel, pow_add, pow_mul, pow_one]
    push_cast
    gcongr
    · exact Nat.floor_le X0.le
    · have := Nat.ceil_lt_add_one (pow_pos X0 4).le
      have := one_le_pow₀ X1 (n := 4)
      rw [pow_succ]; nlinarith
  · rintro g ⟨M, p, l, H⟩
    choose L hL using fun i j => exists_label (q := M * M * q) (by simp [p.ne', hq]) (H i j).1 (z := (X ^ 3 : ℝ) * (g i j).1) (B := B)
      (by
        refine Nat.cast_le (α := ℝ).1 (le_trans ?_ ((pow_le_pow_right₀ X1 (by norm_num : 3 ≤ 4)).trans (Nat.le_ceil _)))
        rw [pow_three']; push_cast; gcongr)
      (by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity), pow_succ X 3]; gcongr; exact (H i j).2.2.1)
    have hg : R g (M, L) := ⟨p.ne', fun i j => ⟨(H i j).2.1, (H i j).2.2.2, (hL i j).2⟩⟩
    have hx := Classical.epsilon_spec (p := (R · (M, L))) ⟨g, hg⟩
    refine ⟨_, Finset.mem_image_of_mem _ (a := (M, L)) ?_, near hg hx, near hx hg⟩
    simp only [t, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨Finset.mem_Icc.2 ⟨p, Nat.le_floor l⟩, fun i j => (hL i j).1⟩

variable (k r) in
theorem isQuot_aut : IsQuot (global k r : Set (G k r)) .univ (quot (global k r) .univ) := by
  simpa using (unimodular_univ k r).toIsClosedSub.isQuot_global

theorem tendsto_exp_mul {a : ℝ} (h : 0 < a) : Tendsto (fun D => exp (a * D)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h)

variable (k) in
theorem norm_le_of_eLpNorm_le (hr : 1 ≤ r) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : ∃ c' : ℝ, ∀ᶠ D : ℝ in atTop,
    ∀ (φ : G k r → ℂ) (q : ℕ), q ≠ 0 → q ≤ exp (a * D) → IsSmooth φ → Fixed (PrincipalCongruenceAdelic k r q) φ →
    LeftInv (global k r) φ → Tame 1 (exp (a * D)) φ →
    eLpNorm φ 2 (quot (global k r) .univ) ≤ .ofReal (exp (-c' * D)) * quot (global k r) .univ (low k r (exp (a * D))) ^ (2⁻¹ : ℝ) →
    ∀ h ∈ low k r (exp (a * D)), ‖φ h‖ ≤ exp (-c * D) := by
  obtain ⟨C, cover⟩ := exists_cover k r
  obtain ⟨C', pos, lip⟩ := exists_lipschitz (k := k) r
  set b := 2 * a + c + 1 with hb
  refine ⟨C * b / 2 + c + 1, ?_⟩
  filter_upwards [(tendsto_exp_mul (a := b) (by positivity)).eventually cover, eventually_ge_atTop 0,
    tendsto_exp_atTop.eventually_ge_atTop r, tendsto_exp_atTop.eventually_ge_atTop (2 * C'),
    tendsto_exp_atTop.eventually_gt_atTop 2] with D cover D0 Dr DC D2 φ q hq le sm fix inv tame L2 h ⟨γ, hγ, hh⟩
  rw [← inv γ hγ]
  generalize γ * h = h at hh
  by_contra! big
  obtain ⟨s, card, hs⟩ := cover q hq (le.trans (by gcongr; linarith))
  have Q := isQuot_aut k r
  set μ := quot (global k r : Set (G k r)) .univ
  set t := exp (-c * D) / 2 with ht
  have t0 : 0 < t := by positivity
  let E := {g | t < ‖φ g‖}
  have op : IsOpen E := isOpen_lt continuous_const sm.cont.norm
  have invE : LeftInv (global k r) (· ∈ E) := fun γ hγ g => by simp only [E, Set.mem_setOf_eq, inv γ hγ]
  have sub : low k r (exp (a * D)) ⊆ ⋃ x ∈ s, (· * x⁻¹) ⁻¹' E := by
    rintro g ⟨γ, hγ, hg⟩
    obtain ⟨x, hx, n, n'⟩ := hs _ (heightLE_mono (by grw [Dr, ← exp_add, ← exp_add]; gcongr; nlinarith)
      (mul_mem_heightLE hr (inv_mem_heightLE hh) hg))
    have := lip _ _ φ (infPart (h⁻¹ * (γ * g) * x⁻¹)) sm tame (inv_nonneg.2 (exp_pos (b * D)).le)
      (fun i j => le_of_eq_of_le (by
        simp only [Matrix.sub_apply, infPart_apply, Prod.fst_sub, Matrix.one_apply]; split_ifs <;> rfl) (n i j).2) h
    rw [← n.apply_mul (by rwa [mul_inv_rev, inv_inv]) fix, mul_assoc, mul_inv_cancel_left, mul_assoc, inv γ hγ,
      norm_sub_rev] at this
    have small : 2 * C' * exp (a * D) * (exp (b * D))⁻¹ ≤ exp (-c * D) := by
      grw [DC, ← exp_neg, ← exp_add, ← exp_add]; gcongr; nlinarith
    refine Set.mem_biUnion hx (show t < ‖φ (g * x⁻¹)‖ from ?_)
    linarith [norm_sub_norm_le (φ h) (φ (g * x⁻¹))]
  have h1 : μ (low k r (exp (a * D))) ≤ s.card * μ E := by
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    rw [← Measure.map_apply (continuous_mul_const _).measurable op.measurableSet,
      Q.sameOn_mul_right (unimodular_univ k r) trivial E op.measurableSet invE]
  set η := exp (-(C * b / 2 + c + 1) * D)
  have h2 : .ofReal (t ^ 2) * μ E ≤ .ofReal (η ^ 2) * μ (low k r (exp (a * D))) := by
    have := (mul_meas_ge_le_pow_eLpNorm' μ two_ne_zero ENNReal.ofNat_ne_top (f := φ) (ε := .ofReal t)).trans
      (ENNReal.rpow_le_rpow L2 (by positivity))
    rw [ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_inv_rpow two_ne_zero] at this
    rw [ENNReal.ofReal_pow t0.le, ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.rpow_two, ← ENNReal.rpow_two]
    refine le_trans (mul_le_mul_right (measure_mono fun g hg => ?_) _) this
    exact (ENNReal.ofReal_le_ofReal (le_of_lt hg)).trans_eq (ofReal_norm _)
  have fin : μ E ≠ ∞ := (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Q.measure_lt_top (isCompact_heightLE k r _) fun g hg _ => hg).ne) h2) (by positivity)).ne
  have := h2.trans (mul_le_mul_right h1 _)
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left (Q.measure_pos op invE ⟨h, show t < _ by linarith, trivial⟩).ne' fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine this.not_gt ?_
  calc η ^ 2 * s.card ≤ η ^ 2 * exp (b * D) ^ C := by gcongr
    _ = (exp (-c * D) / exp D) ^ 2 := by simp only [η, ← exp_sub, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    _ < t ^ 2 := by rw [ht]; gcongr

end AutomorphicGLn.Family.Small
