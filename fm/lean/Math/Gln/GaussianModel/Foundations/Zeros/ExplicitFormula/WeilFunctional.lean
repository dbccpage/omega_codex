import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.TrigonometricPolynomials

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B : Z → ℝ} {κ : Measure Z} {r s : ℝ}

def Beyond (r : ℝ) (A : Z → ℝ) : Prop := ∀ z, A z ≠ 0 → r ≤ Z.pos z

theorem exists_beyond (a : IsBdd A) : ∃ r, Beyond r A :=
  (IsCompact.bddBelow_image a.compact Z.continuous_pos.continuousOn).imp fun _ h z n => h ⟨z, subset_tsupport _ n, rfl⟩

namespace Beyond
variable (a : Beyond r A)
include a

theorem mono (l : s ≤ r) : Beyond s A := fun z n => l.trans (a z n)
theorem smul (t : ℝ) : Beyond r (t • A) := fun z n => a z (right_ne_zero_of_mul n)
theorem shift (y : Z) : Beyond (r + Z.pos y) (shift y A) := fun z n => by simpa using a _ n
theorem tsupport : tsupport A ⊆ {z | r ≤ Z.pos z} := closure_minimal a (isClosed_Ici.preimage Z.continuous_pos)

theorem conv (b : Beyond s B) : Beyond (r + s) (conv A B) := fun z n => by
  obtain ⟨x, h, y, k, rfl⟩ := support_conv A B n
  simpa using add_le_add (a x h) (b y k)

end Beyond

def cut (κ : Measure Z) : Measure Z := κ.restrict {z | 1 ≤ Z.pos z}

structure IsClass (κ : Measure Z) : Prop where
  finite : IsFiniteMeasureOnCompacts κ
  conj (A : Z → ℝ) (z) : ∫ x, leftShift₂ z A x ∂κ = ∫ x, shift z A x ∂κ

theorem isClass_cut (f : ∀ {K}, IsCompact K → 1 ∉ K → κ K < ⊤) (c : ∀ g : Z, κ.map (fun z => g * z * g⁻¹) = κ) : IsClass (cut κ) := by
  refine ⟨⟨fun K k => ?_⟩, fun A g => ?_⟩
  · rw [cut, Measure.restrict_apply k.measurableSet]
    exact f (k.inter_right (isClosed_Ici.preimage Z.continuous_pos)) (by simp)
  · simpa [leftShift₂, shift, mul_assoc, cut] using (MeasurePreserving.setIntegral_preimage_emb ⟨by fun_prop, c g⟩
      ((Homeomorph.mulLeft g).trans (.mulRight g⁻¹)).measurableEmbedding (leftShift₂ g A) {z | 1 ≤ Z.pos z}).symm

theorem isClass_volume : IsClass (cut (volume : Measure Z)) := isClass_cut (fun k _ => k.measure_lt_top)
  fun g => ((measurePreserving_mul_right volume g⁻¹).comp (measurePreserving_mul_left volume g)).map_eq

theorem IsClass.continuous (h : IsClass κ) (a : 𝓔.Tame A) : Continuous fun z => ∫ x, shift z A x ∂κ := by
  have := h.finite
  simpa [← h.conj, leftShift₂] using continuous_integral_apply_inv_mul (μ := κ) (a.2.comp continuous_inv) (a.compact.comp_homeomorph (.inv Z))

theorem IsClass.conv (h : IsClass κ) (a : IsBdd A) (b : IsBdd B) : ∫ x, conv A B x ∂κ = ∫ y, B y * ∫ x, shift y A x ∂κ := by
  have := h.finite; have := a.measurable; have := b.measurable
  obtain ⟨r, p⟩ := a.bdd; obtain ⟨s, q⟩ := b.bdd
  simp only [Zeros.conv, shift, ← integral_const_mul, mul_comm (A _)]
  refine integral_integral_swap ((Measure.integrableOn_of_bounded ((IsCompact.mul a.compact b.compact).prod b.compact).measure_ne_top
    (by fun_prop) (.of_forall fun _ => norm_mul_le_of_le (q _) (p _))).integrable_of_forall_notMem_eq_zero fun x => Not.imp_symm fun n => ?_)
  have m := subset_tsupport B (left_ne_zero_of_mul n)
  exact ⟨⟨_, subset_tsupport A (right_ne_zero_of_mul n), _, m, by simp⟩, m⟩

def weil (κ : Measure Z) (A : Z → ℝ) : ℝ := ∫ z, A z ∂cut volume + comass A - ∫ z, A z ∂cut κ

def W (κ : Measure Z) (A : Z → ℝ) (z : Z) : ℝ := (half z)⁻¹ * weil κ (shift z A)

theorem weil_smul : weil κ (s • A) = s * weil κ A := by simp [weil, integral_const_mul]; ring

theorem Beyond.weil (a : Beyond 1 A) : weil κ A = mass A + comass A - ∫ z, A z ∂κ := by
  simp only [Formula.weil, cut, mass, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z | 1 ≤ Z.pos z}) fun z => Not.imp_symm (a z)]

section
variable (h : 𝓔.Crosses κ) (a : 𝓔.Tame A)
include h

theorem isClass : IsClass (cut κ) := isClass_cut h.finite h.conj

theorem central_W (b : Central B) : Central (W κ B) := fun x y => by
  have e : shift (x * y) B = leftShift₂ x (shift y B) := by rw [← shift_shift, ← b.leftShift_eq_shift_of_central]; ext; simp [shift, leftShift₂, mul_assoc]
  simp only [W, weil, e, (isClass h).conj, isClass_volume.conj, comass_leftShift₂, ← comass_shift, shift_shift, half_mul, mul_comm (half x)]

include a

theorem continuous_W : Continuous (W κ A) :=
  continuous_half_inv.mul (((isClass_volume.continuous a).add (by simp only [comass_shift]; fun_prop)).sub ((isClass h).continuous a))

theorem weil_conv (b : IsBdd B) : weil κ (conv A B) = ∫ y, half y * B y * W κ A y := by
  have e (y) : half y * B y * W κ A y = B y * weil κ (shift y A) := by have := half_pos' y; rw [W]; field_simp
  have i {f : Z → ℝ} (c : Continuous f) : Integrable fun y => B y * f y := b.integrable_smul c
  have i1 := i (isClass_volume.continuous a)
  have i2 := i (Z.continuous_exp.mul_const (comass A))
  simp only [e, weil, mul_sub, mul_add, comass_shift]
  rw [integral_sub (by exact i1.add i2) (i ((isClass h).continuous a)), integral_add i1 i2, (isClass h).conv (bdd a) b, isClass_volume.conv (bdd a) b,
    comass_conv (bdd a) b, mul_comm]
  simp only [← mul_assoc, integral_mul_const, mul_comm (B _) (Z.exp _), comass]

theorem W_conv (b : IsBdd B) (z) : W κ (conv A B) z = ∫ y, half y * B y * W κ A (y * z) := by
  rw [W, ← conv_shift, weil_conv h a (b.shift z), ← integral_const_mul, ← integral_mul_right_eq_self _ z]
  congr 1; ext y; have := half_pos' z; simp [shift]; field_simp

theorem cross (b : 𝓔.Tame B) (p : Beyond r (transpose A)) (q : Beyond s B) (l : 1 ≤ r + s) :
    𝓔.E (A + B) = 𝓔.E A + 𝓔.E B + weil κ (conv (transpose A) B) := by
  have := h.len .zero a b (disjoint_left.2 fun z m n => by
    have := p.tsupport (show z⁻¹ ∈ _ by simpa [tsupport_transpose])
    simp at this; linarith [(q.tsupport n).out])
  have e (z) : conv (transpose A) B z = ∫ σ, Z.exp σ * A σ * B (σ * z) := by rw [conv_apply', ← integral_inv_eq_self]; simp [transpose]
  simp only [Energy.len, zero_add, 𝓔.energy_zero, ← e] at this
  rw [((p.conv q).mono l).weil, mass_conv (bdd a).transpose (bdd b), comass_conv (bdd a).transpose (bdd b), mass_transpose, comass_transpose]
  linarith

theorem bounded_W (b : 𝓔.Tame B) : ∃ c, ∀ z, ‖(W κ (conv A B) z : ℂ)‖ ≤ c := by
  have t := (smooth a.1 (bdd b) b.nonneg).1
  obtain ⟨r, p⟩ := exists_beyond (bdd a)
  obtain ⟨s, q⟩ := exists_beyond (bdd b)
  obtain ⟨u, v⟩ := exists_beyond (bdd t).transpose
  obtain ⟨c, k⟩ := (Z.isCompact_setOf_pos_mem_Icc u (1 - r - s)).exists_bound_of_continuousOn (continuous_W h t).continuousOn
  refine ⟨(√(𝓔.E A) + √(𝓔.E B)) ^ 2 + 𝓔.E A + 𝓔.E B |> max (max c (Real.exp (u / 2) * |comass (conv A B)|)), fun z => ?_⟩
  have o := half_pos' z
  rw [Complex.norm_real]
  rcases le_total (1 - r - s) (Z.pos z) with l | l
  · have b' := (b.shift z).smul (inv_pos.2 o).le
    have e : 𝓔.E ((half z)⁻¹ • shift z B) = 𝓔.E B := by
      rw [← (fin_move b.1 (1, z)).2]; congr 1; ext; simp [move, shift]
    have x := cross h a.transpose b' (by rwa [transpose_transpose]) ((q.shift z).smul _) (by linarith)
    have y := 𝓔.add a.transpose.1 b'.1
    rw [e, (𝓔.transpose a.1).2] at x y
    rw [transpose_transpose, conv_smul, conv_shift, weil_smul, ← W] at x
    have := (Real.sqrt_le_iff.1 y.2).2; have := 𝓔.nonneg y.1; have := 𝓔.nonneg a.1; have := 𝓔.nonneg b.1
    exact le_max_of_le_right (abs_le.2 ⟨by linarith, by linarith⟩)
  refine le_max_of_le_left ((le_total u (Z.pos z)).elim (fun m => le_max_of_le_left (k z ⟨m, l⟩)) fun m => le_max_of_le_right ?_)
  have e (ν) : ∫ x, shift z (conv A B) x ∂cut ν = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x l => by_contra fun n => by
    have := v (x * z⁻¹)⁻¹ (mul_ne_zero (inv_pos.2 (Z.exp_pos _)).ne' (by rwa [inv_inv]))
    simp at this; linarith [l.out]
  rw [W, weil, e, e, comass_shift, ← half_sq, zero_add, sub_zero, sq, mul_assoc, inv_mul_cancel_left₀ o.ne']
  exact norm_mul_le_of_le ((abs_of_pos o).trans_le (Real.exp_le_exp.2 (by linarith))) le_rfl

end

structure Weights (𝓔 : Energy Z) (κ : Measure Z) where
  crosses : 𝓔.Crosses κ
  j : Mode Z → ℂ
  tendsto (π : Mode Z) {A B} : 𝓔.Tame A → 𝓔.Tame B → Tendsto (mean · fun z => π.e z * W κ (conv A B) z) far (𝓝 (j π * π.tr (conv A B)))

theorem tame_conv (a : 𝓔.Tame A) (b : 𝓔.Tame B) : 𝓔.Tame (conv A B) := (smooth a.1 (bdd b) b.nonneg).1

theorem mean_W (h : 𝓔.Crosses κ) (π : Mode Z) (a : 𝓔.Tame A) (b : 𝓔.Tame B) (c : Central B)
    (p : ∀ z, ‖(W κ A z : ℂ)‖ ≤ r) (q : ∀ z, ‖(W κ B z : ℂ)‖ ≤ s) {x y} (u : Tendsto (mean · fun z => π.e z * W κ A z) far (𝓝 x))
    (v : Tendsto (mean · fun z => π.e z * W κ B z) far (𝓝 y)) : π.val B * x = π.val A * y := by
  have k := continuous_W h b
  have t := mean_adjoint ((bdd b).continuous_mul continuous_half) (Complex.continuous_ofReal.comp' (continuous_W h a)) π.continuous_e p π.norm_e_le
    ((u.const_mul (π.val B)).congr fun w => by
      rw [← mean_const_mul]; congr 1; ext z
      have := π.integral_char (fun x y => by simp only [half_mul, c x, mul_comm (half x)]) ((bdd b).continuous_mul continuous_half) z⁻¹
      simp only [Mode.e, mul_inv_rev, inv_inv, π.central z⁻¹, mul_left_comm ((_ * _ : ℝ) : ℂ), integral_const_mul, this, Mode.val, π.tr_eq]; ring)
  have t' := mean_adjoint ((bdd a).continuous_mul continuous_half) (Complex.continuous_ofReal.comp' k) π.continuous_e q π.norm_e_le
    ((v.const_mul (π.val A)).congr' (((eventually_flat 0).filter_mono far_le).mono fun w f => by
      beta_reduce
      rw [(f.mean_integral ((bdd a).continuous_mul continuous_half) (by fun_prop)).2, Mode.val, π.tr_eq, ← integral_div, ← integral_mul_const]
      congr 1; ext y
      have := π.bar.integral_char (fun x y => by simp only [central_W h c x, Z.pos_mul, add_comm]) (f.isBdd.continuous_mul k) y⁻¹
      have e (y) : mean w (fun z => W κ B z * π.e (y * z)) = π.χ 1 * ∫ z, (W κ B z * w (Z.pos z) : ℝ) * π.bar.char (z * y) := by
        rw [← integral_const_mul, mean]; congr 1; ext z; rw [π.central_e, Mode.e, π.bar_char]; push_cast; ring
      have o := e 1
      simp only [one_mul, mul_one, mul_comm _ (π.e _)] at o
      rw [e, this, o, π.bar_dim, π.bar_char y⁻¹, inv_inv]; ring))
  refine tendsto_nhds_unique t (t'.congr fun w => congrArg _ (funext fun z => ?_))
  simp only [← mul_assoc, integral_mul_const, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [← W_conv h a (bdd b), ← W_conv h b (bdd a), conv_comm c]

theorem exists_weights (h : 𝓔.Crosses κ) : Nonempty (Weights 𝓔 κ) := by
  suffices ∀ π : Mode Z, ∃ j, ∀ {A B}, 𝓔.Tame A → 𝓔.Tame B → Tendsto (mean · fun z => π.e z * W κ (conv A B) z) far (𝓝 (j * π.tr (conv A B))) by
    choose j t using this; exact ⟨h, j, t⟩
  intro π
  obtain ⟨β, ⟨t, c, -⟩, n⟩ := π.exists_mollifierFilter 𝓔
  have n : π.tr (conv β β) ≠ 0 := π.tr_conv (bdd t) (bdd t) c ▸ mul_ne_zero n (left_ne_zero_of_mul n)
  obtain ⟨s, q⟩ := bounded_W h t t
  obtain ⟨y, v⟩ := exists_mean fun z => norm_mul_le_of_le (π.norm_e_le z) (q z)
  refine ⟨y / π.tr (conv β β), fun a b => ?_⟩
  obtain ⟨r, p⟩ := bounded_W h a b
  obtain ⟨x, u⟩ := exists_mean fun z => norm_mul_le_of_le (π.norm_e_le z) (p z)
  have := mean_W h π (tame_conv a b) (tame_conv t t) (c.conv c) p q u v
  have := π.dim_ne
  convert u using 2
  simp only [Mode.val] at *; grind

end GaussianFoundations.Zeros.Formula
