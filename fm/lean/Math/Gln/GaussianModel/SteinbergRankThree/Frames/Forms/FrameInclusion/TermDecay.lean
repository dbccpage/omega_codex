import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.VariableExchange
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.JetSurjectivity
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Peaks

noncomputable section

namespace SteinbergRankThree.Lam.Exchange
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t u : ℝ} {w : Bool → ℝ} {θ θ' : σ → (Bool → Hs) → Cl}

theorem Invertible.mul (h : Invertible θ) (h' : Invertible θ') : Invertible fun i z => θ i z * θ' i z :=
  let ⟨a, _, b, e⟩ := h; let ⟨a', _, b', e'⟩ := h'
  ⟨a.mul a', _, b.mul b', fun i => (mul_mul_mul_comm (θ i) (θ' i) _ _).trans (by rw [e, e', mul_one])⟩

theorem invertible_pow {f : (Bool → Hs) → Cl} (a : IsFn ⊥ f) (b : IsInv ⊥ f) (n : ∀ z, f z ≠ 0) (t) : Invertible fun (i : σ) z => f z ^ expo t i :=
  ⟨a.isMult_pow (.expo t), _, b.isFn.isMult_pow (.expo t), fun i => by funext z; simp [n]⟩

def peakOfWidth₂ (u : ℝ) (i : σ) (z : Hs) : Cl := (decayingWeightFunction z ^ 3) ^ expo (u / 6) i

theorem invertible_decayFactor (u a) : Invertible fun (i : σ) z => peakOfWidth₂ u i (z a) := invertible_pow (by is_fn)
  (IsInv.pow (isInv_spike.isFn.comp (isFn_apply a)) 3) (by simp [spike_ne_zero]) _

def fading (t u : ℝ) (i : σ) (z : Hs) : ℝ≥0 := (height z)⁻¹ ^ expo t i * canon z ^ expo u i

theorem eventually_peakOfWidth_mul_le_fading (p : 0 < t) (l : 12 * t ≤ u) : ∀ᶠ i : σ in σ.𝒰, ∀ z, ‖peakOfWidth₂ u i z‖₊ * height z ^ expo t i ≤ fading t u i z := by
  filter_upwards [eventually_exponent_nat_mul 6 (u / 6), scaledExponent_add p.le p.le, scaledExponent_mono (show t + t ≤ u / 6 by linarith)] with i a b c z
  have h := decayingWeightFunction_pow_mul_height z
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by have := canon_pos z; positivity), ← pow_mul] at h
  rw [show ((6 : ℕ) : ℝ) * (u / 6) = u by push_cast; ring] at a
  rw [fading, inv_pow, le_inv_mul_iff₀ (pow_pos (height_pos z) _), mul_left_comm, ← pow_add, ← b, a, pow_mul, peakOfWidth₂, nnnorm_pow, nnnorm_pow]
  grw [pow_le_pow_right₀ (one_le_height z) c, ← mul_pow, h]

theorem taylor_grows (t y) : ∀ᶠ R in atTop, ∃ C, ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 B, ∀ f ∈ Sec 𝕜 (region Hs R) fun _ => B, ∀ z,
    ‖taylorPoly (expo t i) y f z‖₊ ≤ B * (size C i * height z ^ expo t i) := by
  obtain ⟨R₀, m⟩ := exists_region y
  filter_upwards [eventually_ge_atTop R₀] with R l
  replace m := region_mono l m
  have o (n : ℕ) : (1 : ℝ≥0) ≤ ℓ ^ n := one_le_pow₀ one_lt_ell.le
  refine ((IsCount.expo t).pow_le_size (ℓ ^ (R + 1) * ℓ ^ R)).imp fun C h => h.mono fun i h 𝕜 B f k z => ?_
  grw [← h, ← mul_pow]
  refine taylorPoly_le_pow k m (one_le_mul (one_le_mul (o _) (o _)) (one_le_height z)) ?_ _
  rw [mul_assoc]; gcongr
  refine pi_nnnorm_le_iff.2 fun v => ?_
  grw [Pi.sub_apply, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, coord_le_height, coord_le_height, mem_region_iff_height.1 m]
  exact max_le (le_mul_of_one_le_left' (o R)) (le_mul_of_one_le_right' (one_le_height z))

theorem decays_fading (p : 0 < t) (w : Bool → ℝ) :
    (Cocycle.pi fun a => canonical (σ := σ) (w a)).Decays fun i (_ : Bool → G) z => ∏ a, fading t (w a) i (z a) := by
  have weight (a) : IsWeight fun (i : σ) (_ : G) z => fading t (w a) i z :=
    .mul ((IsWeight.of_bounded fun _ => ⟨1, fun z _ => inv_le_one_of_one_le₀ (one_le_height z)⟩).power (.expo t)) (isMetric_metric _).1
  refine (Cocycle.Keeps.pi fun a => keeps_metric (w a)).decays (t := 0) (.pi fun _ => (isMetric_metric _).1) (.pi weight) (half_pos p)
    ((eventually_mul_lt_exponent (half_lt_self p)).mono fun i l g z => ?_)
  have o := inv_le_one_of_one_le₀ (one_le_height z)
  have : height z ≤ ∏ a, height (z a) := height_pi_le.2
    ⟨Finset.one_le_prod fun _ _ => one_le_height _, fun a => Finset.single_le_prod (fun a _ => one_le_height (z a)) (Finset.mem_univ a)⟩
  simp only [fading, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib, size_zero, one_mul, piWeight, metric]
  grw [← NNReal.rpow_le_rpow_of_exponent_ge (inv_pos.2 (height_pos z)) o l.le, NNReal.rpow_natCast, inv_anti₀ (height_pos z) this]

variable (L : Cuts K (Bool → Hs) (Bool → G)) (m : Bool → GL (Fin 3) ℚ_[ℓ]) (y : Hs)

theorem exists_le_jets (p : 0 < t) (l : ∀ a, 12 * t ≤ w a) : ∃ θ, Invertible θ ∧ ∃ R C, ∀ s c, L.only .univ s = s → L.Bdd R c s →
    L.Le (L.mul θ (L.app (jets y t m) s)) fun i _ z => size (c + C) i * ∏ a, fading t (w a) i (z a) := by
  have inv := (invertible_decayFactor (σ := σ) (w true) true).mul (invertible_decayFactor (w false) false)
  obtain ⟨R, h⟩ := (eventually_all.2 fun a => taylor_grows (σ := σ) t (m a • y)).exists
  choose C h using h
  obtain ⟨𝕜₀, has⟩ := (eventually_all.2 fun a => Coef.eventually_has (m a • y)).exists
  refine ⟨_, inv, R + 1, C true + C false, fun s c e k => ?_⟩
  choose b n using fun R => s.exists_bdd (R + 1)
  have le : L.Le s (stair fun S => if S ≤ R then c else b S) :=
    ⟨e, ⊥, leOver_stair fun S => by split_ifs with l; exacts [k.mono (by omega) le_rfl, n S]⟩
  rw [Jets.mul, ← Module.End.mul_apply, ← Jets.app_comp inv.1.isOper (isOper_jets y t m)]
  refine le.app (isMetric_stair _).1 (inv.1.isOper.comp (isOper_jets y t m)) (.of_forall fun 𝕜 _ ε q => ⟨R, ?_⟩)
  filter_upwards [eventually_all.2 h, eventually_peakOfWidth_mul_le_fading p (l true), eventually_peakOfWidth_mul_le_fading p (l false), const_le_size (ℓ * ℓ) q] with i h d d' q g _ f k z _
  have := onFactors_le (𝕜₀ := 𝕜₀) (P := fun _ : Bool => Hs)
    (A := fun a => taylorPoly (expo t i) (m a • y)) (Y := fun _ => region Hs R) (Z := fun a => {z a})
    (C := fun a => size (C a) i * height (z a) ^ expo t i) (D := size c i) (z := z) (𝕜 := 𝕜) (f := f)
    (fun a _ l => isLinear_taylorPoly (fun v => l (has a v)) _)
    (by rintro a 𝕜 f k _ rfl; exact (h a 𝕜 1 f k _).trans (one_mul _).le) ⟨k.1, fun z r => by
      replace r : z ∈ region _ R := mem_region_pi.2 fun a => r a trivial
      simpa [stair, level_le.2 r] using k.2 z r⟩ fun _ => rfl
  grw [Pi.mul_apply, nnnorm_mul, jets, this, Fintype.prod_bool, Fintype.prod_bool, ← d, ← d', ← q]
  simp only [size_add, nnnorm_mul]; exact le_of_eq (by ring)

theorem exists_le_term (p : 0 < t) (l : 12 * t ≤ w false) (l' : 12 * t ≤ w true - w false) : ∃ θ, Invertible θ ∧ ∃ C, ∀ s c,
    (L.Le s fun i g z => size c i * piWeight (fun a => metric (w a)) i g z) →
      L.Le (L.app (term y t m θ) s) fun i _ z => size (c + C) i * ∏ a, fading t (w a) i (z a) := by
  let γ := m false * (m true)⁻¹
  have inv := ((invertible_decayFactor (σ := σ) (w true - w false) true).mul (invertible_decayFactor (w false) false)).mul
    (invertible_pow (f := fun z => ((z true).factor γ)⁻¹ ^ 3) ((Hs.isFn_factor_inv (isFn_apply true) γ).pow 3)
      ((IsInv.inv ((Hs.isFn_factor γ).comp (isFn_apply true))).pow 3) (by simp [Hs.factor_ne_zero]) (w false))
  obtain ⟨R, C, h⟩ := (taylor_grows (σ := σ) t (m false • y)).exists
  obtain ⟨R₁, maps⟩ := (show IsFn ⊥ fun z : Hs => (m true * (m false)⁻¹) • z by is_fn).exists_mapsTo R
  obtain ⟨C₁, h₁⟩ := (isMetric_metric (σ := σ) (w true)).le R₁ 1
  obtain ⟨C₂, h₂⟩ := (IsCount.expo (σ := σ) (w false)).pow_le_size ‖γ.1.det‖₊⁻¹
  have const (c) : IsWeight fun (i : σ) (_ : Bool → G) (_ : Bool → Hs) => size c i := by ordinary
  refine ⟨_, inv, C + C₁ + C₂, fun s c le => le.app ((const c).mul (.pi fun _ => (isMetric_metric _).1)) (isOper_term y t m inv.1)
    (.of_forall fun 𝕜 S ε q => ((isFn_swap (𝕜 := ⊥) m).exists_mapsTo (R ⊔ S)).imp fun S' into => ?_)⟩
  filter_upwards [h, h₁, h₂, eventually_peakOfWidth_mul_le_fading p l, eventually_peakOfWidth_mul_le_fading p l', eventually_exponent_eq_add_sub (s := w false) (t := w true) (by linarith) (by linarith)]
    with i h h₁ h₂ d d' e g _ f k z r
  obtain ⟨𝕜', fn⟩ := ((k.1.comp (isFn_swap m)).eventually_slice z false).exists
  have := h 𝕜' (size c i * (size C₁ i * canon (γ • z true) ^ expo (w false) i)) _ ⟨fn, fun x n =>
    (k.2 _ (into (update_mem_region (region_mono le_sup_right r) (region_mono le_sup_left n)))).trans (by
      beta_reduce; grw [← h₁ _ (maps n)]; simp [piWeight, metric, swap, γ])⟩ (z false)
  have f : fading t (w true) i (z true) = fading t (w true - w false) i (z true) * canon (z true) ^ expo (w false) i := by
    rw [fading, fading, e]; ring
  have n : ‖(z true).factor γ‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (Hs.factor_ne_zero _ _)
  refine ((nnnorm_mul ..).trans_le (mul_le_mul_right this _)).trans ?_
  grw [Fintype.prod_bool, f, ← d, ← d', ← one_le_height (z true), one_pow, ← one_le_size.2 q.le, size_add, size_add, size_add, ← h₂]
  simp only [nnnorm_mul, nnnorm_pow, nnnorm_inv, canon_smul, mul_pow, div_eq_mul_inv, inv_pow]
  exact le_of_eq (by field_simp)

theorem exists_damps (L : Label K (Bool → Hs) (Bool → Γ) (Bool → G)) (p : 0 < w false) (l : w false < w true) : ∃ t > 0, ∃ θ ρ τ B, IsMult θ ∧ IsMetric ρ ∧
    L.Damps (.pi fun a => canonical (w a)) ρ τ (term y t m θ) B (jets y t m) := by
  obtain ⟨t, q, a⟩ := exists_pos_mul_lt (lt_min p (sub_pos.2 l)) 12
  obtain ⟨a, b⟩ := le_min_iff.1 a.le
  obtain ⟨θ, inv, h⟩ := exists_le_term L.toCuts m y q a b
  obtain ⟨θ', inv', R, C, k⟩ := exists_le_jets L.toCuts m y q (w := w) (Bool.rec a (a.trans l.le))
  obtain ⟨B, o, e⟩ := exists_inverse y t m L.toCuts inv inv'
  obtain ⟨R', c, bdd⟩ := L.exists_bdd_app o R
  have j := isOper_jets (σ := σ) y t m
  have eq := (L.app_comp inv'.1.isOper (j.comp o)).trans congr(L.mul θ' * $(L.app_comp j o))
  refine ⟨t, q, θ, _, _, _, inv.1, .pi fun a => isMetric_metric (w a), .pi fun a => (isMetric_metric (w a)).1, .pi fun _ => keeps_metric _, decays_fading q w,
    fun i g z => Finset.prod_le_prod fun _ _ => mul_le_of_le_one_left' (pow_le_one' (inv_le_one_of_one_le₀ (one_le_height _)) _),
    ⟨isOper_term y t m inv.1, inv'.1.isOper.comp (j.comp o), j⟩, h, ⟨R', c + C, fun s u all l => ?_⟩, eq ▸ e, jets_jets⟩
  rw [eq, ← add_assoc]
  exact k _ _ (by rw [only_app _ o, all]) (bdd s u l)

end SteinbergRankThree.Lam.Exchange
