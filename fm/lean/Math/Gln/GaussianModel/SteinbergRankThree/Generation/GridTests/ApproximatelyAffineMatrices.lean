import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.Lagrange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.NormDistance

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule Filter Topology
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef} {R L j : ℕ} {f g : Hs → Cl} {z : Hs}

theorem scaled_mem (i) : scaled R i ∈ Integral 𝕜 (region Hs R) := ⟨by unfold scaled; is_fn, fun z h => by
  simpa [scaled, inv_mul_le_one₀ (pow_pos ell_pos R), Hs.coord_eq] using h.1 i⟩

theorem value_mem (h : f ∈ Integral 𝕜 (region Hs R)) (m : z ∈ region Hs R) (k : 𝕜.Has z) : f z ∈ 𝕜.int := ⟨h.1.apply_mem k, h.2 z m⟩

theorem const_mem_integral {c} (h : c ∈ 𝕜.int) : (fun _ => c) ∈ Integral 𝕜 (region Hs R) := Subalgebra.algebraMap_mem _ (⟨c, h⟩ : 𝕜.int)

def Tame (R : ℕ) (f : Hs → Cl) : Prop := ∀ 𝕜, f ∈ Integral 𝕜 (region Hs R) ∧
  ∀ z ∈ region Hs R, 𝕜.Has z → (f · - f z) ∈ Sec 𝕜 (region Hs R) 1 * linear 𝕜 R z

theorem mul_mem_ideal {Y : Set Hs} {M} (a : f ∈ Integral 𝕜 Y) (b : g ∈ Sec 𝕜 Y 1 * M) : f * g ∈ Sec 𝕜 Y 1 * M := by
  have e : Sec 𝕜 Y 1 * Sec 𝕜 Y 1 = Sec 𝕜 Y 1 := (Integral 𝕜 Y).isIdempotentElem_toSubmodule
  rw [← e, mul_assoc]; exact mul_mem_mul a b

namespace Tame

theorem congr (a : Tame R f) (e : ∀ z, g z = f z) : Tame R g := funext e ▸ a

theorem const {c : ℚ_[ℓ]} (h : ‖c‖ ≤ 1) : Tame R fun _ => algebraMap _ Cl c := fun 𝕜 =>
  ⟨const_mem_integral ⟨𝕜.algebraMap_mem c, (nnnorm_algebraMap' ..).trans_le h⟩, fun _ _ _ => mem_of_eq (zero_mem _) (by simp)⟩

theorem coord (i) : Tame R (scaled R i) := fun 𝕜 =>
  ⟨scaled_mem i, fun _ _ _ => mem_of_eq (mul_mem_mul (Integral 𝕜 _).one_mem (subset_span ⟨i, rfl⟩)) (by simp)⟩

theorem add (a : Tame R f) (b : Tame R g) : Tame R (f + g) := fun 𝕜 =>
  ⟨add_mem (a 𝕜).1 (b 𝕜).1, fun z m k => mem_of_eq (add_mem ((a 𝕜).2 z m k) ((b 𝕜).2 z m k)) fun _ => by simp; ring⟩

theorem mul (a : Tame R f) (b : Tame R g) : Tame R (f * g) := fun 𝕜 => ⟨mul_mem (a 𝕜).1 (b 𝕜).1, fun z m k =>
  mem_of_eq (add_mem (smul_mem _ ⟨_, value_mem (b 𝕜).1 m k⟩ ((a 𝕜).2 z m k)) (mul_mem_ideal (a 𝕜).1 ((b 𝕜).2 z m k))) fun _ => by
    simp [Subring.smul_def]; ring⟩

theorem inv (a : Tame R f) (e : ∀ z, g z * (1 + ℓ * f z) = 1) (h : ∀ 𝕜, IsFn 𝕜 g) : Tame R g := fun 𝕜 => by
  have b : g ∈ Integral 𝕜 (region Hs R) := ⟨h 𝕜, fun z m => by
    have l : ‖ℓ * f z‖₊ < ‖(1 : Cl)‖₊ := by grw [nnnorm_mul, (a 𝕜).1.2 z m]; simpa using inv_lt_one_of_one_lt₀ one_lt_ell
    have := (congrArg nnnorm (e z)).le
    rwa [nnnorm_mul, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne', max_eq_left l.le, nnnorm_one, mul_one] at this⟩
  refine ⟨b, fun z m k => mem_of_eq (natCast_mul_mem ℓ (smul_mem _ (-⟨_, value_mem b m k⟩) (mul_mem_ideal b ((a 𝕜).2 z m k)))) fun x => ?_⟩
  simp [Subring.smul_def]; linear_combination g z * e x - g x * e z

end Tame

theorem tame_form (R) : ∀ᶠ a in 𝓝 0, Tame R (·.form a) := by
  have k (i : Fin 3) (c : ℚ_[ℓ]) : ∀ᶠ a : Fin 3 → ℚ_[ℓ] in 𝓝 0, ‖a i / c‖ ≤ 1 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos
  filter_upwards [k 0 (ℓ ^ R), k 1 (ℓ ^ R), k 2 1] with a h₀ h₁ h₂
  refine ((((Tame.const h₀).mul (.coord 0)).add ((Tame.const h₁).mul (.coord 1))).add (.const h₂)).congr fun z => ?_
  have := ell_ne
  simp [Hs.form_apply, Fin.sum_univ_three, scaled, Algebra.smul_def]; field_simp

theorem tame_smul (R) {s₀ : SL(3, ℚ_[ℓ])} {c : ℚ_[ℓ]} (h : ∀ z : Hs, c • z.form (s₀ 2) = 1) (b : ℚ_[ℓ]) (i) :
    ∀ᶠ s in 𝓝 s₀, Tame R fun z => b • ((s • z).vec i - c • z.form (s₀ i)) := by
  have k (b : ℚ_[ℓ]) (i) : ∀ᶠ s in 𝓝 s₀, Tame R (·.form (b • (s i - s₀ i))) :=
    (Continuous.tendsto' (((show Continuous fun s : SL(3, ℚ_[ℓ]) => s i by fun_prop).sub continuous_const).const_smul b) s₀ 0 (by simp)).eventually (tame_form R)
  obtain ⟨d, hd, d0⟩ : ∃ d : ℚ_[ℓ], Tame R (·.form (d • s₀ i)) ∧ d ≠ 0 := (Eventually.and (f := 𝓝[≠] 0) (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun d : ℚ_[ℓ] => d • s₀ i) (by fun_prop) 0 0 (by simp)).eventually (tame_form R))) self_mem_nhdsWithin).exists
  filter_upwards [k (c / ℓ) 2, k (b * c) i, k (-b * c * c / d) 2] with s h₀ h₁ h₂
  have l0 := ell_ne
  have n (z : Hs) : z.form (s 2) ≠ 0 := z.factor_ne_zero s.toGL
  simp only [Algebra.smul_def] at h
  replace d0 := (map_ne_zero (algebraMap _ Cl)).2 d0
  refine ((h₀.inv (g := fun z => (z.form (c • s 2))⁻¹) (fun z => ?_) fun _ => by is_fn).mul (h₁.add (hd.mul h₂))).congr fun z => ?_
  all_goals
    have := left_ne_zero_of_mul_eq_one (h z)
    have := n z
    have e : (s • z).vec i = (z.form (s 2))⁻¹ * z.form (s i) := z.vec_smul s.toGL i
    simp only [Pi.mul_apply, Pi.add_apply, map_smul, map_sub, e]
    simp only [Algebra.smul_def, eq_inv_of_mul_eq_one_right (h z), map_div₀, map_mul, map_neg, map_natCast]; field_simp; ring

def Moves (R L j : ℕ) (k : Fin 2) (a b : Fin 2 → ℕ) (s : SL(3, ℚ_[ℓ])) : Prop :=
  ∀ i, ∃ f, Tame R f ∧ ∀ z, scaled R i (s • z) = scaled R i z + ℓ ^ L * (scaled R k z * a i + b i + ℓ ^ j * f z)

theorem exists_moves (R) : ∀ᶠ L in atTop, ∀ j k a b, ∃ s₀, ∀ᶠ s in 𝓝 s₀, Moves R L j k a b s := by
  obtain ⟨ε, p, cube⟩ := Metric.mem_nhds_iff.1 <|
    (hasStrictDerivAt_pow 3 (1 : ℚ_[ℓ])).map_nhds_eq (by simp) ▸ range_mem_map (m := fun c : ℚ_[ℓ] => c ^ 3) (f := 𝓝 1)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := ℓ))).eventually_lt_const p, eventually_ne_atTop 0]
    with L l L0 j k a b
  have le : ‖(ℓ : ℚ_[ℓ]) ^ L * a k‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ L := by grw [norm_mul, norm_pow, IsUltrametricDist.norm_natCast_le_one _ (a k), mul_one]
  obtain ⟨c, e : _ ^ 3 = _⟩ := @cube (1 + ℓ ^ L * a k) (by rw [mem_ball_iff_norm, one_pow, add_sub_cancel_left]; exact le.trans_lt l)
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [show (ℓ : ℚ_[ℓ]) ^ L * a k = -1 by linear_combination -e, norm_neg, norm_one] at le
    exact le.not_gt (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one L0)
  let r (i : Fin 2) : Fin 3 → ℚ_[ℓ] := Pi.single i.castSucc 1 + (ℓ ^ L * a i : ℚ_[ℓ]) • Pi.single k.castSucc 1 + (ℓ ^ L * b i / ℓ ^ R : ℚ_[ℓ]) • Pi.single 2 1
  let g : Matrix _ _ _ := .of ![r 0, r 1, Pi.single 2 1]
  have det : g.det = c ^ 3 := by rw [e, Matrix.det_fin_three]; fin_cases k <;> simp [g, r]
  let s₀ : SL(3, ℚ_[ℓ]) := ⟨c⁻¹ • g, by simp [det, c0]⟩
  have h (z : Hs) (i) : c • z.form (s₀ i) = z.form (g i) := by rw [← map_smul]; exact congrArg _ (smul_inv_smul₀ c0 (g i))
  refine ⟨s₀, eventually_all.2 fun i => (tame_smul R (fun z => (h z 2).trans ((z.form_single 2).trans z.vec_two)) (ℓ ^ R / ℓ ^ (L + j)) i.castSucc (c := c)).mono
    fun s t => ⟨_, t, fun z => ?_⟩⟩
  have l0 := ell_ne
  simp only [h, show g i.castSucc = r i by fin_cases i <;> rfl, r, map_add, map_smul, scaled]
  rw [z.form_single, z.form_single, z.form_single, z.vec_two]
  simp only [Algebra.smul_def, map_div₀, map_mul, map_pow, map_natCast]; field_simp; ring

end SteinbergRankThree.CoordinateGeneration.Patch
