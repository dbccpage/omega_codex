import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Multiplicity

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} {X Y : Sys Ω} {T : Frame Ω G P} {E : Profile G} {N A B : Ω.Sub Unit} {C d r t Λ : ℝ}

theorem Polynomial.mul (h : v.Polynomial X) (k : v.Polynomial Y) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) :
    v.Polynomial (X * Y) := fun j => by
  obtain ⟨C, h⟩ := h (j + 1)
  obtain ⟨D, k⟩ := k (j + 1)
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [h, k, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with m h k two
  have p : (0 : ℝ) < m := by linarith
  have l := RankTwoForms.Hybrid.hull_mul_le_mul (Λ := (m : ℝ) ^ (C + (j + 1))) (δ := ((m : ℝ) ^ (j + 1))⁻¹) (x.pow m) (y.pow m) (by positivity)
    (pow_pos p D) (by positivity) (by rwa [div_inv_eq_mul, ← _root_.pow_add])
  rw [← _root_.pow_add, show C + (j + 1) + D = C + D + 1 + j by ring] at l
  grw [mul_pow, l, h]
  calc _ = (m : ℝ) ^ (C + D) * 2 := by field_simp; ring
    _ ≤ _ := by rw [_root_.pow_succ]; gcongr

variable [IsRich Ω]

theorem Setting.hull_eq (R : v.Setting Φ) (x : X.Over R.const R.field) (l : 0 ≤ Λ) : X.hull v.const Λ = X.hull R.const Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  rw [Sys.hull_sys, Sys.hull_sys, R.toRationalField.rawHull_eq R.values (R.le n) a l]

theorem Setting.hull_conj (R : v.Setting Φ) (x : X.Over R.const R.field) (l : 0 ≤ Λ) (φ) : (R.conj φ X).hull v.const Λ = X.hull v.const Λ := by
  rw [R.hull_eq x l, R.hull_eq (R.conj_over φ x) l]
  refine Sys.hull_map _ R.le (fun K => ⟨fun c => ⟨_, R.act_const φ⁻¹ c, ?_⟩, fun ⟨_, c, e⟩ => e ▸ R.act_const φ c⟩) x Λ
  rw [← R.act.mul_apply _ _ (R.le c), inv_mul_cancel, R.act.one_apply (R.le c)]

theorem Polynomial.conj (R : v.Setting Φ) (h : v.Polynomial X) (x : X.Over R.const R.field) (φ) : v.Polynomial (R.conj φ X) := fun k =>
  (h k).imp fun _ h => h.mono fun m h => by rwa [← R.conj_pow φ x, R.hull_conj (x.pow m) (by positivity)]

variable [v.Pointed]

theorem DegLe.rawHull_jets_le (x : v.DegLe (sys N A) d) (m : T ∈ v.frames) (f : S.Fits T E) (oN : On T.sitesᶜ N) (oA : On T.sitesᶜ A)
    (w : T.width ≤ r) (l : 0 ≤ Λ) (h : Λ * E.area ≤ r ^ 2) :
    rawHull v.const Λ (T.space ⊓ N) (v.jets T E A) ≤ T.unit * exc N A * (T.width ^ 2 + (r + T.width) * d) := le_of_forall_pos_le_add fun ε p => by
  have ⟨n, a, rank⟩ := Sys.over_sys.1 x.over
  have u := T.unit_pos
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (T.unit * exc N A + Λ)
  have j := v.excess_jets_le_excess_mark (U := ⊥) m f (nhdsSet_singleton.le S.nhd_mem) (by simp) (by simpa using a) oA q
  rw [Level.thin_bot] at j
  obtain ⟨α, j, b, f', z⟩ := (j.and ((x.hull_le m w q).and ((S.thin_fits f.mem).and thin_ne_zero))).exists
  have z := Divisor.area_pos.2 z
  have i := isMinimiser (Λ := r ^ 2 / α.area) (v.const.inf (v.const_space m) n) (by positivity) (T.K v.pt α ⊔ A)
  generalize minimiser v.const (r ^ 2 / α.area) (T.space ⊓ N) (T.K v.pt α ⊔ A) = Y at i
  have y := i.le.trans inf_le_left
  have j := j v ⟨le_rfl, le_rfl⟩ rfl Y i.mem (by simpa using y)
  rw [show T.mark v.pt α A = T.space ⊓ (T.K v.pt α ⊔ A) by rw [inf_comm, sup_inf_assoc_of_le _ (T.K_le ..)]; simp [Frame.mark], Hulls.excess_inf_right_of_le₂ y] at j
  rw [pad, sys_mul T.on_space (T.on_K ..) oN oA, Sys.hull_sys, excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) oN oA, S.exc_K f', i.eq, mul_comm T.unit,
    mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ z.ne', div_le_iff₀ (by positivity)] at b
  have c := mul_le_mul_of_nonneg_right h (div_nonneg (exc_nonneg Y (T.K v.pt α ⊔ A)) z.le)
  grw [rawHull_le l i.mem]
  linear_combination b + Λ * j + c + small

theorem DegLe.hull_le_of_cell (x : v.DegLe (sys N A) d) (e : S.IsCell E) (f : S.bound * E.peak ≤ 1) (one : 1 ≤ t) (l : 0 ≤ Λ) :
    (sys N A).hull v.const Λ ≤ (1 + (t + 1) * d) / E.area + Λ * (d / t + 2 * (v.acts E A A / exc N A)) := by
  have ⟨n, a, rank⟩ := Sys.over_sys.1 x.over
  obtain ⟨U, c, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨T, m, w, off⟩ := v.exists_frame_off c one_pos
  replace oN := On.compl oN off; replace oA := On.compl oA off
  replace f : S.Fits T E := ⟨v.subset m, e.small, w ▸ f⟩
  have u := T.unit_pos; have z := e.pos
  have s : 0 ≤ Λ * E.area / t := by positivity
  have b := x.rawHull_jets_le (r := t + Λ * E.area / t) m f oN oA (by linarith) l
    (by nlinarith [div_mul_cancel₀ (Λ * E.area) (show t ≠ 0 by positivity)])
  have k : exc (v.jets T E A) (T.K v.pt E ⊔ A) ≤ 2 * (T.unit * E.area * v.acts E A A) := v.dist_jets_mark m f ⟨a, oA⟩ ▸
    (excess_mono₃ le_rfl (sup_le_sup (by simp) inf_le_left)).trans (excess_le_dist₂ _ (T.mark v.pt E A))
  refine (Sys.hull_le_mul v.rich (Sys.source_mem_sys.2 n) (v.over_pad m f e.ne_zero) l).trans ?_
  rw [mul_comm (sys N A), pad, sys_mul T.on_space (T.on_K ..) oN oA, Sys.hull_sys, excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) oN oA, S.exc_K f]
  grw [unnormalisedHull_le_add_kernel l _ _ (v.jets T E A), b, k, w]
  exact le_of_eq (by field_simp; ring)

theorem Holder.polynomial_of_degLe (h : v.Holder B) (x : v.DegLe (sys ⊤ B) d) : v.Polynomial (sys ⊤ B) := fun k => by
  obtain ⟨C, h⟩ := h
  have ⟨_, b, rank⟩ := Sys.over_sys.1 x.over
  have d0 := x.nonneg
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨(k + 2) * (C + 1) + 2, ?_⟩
  filter_upwards [cast.eventually_ge_atTop 1, cast.eventually_ge_atTop (1 + 3 * d + 2 / exc ⊤ B),
    (tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_pow_atTop (n := k + 2) (by simp)).comp cast)).eventually
      (h _ (S.thin_isCell.and ((tendsto_peak_thin.const_mul S.bound).eventually_le_const (u := 1) (by simp))))] with m one big ⟨E, ⟨e, f⟩, area, acts⟩
  dsimp only [Function.comp] at area acts
  have t := one_le_pow₀ (n := k + 2) one; have z := e.pos
  have var := v.jetVar_pow_le e x.over m
  have y := x.pow m
  obtain ⟨N, A, s⟩ := (sys ⊤ B ^ m).exists_rep
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size s).ge)
  rw [← s] at var y ⊢
  rw [jetVar_sys e b, jetVar_sys e (Sys.over_sys.1 y.over).2.1, top_inf_eq, top_inf_eq] at var
  have num : 1 + ((m : ℝ) ^ (k + 2) + 1) * (m * d) ≤ m ^ (k + 2) * m * (1 + 2 * d) := by
    linear_combination one_le_mul_of_one_le_of_one_le t one + m * d * t
  grw [y.hull_le_of_cell e f t (by positivity), var, acts, num, ← area]
  calc _ = (m : ℝ) ^ ((k + 2) * (C + 1) + 1) * (1 + 3 * d + 2 / exc ⊤ B) := by rw [inv_pow]; field_simp; ring
    _ ≤ _ := by rw [_root_.pow_succ _ (_ * _ + 1)]; gcongr

theorem Holder.polynomial (h : v.Holder B) (d : (v.degreeGauge 0).IsBoundedOnFrames B C) : v.Polynomial (sys ⊤ B) := by
  obtain rfl | n := eq_or_ne B ⊤
  · exact fun _ => ⟨0, (eventually_ne_atTop 0).mono fun m z => by simp [Sys.hull_eq_div, z]⟩
  obtain ⟨K, -, k⟩ := v.exists_degLe_of_deficit
  exact h.polynomial_of_degLe (k d.1 n fun T m o => (le_div_iff₀' T.width_pos).2 (d.2 T ⟨m, T.width_pos.le⟩ o))

end SteinbergRankThree.Surface.Var
