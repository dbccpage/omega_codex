import Gln.GaussianModel.RankTwo.Planes.Sheets.CongruenceLevels
import Gln.GaussianModel.RankTwo.Planes.Directions

noncomputable section
namespace RankTwoForms.Planes.Sheets
open GaussianFoundations Maass Lattices Real Finset Filter NumberField IsDedekindDomain Matrix
open NumberField.HeightOneSpectrum (adicAbv adicAbv_natCast_le_one)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {B : G} {s w : Leg} {h lip : ℝ} {d : ℕ}

theorem Tied.integers {D : Depths} {x y : ℕ} (m : D.Divides ⌊(s : ℝ) / w⌋₊ (y - x)) (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (le : V ≤ (h * w) • depthDiv W D) :
    Tied W V h lip d ⟨B, s, w, y⟩ ⟨B, s, w, x⟩ 1 := by
  rw [← map_natCast datum.emb x, ← map_natCast datum.emb y]
  refine directions _ _ _ D.support D l k (fun 𝔭 z => ⟨(m 𝔭).1, fun k l => ⟨by simpa using abs_choose_int (𝔭 := 𝔭) y k, ?_⟩⟩)
    (by simpa only [depthDiv_eq, smul_sum, smul_smul] using le) (.inl rfl)
  refine le_of_mul_le_mul_left ((abs_choose_sub (adicAbv_natCast_le_one ..) (adicAbv_natCast_le_one ..) k).trans
    (((m 𝔭).2 (Finsupp.mem_support_iff.1 z)).trans ?_)) ((adicAbv Fld 𝔭).pos (mod_cast k.factorial_ne_zero))
  obtain ⟨n, e⟩ := Nat.factorial_dvd_factorial (Nat.le_floor l)
  gcongr 1
  rw [e, Nat.cast_mul, Spot.abs, map_mul]; exact mul_le_of_le_one_right (apply_nonneg ..) (adicAbv_natCast_le_one ..)

theorem eventually_bound (B : G) (l : (w : ℝ) ≤ s) : ∀ᶠ ζ : ℕ in atTop, Problem.Bound ⟨B, s, w, ζ⟩ (3 * s * log ζ) := by
  have t := two_le_size B
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * size B), ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    s.pos).eventually_ge_atTop (w * log (2 + column B 0 * fldRoot (s / w)))] with ζ b (c : _ ≤ _ * log ζ)
  refine ⟨1, size B * ζ + size B, ⟨one_ne_zero, isIntegral_one, by simpa using isIntegral_natCast ζ, fun 𝔭 k p _ _ => ⟨1, fun m => ?_, ?_⟩⟩, fun σ v _ i => ?_, ?_⟩
  · simp [(Ideal.eq_top_iff_one 𝔭).2 m, Nat.not_prime_one] at p
  · simpa [Ring.choose_natCast] using isIntegral_natCast (ζ.choose k)
  · simp only [map_one, one_mul, map_natCast]
    grw [norm_add_le, norm_mul, Adele.norm_apply_le, Adele.norm_apply_le, abs_le_size, abs_le_size, Complex.norm_natCast]
  have : log (2 + (size B * ζ + size B) / fldRoot (s / w)) ≤ log (ζ ^ 2) :=
    log_le_log (by positivity) (by grw [div_le_self (by positivity) (Problem.one_le_root l)]; nlinarith)
  dsimp only; grw [this, c, log_pow]; push_cast; linarith

end RankTwoForms.Planes.Sheets
