import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Cell
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls Stars Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Frame Ω G P} {E : Profile G} {Y : Ω.Sub Unit} {ε : ℝ}

theorem one_sub_mul_rk_space_le_exc_add (m : T ∈ v.frames) (f : S.Fits T E) (z : E ≠ 0) (s : tsupport E.star ⊆ S.nhd) (w : 18 * (S.bound * E.peak) ≤ ε * T.width)
    (y : v.const Y) (l : Y ≤ T.space) : (1 - ε) * rk T.space ≤ exc T.space Y + T.width ^ 2 / E.area * exc Y (T.K v.pt E) := by
  have h := transfer (S := S) (ι := Empty) (L := nofun) (α := nofun) (φ := nofun) (w := T.width) (p := S.bound * E.peak) (Y := Y)
    (c := exc Y (T.K v.pt E)) ⟨f.mem, by simp [T.width_pos.le], nofun, nofun, nofun⟩ (by simp) (by simp) f.wide f z s nofun nofun
    (by simpa [spaces]) fun x => by
      simpa [Stars.kernels] using
        v.excess_kernels_le_generic (L := fun _ : Unit => T) (α := fun _ => E) (fun _ => m) (fun _ => f) Subsingleton.pairwise y x
  simp only [spaces, Stars.jets, Finset.univ_eq_empty, Finset.inf_empty, Finset.prod_empty, inf_top_eq, mul_one] at h
  have a := Divisor.area_pos.2 z; have u := T.unit_pos; have o := T.width_pos; have k := f.wide
  have c := (excess_mono₃ l le_rfl).trans (S.exc_K f v.pt).le
  have n : 0 ≤ S.bound * E.peak := mul_nonneg (by linarith [S.one_le_bound]) E.peak_nonneg
  generalize S.bound * E.peak = p at *
  rw [T.rk_space, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ a]
  have h₁ := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ p * (T.width + p))
  have h₂ := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ T.unit * E.area * p)
  have h₃ := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ T.unit * E.area * T.width)
  linarith [(by positivity : 0 ≤ T.unit * E.area * p ^ 2)]

theorem eventually_le_rawHull (e : S.IsCell E) (s : tsupport E.star ⊆ S.nhd) (p : 0 < ε) : ∀ᶠ w : ℝ in atTop, ∀ T ∈ v.frames, T.width = w →
    S.Fits T E ∧ (1 - ε) * rk T.space ≤ rawHull v.const (w ^ 2 / E.area) T.space (T.K v.pt E) := by
  filter_upwards [eventually_ge_atTop (S.bound * E.peak), eventually_ge_atTop (18 * (S.bound * E.peak) / ε)]
  rintro _ a b T m rfl
  have f : S.Fits T E := ⟨v.subset m, e.small, a⟩
  exact ⟨f, le_unnormalisedHull_of_le (v.const_space m) (div_nonneg (sq_nonneg _) e.pos.le) fun Y => v.one_sub_mul_rk_space_le_exc_add m f e.ne_zero s ((div_le_iff₀' p).1 b)⟩

theorem eventually_le_mul_exc_space_inf_add (e : S.IsCell E) (s : tsupport E.star ⊆ S.nhd) (p : 0 < ε) : ∀ᶠ w : ℝ in atTop, ∀ T ∈ v.frames, T.width = w →
    ∀ {Q Y : Ω.Sub Unit}, v.const Q → On T.sitesᶜ Q → v.const Y →
      (1 - ε) * (T.unit * E.area * rk Q) ≤ E.area / w ^ 2 * exc (T.space ⊓ Q) Y + exc Y (T.K v.pt E) := by
  filter_upwards [v.eventually_le_rawHull e s p]
  rintro _ h T m rfl Q Y q o y
  have := e.pos; have := T.width_pos
  have k := mul_le_mul_of_nonneg_right (h T m rfl).2 (rk_nonneg Q)
  rw [← unnormalisedHull_inf_const v.rich (by positivity) (v.const_space m) q T.on_space (T.on_K ..) o, T.rk_space] at k
  convert mul_le_mul_of_nonneg_left (k.trans (rawHull_le (by positivity) y)) (by positivity : 0 ≤ E.area / T.width ^ 2) using 1 <;> field_simp

end SteinbergRankThree.Surface.Var
