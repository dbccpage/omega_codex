import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.NarrowSystems
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  [v.Twists] {Φ : Type} [Group Φ] [TopologicalSpace Φ] {ε w η : ℝ}

namespace Symmetries
variable {R : v.Symmetries Φ} (h : R.ThickPointsRational) (f : R.HasFractions) (k : v.Corrects) (b : HasBalls G)
include h f k b

theorem thin_tighten (t) (p : 0 < ε) (w0 : 0 < w) (η0 : 0 < η) : ∀ᶠ α in thin G, ∀ {X d}, R.Has t (ε / 3) w α X → R.DegLe t X d →
    ∃ᶠ β in thin G, ∃ Y, R.IsTight t ε w (d + η) β Y ∧ R.DegLe t Y (d + η) := by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨ρ, ρ0, pads⟩ := exists_pads h f k b t third
  obtain ⟨C, c, thins⟩ := k.thin
  filter_upwards [R.thin_all (t := t) fun _ _ => thins,
    (tendsto_peak_thin.const_mul C).eventually_le_const (u := min w (η / ρ)) (by rw [mul_zero]; positivity)] with α thins l X d has deg
  refine (pads _ (div_pos η0 ρ0)).mp ?_
  filter_upwards [R.thin_all fun φ m => thins φ m _ third, R.thin_all (t := t) fun φ _ => v.thin_mul_bundle (R.over_conj φ has.over) third]
    with β thins still ⟨Y, tight, narrow⟩
  rw [mul_div_cancel₀ _ ρ0.ne'] at tight narrow
  rw [le_min_iff] at l
  refine ⟨X * Y, ⟨⟨has.over.mul tight.over, fun {φ} m => ?_⟩, fun {φ} m => ?_⟩, deg.mul narrow⟩ <;> rw [R.conj_mul φ has.over tight.over]
  · refine (thins φ m ?_ ?_ (has.has m) (tight.has m)).mono (by linarith) <;> rw [Scaling.peak_app] <;> nlinarith [R.scale_pos φ]
  · obtain ⟨T, mem, Z, fits, z, i⟩ := tight.free m
    exact ⟨T, mem, _, fits, ((deg.le m).mul z).mono (by linarith), ((i.mul_left _).trans (still φ m T mem fits Z z.over)).mono (by linarith)⟩

theorem coarsens : R.Coarsens := fun t ε p => by
  obtain ⟨δ, δ0, jets⟩ := v.thin_has_jets p
  refine ⟨δ / 3, by positivity, fun w w0 η η0 ψ n small fits => ?_⟩
  filter_upwards [thin_tighten h f k b t δ0 w0 η0] with α tight X d c has deg adds
  obtain rfl | ⟨χ, mem⟩ := t.eq_empty_or_nonempty
  · exact ⟨X, ⟨has.over, by simp⟩, has.over, by simp⟩
  have cell φ (m : φ ∈ t) : S.IsCell ((R.scaling φ).app ψ) := ⟨subset_of_mem_nhdsSet (small φ m), R.app_ne_zero φ n⟩
  obtain ⟨β, ⟨Y, tight, deg⟩, jets⟩ := ((tight has deg).and_eventually (R.thin_all fun φ m => jets (small φ m) (cell φ m).ne_zero)).exists
  obtain ⟨Z, j⟩ := h.exists_isJetSys (cell χ mem) (R.conj_over χ deg.over)
  have key {φ} (m : φ ∈ t) : v.IsJetSys ((R.scaling φ).app ψ) (R.conj φ Y) (R.conj φ (R.conj χ⁻¹ Z)) := by
    have := j.conj (φ := χ⁻¹ * φ)
    rw [← R.app_mul, ← R.mul_conj _ _ deg.over, mul_inv_cancel_left, R.mul_conj _ _ j.over] at this
    exact this (cell φ m)
  refine ⟨R.conj χ⁻¹ Z, ⟨R.conj_over _ j.over, fun {φ} m => ?_⟩, R.conj_over _ j.over, fun {φ} m => ?_⟩
  · obtain ⟨T, mem, U, f, u, i⟩ := tight.free m
    exact jets φ m (by rw [Scaling.peak_app]; nlinarith [R.scale_pos φ]) (tight.has m) mem f u.over i (key m)
  · rw [mul_add]; exact (key m).degLe (adds φ m) (deg.le m)

end Symmetries

theorem Setting.nearFrames_of_reaches (R : v.Setting Φ) (h : R.ThickPointsRational) (f : R.HasFractions) (k : v.Corrects) (b : HasBalls G)
    (n : HasConnectedFamily v.frames) (r : ∀ t, ∀ ρ > 1, R.Reaches t ρ) : R.NearFrames :=
  R.nearFrames_of_tight h k n fun t w w0 ε p => by
    obtain ⟨α, ⟨X, has, deg⟩, tight⟩ := ((r t (1 + ε / 2) (by linarith) w w0 (ε / 3) (by positivity)).and_eventually
      (Symmetries.thin_tighten h f k b t p w0 (show 0 < ε / 2 * w by positivity))).exists
    exact (tight has deg).mono fun β ⟨Y, y, _⟩ => ⟨Y, by convert y using 1; ring⟩

end SteinbergRankThree.Surface.Var
