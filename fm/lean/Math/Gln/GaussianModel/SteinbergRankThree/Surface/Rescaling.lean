import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.RescaledLimits
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Divisor Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {t : ℝ}

@[simps] def Frame.rescale (T : Frame Ω G P) (p : 0 < t) : Frame Ω G P :=
  { T with
    K x ψ := T.K x (t • ψ)
    width := T.width / t
    unit := T.unit * t ^ 2
    width_pos := div_pos T.width_pos p
    unit_pos := mul_pos T.unit_pos (pow_pos p 2)
    on_K _ _ := T.on_K ..
    rk_space := by rw [T.rk_space]; field_simp
    K_zero := by simp [scale_zero, T.K_zero]
    K_sup := by simp [scale_sup, T.K_sup]
    K_smul := by simp [scale_about, T.K_smul]
    exc_le x _ _ l := (T.exc_le x (scale_mono t l)).trans_eq (by simp only [area_smul, max_eq_left p.le]; ring) }

variable [Complete Ω]

@[simp] theorem Frame.D_rescale (T T' : Frame Ω G P) (p : 0 < t) (ψ) : (T.rescale p).D (T'.rescale p) ψ = T.D T' (t • ψ) := by
  refine le_antisymm (le_D.2 ⟨(T.rescale p).D_le _ ψ, fun x A B i => ?_⟩) (le_D.2 ⟨T.D_le T' _, fun x _ _ i => T.D_le_box T' x (i.smul t)⟩)
  simpa [Frame.box, scale_scale, p.le, p.ne'] using (T.rescale p).D_le_box (T'.rescale p) x (i.smul t⁻¹)

namespace Frames
omit [Complete Ω]

@[simps] def rescale (S : Frames Ω G P) (p : 0 < t) : Frames Ω G P := { S with frames := (·.rescale p) '' S.frames }

variable {S : Frames Ω G P} {p : 0 < t} {U : Frame Ω G P} {ψ : Profile G}

theorem Fits.of_rescale (f : (S.rescale p).Fits U ψ) : ∃ T : Frame Ω G P, T.rescale p = U ∧ S.Fits T (t • ψ) := by
  obtain ⟨T, m, rfl⟩ := f.mem
  exact ⟨T, rfl, m, (tsupport_smul_subset ..).trans f.small, by simpa [le_div_iff₀' p, p.le, mul_left_comm t] using f.wide⟩

theorem IsStar.of_rescale {ι} [Fintype ι] {M} {α : ι → Profile G} (s : (S.rescale p).IsStar U M α) :
    ∃ (T : Frame Ω G P) (L : ι → Frame Ω G P), T.rescale p = U ∧ (fun i => (L i).rescale p) = M ∧ S.IsStar T L (t • α ·) := by
  obtain ⟨T, m, rfl⟩ := s.mem
  choose L r f using fun i => (s.fits i).of_rescale
  obtain rfl := funext r
  exact ⟨T, L, rfl, rfl, m, by simpa [le_div_iff₀' p, p.le, mul_left_comm t, ← mul_sum] using s.wide, f, s.root, s.leaves⟩

end Frames

@[simps toFrames] def Surface.rescale (S : Surface Ω G P) (p : 0 < t) : Surface Ω G P where
  toFrames := S.toFrames.rescale p
  one_le_bound := S.one_le_bound
  nhd_mem := S.nhd_mem
  compact_nhd := S.compact_nhd
  exists_frame q := have ⟨T, m, w⟩ := S.exists_frame (mul_pos q p); ⟨_, ⟨T, m, rfl⟩, (div_eq_iff p.ne').2 w⟩
  translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.translate_mem m g, rfl⟩
  move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.move_mem m g, rfl⟩
  exc_K f x := by obtain ⟨T, rfl, u⟩ := f.of_rescale; simpa [p.le, mul_assoc] using S.exc_K u x
  le_layer f f' d x _ _ _ _ l k := by
    obtain ⟨T, rfl, u⟩ := f.of_rescale; obtain ⟨T', rfl, v⟩ := f'.of_rescale
    rw [Frame.D_rescale]
    exact S.le_layer u v d x (scale_mono t l) (by simpa [p.le, p, ← mul_sub, ← mul_add] using k)
  mul_le_of_cover s f f' d c w x _ _ k := by
    obtain ⟨T, rfl, u⟩ := f.of_rescale; obtain ⟨T', rfl, v⟩ := f'.of_rescale
    rw [Frame.D_rescale]
    exact S.mul_le_of_cover s u v d ((tsupport_smul_subset ..).trans c) (by simpa [le_div_iff₀' p, p.le, mul_left_comm t] using w) x
      (by simpa [p.le, p, ← mul_sub, ← mul_add] using k)
  grids s := by
    obtain ⟨δ, d, w, h⟩ := S.grids s
    refine ⟨δ, d, w, ?_⟩
    rintro r q _ ⟨T, m, rfl⟩ l
    obtain ⟨n, x, a, b⟩ := h _ (mul_pos p q) T m (by simpa [le_div_iff₀' p, mul_assoc] using l)
    rw [← scale_scale p.le, area_smul, max_eq_left p.le] at b
    exact ⟨n, x, by simpa [div_div] using a, b.trans_eq' (by rw [Frame.rescale_unit]; ring)⟩
  connected n := (S.connected n).imp fun c h w q => have ⟨T, m, e, z⟩ := h _ (mul_pos p q)
    ⟨_, ⟨T, m, rfl⟩, by simp [e, p.ne'], by simpa [scale_scale p.le, mul_left_comm t] using z⟩
  star_le s := by
    obtain ⟨T, L, rfl, rfl, u⟩ := s.of_rescale
    simp only [Frame.D_rescale]
    refine (S.star_le u).trans_eq (congrArg₂ _ ?_ (by simp [p.le, mul_assoc]))
    simp [mul_assoc, ← mul_pow, mul_add, mul_sum, mul_div_cancel₀, p.ne', p.le, mul_left_comm t]
  lists w₀ w α ε e := by
    obtain ⟨n, β, a, b, h⟩ := S.lists w₀ w α ε e
    refine ⟨n, β, a, b, fun r q U M s => ?_⟩
    obtain ⟨T, L, rfl, rfl, u⟩ := s.of_rescale
    simpa [div_eq_iff p.ne', mul_comm _ t, scale_scale p.le, mul_pow, mul_assoc, (mul_pos p q).le, q.le]
      using h _ (mul_pos p q) T L (by simpa only [scale_scale p.le] using u)

end SteinbergRankThree
