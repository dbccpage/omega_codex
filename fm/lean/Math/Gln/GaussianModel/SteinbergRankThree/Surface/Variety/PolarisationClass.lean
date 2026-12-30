import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Points
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
noncomputable section
namespace SteinbergRankThree.Surface.Var.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (s : v.Stage) {T : Frame Ω G P} {ψ : Profile G} {X : Sys Ω} {η w : ℝ}

theorem volume_le_of_hull (h : ∀ (m : ℕ), ∀ η > 0, ∀ ε > 0, ∃ T ∈ v.frames, T.width = η ∧ ∃ᶠ β : Profile G in s.level.thin, ∀ Λ ≥ 0,
    β.area * (v.pad T β * X ^ m).hull v.const (Λ / β.area) ≤ (η + m * w) ^ 2 + ε + ε * Λ) : s.variety.cls X ⬝ s.variety.cls X ≤ w ^ 2 := by
  by_cases x : s.variety.Finite X; swap
  · simp [cls_of_not x, sq_nonneg]
  have n := cls_dot_nonneg (V := s.variety) X X
  have vol := hasVolume x _ n
  generalize s.variety.cls X ⬝ s.variety.cls X = c at *
  refine ge_of_tendsto (f := fun ε : ℝ => w ^ 2 + ε * (c + 2)) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  refine ge_of_tendsto (f := fun η : ℝ => (η + w) ^ 2 + ε * (c + 2)) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [vol ε e, self_mem_nhdsWithin] with η vol (p : 0 < η)
  obtain ⟨m, vol, one⟩ := (vol.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨T, t, width, h⟩ := h m (η * m) (by positivity) ε e
  obtain ⟨β, h, vol⟩ := (h.and_eventually (s.eventually_pads.1 vol T t width)).exists
  replace h := h (m ^ 2 * c) (by positivity)
  replace vol := (abs_le.1 vol).1
  simp only [variety_const, min_self, one_div_mul_eq_div, div_mul_eq_mul_div, div_div_eq_mul_div, one_mul] at vol
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at vol
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < m ^ 2)
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ one (n := 2)) e.le]

theorem volume_le (x : v.Width s.level X w) : s.variety.cls X ⬝ s.variety.cls X ≤ w ^ 2 := s.volume_le_of_hull fun m _ p _ e =>
  let ⟨T, t, w⟩ := v.exists_frame p
  ⟨T, t, w, ((x.pow m).hull_le s.small p e).frequently.mono fun _ h => h T t w⟩

variable {s}

theorem Fits.width (f : s.Fits T ψ) : v.Width s.level (v.pad T ψ) (T.width + 2 * S.bound * ψ.peak) := width_pad f.mem f.fits f.ne_zero f.fixes

theorem Fits.finite (f : s.Fits T ψ) : s.variety.Finite (v.pad T ψ) := .of_width f.width

variable (s)

omit [IsRich Ω] [v.Pointed] in
theorem tendsto_width (w : ℝ) : Tendsto (fun α : Profile G => w + 2 * S.bound * α.peak) s.level.thin (𝓝 w) := by
  simpa using (s.level.tendsto_peak.const_mul (2 * S.bound)).const_add w

theorem tight : ∀ η > 0, ∀ η' > 0, ∀ ε > 0, ∀ᶠ q in s.variety.pads η', ∀ᶠ p in s.variety.pads η,
    s.variety.cls (p.1 * q.1) ⬝ s.variety.cls (p.1 * q.1) ≤ (η + η') ^ 2 + ε := by
  refine fun η _ η' _ ε e => s.eventually_pads.2 ?_
  rintro T' m' rfl
  filter_upwards [s.thin_fits m', (((s.tendsto_width T'.width).const_add η).pow 2).eventually_lt_const (lt_add_of_pos_right _ e)] with α f' l
  refine s.eventually_pads.2 ?_
  rintro T m rfl
  filter_upwards [s.thin_fits m, (((s.tendsto_width _).add_const _).pow 2).eventually_le_const l] with β f
  exact (s.volume_le (f.width.mul f'.width)).trans

theorem exists_H : ∃ H, Nef H ∧ H ⬝ H = 1 ∧ ∀ η > 0, Tendsto (fun p => s.variety.cls p.1) (s.variety.pads η) (𝓝 (η • H)) :=
  s.isSharp.exists_polarisation s.tight

def H : s.variety.Cl := s.exists_H.choose

theorem nef_H : Nef s.H := s.exists_H.choose_spec.1

@[simp] theorem H_dot_H : s.H ⬝ s.H = 1 := s.exists_H.choose_spec.2.1

theorem tendsto_pads (p : 0 < η) : Tendsto (fun p => s.variety.cls p.1) (s.variety.pads η) (𝓝 (η • s.H)) := s.exists_H.choose_spec.2.2 η p

theorem timelike_H : Timelike s.H := s.nef_H.timelike (by simp)

instance : Fact (Timelike s.H) := ⟨s.timelike_H⟩

theorem tendsto_pad (m : T ∈ v.frames) : Tendsto (fun α => s.variety.cls (v.pad T α)) s.level.thin (𝓝 (T.width • s.H)) :=
  fun _ h => s.eventually_pads.1 (s.tendsto_pads T.width_pos h) T m rfl

theorem degree_le_of_volume {a : s.variety.Cl} (h : ∀ t > (0 : ℝ), (a + t • s.H) ⬝ (a + t • s.H) ≤ (w + t) ^ 2) : s.H ⬝ a ≤ w := by
  by_contra! l
  obtain ⟨t, p, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (sub_pos.2 l)).eventually_gt_atTop ((w ^ 2 - a ⬝ a) / 2))).exists
  have := h t p
  simp only [add_dot, dot_add, smul_dot, dot_smul, H_dot_H, dot_comm a s.H, id] at this k
  linarith

theorem degree_le (x : v.Width s.level X w) : s.H ⬝ s.variety.cls X ≤ w := s.degree_le_of_volume fun t p => by
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  refine le_of_tendsto_of_tendsto (((continuous_id.hodgeDot continuous_id).tendsto _).comp ((s.tendsto_pad m).const_add _))
    (((s.tendsto_width _).const_add w).pow 2) ((s.thin_fits m).mono fun α f => ?_)
  simpa only [cls_mul (V := s.variety) (.of_width x) f.finite, Function.comp_apply, id] using s.volume_le (x.mul f.width)

theorem exists_norm_le : ∃ C ≥ 0, ∀ X, ‖s.variety.cls X‖ ≤ C * (s.H ⬝ s.variety.cls X) := by
  obtain ⟨C, p, h⟩ := s.timelike_H.exists_norm_le
  refine ⟨√(2 * C), by positivity, fun X => le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (by simpa using s.nef_H.nonneg X))⟩
  have := h (s.variety.cls X)
  rw [mul_pow, Real.sq_sqrt (by positivity)]; rw [H_dot_H] at this
  linarith [mul_nonneg p.le (cls_dot_nonneg (V := s.variety) X X)]

end SteinbergRankThree.Surface.Var.Stage
