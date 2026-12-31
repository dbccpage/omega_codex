import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {ι : Type} [Fintype ι] {T : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G} {U : Level G} {X : Sys Ω} {ε η w : ℝ}

structure StarAt (U : Level G) (T : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Profile G) : Prop where
  level : S.nhd ∈ 𝓝ˢ (U : Set G)
  root : T ∈ v.frames
  leaf (i) : L i ∈ v.frames
  fits (i) : S.Fits (L i) (α i)
  fixes (i) : U.Fixes (α i)
  ne_zero (i) : α i ≠ 0
  wide : S.bound * ∑ i, (α i).peak < T.width

variable {v} in
theorem StarAt.le_hull (s : v.StarAt U T L α) (h : T.width + ∑ i, (L i).width = w) (e : 0 < ε) : ∀ᶠ β : Profile G in U.thin, ∀ Λ ≥ 0,
    min Λ (w ^ 2) - 14 * w * (S.bound * ∑ i, (α i).peak) - ε ≤ β.area * (v.pad T β * ∏ i, v.pad (L i) (α i)).hull v.const (Λ / β.area) :=
  (Leaves.le_hull s.level T.width_pos ⟨s.leaf, s.fits, s.fixes, s.ne_zero⟩ h rfl s.wide.le e).mono fun _ h => h T s.root rfl

theorem le_hull_pad (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (m : T ∈ v.frames) (e : 0 < ε) :
    ∀ᶠ β : Profile G in U.thin, T.width ^ 2 - ε ≤ β.area * (v.pad T β).hull v.const (T.width ^ 2 / β.area) :=
  (StarAt.le_hull (v := v) (ι := Empty) (L := nofun) (α := nofun) ⟨u, m, nofun, nofun, nofun, nofun, by simp [T.width_pos]⟩ rfl e).mono
    fun _ h => by simpa using h _ (sq_nonneg T.width)

theorem width_pad' {ψ} (m : T ∈ v.frames) (f : S.Fits T ψ) (z : ψ ≠ 0) (u : U.Fixes ψ) : v.Width U (v.pad T ψ) (3 * T.width) :=
  (width_pad m f z u).mono (by linarith [f.wide])

def pads (U : Level G) (η : ℝ) : Filter (Sys Ω × ℝ) := ⨆ (T ∈ v.frames) (_ : T.width = η), U.thin.map fun α => (v.pad T α, 1 / α.area)

variable {v} in
theorem eventually_pads {Q : Sys Ω × ℝ → Prop} :
    (∀ᶠ p in v.pads U η, Q p) ↔ ∀ T ∈ v.frames, T.width = η → ∀ᶠ α in U.thin, Q (v.pad T α, 1 / α.area) := by
  simp only [pads, eventually_iSup, eventually_map]

@[simps const field Width pads] def polarised [IsRich Ω] (U : Level G) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : Hodge.Polarised Ω where
  const := v.const
  field := v.fieldAt U
  le := v.const_le_fieldAt U
  packings := v.rich.packings
  swaps := v.rich.swaps_iff_le_exchangeable.2 ((v.fieldAt_le_field U).trans v.field_le_overfield_const)
  Width := v.Width U
  width_over := Width.over
  width_nonneg := Width.nonneg
  width_one := .one
  width_mono := .mono
  width_mul := .mul
  pads := v.pads U
  pads_neBot p := let ⟨T, m, e⟩ := v.exists_frame p
    ⟨fun h => (eventually_pads.1 (eventually_false_iff_eq_bot.2 h) T m e).exists.choose_spec⟩
  pad_width := ⟨3, fun η _ => eventually_pads.2 fun T m e => by
    filter_upwards [S.level_fits u (v.subset m), U.thin_ne_zero, U.thin_fixes] with α f z x
    exact ⟨e ▸ v.width_pad' m f z x, one_div_pos.2 (Divisor.area_pos.2 z)⟩⟩
  full _ d := eventually_pads.2 fun T m e => by
    filter_upwards [v.le_hull_pad u m d, U.thin_ne_zero] with α h z
    rwa [one_div_mul_eq_div, one_div_mul_eq_div, div_le_iff₀' (Divisor.area_pos.2 z), ← e]
  bound {X w η η' σ Λ} n x p p' s s1 l := eventually_pads.2 fun T' m' e' => by
    have lim : Tendsto (fun α : Profile G => (η + (n * (η' + 2 * S.bound * α.peak) + w / σ)) ^ 2) U.thin (𝓝 ((η + n * η' + w / σ) ^ 2)) :=
      (Continuous.tendsto' (f := fun t => (η + (n * (η' + 2 * S.bound * t) + w / σ)) ^ 2) (by fun_prop) _ _ (by ring)).comp U.tendsto_peak
    filter_upwards [S.level_fits u (v.subset m'), U.thin_ne_zero, U.thin_fixes,
      lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos (mul_pos s l))))] with α f z i k
    refine eventually_pads.2 fun T m e => ?_
    filter_upwards [(((width_pad m' f z i).pow n).mul (x.mono (le_div_self x.nonneg s s1))).hull_le u p
      (ε := σ * Λ / 2 / (1 + Λ)) (by positivity), U.thin_ne_zero] with β h z
    rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀' (Divisor.area_pos.2 z), mul_assoc]
    rw [e'] at h
    linarith [h T m e Λ l.le, div_mul_cancel₀ (σ * Λ / 2) (show 1 + Λ ≠ 0 by positivity)]

end SteinbergRankThree.Surface.Var
