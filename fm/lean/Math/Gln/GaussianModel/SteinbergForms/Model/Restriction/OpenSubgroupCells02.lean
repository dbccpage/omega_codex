import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.CellDependence
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Plateau

noncomputable section

namespace SteinbergForms.OpenHom
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Set

variable {H G : DimGroup} (f : OpenHom H G) {ψ φ : Cell H}

@[simp] theorem push_eq_zero : f.push ψ = 0 ↔ ψ = 0 := not_iff_not.1 (by simp only [← Ne.eq_def, ← Cell.peak_pos, peak_push])

theorem tendsto_one : Tendsto f (𝓝 1) (𝓝 1) := f.isOpenEmbedding.continuous.tendsto' 1 1 (map_one _)

theorem comap_smallSets : (𝓝 (1 : G)).smallSets.comap (f '' ·) = (𝓝 1).smallSets := by
  rw [← smallSets_comap_eq_comap_image, f.isOpenEmbedding.nhds_eq_comap, map_one]

theorem comap_thin : G.thin.comap f.push = H.thin := by
  simp only [DimGroup.thin, comap_inf, comap_comap, comap_principal, ← f.comap_smallSets, Function.comp_def, supp_push, peak_push]
  congr; ext; simp

theorem map_thin : H.thin.map f.push = G.thin := f.comap_thin ▸ map_comap_of_mem
  ((Cell.thin_support (f.isOpenEmbedding.2.mem_nhds ⟨1, map_one _⟩)).mono fun _ s => ⟨_, f.push_pull fun _ _ m => s (Cell.mem_supp m)⟩)

theorem eventually_thin {p : Cell G → Prop} : (∀ᶠ α in G.thin, p α) ↔ ∀ᶠ α in H.thin, p (f.push α) := f.map_thin ▸ .rfl
theorem frequently_thin {p : Cell G → Prop} : (∃ᶠ α in G.thin, p α) ↔ ∃ᶠ α in H.thin, p (f.push α) := f.map_thin ▸ .rfl

theorem volume_image (s : Set H) : volume.real (f '' s) = volume.real s := by
  rw [Measure.real, ← f.isOpenEmbedding.measurableEmbedding.comap_apply, f.comap_volume]; rfl

theorem exists_profile (a : Profile H) : ∃ b : Profile G, (∀ u, b (f u) = a u) ∧ ∀ u ∉ range f, b u = 0 := by
  have e u : Function.extend f a 0 (f u) = a u := f.isOpenEmbedding.injective.extend_apply ..
  have z u (h : u ∉ range f) : Function.extend f a 0 u = 0 := Function.extend_apply' _ _ _ h
  have c : Continuous (Function.extend f a 0) := continuous_iff_continuousAt.2 fun u => by
    by_cases h : u ∈ range f
    · obtain ⟨u, rfl⟩ := h
      exact f.isOpenEmbedding.continuousAt_iff.1 (by simpa only [Function.comp_def, e] using a.continuous.continuousAt)
    · exact EventuallyEq.continuousAt (mem_of_superset (f.isClosedEmbedding.2.compl_mem_nhds h) z)
  refine ⟨⟨Function.extend f a 0, Function.extend_nonneg (f := f) (g := a) (e := 0) a.nonneg le_rfl, fun x => c.comp (continuous_mul_const x), ?_⟩, e, z⟩
  rw [far_self, ← coclosedCompact_eq_cocompact]
  exact hasCompactSupport_iff_eventuallyEq.1 (a.hasCompactSupport.extend_zero f.isOpenEmbedding.continuous)

def profile (a : Profile H) : Profile G := (f.exists_profile a).choose

@[simp] theorem profile_apply (a u) : f.profile a (f u) = a u := (f.exists_profile a).choose_spec.1 u

theorem setOf_profile (a) {p : ℝ → Prop} (z : ¬p 0) : {u | p (f.profile a u)} = f '' {u | p (a u)} :=
  Subset.antisymm (fun u m => by
    obtain ⟨u, rfl⟩ : u ∈ range f := by_contra fun h => z ((f.exists_profile a).choose_spec.2 u h ▸ m)
    simpa using m) (by rintro _ ⟨u, m, rfl⟩; simpa)

theorem push_cube (a) : f.push (.cube a) = .cube (f.profile a) := Cell.ext fun u b => by
  simpa only [mem_push, Cell.mem_cube, mem_image, mem_ofPred] using (Set.ext_iff.1
    (f.setOf_profile a (p := fun t => b.Pos ∧ ∀ i, b i < t) fun h => (h.1 0).asymm (h.2 0)) u).symm

theorem tsupport_profile (a) : tsupport (f.profile a) = f '' tsupport a :=
  (congrArg closure (f.setOf_profile a (p := (· ≠ 0)) (by simp))).trans (f.isClosedEmbedding.closure_image_eq _)

theorem tendsto_profile : Tendsto f.profile (SteinbergRankThree.plateau H 1) (SteinbergRankThree.plateau G 1) := by
  have s := f.tsupport_profile
  refine .inf (.inf (tendsto_comap_iff.2 ?_) (tendsto_principal_principal.2 fun a h => ⟨fun e => h.1 ?_, fun u => le_of_not_gt fun l => ?_⟩))
    (tendsto_comap_iff.2 (tendsto_comap.congr fun a => ?_))
  · simpa only [← f.comap_smallSets, comap_comap, Function.comp_def, s] using tendsto_comap
  · ext u; simpa using congr($e (f u))
  · obtain ⟨u, m, -⟩ := (f.setOf_profile a (p := (1 < ·)) (by simp)).le l
    exact (h.2 u).not_gt m
  · rw [Function.comp, s, f.setOf_profile a (p := (· = 1)) (by simp), volume_image, volume_image]

theorem tendsto_plateau (t) : Tendsto f.push (H.plateau t) (G.plateau t) :=
  tendsto_map'_iff.2 ((tendsto_map.comp f.tendsto_profile).congr fun a => by simp [push_scale, push_cube])

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} (n : S.nhd ⊆ f.range) (v : S.Var) {T : Frame Ω G P}
  {ι : Type} [Finite ι] {A Y : Ω.Sub ι}

omit [IsRich Ω] in
theorem fits_iff (m : T ∈ S.frames) : (f.variety S n).Fits (f.frame T) ψ ↔ S.Fits T (f.push ψ) :=
  ⟨fun h => ⟨m, by simpa using h.small, by simpa using h.wide⟩, fun h => ⟨⟨T, m, rfl⟩, by simpa using h.small, by simpa using h.wide⟩⟩

omit [IsRich Ω] in
theorem var_dom : (f.var n v).dom (f.frame T) = v.dom T := by simp [Variety.Var.dom]

theorem var_spans (m : T ∈ v.frames) (h : v.Spans T Y A) : (f.var n v).Spans (f.frame T) Y A where
  const := h.const
  le := h.le
  thin p := (f.eventually_thin.1 (h.thin p)).mono fun _ l => l.trans_eq (by simp)
  dom := (f.var_dom n v).ge h.dom
  layers p := (h.layers p).imp fun B k => ⟨(f.var_dom n v).ge k.1, k.2.1, (f.eventually_thin.1 k.2.2).mono fun α h u A C w l => by
    rw [f.var_act n v u k.1.1]
    exact h (f u) (f.push A) (f.push C) ((f.fits_iff n (v.subset m)).1 w) (by simpa only [push_sub, push_about] using f.push_mono l)⟩

theorem var_jets (m : T ∈ v.frames) (w : S.Fits T (f.push ψ)) (a : v.dom T A) : (f.var n v).jets (f.frame T) ψ A = v.jets T (f.push ψ) A :=
  (f.var n v).jets_eq_of_reads ⟨T, m, rfl⟩ ((f.fits_iff n w.mem).2 w) <|
    closure_mono (by rintro _ ⟨κ, _, g, Z, B, s, rfl⟩; exact ⟨κ, ‹_›, g, Z, B, f.var_spans n v m s, rfl⟩) (v.reads_jets m w a)

theorem var_acts (c : (f.variety S n).IsCell ψ) (a : v.field A) (Y) : (f.var n v).acts ψ Y A = v.acts (f.push ψ) Y A := by
  obtain ⟨T, m, w, d, o⟩ := v.exists_frame_acts (E := f.push ψ) ⟨by simpa using c.small, by simpa using c.ne_zero⟩ a Y
  rw [v.acts_eq m w d o, (f.var n v).acts_eq ⟨T, m, rfl⟩ ((f.fits_iff n w.mem).2 w) ((f.var_dom n v).ge d) o, f.var_jets n v m w d, area_push]; rfl

end SteinbergForms.OpenHom
