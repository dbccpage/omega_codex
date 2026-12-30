import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.FittingKernelClass
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.KernelCovers
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.FiniteDegree
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {v : S.Var} {v' : S'.Var} {τ : Scaling G} (φ : v.Map v' τ) (s : v.Stage) (s' : v'.Stage)
  {T : Frame Ω G P} {ψ : Profile G} {X : Sys Ω} {A : Ω.Sub Unit} {ε : ℝ}

theorem Map.covers_pad (l : ∀ u ∈ s'.level, τ.aut.symm u ∈ s.level) : ∃ C ≥ 0, ∀ T ψ, s.Fits T ψ →
    ∀ ε > 0, ∃ Y, v'.Width s'.level Y (C * T.width) ∧ Sys.Covers v'.const ε Y ((v.pad T ψ).map φ.emb.toPPoint) := by
  obtain ⟨C, n, h⟩ := v'.exists_covers s'.small (S.compact_nhd.image (map_continuous τ.aut))
  refine ⟨C * τ.scale, mul_nonneg n τ.scale_pos.le, fun T ψ f => ?_⟩
  obtain ⟨T', m, w, u, e⟩ := φ.map_pad f.mem
  rw [mul_assoc, ← w, e]
  refine h T' m _ (τ.app_zero ▸ τ.app_bijective.1.ne f.ne_zero) (f.fixes.scaling l) (τ.tsupport_app ψ ▸ Set.image_mono f.fits.small) ?_ ?_
  · rw [w, τ.peak_app, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right φ.bound_le (peak_nonneg _)).trans f.fits.wide) τ.scale_pos.le
  · rw [← e, Sys.rank_map _ v.const_le (f.over.mono le_rfl s.le_field), v.rank_pad f.fits, τ.area_app, ← u, mul_assoc]

theorem Map.covers (l : ∀ u ∈ s'.level, τ.aut.symm u ∈ s.level) : ∃ C, ∀ X w, v.Width s.level X w →
    ∀ ε > 0, ∃ Y, v'.Width s'.level Y (C * w) ∧ Sys.Covers v'.const ε Y (X.map φ.emb.toPPoint) := by
  obtain ⟨C, n, h⟩ := φ.covers_pad s s' l
  refine ⟨C, ?_⟩
  rintro _ w ⟨ι, _, L, α, x, le, rfl⟩ ε e
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Fintype.card ι)
  choose Y y c using fun i => h _ _ ⟨x.mem i, x.fits i, x.fixes i, x.ne_zero i⟩ δ d
  have o (i) := v.over_pad (x.mem i) (x.fits i) (x.ne_zero i)
  have (t : Finset ι) : v'.Width s'.level (∏ i ∈ t, Y i) (C * ∑ i ∈ t, (L i).width) ∧
      Sys.Covers v'.const (t.card * δ) (∏ i ∈ t, Y i) (∏ i ∈ t, (v.pad (L i) (α i)).map φ.emb.toPPoint) := by
    induction t using Finset.cons_induction with
    | empty => simpa using ⟨.one, .refl _ _⟩
    | cons i t _ ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, mul_add]
      exact ⟨(y i).mul ih.1, ((c i).mul ih.2 ih.1.over ((o i).map _ v.const_le (fun _ => φ.const) fun _ => φ.field)).mono (by simp; linarith)⟩
  rw [Sys.map_prod _ v.const_le fun i _ => o i]
  refine ⟨_, (this _).1.mono (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => ?_).trans le) n), (this .univ).2.mono small.le⟩
  linarith [mul_nonneg S.bound_pos.le (α i).peak_nonneg]

variable [IsRich Ω] [v.Pointed] [IsRich Ω'] [v'.Pointed]

theorem Stage.finite_pad (m : T ∈ v.frames) (f : s.level.Fixes ψ) (w : S.bound * ψ.peak ≤ T.width) (p : 0 < (v.pad T ψ).rank) :
    s.variety.Finite (v.pad T ψ) := s.toPolarised_eq ▸ v.finite_pad s.small m f w p

theorem Stage.exists_finite (a : s.field A) (e : 0 < ε) :
    ∃ B, s.field B ∧ dist A B < ε ∧ ∀ N, v.const N → 0 < exc N B → s.variety.Finite (sys N B) := by
  rw [s.toPolarised_eq, s.field_eq]; exact v.exists_near_finite s.small (s.field_eq.le a) e

namespace Map
variable {s s'} (l : ∀ u ∈ s'.level, τ.aut.symm u ∈ s.level)

variable (s s') in
def Polar : Prop := ∀ T ∈ v.frames,
  Tendsto (fun α => s'.variety.cls ((v.pad T α).map φ.emb.toPPoint)) s.level.thin (𝓝 ((τ.scale * T.width) • s'.H))

omit [IsRich Ω] [v.Pointed] in
theorem polar_of_fits (h : ∀ T ∈ v'.frames, ∀ᶠ α in s.level.thin, s'.Fits T (τ.app α)) : φ.Polar s s' := fun T m => by
  obtain ⟨T', m', w, -, map⟩ := φ.map_pad m
  simpa only [w, map] using s'.tendsto_pad_of_peak (h T' m') (by simpa using s.level.tendsto_peak.const_mul τ.scale)

variable {φ} (h : φ.Polar s s')

def Polar.hom : Variety.Hom s.variety s'.variety where
  emb := φ.emb.restrict s.le_field
  const := φ.const
  field a := s'.field_eq.ge (φ.fieldAt l (s.field_eq.le a))
  bounded ε e := (φ.covers s s' l).imp fun _ h X w _ x => h X w x ε e
  big := by
    obtain ⟨T, m, w⟩ := v.exists_frame one_pos
    obtain ⟨α, f, p⟩ := ((s.thin_fits m).and ((((continuous_id.hodgeDot continuous_id).tendsto _).comp (h T m)).eventually_const_lt (u := 0)
      (by simp [w, τ.scale_pos]))).exists
    exact ⟨_, f.finite, p⟩

theorem Polar.cl_H : (h.hom l).cl s.H = τ.scale • s'.H := by
  obtain ⟨T, m, w⟩ := v.exists_frame one_pos
  simpa [w] using tendsto_nhds_unique_of_eventuallyEq (((h.hom l).cl.continuous.tendsto _).comp (s.tendsto_pad m)) (h T m)
    ((s.thin_fits m).mono fun α f => (h.hom l).cl_cls f.finite)

end Map

namespace Stage
variable {s s'} {s₁ : v.Stage} (l : s₁.level ≤ s.level)

theorem scale_eq {f : Variety.Hom s.variety s'.variety} {t : ℝ} (h : f.cl s.H = t • s'.H) : f.scale = t ^ 2 := by
  simpa only [h, smul_dot, dot_smul, H_dot_H, mul_one, sq] using (f.cl_dot s.H s.H).symm

def incl : Variety.Hom s.variety s₁.variety := ((Map.refl v).polar_of_fits fun _ m =>
  (s.thin_fits m).mono fun α f => (Scaling.one_app α).symm ▸ { f with fixes := f.fixes.anti l }).hom (by exact fun _ m => l m)

include l in
theorem finite_of_le (x : s.variety.Finite X) : s₁.variety.Finite X := X.sys_source ▸ (incl l).finite x

theorem incl_cls (x : s.variety.Finite X) : (incl l).cl (s.variety.cls X) = s₁.variety.cls X := ((incl l).cl_cls x).trans (congrArg _ X.sys_source)

@[simp] theorem incl_H : (incl l).cl s.H = s₁.H := (Map.Polar.cl_H ..).trans (one_smul ..)

@[simp] theorem scale_incl : (incl l).scale = 1 := (scale_eq (by simp)).trans (one_pow 2)

end Stage

namespace Map
variable {s s'} (l : ∀ u ∈ s'.level, τ.aut.symm u ∈ s.level)

include l in
theorem polar : φ.Polar s s' := fun T m => by
  have le : s'.level.comap τ.aut ≤ s.level := fun u m => by simpa using l (τ.aut u) m
  let s₁ := v.stage (s'.level.comap τ.aut) (nhdsSet_mono le s.small)
  let f := (φ.polar_of_fits (s := s₁) fun _ m => (τ.tendsto_app _).eventually (s'.thin_fits m)).hom (by simp [s₁])
  have t := (f.cl.continuous.tendsto _).comp (((Stage.incl (s₁ := s₁) le).cl.continuous.tendsto _).comp (s.tendsto_pad m))
  rw [map_smul, map_smul, Stage.incl_H, Polar.cl_H, smul_smul, mul_comm] at t
  exact t.congr' ((s.thin_fits m).mono fun α x => (congrArg f.cl (Stage.incl_cls _ x.finite)).trans (f.cl_cls (Stage.finite_of_le le x.finite)))

variable (s s') in
def hom (l : ∀ u ∈ s'.level, τ.aut.symm u ∈ s.level := by simp) : Variety.Hom s.variety s'.variety := (φ.polar l).hom l

@[simp] theorem hom_apply {ι : Type} [Finite ι] (A : Ω.Sub ι) : (φ.hom s s' l).emb A = φ.emb A := rfl

include l in
theorem finite (x : s.variety.Finite X) : s'.variety.Finite (X.map φ.emb.toPPoint) := (φ.hom s s' l).finite x

theorem cl_cls (x : s.variety.Finite X) : (φ.hom s s' l).cl (s.variety.cls X) = s'.variety.cls (X.map φ.emb.toPPoint) := (φ.hom s s' l).cl_cls x

@[simp] theorem cl_H : (φ.hom s s' l).cl s.H = τ.scale • s'.H := Polar.cl_H ..

@[simp] theorem scale_hom : (φ.hom s s' l).scale = τ.scale ^ 2 := Stage.scale_eq (φ.cl_H l)

abbrev towerHom : Variety.Hom v.tower.variety v'.tower.variety := φ.hom v.tower v'.tower

end Map

variable (v)

abbrev varietyAt (U : Level G) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : Variety Ω := (v.stage U u).variety

abbrev variety : Variety Ω := v.tower.variety

abbrev H : v.variety.Cl := v.tower.H

end SteinbergRankThree.Surface.Var
