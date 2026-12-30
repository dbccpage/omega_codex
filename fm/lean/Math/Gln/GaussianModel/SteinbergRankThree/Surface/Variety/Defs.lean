import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {ι : Type} [Finite ι] {A : Ω.Sub ι} {τ : Scaling G} {T : Frame Ω G P} {ψ : Profile G} {U U' : Level G}

def Scaling.inner (g : G) : Scaling G where
  scale := 1
  aut := { (MulAut.conj g).symm with
    continuous_toFun := show Continuous fun u => g⁻¹ * u * g by fun_prop
    continuous_invFun := show Continuous fun u => g * u * g⁻¹ by fun_prop }
  scale_pos := one_pos
  preserving := (measurePreserving_mul_right volume g).comp (measurePreserving_mul_left volume g⁻¹)

@[simp] theorem Scaling.inner_scale (g : G) : (inner g).scale = 1 := rfl

@[simp] theorem Scaling.inner_aut (g u : G) : (inner g).aut u = g⁻¹ * u * g := rfl

@[simp] theorem Scaling.inner_aut_symm (g u : G) : (inner g).aut.symm u = g * u * g⁻¹ := rfl

theorem Level.Fixes.scaling (f : U.Fixes ψ) (l : ∀ u ∈ U', τ.aut.symm u ∈ U) : U'.Fixes (τ.app ψ) := fun u m g => by simp [f _ (l u m)]

def Level.comap (U : Level G) (e : G ≃ₜ* G) : Level G where
  toSubgroup := U.toSubgroup.comap e.toMonoidHom
  compact := e.toHomeomorph.isCompact_preimage.2 U.compact
  normal := (((map_continuous e).tendsto' 1 1 (map_one e)).eventually U.normal).mono fun g h u m =>
    show e (g * u * g⁻¹) ∈ U.carrier by simpa only [map_mul, map_inv] using h (e u) m

@[simp] theorem Level.mem_comap {e : G ≃ₜ* G} {g} : g ∈ U.comap e ↔ e g ∈ U := .rfl

theorem Scaling.tendsto_app (τ : Scaling G) (U : Level G) : Tendsto τ.app (U.comap τ.aut).thin U.thin := by
  refine U.tendsto_thin (fun V m => ?_) (by simpa using (U.comap τ.aut).tendsto_peak.const_mul τ.scale)
    ((Level.thin_ne_zero _).mono fun _ z => τ.app_zero ▸ τ.app_bijective.1.ne z) ((Level.thin_fixes _).mono fun _ f => f.scaling (by simp))
  filter_upwards [(U.comap τ.aut).thin_support ((map_continuous τ.aut).tendsto_nhdsSet (fun _ h => h) m)] with α h
  exact (τ.tsupport_app α).le.trans (Set.image_subset_iff.2 h)

namespace Surface

class Ground.Pointed (F : S.Ground) : Prop where
  out : ∃ᶠ x in S.generic, F.Rational x

theorem Ground.GroundLe.pointed {F F' : S.Ground} [h : F.Pointed] (l : F.GroundLe F') : F'.Pointed := ⟨h.out.mono fun _ r => r.mono l⟩

instance [IsRich Ω] : S.ground.Pointed := ⟨.of_forall fun _ _ _ _ => trivial⟩

namespace Var
variable (v : S.Var) (v' : S'.Var)

structure Stage where
  level : Level G
  small : S.nhd ∈ 𝓝ˢ (level : Set G)
  field : SubField Ω
  field_eq : field = v.fieldAt level

abbrev stage (U : Level G) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : v.Stage := ⟨U, u, v.fieldAt U, rfl⟩

abbrev tower : v.Stage := ⟨⊥, show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem, v.field, v.fieldAt_bot.symm⟩

structure Map (τ : Scaling G := 1) where
  emb : PartialFieldEmb v.field Ω'
  bound_le : S'.bound ≤ S.bound
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → v'.const (emb X)
  frame {T : Frame Ω G P} : T ∈ v.frames → ∃ T' ∈ v'.frames, T'.width = τ.scale * T.width ∧ ∀ ψ, emb (T.K v.pt ψ) = T'.K v'.pt (τ.app ψ)

variable {v v'}

namespace Stage
variable (s : v.Stage)

theorem const_le : v.const ≤ s.field := s.field_eq ▸ v.const_le_fieldAt _

theorem le_field : s.field ≤ v.field := s.field_eq ▸ v.fieldAt_le_field _

theorem field_K (m : T ∈ v.frames) (f : s.level.Fixes ψ) : s.field (T.K v.pt ψ) := s.field_eq ▸ v.fieldAt_K m f

structure Fits (T : Frame Ω G P) (ψ : Profile G) : Prop where
  mem : T ∈ v.frames
  fits : S.Fits T ψ
  fixes : s.level.Fixes ψ
  ne_zero : ψ ≠ 0

variable {s} in
theorem Fits.over (f : s.Fits T ψ) : (v.pad T ψ).Over v.const s.field := v.over_pad_of f.mem f.fits f.ne_zero (s.field_K f.mem f.fixes)

theorem thin_fits (m : T ∈ v.frames) : ∀ᶠ α in s.level.thin, s.Fits T α := by
  filter_upwards [S.level_fits s.small (v.subset m), s.level.thin_fixes, s.level.thin_ne_zero] with α a b c using ⟨m, a, b, c⟩

end Stage

namespace Map

def ofHom (f : v.toGround.Hom v'.toGround τ) (b : S'.bound ≤ S.bound) : v.Map v' τ :=
  have h := (v.exists_hom v' f).choose_spec
  ⟨(v.exists_hom v' f).choose, b, fun c => h.1 c ▸ f.const c, fun m => ⟨_, f.mem m, f.width_eq m, h.2 _ m⟩⟩

theorem ofHom_const (f : v.toGround.Hom v'.toGround τ) (b) (c : v.const A) : (ofHom f b).emb A = f.emb A := (v.exists_hom v' f).choose_spec.1 c

theorem ofHom_K (f : v.toGround.Hom v'.toGround τ) (b) (m : T ∈ v.frames) (ψ) : (ofHom f b).emb (T.K v.pt ψ) = (f.frame T).K v'.pt (τ.app ψ) :=
  (v.exists_hom v' f).choose_spec.2 T m ψ

@[simps] def ofLe {v' : S.Var} (l : v.toGround.GroundLe v'.toGround) (p : v'.pt = v.pt) : v.Map v' :=
  ⟨.refl _, le_rfl, fun c => l.const c, fun m => ⟨_, l.frames m, (one_mul _).symm, fun ψ => by rw [p, Scaling.one_app]; rfl⟩⟩

variable (v)

abbrev refl : v.Map v := ofLe (.refl _) rfl

@[simps] def act (g : G) : v.Map v (.inner g) where
  emb := v.act g
  bound_le := le_rfl
  const c := (v.act_const g c).symm ▸ c
  frame {T} m := ⟨_, v.translate_mem m g, (one_mul _).symm, fun ψ => by
    rw [v.act_K g m, T.K_smul, T.translate_K]; congr 1; ext; simp⟩

variable {v} (φ : v.Map v' τ)

theorem fieldAt (l : ∀ u ∈ U', τ.aut.symm u ∈ U) (a : v.fieldAt U A) : v'.fieldAt U' (φ.emb A) := by
  refine PartialFieldEmb.mem_of_adjoin (φ.emb.restrict (v.fieldAt_le_field U)) (fun X c => v'.const_le_fieldAt _ (φ.const c)) (fun p => ?_) a
  obtain ⟨T', m, -, e⟩ := φ.frame p.1.2
  change v'.fieldAt U' (φ.emb _)
  rw [e]; exact v'.fieldAt_K m (p.2.2.scaling l)

theorem field (a : v.field A) : v'.field (φ.emb A) := by simpa using φ.fieldAt (U := ⊥) (U' := ⊥) (by simp) (by simpa)

theorem map_pad (m : T ∈ v.frames) :
    ∃ T' ∈ v'.frames, T'.width = τ.scale * T.width ∧ T'.unit * τ.scale ^ 2 = T.unit ∧ ∀ ψ, (v.pad T ψ).map φ.emb.toPPoint = v'.pad T' (τ.app ψ) := by
  obtain ⟨T', m', w, e⟩ := φ.frame m
  have c := v.const_le (v.const_space m)
  have z : φ.emb T.space = T'.space := by simpa [Frame.K_zero] using e 0
  refine ⟨T', m', w, mul_right_cancel₀ (pow_pos T.width_pos 2).ne' ?_, fun ψ => (Sys.map_sys _ c (v.field_K m ψ)).trans congr(sys $z $(e ψ))⟩
  rw [← T.rk_space, ← φ.emb.rk_eq c, z, T'.rk_space, w]; ring

end Map
end Var
end Surface
end SteinbergRankThree
