import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.StrictInclusion
noncomputable section
namespace SteinbergRankThree.Scaling
open Maass Divisor Filter Topology MeasureTheory Function

variable {G : HaarGroup} {ψ φ A B : Profile G} (τ : Scaling G)

@[simp] theorem area_app (ψ : Profile G) : (τ.app ψ).area = τ.scale ^ 2 * ψ.area := by
  rw [area, ← τ.preserving.integral_comp τ.aut.toHomeomorph.measurableEmbedding]; simp [area, mul_pow, integral_const_mul]

@[simp] theorem peak_app (ψ : Profile G) : (τ.app ψ).peak = τ.scale * ψ.peak :=
  (τ.aut.symm.surjective.iSup_comp (τ.scale * ψ ·)).trans (Real.mul_iSup_of_nonneg τ.scale_pos.le _).symm

theorem tsupport_app (ψ : Profile G) : tsupport (τ.app ψ) = τ.aut '' tsupport ψ := by
  refine .trans ?_ ((tsupport_comp_eq_preimage ψ τ.aut.toHomeomorph.symm).trans (τ.aut.toHomeomorph.image_eq_preimage_symm _).symm)
  exact congrArg closure (Set.ext fun g => mul_ne_zero_iff_left τ.scale_pos.ne')

@[simp] theorem app_le_app : τ.app ψ ≤ τ.app φ ↔ ψ ≤ φ := by rw [Divisor.le_def, τ.aut.surjective.forall]; simp [τ.scale_pos, Divisor.le_def]

theorem app_bijective : Bijective τ.app :=
  ⟨fun _ _ e => le_antisymm (τ.app_le_app.1 e.le) (τ.app_le_app.1 e.ge), fun ψ => ⟨τ.scale⁻¹ • ofFun (ψ ∘ τ.aut) (fun _ => ψ.nonneg _)
    (ψ.continuous.comp τ.aut.continuous) (ψ.hasCompactSupport.comp_homeomorph τ.aut.toHomeomorph), Divisor.ext fun g =>
      show τ.scale * (max _ _ * ψ (τ.aut (τ.aut.symm g))) = _ by simp [τ.scale_pos.le, τ.scale_pos.ne']⟩⟩

@[simp] theorem app_zero : τ.app 0 = 0 := by ext; simp

theorem app_sup (ψ φ : Profile G) : τ.app (ψ ⊔ φ) = τ.app ψ ⊔ τ.app φ := Divisor.ext fun _ => mul_max_of_nonneg _ _ τ.scale_pos.le

theorem app_add (ψ φ : Profile G) : τ.app (ψ + φ) = τ.app ψ + τ.app φ := Divisor.ext fun _ => mul_add ..

theorem app_smul (c : ℝ) (ψ : Profile G) : τ.app (c • ψ) = c • τ.app ψ := Divisor.ext fun _ => mul_left_comm ..

theorem app_star (ψ : Profile G) : τ.app ψ.star = (τ.app ψ).star := by ext; simp

theorem app_lower (ψ : Profile G) (δ) : τ.app (ψ.lower δ) = (τ.app ψ).lower (τ.scale * δ) := by
  ext; simp [mul_max_of_nonneg _ _ τ.scale_pos.le, mul_sub]

theorem app_translate (g : G) (ψ : Profile G) : τ.app (g • ψ) = τ.aut g • τ.app ψ := by ext; simp

theorem app_about (g : G) (ψ : Profile G) : τ.app (ψ.about g) = (τ.app ψ).about (τ.aut g) := by ext; simp

@[simp] theorem margin_app : Margin (τ.app ψ) (τ.app A) (τ.app B) ↔ Margin ψ A B := by
  rw [Margin, τ.aut.surjective.forall₂]; simp [Margin, ← mul_add, τ.scale_pos]

@[simp] theorem inGraphs_app : InGraphs (τ.app ψ) (τ.app A) (τ.app B) ↔ InGraphs ψ A B := by simp [inGraphs_iff_margin, ← app_star]

theorem tendsto_app_thin : Tendsto τ.app (thin G) (thin G) := by
  refine (Level.tendsto_thin ⊥ (fun V v => ?_) (by simpa using tendsto_peak_thin.const_mul τ.scale)
    (thin_ne_zero.mono fun α z => peak_pos.1 (by simp [τ.scale_pos, peak_pos.2 z])) (by simp)).mono_right Level.thin_bot.le
  simp only [tsupport_app, Set.image_subset_iff]
  exact thin_support (τ.aut.continuous.tendsto' 1 1 (map_one τ.aut) (nhds_le_nhdsSet (one_mem (⊥ : Level G)) v))

end SteinbergRankThree.Scaling
