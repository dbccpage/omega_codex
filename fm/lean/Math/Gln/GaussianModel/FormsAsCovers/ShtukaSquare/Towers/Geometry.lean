import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.MixedDegrees
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Torsion

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K σ : Type} [OpField K] [Fintype σ] {d : ℕ}

variable (K σ d) in
structure Polarised where
  F : Type
  [field : OpField F]
  [consts : Consts K F]
  [serves : Serves K F]
  tower : Tower K F late σ d
attribute [instance] Polarised.field Polarised.consts Polarised.serves

namespace Polarised
variable (X : Polarised K σ d)
abbrev Lim : Type := UltraPower X.F late

instance sections : Sections X.Lim where
  const := (emb (UltraPower K late) X.Lim).toRingHom.range
  isClosed_const := (emb (UltraPower K late) X.Lim).isometry.isClosedEmbedding.isClosed_range
  smul_const := by rintro g _ ⟨c, rfl⟩; exact ⟨g • c, map_smul (emb _ X.Lim) g c⟩
  regular_const := by rintro _ ⟨c, rfl⟩; obtain ⟨d, e⟩ := OpField.regular c; exact ⟨_, ⟨d, rfl⟩, by simp only [← map_mul, e]⟩
  fraction_const := let ⟨c, h⟩ := OpField.exists_fraction (R := UltraPower K late); ⟨_, ⟨c, rfl⟩, by rwa [norm_hom]⟩
  swaps_const g T x c f := let ⟨θ, u, l, e⟩ := Serves.out (K := UltraPower K late) g T x c f
    ⟨emb _ _ θ, ⟨θ, rfl⟩, u.map _, (OpHom.lies_iff _).2 l, e⟩
  sec t := X.tower.𝒜 (const σ t)
  const_mem := by rintro _ ⟨c, rfl⟩; exact X.tower.const_mem c
  mul_mem a b := X.tower.mul_mem a b

variable [NeZero d]
set_option maxHeartbeats 800000 in
def geometry : Geometry X.Lim where
  Λ := (Values K)ᵐᵒᵖ
  G := Rk
  Amb := X.tower.AmbientFunctions
  Γ t := X.tower.Γ (const σ t)
  smul_mem s m := s _ _ m
  finite _ := Rk_ne_top (X.tower.fg_Γ _) _
  kernel {ι _ g p t ξ} m e n := (X.tower.kernel (g := fun _ : Unit => g) m (fun _ => e) n).imp fun _ h => ⟨h.1, h.2.1 (), h.2.2⟩
  solve {ι _ g a t} l := by
    obtain ⟨b, m, e⟩ := X.tower.exists_solution (β := Unit) (g := fun _ => g) (a := fun _ => a) (D := fun _ => const σ t) <| l.mono fun n l ξ m => by
      have closed : Saturated (X.tower.image g fun _ => const σ (t + (n : ℝ)⁻¹)) := by
        simpa only [sup_bot_eq] using Saturated.sup_of_field Ambient.saturated_bot (X.tower.fg_image g fun _ => const σ (t + (n : ℝ)⁻¹))
      obtain ⟨μ, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => X.tower.im (g j) (const σ (t + (n : ℝ)⁻¹))) (a • ξ)).1
        (by simpa only [Finset.mem_univ, iSup_true, Tower.image, DistribSMul.toLinearMap_apply] using closed l ⟨ξ, m, rfl⟩)
      choose η m k using fun j => (μ j).2
      exact ⟨η, m, fun _ => e ▸ Finset.sum_congr rfl fun j _ => k j⟩
    exact ⟨b, m, e ()⟩
  limits := Model.slow.map Model.along
  lim_const := Model.along_const
  lim_add := Model.along_add
  lim_mul := Model.along_mul
  lim_norm := Model.along_norm
  lim_consts {x} m := by
    choose c e using m
    obtain ⟨z, rfl⟩ := Model.exists_terms c
    obtain rfl : (fun n => UltraPower.mk late fun m => emb K X.F (z n m)) = x := funext fun n => (emb_mk _).symm.trans (e n)
    exact eventually_map.2 <| (Model.along_mk fun n m => emb K X.F (z n m)).mono fun k e => ⟨_, (emb_mk fun m => z (k m) m).trans e.symm⟩
  lim_sec m := X.tower.lim_mem m
  lim_len {ι _ x w} t m := X.tower.tendsto_len (a := const σ w + const σ t) (t := fun _ => const σ t) (by rw [add_sub_cancel_right]; exact m)

theorem len_Γ {t : ℝ} (p : 0 < t) : X.geometry.len (X.geometry.Γ t) = X.tower.v * t ^ (d * Fintype.card σ) :=
  (congrArg ENNReal.toReal (X.tower.Rk_Γ _)).trans (by rw [ENNReal.toReal_ofReal (X.tower.len_nonneg _), X.tower.len_of_pos (t := const σ t) fun _ => p]; simp [pow_mul])

theorem ample : X.geometry.Ample := ⟨⟨_, X.tower.v_pos, _, fun _ => X.len_Γ⟩, fun {t} z => by
  obtain rfl | p := z.eq_or_lt
  · exact ⟨1, Sections.const_mem (one_mem _), isUnit_one⟩
  obtain ⟨θ, m⟩ := ((approx_pos (t := const σ t) fun _ => p).mono fun _ p => X.tower.nonempty p).choice
  exact ⟨_, X.tower.scalar_mem m, (isScalar_mk (m.mono fun _ => X.tower.scalar)).1⟩⟩

class Acts (𝔾 : Type) [Group 𝔾] where
  hom : 𝔾 → X.F →ₒ X.F
  one (s) : hom 1 s = s
  mul (g h s) : hom (g * h) s = hom g (hom h s)
  const (g a) : hom g (emb K X.F a) = emb K X.F a
  above (g) (h : IsAuto K (hom g)) : X.tower.Above (X.tower.map h one_pos)

variable (𝔾 : Type) [Group 𝔾] [A : X.Acts 𝔾]
instance action : MulSemiringAction (ℕ → 𝔾) X.Lim where
  smul g := termwise (A.hom <| g ·)
  one_smul := (UltraPower.mk_surjective late).forall.2 fun s => (termwise_mk ..).trans (congrArg _ (funext fun _ => A.one _))
  mul_smul g h := (UltraPower.mk_surjective late).forall.2 fun s => by change termwise _ _ = termwise _ (termwise _ _); simp only [termwise_mk, Pi.mul_apply, A.mul]
  smul_zero _ := map_zero (termwise _)
  smul_add _ := map_add (termwise _)
  smul_one _ := map_one (termwise _)
  smul_mul _ := map_mul (termwise _)

variable {𝔾} in
omit [NeZero d] in
theorem smul_mk (g : ℕ → 𝔾) (s) : g • (UltraPower.mk late s : X.Lim) = .mk late fun n => A.hom (g n) (s n) := termwise_mk ..

variable [Nonempty σ]
set_option maxHeartbeats 800000 in
theorem symmetric : X.geometry.Symmetric (ℕ → 𝔾) ∧ X.geometry.Strong (ℕ → 𝔾) := by
  have auto (g) : IsAuto K (A.hom g) := ⟨⟨.id K, A.const g⟩, (A.hom g⁻¹).toRingHom, .id K, A.const _, fun s => (A.mul ..).symm.trans (by rw [inv_mul_cancel, A.one])⟩
  have le (g : ℕ → 𝔾) {ι : Type} [Fintype ι] (s : ι → X.Lim) (t) : Rk (X.tower.image (g • s ·) t) ⊥ ≤ Rk (X.tower.image s t) ⊥ := by
    have := Tower.Rk_termwise (fun n => A.above (g n) (auto _)) s Empty.elim t 0
    simp only [Tower.image.eq_1 (ι := Empty), iSup_of_empty, one_smul, Rat.cast_one, one_pow, mul_one, div_self X.tower.v_pos.ne', ENNReal.ofReal_one, one_mul] at this
    exact this
  have eq (g : ℕ → 𝔾) {ι : Type} [Fintype ι] (s : ι → X.Lim) (t) := congrArg ENNReal.toReal ((le g s t).antisymm (by simpa only [inv_smul_smul] using le g⁻¹ (g • s ·) t))
  refine ⟨⟨?_, fun g t s m => Tower.termwise_mem (fun n => A.above (g n) (auto _)) (by rw [one_smul]; exact m), fun g ι _ s _ t _ => eq g s _⟩,
    fun {ι _ g p t ξ} m e n => (X.tower.kernel (g := fun _ : Unit => g) m (fun _ => e) n).imp fun _ h => ⟨h.1, h.2.1 (), h.2.2⟩, fun g ι _ s _ t _ => eq g s _⟩
  rintro g _ ⟨c, rfl⟩
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  change g • emb _ X.Lim (UltraPower.mk late c) = emb _ X.Lim (UltraPower.mk late c)
  simp only [emb_mk, smul_mk, A.const]

end Polarised
end FormsAsCovers.Blur.True
