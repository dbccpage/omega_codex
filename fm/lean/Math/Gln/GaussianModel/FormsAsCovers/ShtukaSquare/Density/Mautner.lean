import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Rosenlicht
import Gln.GaussianModel.AllRanks.ShtukaField.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix NumberField
open GaussianFoundations.Ideles (Adele Idele inorm)
open RamanujanBound.Cusp (GA global dilate)
open RamanujanBound.Cusp.Volume (corner det_corner continuous_corner)

variable {F : Type} [Field F] [NumberField F] {k : ℕ} {Ω : Lin} [Tensor Ω] {H H' ι : Type} [Group H] [Group H'] [Finite ι]

theorem exists_multiple (c : Adele F) {U : Set (Adele F)} (h : U ∈ 𝓝 0) : ∃ (a : Fˣ) (b : F), algebraMap F _ a * c + algebraMap F _ b ∈ U := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)
  obtain ⟨N, ⟨u, m, e⟩, z⟩ := (((mapClusterPt_zero_atTop_nsmul (π c)).frequently (p := (· ∈ π '' U))
    (QuotientAddGroup.isOpenMap_coe.image_mem_nhds h)).and_eventually (eventually_ne_atTop 0)).exists
  obtain ⟨b, e⟩ := QuotientAddGroup.eq.1 ((map_nsmul π N c).trans e.symm)
  refine ⟨.mk0 (N : F) (Nat.cast_ne_zero.2 z), b, ?_⟩
  rw [show algebraMap F (Adele F) b = _ from e]; simpa

namespace Action

@[reducible] def comap (𝒜 : Action Ω H) (f : H' →* H) : Action Ω H' := ⟨fun h => 𝒜.σ (f h), by simp [𝒜.one], by simp [𝒜.mul]⟩

def stabiliser (𝒜 : Action Ω H) (X : Ω.Sub ι) : Subgroup H where
  carrier := {h | 𝒜.σ h X = X}
  one_mem' := 𝒜.one X
  mul_mem' a b := (𝒜.mul ..).trans ((congrArg _ b).trans a)
  inv_mem' {h} a := (congrArg _ a.symm).trans (by rw [← 𝒜.mul, inv_mul_cancel, 𝒜.one])

variable [NeZero k] (𝒜 : Action Ω (GA k F)) {X : Ω.Sub ι} {g g' : GA k F} (cont : Continuous (𝒜.σ · X)) (fix : (𝒜.comap global).field X)
include cont fix

theorem special_fixes (d : g.det = 1) : 𝒜.σ g X = X := by
  replace fix : ∀ γ, 𝒜.σ (global γ) X = X := (field_iff _).1 fix
  refine Refine.special_mem (H := 𝒜.stabiliser X) (isClosed_eq cont continuous_const) (fun {i j} ne c => eq_of_forall_dist_le fun ε p => ?_) fix d
  let T (c : Adele F) : GA k F := (SpecialLinearGroup.transvection ne c).toGL
  have val (c) : (T c).1 = transvection i j c := rfl
  have t : Continuous T := SpecialLinearGroup.continuous_toGL.comp <| continuous_induced_rng.2 <| continuous_matrix fun a b => by
    show Continuous fun c : Adele F => (1 + single i j c) a b
    simp only [Matrix.add_apply, single_apply]; split_ifs <;> fun_prop
  obtain ⟨a, b, l⟩ := exists_multiple c ((cont.comp t).tendsto' 0 X (by simp [show T 0 = 1 from Units.ext (by simp [val]), 𝒜.one]) (Metric.closedBall_mem_nhds X p))
  let γ : GL (Fin k) F := .mkOfDetNeZero (diagonal fun s => if s = i then a.1 else 1) (by simp)
  have e : T (algebraMap F _ a * c + algebraMap F _ b) * global γ = global ((SpecialLinearGroup.transvection ne b).toGL * γ) * T c := by
    have x : global (SpecialLinearGroup.transvection ne b).toGL = T (algebraMap F _ b) := Units.ext <| by
      show (1 + single i j b).map _ = 1 + single i j _
      ext r s; simp [one_apply, single_apply, apply_ite (algebraMap F (Adele F))]
    have y : T (algebraMap F _ a * c) * global γ = global γ * T c := Units.ext <| by
      show (1 + single i j _) * (diagonal _).map (algebraMap F _) = (diagonal _).map (algebraMap F _) * (1 + single i j c)
      rw [diagonal_map (map_zero _)]; ext r s
      simp only [mul_diagonal, diagonal_mul, Matrix.add_apply, one_apply, single_apply]
      split_ifs <;> first | (exfalso; omega) | simp
    rw [map_mul, x, mul_assoc, ← y, ← mul_assoc, add_comm]
    exact congrArg (· * _) (Units.ext (transvection_mul_transvection_same _ _ ne ..).symm)
  have := congrArg (𝒜.σ · X) e
  simp only [𝒜.mul, fix] at this
  rw [← (𝒜.σ (global ((SpecialLinearGroup.transvection ne b).toGL * γ))).isometry.dist_eq]
  exact (congrArg₂ dist this.symm (fix _)).trans_le l

theorem eq_of_det (a : Fˣ) (e : g.det * GaussianFoundations.Ideles.diag a = g'.det) : 𝒜.σ g X = 𝒜.σ g' X := by
  have d : (global (corner (0 : Fin k) a)).det = GaussianFoundations.Ideles.diag a := by rw [GeneralLinearGroup.map_det, det_corner]; rfl
  have := 𝒜.special_fixes cont fix (g := g'⁻¹ * (g * global (corner 0 a))) (by rw [map_mul, map_mul, d, e, map_inv, inv_mul_cancel])
  conv_rhs => rw [← this, ← 𝒜.mul, mul_inv_cancel_left, 𝒜.mul]
  exact congrArg _ ((field_iff _).1 fix _).symm

theorem field_act (g) : (𝒜.comap global).field (𝒜.σ g X) := (field_iff _).2 fun γ => by
  refine (𝒜.mul ..).symm.trans (𝒜.eq_of_det cont fix γ.det ?_).symm
  rw [map_mul, GeneralLinearGroup.map_det, mul_comm]; rfl

theorem exists_tendsto {I : Type} {𝒰 : Ultrafilter I} {g : I → GA k F} (t : Tendsto (fun i => (inorm (g i).det).log) 𝒰 (𝓝 0)) : ∃ Y, Tendsto (fun i => 𝒜.σ (g i) X) 𝒰 (𝓝 Y) := by
  obtain ⟨C, compact, h⟩ := GaussianFoundations.Ideles.exists_compact (K := F)
  have z : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  choose a m using fun i => h ((dilate F ((inorm (g i).det).log / Module.finrank ℚ F))⁻¹ * (g i).det) <| by
    simp [mul_div_cancel₀ _ z, Real.exp_log (GaussianFoundations.Ideles.inorm_pos _), (GaussianFoundations.Ideles.inorm_pos _).ne']
  obtain ⟨c, -, lim⟩ := compact.ultrafilter_le_nhds' (𝒰.map _) (univ_mem' (f := 𝒰.1) m)
  refine ⟨_, (((cont.comp (continuous_corner (0 : Fin k))).tendsto _).comp
    ((((RamanujanBound.Cusp.continuous_dilate (E := F)).tendsto _).comp (t.div_const (Module.finrank ℚ F : ℝ))).mul lim)).congr fun i => (𝒜.eq_of_det cont fix (a i) ?_).symm⟩
  simp only [Function.comp_apply, det_corner, mul_assoc, mul_inv_cancel_left]

end Action

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (n : ℕ) [HasField n]

def adelic : Action (Sht W n) (GA (frank n) (Fld n)) :=
  ⟨fun g => Sht.act W (resGL n g), by simp, fun g h X => by rw [map_mul, Sht.act_act _ (restrictScalarsGL_mem n g) (restrictScalarsGL_mem n h)]⟩

def legFunctions : SubField (Sht W n) := ((adelic W n).comap global).field

variable {W n}

theorem adelic_apply (g) : (adelic W n).σ g = Sht.act W (resGL n g) := rfl

theorem legFunctions_iff {X : (Sht W n).Sub ι} : legFunctions W n X ↔ ∀ γ, Sht.act W (resGL n (global γ)) X = X := Action.field_iff _

theorem continuous_adelic (X : (Sht W n).Sub ι) : Continuous ((adelic W n).σ · X) :=
  (Sht.continuousOn_act X).comp_continuous (continuous_restrictScalarsGL n) (restrictScalarsGL_mem n)

end FormsAsCovers.Blur.Dense
