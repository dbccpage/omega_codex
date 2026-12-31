import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.HeckeOperators
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeFrames

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.𝔸 FormsAsCovers.Tube NumberField Global
open RamanujanBound.Cusp (GA global comp LatAt latFun)
open RamanujanBound.Statement (matrixAt HasSatake)
open RamanujanBound.Lat (std)
open Grand.Cusp (unitsOff mem_unitsOff)

theorem exists_unitsOff {E : Type} [Field E] [NumberField E] {k j : ℕ} {v : GaussianFoundations.Ideles.Place E} {ϖ} {M : Matrix (Fin k) (Fin k) (𝓞 E)}
    (p : v.asIdeal = .span {ϖ}) (d : Associated M.det (ϖ ^ j)) :
    ∃ γ : GL (Fin k) E, γ.1 = M.map (algebraMap _ _) ∧ (matrixAt v (comp v (global γ)))⁻¹ * global γ ∈ unitsOff k ∅ := by
  have u {R : Type} [CommRing R] (f : 𝓞 E →+* R) (h : IsUnit (f ϖ)) : IsUnit (f.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← f.map_det, (d.map f).isUnit_iff, map_pow]; exact h.pow j
  obtain ⟨γ, e⟩ := u (algebraMap _ E) (by simpa [p] using v.ne_bot)
  refine ⟨γ, e, mem_unitsOff.2 fun w _ => ?_⟩
  obtain rfl | ne := eq_or_ne w v
  · simp
  have o : ϖ ∉ w.asIdeal := fun m => ne (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (by simpa [p])).symm)
  obtain ⟨δ, h⟩ := u (algebraMap _ (w.adicCompletionIntegers E)) (by_contra fun h => ((RamanujanBound.Cusp.isUnit_iff_norm w).1 h).ne (norm_eq_one o))
  rw [map_mul, map_inv, RamanujanBound.Cusp.comp_matrixAt_ne ne, inv_one, one_mul]
  refine ⟨δ, Units.ext (Matrix.ext fun i j => ?_)⟩
  simp only [RamanujanBound.Cusp.comp_apply, Matrix.GeneralLinearGroup.map_apply, h, e]; rfl

variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {v : GaussianFoundations.Ideles.Place (Fld n)} {ϖ : 𝓞 (Fld n)} {x y : Frame n}
  {M : Matrix (Fin (frank n)) (Fin (frank n)) (𝓞 (Fld n))} {φ : GA (frank n) (Fld n) → ℂ}

theorem realGL_matrixAt (h) : realGL (rep n (matrixAt v h)) = 1 := by simp [rep_eq, reframe, realGL_restrictScalarsGL]

theorem isInt_rep {γ : GL _ (Fld n)} (e : γ.1 = M.map (algebraMap _ _)) : IsInt (rep n (global γ)) (toInt (coords n).vec M) := by
  rw [IsInt, val_rep, ← repMat_int]
  exact congrArg _ (Matrix.ext fun i j => by simp only [Matrix.GeneralLinearGroup.map_apply, e, Matrix.map_apply])

variable [NeZero N] (p : v.asIdeal = .span {ϖ}) (o : ↑N ∉ v.asIdeal)
include p o

theorem exists_sub (d : Associated M.det (ϖ ^ j)) : ∃ y, IsSub N M y ∧
    ∀ h : GL _ (v.adicCompletion (Fld n)), h.1 = M.map (algebraMap _ _) → ∃ γ, rep n ((matrixAt v h)⁻¹ * global γ) = adelic y := by
  obtain ⟨γ, e, m⟩ := exists_unitsOff p d
  obtain ⟨y, k⟩ := exists_frame m
  refine ⟨y, ⟨mem_frames.2 ⟨_, k⟩, ?_, ?_⟩, fun h l => ⟨γ, ?_⟩⟩
  · rw [← realGL_adelic, ← k, map_mul, map_mul, ← map_inv, realGL_matrixAt, one_mul]
    exact congrArg (·.map Prod.fst) (isInt_rep e)
  · have := repMat_multiples (A := ((matrixAt v (comp v (global γ)))⁻¹ * global γ).1 - (global γ).1) (NeZero.ne N)
    rw [map_sub, ← val_rep, ← val_rep, k, isInt_rep e] at this
    refine this.2 fun i j => GaussianFoundations.Ideles.mem_multiples.2 fun w => ?_
    rw [Matrix.sub_apply]
    obtain rfl | ne := eq_or_ne w v
    · refine (GaussianFoundations.Ideles.mem_integral.1 (sub_mem (Grand.Cusp.mem_unitsOff_empty.1 m i j).1 ?_) w).trans (by simpa using (norm_eq_one o).ge)
      rw [Matrix.GeneralLinearGroup.map_apply, e]; exact GaussianFoundations.Ideles.algebraMap_mem_integral _
    · rw [map_sub, ← RamanujanBound.Cusp.comp_apply, ← RamanujanBound.Cusp.comp_apply, map_mul, map_inv, RamanujanBound.Cusp.comp_matrixAt_ne ne, inv_one, one_mul, sub_self, norm_zero]
      exact norm_nonneg _
  · rwa [show h = comp v (global γ) from Units.ext (Matrix.ext fun i j => by
      simp only [RamanujanBound.Cusp.comp_apply, Matrix.GeneralLinearGroup.map_apply, l, e]; rfl)]

theorem exists_isSub (d : Associated M.det (ϖ ^ j)) : ∃ y, IsSub N M y := (exists_sub p o d).imp fun _ => And.left

theorem IsTame.exists_eigen {α} (t : IsTame N φ) (c : RamanujanBound.Statement.IsCuspForm φ) (s : HasSatake v φ α) (m : x ∈ frames n) :
    ∃ f : LatAt (frank n) v → ℂ, RamanujanBound.Lat.IsEigen α⁻¹ f ∧ f (std _ _ _) = Cusp.value N φ (span N x) ∧
      ∀ {M y} {j : ℕ} {h : GL _ (v.adicCompletion (Fld n))}, Associated M.det (ϖ ^ j) → IsSub N M y → h.1 = M.map (algebraMap _ _) →
        f (h • std _ _ _) = Cusp.value N φ (span N (x * y)) := by
  obtain ⟨g, e⟩ := mem_frames.1 m
  have k (h) : latFun v φ (h • std _ _ _) (g⁻¹ * matrixAt v (comp v g)) = φ (g * (matrixAt v h)⁻¹)⁻¹ := by
    rw [RamanujanBound.Cusp.latFun_smul_std s.1, ← s.1 _ (inv_mem (mem_unitsOff.1 (mem_of_frame e) v (by simp)))]
    exact congrArg φ (GA.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v; simp; simp [ne])
  refine ⟨_, (RamanujanBound.Cusp.isEigen_latFun c s).map (.proj (g⁻¹ * matrixAt v (comp v g))), ?_, fun {M y j h} d a l => ?_⟩
  · rw [← lattice_frame e, t.value]; simpa using k 1
  obtain ⟨y', b, r⟩ := exists_sub p o d
  obtain ⟨γ, r⟩ := r h l
  have : mark N y = mark N y' := mark_eq.2 ⟨Units.ext (a.real.trans b.real.symm), fun i j => by simpa using sub_mem (a.finite i j) (b.finite i j)⟩
  rw [span, map_mul, this, ← map_mul, ← span, ← lattice_frame (g := g * ((matrixAt v h)⁻¹ * global γ)) (by rw [map_mul, e, r, map_mul]), ← mul_assoc,
    lattice_global, t.value, ← k, LinearMap.proj_apply]

end FormsAsCovers.Tests.Cusp
