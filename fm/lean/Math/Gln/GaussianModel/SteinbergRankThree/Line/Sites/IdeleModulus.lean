import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.MultiplierGroup

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles Maass Filter Topology MeasureTheory
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {v : Place K} (g : (Away v)ˣ)

theorem modulus_pos : 0 < modulus g := distribHaarChar_pos (A := Away v) (g := g)

theorem volume_smul (s : Set (Away v)) : volume (g • s) = .ofReal (modulus g) * volume s := by
  rw [← distribHaarChar_mul]; exact congrArg (· * _) ENNReal.ofReal_coe_nnreal.symm

theorem map_smul_volume : volume.map (g • · : Away v → Away v) = ENNReal.ofReal (modulus g)⁻¹ • volume := Measure.ext fun s m => by
  rw [Measure.map_apply (continuous_const_smul g).measurable m, Set.preimage_smul, volume_smul, map_inv]; rfl

theorem integral_comp_smul (f : Away v → ℝ) : ∫ u, f (g • u) = (∫ u, f u) / modulus g := by
  refine ((Homeomorph.smul g).measurableEmbedding.integral_map f).symm.trans ?_
  change ∫ u, f u ∂volume.map (g • ·) = _
  rw [map_smul_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (modulus_pos g)).le, smul_eq_mul, inv_mul_eq_div]

variable {g} in
theorem measurePreserving_of_modulus (e : modulus g = 1) : MeasurePreserving (g • · : Away v → Away v) :=
  ⟨(continuous_const_smul g).measurable, by simp [map_smul_volume, e]⟩

theorem modulus_toGL {x : Idele K} (h : ‖ev v x.1‖ = 1) : modulus (toGL v x) = inorm x := by
  have : volume (toGL v x • square v) = volume (x • domain K) := by
    rw [volume_apply (measurableSet_square.const_smul _)]; congr 1; ext z
    rw [GaussianFoundations.Ideles.mem_smul, mem_domain_iff (v := v), proj_smul, map_inv, ← Set.mem_smul_set_iff_inv_smul_mem]; simp [h]
  rw [volume_smul, GaussianFoundations.Ideles.volume_smul] at this
  simpa [(modulus_pos _).le, (inorm_pos x).le] using this

@[simp] theorem inorm_idele : inorm (idele g) = modulus g := by rw [← modulus_toGL (v := v) (by simp), toGL_idele]

theorem inorm_eq (x : Idele K) : inorm x = modulus (toGL v x) * ‖ev v x.1‖ := by
  have e : (pnorm v : ℝ)⁻¹ ^ (-ord v x) = ‖ev v x.1‖⁻¹ := by rw [norm_ev, inv_zpow]
  have z := (norm_ev_pos v x).ne'
  have := modulus_toGL (v := v) (x := x * primeIdele v ^ (-ord v x)) (by
    rw [Units.val_mul, map_mul, norm_mul, ev_zpow, norm_zpow, norm_ev_primeIdele, e, mul_inv_cancel₀ z])
  rw [map_mul (toGL v), map_zpow, toGL_π, one_zpow, mul_one, map_mul, map_zpow, inorm_primeIdele, e] at this
  rw [this, inv_mul_cancel_right₀ z]

@[simp] theorem pos_idele : GaussianFoundations.Ideles.pos (idele g : Class K) = -Real.log (modulus g) := by rw [pos_mk, inorm_idele]
@[fun_prop] theorem continuous_modulus : Continuous (modulus (v := v)) := (continuous_inorm.comp continuous_idele).congr inorm_idele

theorem modulus_principal (γ : Kˣ) : modulus (principal v γ) = ‖algebraMap K (v.adicCompletion K) γ‖⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← inorm_diag γ, inorm_eq (v := v), toGL_diag, diag_val, ev_algebraMap])

theorem modulus_of_valuation {γ : Kˣ} {j} (h : v.valuation K γ = WithZero.exp j) : modulus (principal v γ) = (pnorm v : ℝ) ^ (-j) := by
  rw [modulus_principal, norm_eq_zpow ((valued_algebraMap ..).trans h), zpow_neg]

@[simp] theorem Embedding.Circle.modulus_idele {E : Type} [NormedField E] {F : Embedding v E} (f : F.Circle) : modulus f.idele = 1 :=
  (modulus_of_valuation (j := 0) f.valuation_rat).trans (by simp)

@[simp] theorem mass_pull (D : Div v) : (pull g D).mass = D.mass / modulus g := by simp only [mass_div, pull_apply, integral_comp_smul]
@[simp] theorem mass_pullProfile (α : Profile (Shift v)) : (pullProfile g α).mass = α.mass / modulus g := mass_pull g α

end SteinbergRankThree.Line
