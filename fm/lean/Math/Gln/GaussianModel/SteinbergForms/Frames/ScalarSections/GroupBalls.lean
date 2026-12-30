import Gln.GaussianModel.SteinbergForms.Frames.Defs
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells
import Gln.GaussianModel.SteinbergForms.Lamination.Groups
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.RealRepresentation

noncomputable section

namespace SteinbergForms
open Maass Filter Topology MeasureTheory SteinbergRankThree.Balls

namespace Balls
variable {H : DimGroup} {A : Type*} [NormedRing A] {ρ : H →* A}

theorem hasBalls [NormedSpace ℝ A] [FiniteDimensional ℝ A] (h : IsRealPart (G := H) ρ) (c : Continuous ρ) : HasBalls H := h.hasBalls c

section Adjoint
open Matrix
open scoped Kronecker MatrixGroups
variable {I κ : Type} [Fintype κ] [DecidableEq κ]

def adjoint : (I → Matrix κ κ ℂ)ˣ →* (I → Matrix (κ × κ) (κ × κ) ℂ) where
  toFun x w := x.1 w ⊗ₖ (x⁻¹.1 w)ᵀ
  map_one' := by ext1; simp
  map_mul' x y := by ext1; simp only [_root_.mul_inv_rev, Units.val_mul, Pi.mul_apply, transpose_mul, mul_kronecker_mul]

theorem eventually_smul_mem [Nonempty κ] {U : Set (SpecialLinearGroup κ ℂ)} (u : U ∈ 𝓝 1) :
    ∀ᶠ y : Matrix κ κ ℂ in 𝓝 1, ∃ x ∈ U, ∃ c : ℂ, x.1 = c • y := by
  obtain ⟨V, v, s⟩ := (mem_nhds_subtype _ _ _).1 u
  have d : Tendsto (fun y : Matrix κ κ ℂ => y.det⁻¹) (𝓝 1) (𝓝 1) := by simpa using (continuous_id.matrix_det.tendsto (1 : Matrix κ κ ℂ)).inv₀ (by simp)
  have t := (d.cpow (tendsto_const_nhds (x := (Fintype.card κ : ℂ)⁻¹)) (by simp)).smul (tendsto_id (x := 𝓝 (1 : Matrix κ κ ℂ)))
  rw [Complex.one_cpow, one_smul] at t
  filter_upwards [t.eventually_mem v, d.eventually_ne one_ne_zero] with y m z
  exact ⟨⟨_, by rw [det_smul, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]; exact inv_mul_cancel₀ (by simpa using z)⟩, s m, _, rfl⟩

end Adjoint

open NumberField
open scoped Matrix.Norms.Operator
variable [Datum]

def realAdjoint : Gd →* (InfinitePlace F → Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
  QuotientGroup.lift (unseen.comap Gw.val) (adjoint.comp ((Units.map (realMat (B := D') (S := lams)).toMonoidHom).comp Gw.val)) fun g u => by
    refine funext fun w => ?_
    obtain ⟨r, -, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (((G.mem_unseen (g := ⟨g.val, (mem_unseen.1 u).2.1⟩)).1 u).1 w)
    replace e : realMat g.val.1 w = r • 1 := e.symm.trans (Matrix.smul_one_eq_diagonal r).symm
    have k : realMat g.val.1 w * realMat g.val⁻¹.1 w = 1 := by rw [← Pi.mul_apply, ← map_mul]; simp
    change Matrix.kroneckerMap (· * ·) (realMat g.val.1 w) (realMat g.val⁻¹.1 w).transpose = 1
    rw [e, smul_one_mul] at k
    rw [e, Matrix.smul_kronecker, ← Matrix.kronecker_smul, ← Matrix.transpose_smul, k]; simp

theorem continuous_realAdjoint : Continuous realAdjoint := by
  refine Gw.isOpenQuotientMap.continuous_comp_iff.1 (continuous_pi fun w => continuous_matrix fun i j => ?_)
  have c {f : Gw → Addr} (c : Continuous f) (i j) : Continuous fun g => realMat (f g) w i j := ((continuous_apply w).comp (continuous_realMat.comp c)).matrix_elem i j
  exact (c (f := fun g => g.val.1) (by fun_prop) i.1 j.1).mul (c (f := fun g => g.val⁻¹.1) (by fun_prop) j.2 i.2)

def finitePart : G →* G := .mk' (fun g => (G.real (G.realPart g))⁻¹ * g) fun g h => by
  have := G.conj_real ((G.real (G.realPart g))⁻¹ * g) (G.realPart h)⁻¹
  simp only [map_mul, map_inv, G.realPart_real, inv_mul_cancel, one_mul, inv_one, mul_one] at this
  rw [← mul_assoc _ _ h, ← mul_assoc _ _ h, mul_inv_eq_iff_eq_mul.1 this]
  simp [mul_assoc]

theorem isRealPart : IsRealPart (G := 𝔾) realAdjoint := fun W w => by
  let π := LeafGroup.toTranslationGroup.comp G.toGc
  have c : Continuous π := LeafGroup.continuous_groupInclusion.comp G.continuous_toGc
  obtain ⟨R, r, V, v, s⟩ := mem_nhds_prod_iff.1 (Continuous.tendsto' (f := fun p : ArchimedeanGroup × G => π (G.real p.1 * p.2)) (by fun_prop) (1, 1) 1 (by simp) w)
  obtain ⟨N, z, l⟩ := G.exists_level_subset v
  obtain ⟨J, -, U, u, k⟩ := Filter.mem_pi.1 (nhds_pi (A := fun _ : InfinitePlace F => Matrix.SpecialLinearGroup (Fin n) ℂ) ▸ r)
  let O := ((G.level N).comap finitePart).map π
  have o : IsOpen (O : Set Gd) := O.isOpen_of_mem_nhds
    ((LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap.comp G.isOpenQuotientMap_toGc.isOpenMap).image_mem_nhds (G.eventually_level z))
  refine ⟨O, ⟨O.isClosed_of_isOpen o, o⟩, O.one_mem, ?_⟩
  have t (w) : Tendsto (fun g => Matrix.of fun i j => realAdjoint g w (i, 0) (j, 0)) (comap realAdjoint (𝓝 1)) (𝓝 1) :=
    (Continuous.tendsto' (f := fun a : InfinitePlace F → Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ => Matrix.of fun i j => a w (i, 0) (j, 0))
      (continuous_matrix fun _ _ => by simp only [Matrix.of_apply]; fun_prop) 1 1 (by ext; simp [Matrix.one_apply])).comp tendsto_comap
  filter_upwards [eventually_all.2 fun w => (t w).eventually (eventually_smul_mem (u w))]
  rintro _ h ⟨g, m, rfl⟩
  choose x mem a e using h
  have same : G.toGc (G.real (x * (G.realPart g)⁻¹)) = 1 := G.toGc_eq_one.2 (G.mem_unseen.2 ⟨fun w => by
    obtain ⟨b, e⟩ : ∃ b : ℂ, (x w).1 = b • (G.realPart g w).1 := ⟨a w * realMat g.1⁻¹.1 w 0 0, by
      rw [e, mul_smul]; congr 1; ext; exact mul_comm ..⟩
    have : (x w * (G.realPart g w)⁻¹).1 = b • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, e, smul_mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [G.realPart_real]
    exact Subgroup.mem_center_iff.2 fun y => Subtype.ext (show y.1 * (x w * (G.realPart g w)⁻¹).1 = (x w * (G.realPart g w)⁻¹).1 * y.1 by rw [this]; simp),
    fun v h _ => ⟨1, (G.fin_real h _).trans (map_one _).symm⟩, fun v h _ => G.fin_real h _⟩)
  have : π (G.real x * finitePart g) ∈ W := s (a := (x, finitePart g)) ⟨k fun w _ => mem w, l m⟩
  simpa [π, finitePart, ← mul_assoc, show G.toGc (G.real x) = G.toGc (G.real (G.realPart g)) by simpa [mul_inv_eq_one] using same] using this

end Balls

open scoped Matrix.Norms.Operator
variable [Datum]

theorem hasBalls : HasBalls 𝔾 := Balls.hasBalls Balls.isRealPart Balls.continuous_realAdjoint

theorem OpenHom.hasBalls {H : DimGroup} (f : OpenHom H 𝔾) : HasBalls H := by
  refine Balls.hasBalls (ρ := Balls.realAdjoint.comp f.toMonoidHom) (fun W w => ?_) (Balls.continuous_realAdjoint.comp f.isOpenEmbedding.continuous)
  obtain ⟨O, o, one, e⟩ := Balls.isRealPart (f '' W) (map_one f.toMonoidHom ▸ f.isOpenEmbedding.image_mem_nhds.2 w)
  exact ⟨f ⁻¹' O, o.preimage f.isOpenEmbedding.continuous, by simpa using one,
    (((tendsto_comap_iff (f := f.toMonoidHom) (g := Balls.realAdjoint)).2 tendsto_comap).eventually e).mono fun g h m => f.isOpenEmbedding.injective.mem_set_image.1 (h m)⟩

end SteinbergForms
