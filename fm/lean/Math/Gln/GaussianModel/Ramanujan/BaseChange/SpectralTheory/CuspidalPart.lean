import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.HeckeOperators
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerLatticeSupport

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n j m : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ F : GA n E → ℂ} {g x : GA n E} {w : L2 n E} {h : Hecke n} {a : E}

variable (n) in
def triangular (R : Type) [CommRing R] : Subgroup (GL (Fin n) R) :=
  ⟨⟨⟨{b | b.1.BlockTriangular id}, Matrix.BlockTriangular.mul⟩, Matrix.blockTriangular_one⟩, fun {b} t => by
    have := b.invertible; simpa using Matrix.blockTriangular_inv_of_blockTriangular t⟩

theorem triangular_mul {R : Type} [CommRing R] {b} (t : b ∈ triangular n R) (x) : ∃ y, b * unipotent j x = unipotent j y * b := by
  refine ⟨(b.1 * ((unipotent j x).1 - 1) * b⁻¹.1 : Matrix ..), mul_inv_eq_iff_eq_mul.1 (Units.ext (Matrix.ext fun i k => ?_))⟩
  rw [unipotent_apply, ite_eq_left_iff (p := i < j ∧ j ≤ k) |>.2 fun o => .symm ?_]
  · rw [mul_sub, sub_mul, mul_one, b.mul_inv]; exact (add_sub_cancel ..).symm
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.sub_apply, unipotent_apply, Matrix.one_apply, add_sub_cancel_left]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
  obtain l | l | l : p < i ∨ k < q ∨ ¬(p < j ∧ j ≤ q) := by omega
  exacts [by simp [t l], by rw [inv_mem t l, mul_zero], by simp [l]]

theorem exists_triangular (x : GL (Fin n) (Loc v)) : ∃ γ ∈ triangular n E, (comp v (global γ))⁻¹ * x ∈ maximalCompact n v := by
  let B := ((triangular n E).map ((comp v).comp global)).topologicalClosure
  have near {b} (t : b ∈ triangular n (Loc v)) : b ∈ B := by
    let cut (X : Fin n → Fin n → Loc v) : Matrix (Fin n) (Fin n) (Loc v) := .of fun i k => if k < i then 0 else X i k
    have c : Continuous cut := continuous_matrix fun i k => .if_const _ continuous_const (by fun_prop)
    have e : cut b.1 = b.1 := Matrix.ext fun i k => ite_eq_right_iff.2 fun l => (t l).symm
    have d := DenseRange.piMap fun _ : Fin n => DenseRange.piMap fun _ : Fin n => v.denseRange_algebraMap E
    have o : IsOpen {X : Matrix (Fin n) (Fin n) (Loc v) | X.det ≠ 0} := isOpen_ne.preimage continuous_id.matrix_det
    have emb : IsEmbedding (Units.val : GL (Fin n) (Loc v) → _) := Units.isEmbedding_val_mk' (f := Inv.inv)
      (fun X u => (continuousAt_matrix_inv X (by simpa using continuousAt_inv₀ (X.isUnit_iff_isUnit_det.1 u).ne_zero)).continuousWithinAt) (by simp)
    refine (emb.closure_eq_preimage_closure_image _).ge (closure_mono ?_ (o.inter_closure ⟨b.det_ne_zero, e ▸ mem_closure_image c.continuousAt (d b.1)⟩))
    rintro _ ⟨ne, _, ⟨X, rfl⟩, rfl⟩
    have : (algebraMap E _).mapMatrix (.of fun i k => if k < i then 0 else X i k) = cut fun i k => algebraMap E _ (X i k) :=
      Matrix.ext fun i k => by by_cases l : k < i <;> simp [cut, l]
    exact ⟨_, ⟨.mkOfDetNeZero (.of fun i k => if k < i then 0 else X i k) fun z => ne (congr(($this).det).symm.trans (by rw [← RingHom.map_det, z, map_zero])),
      fun i k l => ite_eq_left l, rfl⟩, this⟩
  obtain ⟨b, t, e⟩ : ∃ b ∈ triangular n (Loc v), b • (.std _ _ n : LatAt n v) = x • .std _ _ n := by
    obtain ⟨μ, b, t, e⟩ := exists_diag (P := fun A : LatAt n v => ∃ b ∈ triangular n (Loc v), b • A = x • .std _ _ n) (fun k y A ⟨b, t, e⟩ =>
      ⟨b * (column k y)⁻¹, mul_mem t (inv_mem fun i p (l : p < i) => by
        rw [column, unipotent_apply, ite_eq_right l.ne', ite_eq_right (by omega), add_zero]), by simpa [mul_smul]⟩) ⟨1, one_mem _, one_smul ..⟩
    exact ⟨b * Lat.torus _, mul_mem t (Matrix.blockTriangular_diagonal _), (mul_smul ..).trans e⟩
  obtain ⟨_, o, γ, t, rfl⟩ := mem_closure_iff.1 (near t) _ (isOpen_maximalCompact.preimage (continuous_inv.mul_const x)) (QuotientGroup.eq.1 (smul_std_eq_iff.1 e))
  exact ⟨γ, t, o⟩

theorem constant_unipotent (left : ∀ γ g, φ (global γ * g) = φ g) (y) : constant j φ (unipotent j y * g) = constant j φ g := by
  let := borel (AdeleClass E)
  have : BorelSpace (AdeleClass E) := ⟨rfl⟩
  obtain ⟨μ, _, e⟩ := exists_haar n E
  obtain ⟨F, f⟩ := (Function.factorsThrough_iff (f := fun (x : Fin n → Fin n → Adele E) i k => (x i k : AdeleClass E)) fun x => φ (unipotent j x * g)).1 fun x y q => by
    choose a p using fun i k => QuotientAddGroup.eq_iff_sub_mem.1 (congrFun₂ q i k)
    simp only [← left (unipotent j a) (unipotent j y * g), map_unipotent, ← mul_assoc, ← unipotent_add]
    exact congrArg (fun x => φ (unipotent j x * g)) (funext₂ fun i k => sub_eq_iff_eq_add.1 (p i k).symm)
  simp only [constant, ← mul_assoc, ← unipotent_add, funext_iff.1 f]
  exact (e fun x => F (x + fun i k => (y i k : AdeleClass E))).symm.trans ((integral_add_right_eq_self ..).trans (e F))

theorem constant_triangular (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) {γ} (t : γ ∈ triangular n E) :
    constant j φ (global γ * g) = constant j φ g := by
  replace t : global γ ∈ triangular n (Adele E) := Matrix.BlockTriangular.map _ t
  have a (y) : ∫ x, φ (unipotent j x * (global γ * (unipotent j y * g))) ∂box n E = constant j φ (global γ * g) := by
    obtain ⟨z, e⟩ := triangular_mul (j := j) t y
    rw [← mul_assoc, e, mul_assoc]; exact constant_unipotent left z
  have b (x) : ∫ y, φ (unipotent j x * (global γ * (unipotent j y * g))) ∂box n E = constant j φ g := by
    obtain ⟨z, e⟩ := triangular_mul (j := j) (inv_mem t) x
    refine .trans (integral_congr_ae (.of_forall fun y => (left γ⁻¹ _).symm.trans ?_)) (constant_unipotent left z)
    simp only [map_inv, ← mul_assoc, e, inv_mul_cancel_right, ← unipotent_add, add_comm]
  obtain ⟨C, cpt, e⟩ := exists_box n E
  have swap {f : _ → _ → ℂ} (c : Continuous (Function.uncurry f)) := integral_integral_swap (μ := box n E) (ν := box n E) (f := f) (by
    rw [← e, Measure.prod_restrict]; exact c.continuousOn.integrableOn_compact (cpt.prod cpt))
  have := swap (f := fun x y => φ (unipotent j x * (global γ * (unipotent j y * g))))
    (c.comp' (continuous_unipotent.fst'.fun_mul ((continuous_unipotent.snd'.mul_const g).const_mul _)))
  simpa only [a, b, integral_const, probReal_univ, one_smul] using this.symm

theorem compactSeed_right (s : IsCompactSeed a F) (x) : IsCompactSeed a fun g => F (g * x) :=
  have ⟨C, c, o⟩ := s.compact
  ⟨s.1.comp (continuous_mul_const x), by simp [mul_assoc, s.left], ⟨_, (Homeomorph.mulRight x).isCompact_preimage.2 c, fun g z => by simpa [mul_assoc] using o _ z⟩,
    (s.unramified.and (eventually_compact x)).mono fun _ h => unramified_right h.1 h.2⟩

theorem excess_mem_cusp (c : SlowConstant n v) (ne : a ≠ 0) (s : IsCompactSeed a F) (u : IsUnramified v F) (r : Rep w (series F)) (small : Small (n * m) h)
    (pos : 0 ≤ flatOp v h m) : excess (flatOp v h m) w ∈ cusp n E := by
  refine mem_orthogonal_span.2 ?_
  rintro _ ⟨j, κ, p, q, ker, rfl⟩
  have slow : Slow fun k => ∫⁻ g in tsupport κ, ‖constant j (hecke v (h ^ k) (m * k) (series F)) g‖ₑ ∂haar := by
    refine ker.2.induction_on (p := fun C => Slow fun k => ∫⁻ g in C, ‖constant j (hecke v (h ^ k) (m * k) (series F)) g‖ₑ ∂haar) (by simp [Slow])
      (fun _ _ l t => slow_mono t 1 fun k => by simpa using lintegral_mono_set l)
      (fun _ _ s t => slow_mono (slow_add s t) 1 fun k => by simpa using lintegral_union_le ..) fun g _ => ?_
    obtain ⟨γ, t, o⟩ := exists_triangular (comp v g)
    obtain ⟨x, rfl⟩ := mul_left_surjective (global γ) g
    rw [map_mul, inv_mul_cancel_left] at o
    obtain ⟨V, nhd, slow⟩ := c a _ ne (compactSeed_right s x) (unramified_right u o) m h small j p q
    let e := (Homeomorph.mulRight x).trans (.mulLeft (global γ))
    refine ⟨e '' V, nhdsWithin_le_nhds (by simpa [e] using e.isOpenMap.image_mem_nhds nhd), slow_mono slow 1 fun k => le_of_eq ?_⟩
    rw [← MeasurePreserving.setLIntegral_comp_emb (g := e) ((measurePreserving_mul_left haar _).comp (measurePreserving_mul_right haar x)) e.measurableEmbedding,
      ENNReal.coe_one, one_mul]
    refine lintegral_congr fun g => congrArg enorm ((constant_triangular (continuous_hecke s.continuous_series) (hecke_global s.isSeed.series_global) t).trans ?_)
    simp only [← funext (series_mul_right F · x), hecke_right (unramified_series u) o, mul_assoc]; rfl
  obtain ⟨B, b⟩ := ker.2.exists_bound_of_continuous ker.1
  refine slow_excess pos (innerSL ℂ (constantTermKernel j κ) ∘L .apply ℂ _ w) (slow_mono slow B.toNNReal fun k => ?_)
  change ‖⟪constantTermKernel j κ, (flatOp v h m ^ k) w⟫_ℂ‖ₑ ≤ _
  rw [inner_constantTermKernel ker (r.pow (unramified_series u) small.1 k), constant_conv ker (continuous_hecke s.continuous_series), Bounded.conv,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport κ) fun g o => by simp [image_eq_zero_of_notMem_tsupport o]]
  grw [enorm_integral_le_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun g => by grw [enorm_smul, one_mul, ← ofReal_norm, b]; rfl

end RamanujanBound.Change.Spectral
