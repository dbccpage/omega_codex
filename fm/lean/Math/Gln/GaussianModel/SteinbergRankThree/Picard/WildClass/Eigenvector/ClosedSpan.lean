import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Cochains

noncomputable section

namespace SteinbergRankThree.Picard.Wild.Eigen

open Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Descent.Representation
open scoped MatrixGroups

variable [Datum] (f : SteinbergForm)

abbrev Fn := Gt × GL (Fin 3) ℚ_[ℓ] →ᵇ ℂ

def shift (g : Gt) : Fn →L[ℂ] Fn := compContinuousCLM ℂ ℂ ⟨fun x => (x.1 * g, x.2), by fun_prop⟩

@[simp] theorem shift_apply (g F x) : shift g F x = F (x.1 * g, x.2) := rfl

@[simp] theorem shift_one (F) : shift 1 F = F := by ext; simp

theorem shift_shift (g h F) : shift g (shift h F) = shift (g * h) F := by ext; simp [mul_assoc]

theorem norm_shift (g F) : ‖shift g F‖ ≤ ‖F‖ := norm_compContinuous_le ..

def ofForm : Fn := .ofNormedAddCommGroup (fun x => f.φ x.1 x.2) (by fun_prop) 1 fun _ => f.norm_le ..

@[simp] theorem ofForm_apply (x) : ofForm f x = f.φ x.1 x.2 := rfl

def span : Submodule ℂ Fn := (Submodule.span ℂ (.range (shift · (ofForm f)))).topologicalClosure

instance : CompleteSpace (span f) := Submodule.topologicalClosure.completeSpace _

theorem shift_ofForm_mem (g) : shift g (ofForm f) ∈ span f := subset_closure (Submodule.subset_span ⟨g, rfl⟩)

def point : C(AllPlacesGroup₂, Gt × GL (Fin 3) ℚ_[ℓ]) :=
  ⟨fun x => (G.toGt x.1, x.2), G.isOpenEmbedding_toGt.continuous.prodMap Matrix.SpecialLinearGroup.continuous_toGL⟩

theorem point_apply (x) : point x = (G.toGt x.1, x.2.toGL) := rfl

variable {f} {F F' : Fn} (m : F ∈ span f) (m' : F' ∈ span f)

section

include m

@[elab_as_elim] theorem span_induction {P : Fn → Prop} (closed : IsClosed {F | P F}) (of : ∀ g, P (shift g (ofForm f)))
    (add : ∀ F F', P F → P F' → P (F + F')) (smul : ∀ (c : ℂ) F, P F → P (c • F)) : P F :=
  closure_minimal (fun _ m => Submodule.span_induction (p := fun F _ => P F) (Set.forall_mem_range.2 of) (by simpa using smul 0 _ (of 1))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) m) closed m

theorem shift_mem (g) : shift g F ∈ span f := span_induction m (isClosed_closure.preimage (shift g).continuous)
  (fun _ => (shift_shift ..).symm ▸ shift_ofForm_mem f _) (fun _ _ => (span f).add_mem) fun c _ => (span f).smul_mem c

theorem continuous_shift : Continuous (shift · F) := continuous_iff_continuousAt.2 fun g => by
  refine span_induction m ((LipschitzWith.uniformEquicontinuous (shift ·) 1 fun g => .of_dist_le_mul fun F F' => by
    simpa [dist_eq_norm] using norm_shift g (F - F')).equicontinuous.isClosed_setOfPred_tendsto (shift g).continuous) (fun h => ?_)
    (fun _ _ a b => a.add b) fun c _ a => a.const_smul c
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [Continuous.tendsto' (f := fun k : Gt => ((g * h)⁻¹ * (k * h)).1) (by fun_prop) g 1 (by simp) (f.uniform ε e)] with k near
  exact (dist_le e.le).2 fun x => by simpa [dist_eq_norm, mul_assoc] using near (x.1 * (g * h)) x.2

theorem apply_eq (A B : Fn →L[ℂ] ℂ) (h : ∀ g, A (shift g (ofForm f)) = B (shift g (ofForm f))) : A F = B F :=
  A.eqOn_closure_span (Set.forall_mem_range.2 h) m

theorem left (δ h s) : F (toGt δ * h, unitMat δ * s) = F (h, s) := apply_eq m (evalCLM ℂ _) (evalCLM ℂ _) fun g => by simp [mul_assoc, f.left]

theorem harmonic (h) : IsHarmonic fun s => F (h, s) where
  iwahori s k i := apply_eq m (evalCLM ℂ _) (evalCLM ℂ _) fun _ => (f.harmonic _).iwahori s k i
  rotation s := apply_eq m (evalCLM ℂ _) (evalCLM ℂ _) fun _ => (f.harmonic _).rotation s
  sum s := by
    refine .trans ?_ (apply_eq m (evalCLM ℂ (h, s) + ∑ a ∈ .range ℓ, evalCLM ℂ (h, s * (adjacentAt ℓ a).toGL)) 0 fun _ => by simpa using (f.harmonic _).sum s)
    rw [_root_.add_apply, _root_.sum_apply]; rfl

theorem periodic : Γ.Periodic fun x => F (point x) := fun γ x => by
  refine .trans ?_ (left m γ (G.toGt x.1) x.2); exact congrArg F (Prod.ext rfl (Units.ext rfl))

end

variable (f) in
theorem exists_compact : ∃ C, IsCompact C ∧ ∀ x, ∃ y ∈ C, ∀ F ∈ span f, F x = F (point y) := by
  obtain ⟨C, C', c, c', k⟩ := Γ.cocompact
  refine ⟨_, c.prod c', fun ⟨h, s⟩ => ?_⟩
  obtain ⟨δ, g, e⟩ := mem_Gt.1 h.2
  obtain rfl : toGt δ * G.toGt g = h := Subtype.ext e
  obtain ⟨s, rfl⟩ := mul_left_surjective (unitMat δ) s
  obtain ⟨t, det, right⟩ := exists_det_eq (inv_ne_zero s.det_ne_zero)
  obtain ⟨a, e⟩ : ∃ a : SL(3, ℚ_[ℓ]), a.toGL = s * t := ⟨⟨(s * t).1, by simp [det, s.det_ne_zero]⟩, Units.ext rfl⟩
  obtain ⟨γ, k⟩ := k g a
  exact ⟨Γ.diag γ * (g, a), k, fun F m => (periodic m γ _).trans (by rw [left m, ← right (harmonic m _), ← e]; rfl) |>.symm⟩

def restrict : Fn →L[ℂ] Lp ℂ 2 Γ.prob := toLp 2 Γ.prob ℂ ∘L compContinuousCLM ℂ ℂ point

theorem coeFn_restrict (F) : restrict F =ᵐ[Γ.prob] fun x => F (point x) := coeFn_toLp 2 Γ.prob ℂ _

include m

theorem eq_zero_of_restrict (z : restrict F = 0) : F = 0 := by
  have a : ∀ᵐ x ∂Γ.prob, F (point x) = 0 := (coeFn_restrict F).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 z)
  have b : volume Γ.domain ≠ ⊤ := measure_ne_top_of_subset subset_closure Γ.exists_domain.choose_spec.2.1.measure_ne_top
  rw [Γ.prob, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 b), ae_iff, Measure.restrict_apply₀' Γ.isFundamentalDomain.nullMeasurableSet] at a
  have e : (fun x => F (point x)) = 0 := by
    refine Measure.eq_of_ae_eq (Γ.isFundamentalDomain.measure_zero_of_invariant _ ?_ a) (by fun_prop) continuous_const
    rintro ⟨_, γ, rfl⟩
    exact (Set.eq_preimage_iff_image_eq (Group.mulLeft_bijective (Γ.diag γ))).1 (Set.ext fun x => (periodic m γ x).congr_left.not.symm)
  obtain ⟨C, -, k⟩ := exists_compact f
  exact ext fun x => (k x).elim fun y k => (k.2 F m).trans (congrFun e y)

include m' in
theorem inner_shift (u : G) : ⟪restrict (shift (G.toGt u) F), restrict F'⟫_ℂ = ⟪restrict F, restrict (shift (G.toGt u⁻¹) F')⟫_ℂ := by
  have k (F F') : ⟪restrict F, restrict F'⟫_ℂ = ∫ x, F' (point x) * star (F (point x)) ∂Γ.prob :=
    inner_toLp Γ.prob (F.compContinuous point) (F'.compContinuous point)
  have p : Γ.Periodic fun x => shift (G.toGt u⁻¹) F' (point x) * star (F (point x)) := fun γ x => congr($(periodic (shift_mem m' _) γ x) * star $(periodic m γ x))
  rw [k, k, ← p.integral_mul_right (u, 1)]
  simp [point_apply]

end SteinbergRankThree.Picard.Wild.Eigen
