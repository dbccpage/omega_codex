import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.CompactOperator
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Descent.Representation

variable [Datum] {f : SteinbergForm}

namespace Eigen

variable {F : Fn}

open Classical in
def cochain (F : Fn) (h : Addrˣ) (s : GL (Fin 3) ℚ_[ℓ]) : ℝ := if m : h ∈ Gt then (F (⟨h, m⟩, s)).re else 0

@[simp] theorem cochain_val (g : Gt) (s) : cochain F g s = (F (g, s)).re := dite_eq_left g.2

structure Invariant (φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ) : Prop where
  left (δ h s) : φ (unitAddr δ * h) (unitMat δ * s) = φ h s
  harmonic (h) : IsHarmonic (φ h)

theorem invariant (m : F ∈ span f) : Invariant (cochain F) where
  left δ h s := by
    by_cases g : h ∈ Gt
    · lift h to Gt using g
      rw [← val_toGt, ← Subgroup.coe_mul, cochain_val, cochain_val, left m]
    · simp [cochain, Subgroup.mul_mem_cancel_left _ (unitAddr_mem_Gt δ), g]
  harmonic h := by
    unfold cochain; split
    exacts [(harmonic m _).map Complex.reAddGroupHom, by constructor <;> simp]

theorem Invariant.inner_eq {φ ψ} (a : Invariant φ) (b : Invariant ψ) {x x' y y' : Lp ℝ 2 Γ.prob} (g : Gt) {h k : Addrˣ}
    (p : x =ᵐ[Γ.prob] fun z => φ (z.1 * (g * h)) z.2) (q : y =ᵐ[Γ.prob] fun z => ψ (z.1 * (g * k)) z.2)
    (p' : x' =ᵐ[Γ.prob] fun z => φ (z.1 * h) z.2) (q' : y' =ᵐ[Γ.prob] fun z => ψ (z.1 * k) z.2) : ⟪x, y⟫_ℝ = ⟪x', y'⟫_ℝ := by
  refine (integral_congr_ae (q.mul p)).trans (.trans ?_ (integral_congr_ae (q'.mul p')).symm)
  simp only [Pi.mul_apply, ← mul_assoc]
  exact integral_mul_Gt (F := fun x s => ψ (x * k) s * φ (x * h) s) (fun δ x s => by simp only [mul_assoc, a.left, b.left])
    (fun _ n => (exists_det_eq n).imp fun _ ⟨d, e⟩ => ⟨d, fun x s => congr($(Complex.ofReal_injective (e ((b.harmonic _).map Complex.ofRealHom.toAddMonoidHom) s)) *
      $(Complex.ofReal_injective (e ((a.harmonic _).map Complex.ofRealHom.toAddMonoidHom) s)))⟩) g.2

def real : Fn →L[ℝ] Lp ℝ 2 Γ.prob := Complex.reCLM.compLpL 2 Γ.prob ∘L restrict.restrictScalars ℝ

theorem coeFn_real (F) : real F =ᵐ[Γ.prob] fun x => (F (point x)).re := (Complex.reCLM.coeFn_compLpL _).trans ((coeFn_restrict F).fun_comp _)

theorem coeFn_real_shift (F g) : real (shift g F) =ᵐ[Γ.prob] fun x => cochain F (x.1 * g) x.2 :=
  (coeFn_real _).trans (.of_forall fun x => (cochain_val (G.toGt x.1 * g) _).symm)

theorem occurs (m : F ∈ span f) : Occurs f fun g => real (shift g⁻¹ F) where
  inner_mul a b g := by
    simp only [mul_inv_rev]
    exact (invariant m).inner_eq (invariant m) g⁻¹ (coeFn_real_shift F (g⁻¹ * a⁻¹)) (coeFn_real_shift F (g⁻¹ * b⁻¹)) (coeFn_real_shift ..) (coeFn_real_shift ..)
  inner_vector a g c h := by
    simp only [mul_inv_rev, inv_inv]
    exact (invariant m).inner_eq (ψ := fun h s => (c * f.φ h s).re) ⟨by simp [f.left], fun h => (f.harmonic h).map (Complex.reAddGroupHom.comp (.mulLeft c))⟩ g
      (coeFn_real_shift F (g * a⁻¹)) (coeFn_vector ..) (coeFn_real_shift ..) (coeFn_vector ..)
  mem := by
    rw [← one_smul ℂ (shift _ F)]; generalize (1 : ℂ) = c; revert c
    refine span_induction (shift_mem m 1⁻¹) ?_ (fun g c => subset_closure (Submodule.subset_span ⟨c, g, Lp.ext ((coeFn_vector ..).trans
      (coeFn_real (c • shift g (ofForm f))).symm)⟩))
      (fun _ _ a b c => by simpa only [smul_add, map_add] using add_mem (a c) (b c)) fun d _ a c => by simpa only [mul_smul] using a (c * d)
    rw [Set.ofPred_forall]; exact isClosed_iInter fun c => isClosed_closure.preimage (real.continuous.comp (continuous_const_smul c))

theorem exists_shift_ne (m : F ∈ span f) (n : F ≠ 0) : ∃ g, shift g F ≠ F := by
  contrapose! n
  have e (g s) : F (g, s) = F (1, s) := by simpa using congr($(n g) (1, s))
  have const (x) : F x = F (1, 1) := by
    obtain ⟨C, -, k⟩ := exists_compact f
    obtain ⟨⟨g, s⟩, -, k⟩ := k x
    rw [k F m, point_apply, e]
    refine Γ.denseRange_toSL.induction_on (p := fun s => F (1, s.toGL) = F (1, 1)) s (isClosed_eq (by fun_prop) continuous_const) fun γ => ?_
    rw [← left m γ 1 1, e (_ * _), mul_one]; exact congrArg (F ⟨1, ·⟩) (Units.ext rfl)
  have := (harmonic m 1).sum 1
  simp only [const (1, 1 * _), Finset.sum_const, ← succ_nsmul'] at this
  exact ext fun x => (const x).trans ((smul_eq_zero.1 this).resolve_left (Nat.succ_ne_zero _))

theorem exists_multiple (m : F ∈ span f) (n : F ≠ 0) {r : ℝ} (p : 0 < r) : ∃ c : ℂ, ‖c‖ = r ∧ real (c • F) ≠ 0 := by
  by_contra! h
  refine n (eq_zero_of_restrict m (Lp.eq_zero_iff_ae_eq_zero.2 ?_))
  have k (c : ℂ) (e : ‖c‖ = 1) := (coeFn_real _).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (h (r * c) (by simp [e, p.le])))
  filter_upwards [coeFn_restrict F, k 1 (by simp), k .I (by simp)] with x e a b
  exact e.trans (Complex.ext (by simpa [p.ne'] using a) (by simpa [p.ne'] using b))

end Eigen

variable (f) in
structure Eigencochain (w : G → ℝ) where
  φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ
  invariant : Eigen.Invariant φ
  continuous : Continuous fun x : Gt × _ => φ x.1 x.2
  le_one (h s) : |φ h s| ≤ 1
  v : C(Gt, Lp ℝ 2 Γ.prob)
  inner_eq (u : Gt) : ⟪v u, v 1⟫_ℝ = ∫ x, φ x.1 x.2 * φ (x.1 * u.1⁻¹) x.2 ∂Γ.prob
  occurs : Occurs f v
  moves : ∃ g, v g ≠ v 1
  μ : ℝ
  μ_ne_zero : μ ≠ 0
  eigen (g) : ∫ u, w u • v (G.toGt u * g) = μ • v g

open Eigen in
variable (f) in
theorem exists_eigencochain : ∃ V ∈ 𝓝 (1 : G), ∀ w, IsEven w → 0 ≤ w → w.support ⊆ V → 0 < ∫ u, w u → Nonempty (Eigencochain f w) := by
  refine (exists_eigenvector f).imp fun V => .imp_right fun k w h n sub pos => ?_
  obtain ⟨F, m, le, ⟨g, ne⟩, μ, μ0, e⟩ : ∃ F ∈ span f, ‖F‖ ≤ 1 ∧ (∃ g, real (shift g F) ≠ real F) ∧
      ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x, ∫ u, w u • shift (G.toGt u) F x = μ • F x := by
    obtain ⟨F, m, F0, μ, μ0, e⟩ := k w h n sub pos
    obtain ⟨g, ne⟩ := exists_shift_ne m F0
    obtain ⟨c, le, ne⟩ := exists_multiple (sub_mem (shift_mem m g) m) (sub_ne_zero.2 ne) (inv_pos.2 (norm_pos_iff.2 F0))
    rw [smul_sub, map_sub, ← map_smul, sub_ne_zero] at ne
    exact ⟨_, (span f).smul_mem c m, by simp [norm_smul, le, F0], ⟨g, ne⟩, μ, μ0, fun x => by
      simpa only [← integral_smul, smul_comm c, shift_apply, coe_smul] using congr(c • $(e x))⟩
  have i : Integrable fun u => w u • shift (G.toGt u) F := (span f).subtypeL.integrable_comp (Eigen.integrable h ⟨F, m⟩)
  replace e : ∫ u, w u • shift (G.toGt u) F = μ • F := ext fun x => ((evalCLM ℂ x).integral_comp_comm i).symm.trans (e x)
  refine ⟨cochain F, invariant m, by simp only [cochain_val]; fun_prop, fun h s => ?_, ⟨_, real.continuous.comp ((continuous_shift m).comp continuous_inv)⟩,
    fun u => (integral_congr_ae ((coeFn_real_shift F 1⁻¹).mul (coeFn_real_shift F u⁻¹))).trans (by simp), occurs m, ⟨g⁻¹, by simpa⟩, μ, μ0, fun g => ?_⟩
  · unfold cochain; split
    exacts [(Complex.abs_re_le_norm _).trans ((F.norm_coe_le_norm _).trans le), by simp]
  · rw [← integral_inv_eq_self]
    simpa [e, h.symm, shift_shift] using (real ∘L (shift g⁻¹).restrictScalars ℝ).integral_comp_comm i

end SteinbergRankThree.Picard.Wild
