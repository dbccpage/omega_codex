import Gln.GaussianModel.Foundations.Moduli.Matrices.Volume

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Submodule RealInnerProductSpace Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
abbrev HilbertSchmidtOperators := PiLp 2 fun _ : Fin (finrank ℝ E) => E

def op : HilbertSchmidtOperators E ≃ₗ[ℝ] E →L[ℝ] E := WithLp.linearEquiv .. ≪≫ₗ (stdOrthonormalBasis ℝ E).toBasis.constr ℝ ≪≫ₗ LinearMap.toContinuousLinearMap

theorem op_basis (K : HilbertSchmidtOperators E) (i) : op K (stdOrthonormalBasis ℝ E i) = K i := by simp [op]

def pr (U : Submodule ℝ E) : HilbertSchmidtOperators E := .toLp 2 fun i => U.starProjection (stdOrthonormalBasis ℝ E i)

@[simp] theorem orthProj_bot : pr (⊥ : Submodule ℝ E) = 0 := by ext; simp [pr]

theorem inner_orthProj {U : Submodule ℝ E} {n} (b : OrthonormalBasis (Fin n) ℝ U) {K : HilbertSchmidtOperators E} {T : E →L[ℝ] E}
    (h : ∀ i, T (stdOrthonormalBasis ℝ E i) = K i) : ⟪pr U, K⟫ = ∑ j, ⟪(b j : E), T (b j)⟫ := by
  simp only [PiLp.inner_apply, pr, ← h, starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, coe_sum, sum_inner]
  rw [Finset.sum_comm]; congr! 1 with j
  conv_rhs => arg 3; rw [← (stdOrthonormalBasis ℝ E).sum_repr' (b j)]
  simp [inner_sum, inner_smul_left, inner_smul_right, real_inner_comm (b j : E)]

theorem inner_orthProj_of_le {U V : Submodule ℝ E} (h : U ≤ V) : ⟪pr U, pr V⟫ = finrank ℝ U := by
  have n (j) : ‖(stdOrthonormalBasis ℝ U j : E)‖ = 1 := (stdOrthonormalBasis ℝ U).norm_eq_one j
  rw [inner_orthProj (stdOrthonormalBasis ℝ U) (T := V.starProjection) fun _ => rfl]
  simp [fun x : U => starProjection_eq_self_iff.2 (h x.2), n]

theorem finrank_inf_le_inner (U V : Submodule ℝ E) : finrank ℝ ↥(U ⊓ V) ≤ ⟪pr U, pr V⟫ := by
  have e (W : Submodule ℝ E) : ⟪pr U, pr W⟫ = ∑ j, ‖W.starProjection (stdOrthonormalBasis ℝ U j)‖ ^ 2 := by
    rw [inner_orthProj (stdOrthonormalBasis ℝ U) (T := W.starProjection) fun _ => rfl]
    congr! 1; rw [real_inner_comm]; exact W.re_inner_starProjection_eq_normSq _
  rw [← inner_orthProj_of_le inf_le_left, real_inner_comm, e, e]
  gcongr
  rw [← starProjection_comp_starProjection_of_le inf_le_right]
  exact norm_starProjection_apply_le ..

def projectionForForm (U : Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : HilbertSchmidtOperators E := pr (U.map g.toLinearMap)

@[simp] theorem projectionAt_bot : projectionForForm (⊥ : Submodule ℝ E) = 0 := by ext1; simp [projectionForForm]

theorem inner_projectionAt {U V : Submodule ℝ E} (h : U ≤ V ∨ V ≤ U) (g) : ⟪projectionForForm U g, projectionForForm V g⟫ = finrank ℝ ↥(U ⊓ V) := by
  obtain h | h := h
  · rw [inf_eq_left.2 h, projectionForForm, projectionForForm, inner_orthProj_of_le (map_mono h), g.finrank_map_eq]
  · rw [inf_eq_right.2 h, real_inner_comm, projectionForForm, projectionForForm, inner_orthProj_of_le (map_mono h), g.finrank_map_eq]

theorem finrank_inf_le_inner_projectionAt (U V : Submodule ℝ E) (g) : finrank ℝ ↥(U ⊓ V) ≤ ⟪projectionForForm U g, projectionForForm V g⟫ := by
  rw [← g.finrank_map_eq, Submodule.map_inf _ g.injective]; exact finrank_inf_le_inner ..

theorem norm_projectionAt_le (U : Submodule ℝ E) (g) : ‖projectionForForm U g‖ ≤ √(finrank ℝ E) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, inner_projectionAt (.inl le_rfl)]; exact_mod_cast finrank_le _

variable (E) in
def gradients : PointedCone ℝ ((E ≃ₗ[ℝ] E) → HilbertSchmidtOperators E) where
  carrier := {M | ∃ (f : (E ≃ₗ[ℝ] E) → ℝ) (B C : ℝ), ∀ g, 0 ≤ f g ∧ ‖M g‖ ≤ B ∧ ∀ (h : E ≃ₗ[ℝ] E) (K : HilbertSchmidtOperators E),
    (∀ x, h x = x + op K x) → ‖op K‖ ≤ 1 / 6 → f (g ≪≫ₗ h) ≤ f g + 2 * ⟪M g, K⟫ + C * ‖op K‖ ^ 2}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := fun ⟨f, B, C, H⟩ ⟨f', B', C', H'⟩ => ⟨f + f', B + B', C + C', fun g =>
    ⟨add_nonneg (H g).1 (H' g).1, norm_add_le_of_le (H g).2.1 (H' g).2.1, fun h K e s => by
      simp only [Pi.add_apply, inner_add_left]; linarith [(H g).2.2 h K e s, (H' g).2.2 h K e s]⟩⟩
  smul_mem' := fun ⟨c, p⟩ M ⟨f, B, C, H⟩ => ⟨fun g => c * f g, c * B, c * C, fun g => by
    simp only [Nonneg.mk_smul, Pi.smul_apply, norm_smul_of_nonneg p, real_inner_smul_left]
    exact ⟨mul_nonneg p (H g).1, by grw [(H g).2.1], fun h K e s => by grw [(H g).2.2 h K e s]; linarith⟩⟩

theorem defect_mem (A B : Submodule ℝ E) : projectionForForm A + projectionForForm B - projectionForForm (A ⊔ B) - projectionForForm (A ⊓ B) ∈ gradients E := by
  obtain ⟨C, hC⟩ := logVol_submodular A B
  refine ⟨fun g => logVol A g + logVol B g + C - logVol (A ⊔ B) g - logVol (A ⊓ B) g, _, 76 * finrank ℝ E, fun g => ⟨by linarith [hC g],
    norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_projectionAt_le ..) (norm_projectionAt_le ..)) (norm_projectionAt_le ..)) (norm_projectionAt_le ..), fun h K e s => ?_⟩⟩
  have (U : Submodule ℝ E) : |logVol (U.map g.toLinearMap) h - 2 * ⟪projectionForForm U g, K⟫| ≤ finrank ℝ E * (19 * ‖op K‖ ^ 2) := by
    obtain ⟨b, hb⟩ := logVol_near (U.map g.toLinearMap) e s
    rwa [projectionForForm, inner_orthProj b (op_basis K)]
  simp only [abs_le] at this
  simp only [logVol_trans, Pi.add_apply, Pi.sub_apply, inner_add_left, inner_sub_left]
  linarith [this A, this B, this (A ⊔ B), this (A ⊓ B)]

theorem exists_small {M} (m : M ∈ gradients E) {ε : ℝ} (p : 0 < ε) : ∃ g, ‖M g‖ < ε := by
  obtain ⟨f, B, C, H⟩ := m
  obtain ⟨D, hD⟩ : ∃ D, ∀ g, ‖op (M g)‖ ≤ D := ⟨_, fun g => (op (E := E)).toLinearMap.toContinuousLinearMap.le_opNorm_of_le (H g).2.1⟩
  have ev {a b : ℝ} (h : 0 < b) : ∀ᶠ t in 𝓝[>] 0, t * a < b :=
    ((continuous_id.mul_const a).tendsto' 0 0 (zero_mul a)).eventually_lt_const h |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, t₀ : 0 < t, t₁, t₂⟩ := (eventually_mem_nhdsWithin.and ((ev (a := D) (b := 1 / 6) (by simp)).and (ev (a := |C| * D ^ 2) (pow_pos p 2)))).exists
  by_contra! big
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ g, f g) (show 0 < t * ε ^ 2 by positivity))
  have n : ‖op (-(t • M g))‖ ≤ t * D := by rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg t₀.le]; grw [hD g]
  let h := (ContinuousLinearEquiv.ofUnit (Units.oneSub (-op (-(t • M g))) (by rw [norm_neg]; linarith))).toLinearEquiv
  have h₁ := (H g).2.2 h (-(t • M g)) (fun x => sub_neg_eq_add x _) (by linarith)
  have h₂ := ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun g => (H g).1⟩ (g ≪≫ₗ h)
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₁
  grw [le_abs_self C, n, ← big g] at h₁
  nlinarith

end GaussianFoundations.Moduli.Matrices
