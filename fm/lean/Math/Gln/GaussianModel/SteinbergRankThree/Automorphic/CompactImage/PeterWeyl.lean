import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset MeasureTheory Matrix Automorphic
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ} {f : G → ℂ}

variable (G) in
def charSpan : Submodule ℂ (G → ℂ) := .span ℂ {f | ∃ d, IsChar d f}

section
variable (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g ∈ unitaryGroup ι ℂ) {M : Matrix ι ι ℂ}
include u

omit [TopologicalSpace G] in
theorem star_eq_inv (g) : star (ρ g) = ρ g⁻¹ := left_inv_eq_right_inv (u g).1 (by simp [← map_mul])

include c

theorem isChar_block (p : ι → Prop) [DecidablePred p] (z : ∀ g i j, p i → ¬p j → ρ g i j = 0) : ∃ d, IsChar d fun g => ∑ i : Subtype p, ρ g i i := by
  let σ : G →* Matrix (Subtype p) (Subtype p) ℂ := ⟨⟨fun g => (ρ g).toBlock p p, by simp⟩, fun g h => by
    dsimp only; rw [map_mul, toBlock_mul_eq_add p p p, show (ρ g).toBlock p (¬p ·) = 0 from ext fun i j => z g _ _ i.2 j.2]; simp⟩
  refine ⟨_, isChar_trace σ (c.matrix_submatrix _ _) fun g => mem_unitaryGroup_iff.2 ?_⟩
  rw [show star (σ g) = σ g⁻¹ from congr(toBlock $(star_eq_inv ρ u g) p p), ← map_mul, mul_inv_cancel, map_one]

theorem trace_hermitian (h : M.IsHermitian) (k : ∀ g, Commute M (ρ g)) : ∃ f : ℝ → G → ℂ, (∀ r, ∃ d, IsChar d (f r)) ∧
    ∀ g, (M * ρ g).trace = ∑ r ∈ univ.image h.eigenvalues, r * f r g := by
  let a := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary)
  have e : a M = _ := h.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨σ, s⟩ : ∃ σ : G →* Matrix ι ι ℂ, ⇑σ = fun g => a (ρ g) := ⟨⟨⟨fun g => a (ρ g), by simp⟩, by simp⟩, rfl⟩
  refine ⟨_, fun r => isChar_block σ (by simp only [s, a, Unitary.conjStarAlgAut_apply]; fun_prop)
    (fun g => by simp only [s, mem_unitaryGroup_iff, ← map_star, ← map_mul, (u g).2, map_one])
    (h.eigenvalues · = r) fun g i j x y => ?_, fun g => ?_⟩
  · have := congr($(((k g).map a).eq) i j)
    rw [e, diagonal_mul, mul_diagonal, mul_comm, mul_eq_mul_left_iff] at this
    rw [s]; exact this.resolve_left (by simpa [x] using Ne.symm y)
  calc _ = (a (M * ρ g)).trace := by rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle]; simp
    _ = _ := ?_
  rw [map_mul, e]
  refine (sum_image' _ fun i _ => ?_).symm
  rw [sum_subtype (p := (h.eigenvalues · = h.eigenvalues i)) (F := inferInstance) (filter ..) (by simp), Finset.mul_sum]
  exact sum_congr rfl fun j _ => by simp [j.2, s]

theorem trace_mem (k : ∀ g, Commute M (ρ g)) : (fun g => (M * ρ g).trace) ∈ charSpan G := by
  have herm {M} (k : ∀ g, Commute M (ρ g)) : (fun g => ((M + star M) * ρ g).trace) ∈ charSpan G := by
    obtain ⟨f, a, b⟩ := trace_hermitian ρ c u (IsSelfAdjoint.add_star_self M) fun g => (k g).add_left (by simpa [star_eq_inv ρ u] using (k g⁻¹).star_star)
    convert Submodule.sum_smul_mem (charSpan G) (t := univ.image _) Complex.ofReal fun r _ => Submodule.subset_span (a r) with g
    simpa using b g
  convert (charSpan G).smul_mem 2⁻¹ (sub_mem (herm k) ((charSpan G).smul_mem Complex.I (herm fun g => (k g).smul_left Complex.I))) with g
  simp [add_mul, mul_add, ← mul_assoc]; ring

end

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem integrable {E : Type} [NormedAddCommGroup E] {f : G → E} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem map_integral {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {f : G → E} (c : Continuous f) (L : E → E') (l : IsLinearMap ℝ L) : L (∫ g, f g ∂μ) = ∫ g, L (f g) ∂μ :=
  have := FiniteDimensional.complete ℝ E
  ((l.mk' L).toContinuousLinearMap.integral_comp_comm (integrable μ c)).symm

theorem integral_char (h : IsChar d f) : 0 ≤ ∫ g, f g ∂μ ∧ ∃ (s : Finset ℝ) (e : ℝ → G → ℂ), (∀ r ∈ s, 0 ≤ r) ∧ (∀ r, ∃ d, IsChar d (e r)) ∧
    ∀ g, f g - ∫ g, f g ∂μ = ∑ r ∈ s, r * e r g := by
  obtain ⟨ρ, c, u, t⟩ := h
  let P := ∫ g, ρ g ∂μ
  have tr : P.trace = ∫ g, f g ∂μ := (map_integral μ c trace ⟨by simp, by simp⟩).trans (by simp [t])
  have left g : ρ g * P = P := (map_integral μ c (ρ g * ·) ⟨mul_add _, by simp⟩).trans (by simpa using integral_mul_left_eq_self (μ := μ) ρ g)
  have sq : star P * P = P := (map_integral μ c (star · * P) ⟨by simp [add_mul], by simp⟩).trans (by simp [star_eq_inv ρ u, left])
  have self : star P = P := sq ▸ IsSelfAdjoint.star_mul_self P
  have right g : P * ρ g = P := by simpa [self, star_eq_inv ρ u] using congr(star $(left g⁻¹))
  have pos : (1 - P).PosSemidef := by
    convert posSemidef_conjTranspose_mul_self (1 - P); rw [self] at sq; simp [← star_eq_conjTranspose, self, mul_sub, sub_mul, sq]
  obtain ⟨e, a, b⟩ := trace_hermitian ρ c u pos.1 fun g => (Commute.one_left _).sub_left ((right g).trans (left g).symm)
  exact ⟨tr ▸ sq ▸ (posSemidef_conjTranspose_mul_self P).trace_nonneg, _, e, forall_mem_image.2 fun i _ => pos.eigenvalues_nonneg i, a,
    fun g => .trans (by simp [sub_mul, right, tr, t]) (b g)⟩

variable (G) in
def entries : Submonoid C(G, ℂ) where
  carrier := {f | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ), Continuous ρ ∧ (∀ g, ρ g ∈ unitaryGroup ι ℂ) ∧
    ∃ i j, ∀ g, f g = ρ g i j}
  one_mem' := ⟨Unit, inferInstance, inferInstance, 1, continuous_const, fun _ => one_mem _, (), (), fun _ => rfl⟩
  mul_mem' := fun ⟨ι, _, _, ρ, c, u, i, j, e⟩ ⟨κ, _, _, σ, c', u', k, l, e'⟩ => ⟨ι × κ, inferInstance, inferInstance,
    ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩, continuous_matrix fun i j => (c.matrix_elem _ _).mul (c'.matrix_elem _ _),
    fun g => kronecker_mem_unitary (u g) (u' g), (i, k), (j, l), fun g => congr($(e g) * $(e' g))⟩

theorem average_mem {p : C(G, ℂ)} (m : p ∈ StarAlgebra.adjoin ℂ (entries G)) : (fun g => ∫ x, p (x⁻¹ * g * x) ∂μ) ∈ charSpan G := by
  have : star (entries G : Set C(G, ℂ)) ⊆ entries G := fun f ⟨ι, _, _, ρ, c, u, i, j, e⟩ => ⟨ι, _, _, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ,
    c.matrix_map continuous_star, fun g => map_star_mem_unitaryGroup_iff.2 (u g), i, j, by simp [← e]⟩
  have m := (StarAlgebra.adjoin_eq_span (R := ℂ) _).le m
  rw [Set.union_eq_left.2 this, Submonoid.closure_eq] at m
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ a b => ?_) (fun c p _ a => ?_) m
  · rintro p ⟨ι, _, _, ρ, c, u, i, j, e⟩
    have k : Continuous fun x => ρ x * single j i 1 * ρ x⁻¹ := by fun_prop
    convert trace_mem ρ c u (M := ∫ x, ρ x * single j i 1 * ρ x⁻¹ ∂μ) fun g => ?_ with g
    · rw [map_integral μ k (fun M => (M * ρ g).trace) ⟨by simp [add_mul], by simp⟩]
      congr with x
      rw [e, mul_assoc (ρ x), mul_assoc (ρ x), trace_mul_comm]; simp [mul_assoc, trace_single_mul]
    rw [commute_iff_eq, map_integral μ k (· * ρ g) ⟨by simp [add_mul], by simp⟩, map_integral μ k (ρ g * ·) ⟨mul_add _, by simp⟩,
      ← integral_mul_left_eq_self _ g]
    simp [mul_assoc, ← star_eq_inv ρ u, (u g).1]
  · convert (charSpan G).zero_mem; simp
  · convert add_mem a b; exact integral_add (integrable μ (by fun_prop)) (integrable μ (by fun_prop))
  · convert (charSpan G).smul_mem c a; exact integral_const_mul ..

include μ in
theorem exists_near [T2Space G] (c : Continuous f) (k : ∀ x g, f (x⁻¹ * g * x) = f g) {ε : ℝ} (pos : 0 < ε) : ∃ p ∈ charSpan G, ∀ g, ‖f g - p g‖ ≤ ε := by
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ (entries G : Set C(G, ℂ))) fun x y n => by
    obtain ⟨d, ρ, c, u, z⟩ := GaussianFoundations.Galois.exists_rep (compl_singleton_mem_nhds (mt inv_mul_eq_one.1 n |> Ne.symm))
    obtain ⟨i, j, n⟩ : ∃ i j, ρ x i j ≠ ρ y i j := by
      by_contra! e; exact z _ (by rw [map_mul, ← ext e, ← map_mul]; simp) rfl
    exact ⟨_, ⟨⟨_, c.matrix_elem i j⟩, StarAlgebra.subset_adjoin _ _ ⟨_, _, _, ρ, c, by simp [mem_unitaryGroup_iff, u, ← map_mul], i, j, fun _ => rfl⟩, rfl⟩, n⟩
  obtain ⟨p, m, l⟩ := Metric.mem_closure_iff.1 (this.ge (StarSubalgebra.mem_top (x := ⟨f, c⟩))) ε pos
  refine ⟨_, average_mem μ m, fun g => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f g - p (x⁻¹ * g * x)) (C := ε) (.of_forall fun x => by
    rw [← k x g, ← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist (f := ⟨f, c⟩) _).trans l.le)
  rw [integral_sub (by simp) (integrable μ (by fun_prop))] at this
  simpa using this

end SteinbergRankThree.Analysis.Image
