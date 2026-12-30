import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.HighestWeights
import Gln.GaussianModel.Foundations.CompactLieGroups.TangentSpace
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Set hiding diagonal
open Filter Topology Matrix Polynomial GaussianFoundations.Lie Motives.Induction
open scoped InnerProductSpace

def HasNoRootOfUnityRatio (s : Set ℂ) : Prop := ∀ n > 0, InjOn (· ^ (n : ℕ)) s

theorem eq_of_sums {s t : Multiset ℂ} (h : ∀ k : ℕ, (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  have e (s : Multiset ℂ) (k) : Finsupp.linearCombination ℕ (fun z => ⇑(powersHom ℂ z)) s.toFinsupp k = (s.map (· ^ k.toAdd)).sum := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_multiset_map_count]
  exact Multiset.toFinsupp.injective <| ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective).restrict_scalars' ℕ <|
    funext fun k => (e s k).trans ((h _).trans (e t k).symm)

section
variable {n : Type} [Fintype n] [DecidableEq n]

instance instCompactSpaceSubtypeMatrixComplexMemSubmonoidUnitaryGroup : CompactSpace (unitaryGroup n ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem exists_simple_weight [Nonempty n] {𝔭 : Submodule ℝ (Matrix n n ℂ)} (sym : ∀ H ∈ 𝔭, IsHermitian H)
    (lie : ∀ X ∈ 𝔭, ∀ Y ∈ 𝔭, Complex.I • (X * Y - Y * X) ∈ 𝔭) (diag : ∀ f, diagonal f ∈ Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))) :
    ∃ H m j, ∀ i, (sym H m).eigenvalues i = (sym H m).eigenvalues j → i = j := by
  let e := toLpLinAlgEquiv (R := ℂ) (n := n) 2
  obtain ⟨_, ⟨H, m, rfl⟩, μ, has, orth⟩ := exists_highest (𝔭 := 𝔭.map (e.toLinearMap.restrictScalars ℝ))
    (by rintro _ ⟨H, m, rfl⟩; exact isSymmetric_toEuclideanLin_iff.2 (sym H m))
    (by rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, lie X x Y y, by simp⟩)
  have h := sym H m
  obtain ⟨_, ⟨j, rfl⟩, eq⟩ := h.spectrum_eq_image_range ▸ AlgEquiv.spectrum_eq e H ▸ has.mem_spectrum
  refine ⟨H, m, j, fun i same => by_contra fun ne => ?_⟩
  let v := h.eigenvectorBasis
  have mem {i} (k : h.eigenvalues i = h.eigenvalues j) : v i ∈ Module.End.eigenspace (e H) μ :=
    Module.End.mem_eigenspace_iff.2 (by rw [← eq, ← k]; exact congrArg (WithLp.toLp 2) (h.mulVec_eigenvectorBasis i))
  have disj {x y : EuclideanSpace ℂ n} (a : x ∈ Module.End.eigenspace (e H) μ) (b : y ∈ Module.End.eigenspace (e H) μ)
      (o : ⟪y, x⟫_ℂ = 0) (k) : x k = 0 ∨ y k = 0 := by
    have := orth x a y b o (e (diagonal (Pi.single k 1))) ((e.toAlgHom.map_adjoin _).le ⟨_, diag _, rfl⟩)
    simpa [e, PiLp.inner_apply, mulVec_diagonal, Pi.single_apply] using this
  refine v.orthonormal.ne_zero i (PiLp.ext fun k => ?_)
  have a := disj (mem same) (mem rfl) (v.orthonormal.2 (Ne.symm ne)) k
  have b := disj (add_mem (mem same) (mem rfl)) (sub_mem (mem same) (mem rfl))
    (by simp [inner_add_right, inner_sub_left, ne, Ne.symm ne]) k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at b ⊢
  grind only

open scoped Matrix.Norms.L2Operator
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {ρ : K →* Matrix n n ℂ} (c : Continuous ρ)
  (u : ∀ g, star (ρ g) = ρ g⁻¹)
include c u

theorem mem_adjoin_tangent {g} (h : HasNoRootOfUnityRatio (spectrum ℂ (ρ g))) : ρ g ∈ Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ)) := by
  have near := (c.tendsto' 1 1 ρ.map_one).eventually ((eventually_matrixLog_mem_tangent c).and eventually_exp_matrixLog₂)
  obtain ⟨k, ⟨m, e⟩, pos⟩ := (((mapClusterPt_one_atTop_pow g).frequently near).and_eventually (eventually_gt_atTop 0)).exists
  have mem : ρ g ^ k ∈ Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ)) := by
    rw [← map_pow, ← e]
    have closed := (Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ))).toSubmodule.closed_of_finiteDimensional
    exact NormedSpace.exp_mem (R := ℂ) (s := Algebra.adjoin ℂ _) closed (Algebra.subset_adjoin (m ⟨_, rfl⟩))
  have : IsStarNormal (ρ g) := ⟨u g ▸ (Commute.refl g).inv_left.map ρ⟩
  refine Algebra.adjoin_singleton_le mem ((Algebra.adjoin_singleton_eq_range_aeval ..).ge ⟨Lagrange.interpolate (ρ g).finite_spectrum.toFinset (· ^ k) id, ?_⟩)
  change aeval (ρ g ^ k) _ = _
  rw [← aeval_X_pow (R := ℂ), ← aeval_comp, ← cfc_polynomial _ (ρ g)]
  refine (cfc_congr fun z m => ?_).trans (cfc_id ℂ (ρ g))
  rw [eval_comp, eval_X_pow]
  exact Lagrange.eval_interpolate_at_node (v := (· ^ k)) id (by simpa using h k pos) (by simpa)

theorem exists_simple_root [Nonempty n] (diag : ∀ f, diagonal f ∈ Submodule.span ℂ (ρ '' {g | HasNoRootOfUnityRatio (spectrum ℂ (ρ g))})) :
    ∃ g z, (ρ g).charpoly.roots.count z = 1 := by
  let 𝔭 := (tangent c).comap (DistribSMul.toLinearMap ℝ _ Complex.I)
  have mem {H} : H ∈ 𝔭 ↔ Complex.I • H ∈ tangent c := Iff.rfl
  have sym (H) (m : H ∈ 𝔭) : IsHermitian H := by simpa using! star_of_mem_tangent c u (mem.1 m)
  obtain ⟨H, m, j, simple⟩ := exists_simple_weight sym
    (fun X x Y y => by simpa [mem, smul_sub, smul_smul] using lie_mem_tangent c (mem.1 x) (mem.1 y)) fun f => by
      refine (Submodule.span_le (p := (Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))).toSubmodule)).2 (image_subset_iff.2 fun g h => ?_) (diag f)
      refine Algebra.adjoin_le (S := Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))) (fun X x => ?_) (mem_adjoin_tangent c u h)
      have : Complex.I • X ∈ 𝔭 := mem.2 (by simpa [smul_smul] using x)
      exact ((Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))).toSubmodule.smul_mem_iff Complex.I_ne_zero).1 (Algebra.subset_adjoin this)
  have h := sym H m
  obtain ⟨t, pos, small⟩ := exists_pos_mul_lt Real.pi_pos ‖h.eigenvalues‖
  obtain ⟨g, e⟩ := mem.1 m t
  let f (i) : ℂ := Circle.exp (h.eigenvalues i * t)
  have : (ρ g).charpoly = ∏ i, (X - C (f i)) := by
    have : t • Complex.I • H = Unitary.toUnits h.eigenvectorUnitary * diagonal (fun i => (h.eigenvalues i * t : ℝ) * Complex.I) *
        (Unitary.toUnits h.eigenvectorUnitary)⁻¹.1 := by
      conv_lhs => rw [h.spectral_theorem, ← smul_assoc, ← map_smul, ← diagonal_smul]
      simp only [Unitary.conjStarAlgAut_apply]
      congr 3; ext; simp; ring
    rw [e, this, Matrix.exp_units_conj, charpoly_mul_comm, Units.inv_mul_cancel_left, exp_diagonal, charpoly_diagonal]
    simp [f, Complex.exp_eq_exp_ℂ]
  have inside (i) : h.eigenvalues i * t ∈ Ioo (-Real.pi) Real.pi := abs_lt.1 <| by
    rw [abs_mul, abs_of_pos pos]; exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm h.eigenvalues i) pos.le).trans_lt small
  refine ⟨g, f j, ?_⟩
  rw [this, roots_prod _ _ (this ▸ (charpoly_monic _).ne_zero)]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.count_map]
  refine Finset.card_eq_one (s := {i | f j = f i}).2 ⟨j, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun i k => simple i ?_⟩⟩
  have := congrArg Complex.arg (Finset.mem_filter.1 k).2
  rw [Circle.arg_exp (inside _).1 (inside _).2.le, Circle.arg_exp (inside _).1 (inside _).2.le] at this
  exact mul_right_cancel₀ pos.ne' this.symm

end

theorem exists_large {G I : Type} [Group G] [Fintype I] [Nonempty I] {n : I → ℕ} {d : ℕ} (pos : ∀ i, 0 < n i)
    (π : G →* ∀ i, unitaryGroup (Fin (n i)) ℂ) {S : Set G} (dense : ∀ g, π g ∈ closure (π '' S))
    (span : Submodule.span ℂ (range fun g i => (π g i).1) = ⊤)
    (h : ∀ g ∈ S, ∃ s : Multiset ℂ, s.card = d ∧ (∀ z ∈ s, ‖z‖ ≤ 1) ∧ HasNoRootOfUnityRatio {z | z ∈ s} ∧
      ∀ k : ℕ, ∑ i, n i * ((π g i).1 ^ k).trace = d * (s.map (· ^ k)).sum) : ∃ i, d ≤ n i := by
  classical
  let K := π.range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : Nonempty (Σ i, Fin (n i)) := ⟨Classical.arbitrary I, 0, pos _⟩
  let ρ : (∀ i, unitaryGroup (Fin (n i)) ℂ) →* Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℂ :=
    (blockDiagonal'RingHom _ ℂ).toMonoidHom.comp (.piMap fun _ => Submonoid.subtype _)
  have eq (g) : ρ g = blockDiagonal' fun i => (g i).1 := rfl
  have c : Continuous ρ := Continuous.matrix_blockDiagonal' (continuous_pi fun i => (continuous_apply i).subtype_val)
  have total (m : I → ℕ) (g : ∀ i, unitaryGroup (Fin (n i)) ℂ) (k : ℕ) :
      ((∑ i, m i • (g i).1.charpoly.roots).map (· ^ k)).sum = ∑ i, m i * ((g i).1 ^ k).trace :=
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))) ..).trans (by simp only [map_nsmul]; simp [trace_pow])
  have roots (g) : (ρ g).charpoly.roots = ∑ i, 1 • (g i).1.charpoly.roots := eq_of_sums fun k => by
    rw [total, ← trace_pow, ← map_pow, eq]; simp [trace_blockDiagonal']
  have equal {g : ∀ i, unitaryGroup (Fin (n i)) ℂ} {s : Multiset ℂ} (e : ∀ k : ℕ, ∑ i, n i * ((g i).1 ^ k).trace = d * (s.map (· ^ k)).sum) (z) :
      ∑ i, n i * (g i).1.charpoly.roots.count z = d * s.count z := by
    have := eq_of_sums (t := d • s) fun k => (total n g k).trans (by simp [e, Multiset.map_nsmul, Multiset.sum_nsmul])
    simpa only [Multiset.count_sum', Multiset.count_nsmul] using congr(Multiset.count z $this)
  obtain ⟨g, z, one⟩ := exists_simple_root (ρ := ρ.comp K.subtype) (c.comp continuous_subtype_val) (fun g => blockDiagonal'_conjTranspose _) fun f => by
    set V := Submodule.span ℂ (ρ.comp K.subtype '' {g | HasNoRootOfUnityRatio (spectrum ℂ (ρ.comp K.subtype g))})
    have mem (g) : ρ (π g) ∈ V := by
      refine (V.closed_of_finiteDimensional.preimage c).closure_subset_iff.2 (image_subset_iff.2 fun g m => ?_) (dense g)
      obtain ⟨s, -, -, neat, e⟩ := h g m
      refine Submodule.subset_span ⟨⟨π g, subset_closure ⟨g, rfl⟩⟩, fun k p => (neat k p).mono fun z m => ?_, rfl⟩
      have m : z ∈ (ρ (π g)).charpoly.roots := (mem_roots (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 m)
      obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 (roots _ ▸ m)
      by_contra no
      have := Finset.sum_eq_zero_iff.1 ((equal e z).trans (by rw [Multiset.count_eq_zero.2 no, mul_zero])) i (by simp)
      exact Multiset.count_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pos i).ne') (Multiset.mem_of_mem_nsmul m)
    have := (Submodule.span_le (p := V.comap (IsLinearMap.mk' (R := ℂ) blockDiagonal' ⟨blockDiagonal'_add, blockDiagonal'_smul⟩))).2
      (range_subset_iff.2 mem) (span.ge (Submodule.mem_top (x := fun i => diagonal fun a => f ⟨i, a⟩)))
    exact blockDiagonal'_diagonal (fun i a => f ⟨i, a⟩) ▸ this
  obtain ⟨⟨_, s⟩, e, rfl⟩ : g.1 ∈ Prod.fst '' ⋂ k : ℕ, {x : (∀ i, unitaryGroup (Fin (n i)) ℂ) × (Fin d → Metric.closedBall (0 : ℂ) 1) |
      ∑ i, n i * ((x.1 i).1 ^ k).trace = d * ∑ j, (x.2 j).1 ^ k} := by
    refine (isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun k => isClosed_eq (by fun_prop) (by fun_prop))).closure_subset_iff.2
      (image_subset_iff.2 fun g m => ?_) (closure_minimal (range_subset_iff.2 dense) isClosed_closure g.2)
    obtain ⟨⟨s⟩, rfl, le, -, e⟩ := h g m
    exact ⟨(π g, fun j => ⟨s[j.1]'j.2, by simpa using le _ (List.getElem_mem _)⟩),
      mem_iInter.2 fun k => (e k).trans (congrArg _ (Fin.sum_univ_fun_getElem s (· ^ k)).symm), rfl⟩
  have e := equal (g := g.1) (s := Finset.univ.1.map fun j => (s j).1) (fun k => (mem_iInter.1 e k).trans (by rw [Multiset.map_map]; rfl)) z
  simp only [MonoidHom.comp_apply, roots, Multiset.count_sum', one_smul, K.subtype_apply] at one
  obtain ⟨i, -, max⟩ := Finset.univ.exists_max_image n Finset.univ_nonempty
  refine ⟨i, (Nat.le_of_dvd (one.ge.trans (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (pos i))) ⟨_, e⟩).trans ?_⟩
  rw [← mul_one (n i), ← one, Finset.mul_sum]
  exact Finset.sum_le_sum fun j m => Nat.mul_le_mul_right _ (max j m)

end GaussianFoundations.SlidingFunctions.Packets
