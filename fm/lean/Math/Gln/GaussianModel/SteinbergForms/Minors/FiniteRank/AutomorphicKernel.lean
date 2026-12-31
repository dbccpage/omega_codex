import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.Defs

noncomputable section
namespace SteinbergForms.Minors
open Filter Topology Function Finset
open scoped Pointwise

variable [Datum] {C K : Set LeafGroup} {φ ψ : LeafGroup → ℝ}

theorem lattice_finite (c : IsCompact C) : {γ : lattice | γ.1 ∈ C}.Finite :=
  (((SteinbergForms.Lam.finite_toGc c isCompact_deep).image Γ.toGc).preimage Subtype.val_injective.injOn).subset fun ⟨_, γ, d, e⟩ h => ⟨γ, ⟨e ▸ h, d⟩, e⟩

theorem lattice_cocompact : ∃ C, IsCompact C ∧ ∀ g : LeafGroup, ∃ γ : lattice, γ * g ∈ C := by
  obtain ⟨C, c, h⟩ := Γ.exists_compact_G deep.mem_nhds_one
  refine ⟨_, c.image G.continuous_toGc, G.toGc_surjective.forall.2 fun g => ?_⟩
  obtain ⟨γ, a, b⟩ := h g 1
  exact ⟨⟨_, γ, by simpa using b, rfl⟩, _, a, by simp⟩

theorem kernel_mul (ψ) (γ δ : lattice) (g g') : kernel ψ (γ * g) (δ * g') = kernel ψ g g' :=
  .trans (by simp [kernel, mul_assoc]) (finsum_comp_equiv ((Equiv.mulLeft δ⁻¹).trans (.mulRight γ)))

theorem kernel_mul_left (ψ) (γ : lattice) (g g') : kernel ψ (γ * g) g' = kernel ψ g g' := by simpa using kernel_mul ψ γ 1 g g'

theorem exists_terms (c : IsCompact C) (k : IsCompact K) : ∃ s : Finset lattice, ∀ {ψ : LeafGroup → ℝ}, support ψ ⊆ C → ∀ g ∈ K, ∀ g' ∈ K,
    (support fun γ : lattice => ψ (g'⁻¹ * γ * g)) ⊆ s :=
  ⟨(lattice_finite ((k.mul c).mul k.inv)).toFinset, fun s _ a _ b _ n => by
    simpa [mul_assoc] using Set.mul_mem_mul (Set.mul_mem_mul b (s n)) (Set.inv_mem_inv.2 a)⟩

theorem finite_terms (c : HasCompactSupport ψ) (g g' : LeafGroup) : (support fun γ : lattice => ψ (g'⁻¹ * γ * g)).Finite :=
  let ⟨s, h⟩ := exists_terms c (Set.toFinite {g, g'}).isCompact; s.finite_toSet.subset (h subset_closure g (by simp) g' (by simp))

theorem kernel_sub (a : HasCompactSupport φ) (b : HasCompactSupport ψ) (g g') : kernel (φ - ψ) g g' = kernel φ g g' - kernel ψ g g' :=
  finsum_sub_distrib (finite_terms a g g') (finite_terms b g g')

theorem exists_kernel_le (c : IsCompact C) : ∃ N : ℕ, ∀ {ψ a}, support ψ ⊆ C → (∀ u, |ψ u| ≤ a) → ∀ g g', |kernel ψ g g'| ≤ N * a := by
  obtain ⟨K, k, move⟩ := lattice_cocompact
  obtain ⟨s, h⟩ := exists_terms c k
  refine ⟨#s, fun {ψ _} sub l g g' => ?_⟩
  obtain ⟨⟨γ, a⟩, δ, b⟩ := And.intro (move g) (move g')
  grw [← kernel_mul ψ γ δ, kernel, finsum_eq_sum_of_support_subset _ (h sub _ a _ b), abs_sum_le_sum_abs, sum_le_sum fun _ _ => l _]; simp

theorem continuous_kernel (h : Continuous ψ) (c : HasCompactSupport ψ) : Continuous (kernel ψ).uncurry := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨K, k, sub⟩ := exists_compact_superset (Set.toFinite {g.1, g.2}).isCompact
  obtain ⟨s, e⟩ := exists_terms c k
  refine Continuous.continuousAt (f := fun g : LeafGroup × LeafGroup => ∑ γ ∈ s, ψ (g.2⁻¹ * γ * g.1)) (by fun_prop) |>.congr ?_
  filter_upwards [(isOpen_interior.prod isOpen_interior).mem_nhds (x := g) ⟨sub (by simp), sub (by simp)⟩] with g m
  exact (finsum_eq_sum_of_support_subset _ (e subset_closure _ (interior_subset m.1) _ (interior_subset m.2))).symm

end SteinbergForms.Minors
