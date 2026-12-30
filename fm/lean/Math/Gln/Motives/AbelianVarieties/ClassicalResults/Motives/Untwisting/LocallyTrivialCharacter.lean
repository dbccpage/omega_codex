import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open Filter Topology

theorem exists_eventually_eq_one {G K I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K]
    [TopologicalSpace K] [T1Space K] [ContinuousMul K] [Finite I] (η : I → G →* K) {N : ℕ} {D : Set G}
    (c : ∀ i, Continuous (η i)) (hN : N ≠ 0) (hD : Dense D) (h : ∀ σ ∈ D, ∃ i, η i σ ^ N = 1) :
    ∃ i, ∀ᶠ σ in 𝓝 (1 : G), η i σ = 1 := by
  classical
  have := Fintype.ofFinite I
  let Z (i : I) : Subgroup G := ((powMonoidHom N).comp (η i)).ker
  have cl (i : I) : IsClosed (Z i : Set G) := (isClosed_singleton (x := (1 : K))).preimage ((c i).pow N)
  have cover : ⋃ i, (Z i : Set G) = Set.univ := by
    rw [← (isClosed_iUnion_of_finite cl).closure_eq]
    exact (hD.mono fun σ m => Set.mem_iUnion.2 (h σ m)).closure_eq
  obtain ⟨i, -, fin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := Z) (g := fun _ => 1) (s := Finset.univ)
    (by simpa using cover)
  have o := ((Polynomial.nthRootsFinset N (1 : K)).erase 1).finite_toSet.isClosed.isOpen_compl.preimage (c i)
  refine ⟨i, ?_⟩
  filter_upwards [((Z i).isOpen_of_isClosed_of_finiteIndex (cl i)).mem_nhds (Z i).one_mem,
    o.mem_nhds (x := 1) (by simp)] with σ a b
  by_contra ne
  exact b (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ne, (Polynomial.mem_nthRootsFinset hN.bot_lt 1).2 a⟩))

theorem u6 (ℓ : ℕ) [Fact ℓ.Prime] : U6 ℓ := fun _ _ _ η _ _ c hN hD h => exists_eventually_eq_one η c hN hD h

end AbelianMotives.ClassicalResults₂.Hodge
