import Gln.GaussianModel.SteinbergForms.Lamination.Lists.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree.Half SteinbergRankThree.Lam Set Filter Topology
open scoped Pointwise NNReal

variable [Datum] {y z : Hs₂} {k : LocalGL₂} {δ : D'ˣ}

theorem exists_vertices : (region Hs₂ 0).Nonempty := let ⟨z, h⟩ := exists_vertex (m := m); ⟨fun _ => z, mem_region_pi.2 fun _ => h⟩

theorem smul_mem_zero (a : y ∈ region Hs₂ 0) (b : z ∈ region Hs₂ 0) (h : k • y ∈ region Hs₂ 0) : k • z ∈ region Hs₂ 0 := by
  rw [mem_region_pi] at *; exact fun e => (smul_mem_region_zero (b e)).2 ((smul_mem_region_zero (a e)).1 (h e))

theorem mem_vertexGroup (h : z ∈ region Hs₂ 0) : δ ∈ vertexGroup ↔ unitMat δ • z ∈ region Hs₂ 0 := by
  refine MulAction.mem_stabilizer_set.trans ⟨fun k => (k z).2 h, fun k y => ⟨fun a => ?_, fun a => smul_mem_zero h a k⟩⟩
  simpa only [inv_smul_smul] using smul_mem_zero (k := (unitMat δ)⁻¹) k a (by rwa [inv_smul_smul])

theorem isVertex_smul (h : z ∈ region Hs₂ 0) (k : LocalGL₂) (e) : IsVertex ((k • z) e) := (Hs.isVertex_of_mem (mem_region_pi.1 h e)).smul (k e)

theorem ell_le_height (h : z ∈ region Hs₂ 0) (n : δ ∉ vertexGroup) : ℓ ≤ height (unitMat δ • z) := by
  obtain ⟨e, n⟩ := not_forall.1 (mt ((mem_vertexGroup h).2 ∘ mem_region_pi.2) n)
  exact ((isVertex_smul h _ e).ell_le_height n).trans ((height_pi_le.1 le_rfl).2 e)

theorem exists_unit_near (k : LocalGL₂) : ∃ δ, ∀ z : Hs₂, k • z ∈ region Hs₂ 0 → unitMat δ • z ∈ region Hs₂ 0 := by
  have o : ∀ᶠ g : LocalGL₂ in 𝓝 1, ∀ e i j, ‖g e i j‖₊ ≤ 1 := eventually_all.2 fun e => eventually_all.2 fun i => eventually_all.2 fun j =>
    mem_of_superset (((IsUltrametricDist.isOpen_closedBall (0 : ℚ_[ℓ]) one_ne_zero).preimage
      ((Units.continuous_val.comp (continuous_apply e)).matrix_elem i j)).mem_nhds (by by_cases c : i = j <;> simp [c])) fun _ => mem_closedBall_zero_iff.1
  obtain ⟨δ, a, b⟩ := denseRange_unitMat.mem_nhds ((continuous_mul_const k⁻¹).tendsto' k 1 (mul_inv_cancel k) (o.and (continuous_inv.tendsto' 1 1 inv_one o)))
  refine ⟨δ, fun z h => mem_region_pi.2 fun e => ?_⟩
  replace h := mem_region_pi.1 h e
  rw [← inv_smul_smul k z, smul_smul]
  refine (spread_eq_one_of_mem h).1 ((spread_comm ..).trans (le_antisymm ((spread_smul_le (a e) (b e) _).trans ?_) (one_le_spread ..)))
  grw [mem_region_iff_height.1 h]; simp

theorem exists_finset_units (R) : ∃ Δ : Finset D'ˣ, ∀ z ∈ region Hs₂ R, (∀ e, IsVertex (z e)) → ∃ δ ∈ Δ, unitMat δ • z ∈ region Hs₂ 0 := by
  classical
  obtain ⟨s, h⟩ := exists_finset_vertices (m := m) R
  choose δ d using exists_unit_near
  refine ⟨(Fintype.piFinset fun _ => s).image δ, fun z r v => ?_⟩
  choose k a b using fun e => h _ (mem_region_pi.1 r e) (v e)
  exact ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 a), d k z (mem_region_pi.2 b)⟩

theorem vertexGroup_finite {C : Set Gd} (c : IsCompact C) : {δ | δ ∈ vertexGroup ∧ toTranslationGroup δ ∈ C}.Finite :=
  let ⟨z, v⟩ := exists_vertices; (finite_units c 0).subset fun _ h => ⟨h.2, z, v, (mem_vertexGroup v).1 h.1⟩

end SteinbergForms.Lam.Lists
