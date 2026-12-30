import Gln.GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.LowerPartClosure

namespace FormsAsCovers.Labels
open CategoryTheory Limits Set RamanujanBound RamanujanBound.Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D}

theorem rightCont (c : Shear.IsComplete σ) : RightCont σ := fun θ E e ε pos => by
  obtain ⟨w, anti, mem, lim⟩ := exists_seq_strictAnti_tendsto' (one_half_pos (α := ℝ))
  have cut (n : ℕ) := σ.cuts_lo (add_le_add (le_refl θ) (anti n.lt_add_one).le) E
  choose f g t using fun n => (cut n).1
  obtain ⟨L, p, -, near, -⟩ := c.limit (fun n => σ.lo (θ + w n) E) f (δ := fun n => σ.mass (σ.lo (θ + w n) E) - σ.mass (σ.lo (θ + w (n + 1)) E))
    ⟨θ, θ + 1 / 2, fun n => ⟨e.lo _, (σ.below_lo ..).mono (by linarith [(mem n).2])⟩⟩
    (summable_of_sum_range_le (c := σ.mass (σ.lo (θ + w 0) E)) (fun n => by simp [σ.mass_cuts (cut n)]) fun n => by
      rw [Finset.sum_range_sub']; simp)
    fun n => ⟨_, _, t n, by simp [σ.mass_cuts (cut n)]⟩
  have low : σ.below θ L := σ.below_of_approx fun ε q => ((near ε q).and (lim.eventually_le_const q)).exists.elim fun n h =>
    ⟨_, (σ.below_lo (θ + w n) E).mono (by linarith [h.2]), .inr ⟨_, h.1⟩⟩
  obtain ⟨n, C, g, t, m⟩ := (near ε pos).exists
  obtain ⟨v, h⟩ := t.desc (𝟙 _) (low.perp (e.lo _) le_rfl _)
  exact ⟨w n, Ioo_subset_Ioc_self (mem n), (σ.mass_retract ⟨g, v, h⟩).trans m⟩

end FormsAsCovers.Labels
