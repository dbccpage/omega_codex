import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.MeshGrading

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Finset
variable {k i : ℕ}

def notch (k i : ℕ) (x : ℝ) : ℝ := (k : ℝ)⁻¹ * ⌊k * x + i / k⌋

theorem notch₂ (k i) : Score (notch k i) :=
  (Score.mul (by positivity)).comp (Score.floor.comp ((Score.add _).comp (Score.mul k.cast_nonneg)))

theorem abs_notch (h : i < k) (x) : |notch k i x - x| ≤ (k : ℝ)⁻¹ := by
  have p : (0 : ℝ) < k := mod_cast h.pos
  have : (i / k : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one p).2 (mod_cast h.le)⟩
  rw [show notch k i x - x = (k : ℝ)⁻¹ * (⌊k * x + i / k⌋ - k * x) by simp [notch, mul_sub, p.ne'], abs_mul, abs_of_pos (inv_pos.2 p)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith [this.1, Int.lt_floor_add_one (k * x + i / k)],
    by linarith [this.2, Int.floor_le (k * x + i / k)]⟩)

theorem sum_notch (h : 0 < k) (y x : ℝ) :
    ∑ i ∈ range k, (y - notch k i x) ^ 2 ≤ k * ((1 + (k : ℝ)⁻¹ ^ 2) * (y - x) ^ 2 + 2 * (k : ℝ)⁻¹ ^ 2) := by
  have p : (0 : ℝ) < k := mod_cast h
  have a : |∑ i ∈ range k, (notch k i x - x)| ≤ (k : ℝ)⁻¹ := by
    simpa [notch, ← mul_sum, ← Int.cast_sum, Int.sum_floor_add_div] using abs_notch h (k * x)
  have b := sum_le_card_nsmul (range k) _ _ fun i m => pow_le_pow_left₀ (abs_nonneg _) (abs_notch (mem_range.1 m) x) 2
  have c : |-2 * (y - x)| ≤ (y - x) ^ 2 + 1 := abs_le.2 ⟨by linarith [sq_nonneg (y - x - 1)], by linarith [sq_nonneg (y - x + 1)]⟩
  have d := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul c a (abs_nonneg _) (by positivity)))
  have e i : (y - notch k i x) ^ 2 = (y - x) ^ 2 + -2 * (y - x) * (notch k i x - x) + |notch k i x - x| ^ 2 := by rw [sq_abs]; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  refine (add_le_add (add_le_add le_rfl d) b).trans_eq ?_
  simp; field_simp; ring

theorem exists_mesh {β γ I : Type} [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [BoundedOrder γ] [RankLattice γ] [Fintype I]
    {M : GaussianFoundations.Flag β} {u v} (b : M.LawSupportedIn (.Icc u v)) (ρ : Map β γ) (a : I → GaussianFoundations.Flag γ) (h : 0 < k) :
    ∃ m : Mesh β, m.η = (k : ℝ)⁻¹ ∧ (∃ φ h, m.M = M.comp φ h) ∧ m.M ≤ M.shift m.η ∧ M ≤ m.M.shift m.η ∧
      ∑ s, d2 (a s) (m.M.map ρ) ^ 2 ≤ ∑ s, ((1 + m.η ^ 2) * d2 (a s) (M.map ρ) ^ 2 + 2 * m.η ^ 2 * rk (⊤ : γ)) := by
  obtain ⟨i, m, l⟩ := exists_le_of_sum_le (nonempty_range_iff.2 h.ne') (f := fun i => ∑ s, d2 (a s) ((M.comp _ (notch₂ k i)).map ρ) ^ 2)
    (g := fun _ => ∑ s, ((1 + (k : ℝ)⁻¹ ^ 2) * d2 (a s) (M.map ρ) ^ 2 + 2 * (k : ℝ)⁻¹ ^ 2 * rk (⊤ : γ))) <| by
      rw [sum_comm, sum_comm (s := range k)]; refine sum_le_sum fun s _ => ?_
      simp only [map_comp]; generalize a s = a, M.map ρ = M
      have e i : d2 a (M.comp _ (notch₂ k i)) ^ 2 = ∫ p, (p.1 - notch k i p.2) ^ 2 ∂joint a M := by
        simpa [d2_sq_eq_integral] using integral_joint_comp a M .id (notch₂ k i) fun p => (p.1 - p.2) ^ 2
      have f i : Integrable (fun p => (p.1 - notch k i p.2) ^ 2) (joint a M) :=
        ((memLp_fst a M).sub ((joint_snd a M ▸ (notch₂ k i).memLp M).comp_of_map measurable_snd.aemeasurable)).integrable_sq
      have g := (memLp_sub a M).integrable_sq
      simp only [e]; rw [← integral_finsetSum _ fun i _ => f i]
      refine (integral_mono (integrable_finsetSum _ fun i _ => f i) (by fun_prop) fun p => sum_notch h p.1 p.2).trans_eq ?_
      rw [integral_const_mul, integral_add (by fun_prop) (by fun_prop), integral_const_mul, ← d2_sq_eq_integral]; simp; ring
  have n x := abs_le.1 (abs_notch (mem_range.1 m) x)
  refine ⟨⟨M.comp _ (notch₂ k i), (Icc ⌊k * u + i / k⌋ ⌊k * v + i / k⌋).image fun j : ℤ => (k : ℝ)⁻¹ * j, (k : ℝ)⁻¹, by positivity,
    b.comp _ (Finset.measurableSet _) fun x ⟨_, _⟩ => mem_image_of_mem _ (mem_Icc.2 ⟨by gcongr, by gcongr⟩), ?_⟩, rfl, ⟨_, notch₂ k i, rfl⟩,
    ?_, ?_, l⟩
  · simp only [forall_mem_image]; intro c _ d _ l
    rw [← mul_add_one]; gcongr; exact_mod_cast Int.add_one_le_of_lt (Int.cast_lt.1 (lt_of_mul_lt_mul_left l (by positivity)))
  · exact comp_le_comp _ (notch₂ k i) (.add _) fun x => by linarith [n x]
  · rw [shift, comp_comp]; exact (comp_id M .id).ge.trans (comp_le_comp _ _ _ fun x => by linarith [n x])

end Maass.HardSubspace₂.Copies
