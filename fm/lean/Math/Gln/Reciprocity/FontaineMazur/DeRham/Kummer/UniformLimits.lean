import Mathlib

open Filter Topology

namespace FontaineMazurTheory.DeRham.Kummer

variable {X A : Type} [NormedCommRing A] {T : Subring (X → A)} {f : X → A} {p : ℕ}

structure IsUniform (T : Subring (X → A)) : Prop where
  bounded : ∀ {f}, f ∈ T → ∃ M, ∀ s, ‖f s‖ ≤ M
  closed : ∀ {f : X → A}, (∀ ε > 0, ∃ g ∈ T, ∀ s, ‖f s - g s‖ ≤ ε) → f ∈ T
  const : ∀ c : A, (fun _ => c) ∈ T

theorem IsUniform.const_mul (h : IsUniform T) (c : A) (hf : f ∈ T) : (fun s => c * f s) ∈ T :=
  T.mul_mem (h.const c) hf

theorem IsUniform.closed_pow (h : IsUniform T) {r : ℝ} (hr : r < 1)
    (near : ∀ n : ℕ, ∃ g ∈ T, ∀ s, ‖f s - g s‖ ≤ r ^ n) : f ∈ T := h.closed fun _ pos => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos hr
  obtain ⟨g, hg, le⟩ := near n
  exact ⟨g, hg, fun s => (le s).trans hn.le⟩

theorem IsUniform.tsum [CompleteSpace A] (h : IsUniform T) {f : ℕ → X → A} (hf : ∀ n, f n ∈ T) {u : ℕ → ℝ}
    (hu : Summable u) (le : ∀ n s, ‖f n s‖ ≤ u n) : (fun s => ∑' n, f n s) ∈ T := h.closed fun ε pos => by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum_nat hu le) ε pos).exists
  exact ⟨∑ i ∈ Finset.range n, f i, sum_mem fun i _ => hf i, fun s => by
    simpa [dist_eq_norm] using (hn s).le⟩

def hull (p : ℕ) (T : Subring (X → A)) : Subring (X → A) where
  carrier := {f | (∃ M, ∀ s, ‖f s‖ ≤ M) ∧
    ∀ ε > 0, ∃ (k : ℕ) (g : X → A), (p : X → A) ^ k * g ∈ T ∧ ∀ s, ‖f s - g s‖ ≤ ε}
  zero_mem' := ⟨⟨0, by simp⟩, fun ε h => ⟨0, 0, by simp, by simp [h.le]⟩⟩
  one_mem' := ⟨⟨‖(1 : A)‖, by simp⟩, fun ε h => ⟨0, 1, by simp, by simp [h.le]⟩⟩
  neg_mem' := fun ⟨h, near⟩ => ⟨by simpa using h, fun ε pos => by
    obtain ⟨k, g, hg, le⟩ := near ε pos
    exact ⟨k, -g, by simpa using hg, fun s => by simpa [norm_sub_rev, neg_add_eq_sub] using le s⟩⟩
  add_mem' := fun ⟨⟨M, hM⟩, near⟩ ⟨⟨M', hM'⟩, near'⟩ =>
    ⟨⟨M + M', fun s => norm_add_le_of_le (hM s) (hM' s)⟩, fun ε pos => by
      obtain ⟨k, g, hg, le⟩ := near _ (half_pos pos)
      obtain ⟨k', g', hg', le'⟩ := near' _ (half_pos pos)
      refine ⟨k + k', g + g', ?_, fun s => ?_⟩
      · convert add_mem (mul_mem (pow_mem (natCast_mem T p) k') hg)
          (mul_mem (pow_mem (natCast_mem T p) k) hg') using 1
        ring
      · simpa [add_sub_add_comm] using norm_add_le_of_le (le s) (le' s)⟩
  mul_mem' := fun {f f'} ⟨⟨M, hM⟩, near⟩ ⟨⟨M', hM'⟩, near'⟩ =>
    ⟨⟨M * M', fun s => norm_mul_le_of_le (hM s) (hM' s)⟩, fun ε pos => by
      have lim : Tendsto (fun δ : ℝ => δ * M' + M * δ + δ * δ) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨δ, small, pos'⟩ := ((lim.eventually_le_const pos).and self_mem_nhdsWithin).exists
      obtain ⟨k, g, hg, le⟩ := near δ pos'
      obtain ⟨k', g', hg', le'⟩ := near' δ pos'
      refine ⟨k + k', g * g', ?_, fun s => le_trans ?_ small⟩
      · convert mul_mem hg hg' using 1
        ring
      · refine (congrArg norm ?_).trans_le (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le (le s) (hM' s))
          (norm_mul_le_of_le (hM s) (le' s))) (norm_mul_le_of_le (le s) (le' s)))
        simp only [Pi.mul_apply]; ring⟩

theorem mem_hull (h : f ∈ T) {M : ℝ} (le : ∀ s, ‖f s‖ ≤ M) : f ∈ hull p T :=
  ⟨⟨M, le⟩, fun ε pos => ⟨0, f, by simpa using h, by simp [pos.le]⟩⟩

theorem isUniform_hull (const : ∀ c : A, (fun _ : X => c) ∈ hull p T) : IsUniform (hull p T) where
  bounded h := h.1
  const := const
  closed {f} near := by
    refine ⟨?_, fun ε pos => ?_⟩
    · obtain ⟨g, ⟨⟨M, hM⟩, -⟩, le⟩ := near 1 one_pos
      exact ⟨1 + M, fun s => by simpa using norm_add_le_of_le (le s) (hM s)⟩
    · obtain ⟨g, hg, le⟩ := near _ (half_pos pos)
      obtain ⟨k, g', hg', le'⟩ := hg.2 _ (half_pos pos)
      exact ⟨k, g', hg', fun s => by simpa using norm_add_le_of_le (le s) (le' s)⟩

end FontaineMazurTheory.DeRham.Kummer
