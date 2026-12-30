import Gln.GaussianModel.FormsAsCovers.Period.Divisors.PlacesOverShtukas

namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit Grand.Limit.Build FormsAsCovers.Graph FormsAsCovers.Period Filter Topology

variable {P E : Type} [Divisors P] [AddCommGroup E] [Module ℚ E] (val : P → Val E) (V : Submodule ℚ E) {u : P → ℝ}

def limits : Submodule ℝ (P → ℝ) where
  carrier := {u | ∀ ε > 0, ∃ χ ∈ V, (∃ M, ∀ p, |val p χ| ≤ M * majorant p) ∧ ∀ p, |val p χ - u p| ≤ ε * majorant p}
  zero_mem' ε q := ⟨0, zero_mem _, ⟨0, by simp⟩, fun p => by simpa using (mul_pos q (majorant_pos p)).le⟩
  add_mem' a b ε q := let ⟨_, m, ⟨M, x⟩, l⟩ := a _ (half_pos q); let ⟨_, n, ⟨N, y⟩, k⟩ := b _ (half_pos q)
    ⟨_, add_mem m n, ⟨M + N, fun p => by grw [map_add, abs_add_le, x, y, add_mul]⟩, fun p => by have := l p; have := k p; rw [map_add]; dsimp; grind⟩
  smul_mem' c u h ε q := by
    obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (half_pos q) |c|
    obtain ⟨χ, m, ⟨M, b⟩, l⟩ := h δ z
    obtain ⟨η, z, tiny⟩ := exists_pos_mul_lt (half_pos q) M
    obtain ⟨r, near⟩ := exists_rat_near c z
    refine ⟨r • χ, V.smul_mem _ m, ⟨|(r : ℝ)| * M, fun p => by grw [Val.map_rat, abs_mul, b, mul_assoc]⟩, fun p => ?_⟩
    have := majorant_pos p
    rw [Val.map_rat, show r * val p χ - (c • u) p = c * (val p χ - u p) - (c - r) * val p χ by dsimp; ring]
    grw [abs_sub, abs_mul, abs_mul, l, near, b]; nlinarith

variable {val V}

theorem mem_limits (h : ∀ ε > 0, ∃ v ∈ limits val V, ∀ p, |v p - u p| ≤ ε * majorant p) : u ∈ limits val V := fun _ q =>
  let ⟨_, m, l⟩ := h _ (half_pos q)
  (m _ (half_pos q)).imp fun _ => .imp_right <| .imp_right fun k p => by have := l p; have := k p; grind

theorem unit_mem_limits {χ} (m : χ ∈ V) (unit : (val · χ) ∈ units P) : (val · χ) ∈ limits val V := fun ε q =>
  ⟨χ, m, Divisors.exists_le (Divisors.unit_mem unit), fun p => by simpa using (mul_pos q (majorant_pos p)).le⟩

theorem exists_basis {n : ℕ} [HasField n] {c : P → Chain n} (h : IsChains c) : ∃ ψ : ℕ → Exponent n, ∀ φ, ∀ ε > 0,
    ∃ v ∈ Submodule.span ℝ (.range fun i p => (c p).val (ψ i)), ∀ p, |v p - (c p).val φ| ≤ ε * majorant p := by
  obtain ⟨k, C, bound⟩ := h.bound
  obtain ⟨l, -, ψ, sum, cube⟩ := exists_cube n k
  refine ⟨ψ, fun φ ε q => ?_⟩
  obtain ⟨r, z, small⟩ := exists_pos_mul_lt one_pos (size l φ)
  obtain ⟨a, one, e⟩ := cube ⟨r • φ, by rw [size_smul, abs_of_pos z, mul_comm]; exact small.le⟩
  obtain ⟨m, lt⟩ := (((tendsto_sum_nat_add (size k <| ψ ·)).mul_const |C|).eventually_lt_const (u := r * ε) (by simpa using mul_pos z q)).exists
  refine ⟨r⁻¹ • ∑ i ∈ .range m, a i • fun p => (c p).val (ψ i),
    Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), fun p => ?_⟩
  have w := majorant_pos p
  have := ((hasSum_nat_add_iff' m).2 (e (c p))).norm_le_of_bounded (((summable_nat_add_iff m).2 sum).hasSum.mul_right (|C| * majorant p)) fun i => by
    have := (ψ (i + m)).val.gauge_nonneg k
    grw [Real.norm_eq_abs, abs_mul, one, one_mul, Chain.val_apply, bound, ← gauge_le_size, ← le_abs_self C]
    exact le_of_eq (by rw [mul_comm C, mul_assoc])
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (this.trans (by nlinarith))) z
  refine (congrArg (· * _) (abs_of_pos z).symm).trans ?_
  rw [← abs_mul, norm_sub_rev]
  simp [mul_sub, z.ne']

theorem separable (mem : ∀ u, u ∈ units P ↔ ∃ ψ, (val · ψ) = u) {ι : Type} [Countable ι] {n : ι → ℕ} [∀ i, HasField (n i)] {c : ∀ i, P → Chain (n i)}
    (h : ∀ i, IsChains (c i)) {t : Set (P → ℝ)} (count : t.Countable) (sub : t ⊆ units P)
    (span : units P ≤ .span ℝ (t ∪ ⋃ i, .range fun φ p => (c i p).val φ)) :
    ∃ s : Set E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |val p χ - val p ψ| ≤ ε * majorant p := by
  have := count.to_subtype
  choose ψ basis using fun i => exists_basis (h i)
  choose a ha using fun u : t => (mem u).1 (sub u.2)
  choose b hb using fun q : ι × ℕ => (mem _).1 ((h q.1).unit (ψ q.1 q.2).val)
  let V := Submodule.span ℚ (.range (Sum.elim a b))
  have gen (q) : (val · (Sum.elim a b q)) ∈ limits val V := unit_mem_limits (Submodule.subset_span ⟨q, rfl⟩) ((mem _).2 ⟨_, rfl⟩)
  suffices units P ≤ limits val V from ⟨V, Set.countable_coe_iff.1 (inferInstanceAs (Countable V)),
    fun χ ε q => (this ((mem _).2 ⟨χ, rfl⟩) ε q).imp fun _ => .imp_right And.right⟩
  refine span.trans (Submodule.span_le.2 (Set.union_subset (fun u m => ?_) (Set.iUnion_subset fun i => Set.range_subset_iff.2 fun φ => ?_)))
  · exact Set.mem_of_eq_of_mem (ha ⟨u, m⟩).symm (gen (.inl _))
  exact mem_limits fun ε q => (basis i φ ε q).imp fun _ => .imp_left fun m =>
    Submodule.span_le.2 (Set.range_subset_iff.2 fun j => Set.mem_of_eq_of_mem (hb (i, j)).symm (gen (.inr _))) m

end FormsAsCovers.Summit.Total
