import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.FiniteCover

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter Topology Patch
open scoped NNReal MatrixGroups

variable [Datum]

theorem Patch.Moves.mem {R L j k a b s z} (h : Moves R L j k a b s) (l : 2 * R < L) (m : z ∈ region Hs R) : s • z ∈ region Hs R := by
  refine mem_of_offset l m (pi_nnnorm_le_iff.2 fun i => ?_)
  obtain ⟨f, t, e⟩ := h i
  rw [mul_left_cancel₀ (pow_ne_zero L Patch.ell_ne) (add_left_cancel ((offset_spec R L z (s • z) i).symm.trans (e z)))]
  have : scaled R k * a i + b i + ℓ ^ j * f ∈ Integral ⊥ (region Hs R) :=
    add_mem (add_mem (mul_mem (scaled_mem k) (natCast_mem ..)) (natCast_mem ..)) (mul_mem (pow_mem (natCast_mem ..) j) (t ⊥).1)
  exact this.2 z m

theorem solves_near (R₀ : ℕ) : ∃ (K : ℝ≥0) (C : ℕ), 0 < C ∧ ∀ j, ∃ (b : ℕ) (s₀ : Fin 2 → Grid j → SL(3, ℚ_[ℓ])), ∀ᶠ s in 𝓝 s₀,
    Solves (fun k => ⟨Grid j, s k, s k, C * ℓ ^ j⟩) R₀ b K := by
  obtain ⟨L, hL, moves⟩ := ((eventually_gt_atTop (2 * R₀)).and (exists_moves R₀)).exists
  obtain ⟨K, C, p, h⟩ := solves_of_follows hL
  refine ⟨K, C, p, fun j => (h j).imp fun b h => ?_⟩
  choose s₀ near using fun k (w : Grid j) => moves j k (fun i => w (0, i)) fun i => w (1, i)
  refine ⟨s₀, ?_⟩
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun w => ((continuous_apply_apply k w).tendsto s₀).eventually (near k w)] with s hs
  refine h s s b (fun k w z m => and_self_iff.2 ((hs k w).mem hL m)) fun z m 𝕜 has => ⟨linear 𝕜 R₀ z, fun k x => scaled R₀ k x - scaled R₀ k z,
    fun k => ⟨mem_span_family _ k, le_rfl, ?_, ⟨_, value_mem (scaled_mem k) m has⟩, fun w i => ?_⟩, le_mul_of_one_le_of_le one_le_sec ?_, le_rfl⟩
  · exact span_family_le_iff.2 fun i => (Integral 𝕜 _).sub_mem (scaled_mem i) (const_mem_integral (value_mem (scaled_mem i) m has))
  · obtain ⟨f, t, e⟩ := hs k w i
    exact ⟨⟨_, value_mem (t 𝕜).1 m has⟩, _, (t 𝕜).2 z m has, e z, fun x => by rw [e, e]; ring⟩
  · exact span_family_le_iff.2 (Fin.forall_fin_two.2 ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _), Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩)

theorem solves_far (R₀ : ℕ) : ∃ (K : ℝ≥0) (C : ℕ), 0 < C ∧ ∀ j, ∃ s₀ : Fin 2 → Grid j → SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ]), ∀ᶠ s in 𝓝 s₀,
    Solves (fun k => ⟨Grid j, fun u => (s k u).1, fun u => (s k u).2, C * ℓ ^ j⟩) R₀ 0 K := by
  obtain ⟨L, hL, moves⟩ := ((eventually_gt_atTop (2 * R₀)).and (exists_moves R₀)).exists
  obtain ⟨K, C, p, h⟩ := solves_of_follows hL
  refine ⟨K, C, p, fun j => (h j).elim fun b h => ?_⟩
  choose s₁ near₁ using fun w : Grid j => moves j 0 0 fun i => w (1, i)
  choose s₂ near₂ using fun w : Grid j => moves j 0 0 fun i => w (0, i) + w (1, i)
  refine ⟨fun _ w => (s₁ w, s₂ w), ?_⟩
  filter_upwards [eventually_all.2 fun k : Fin 2 => eventually_all.2 fun w =>
    ((continuous_apply_apply k w).tendsto fun _ w => (s₁ w, s₂ w)).eventually ((near₁ w).prod_nhds (near₂ w))] with s hs
  refine h _ _ 0 (fun k w z m => (hs k w).imp (·.mem hL m) (·.mem hL m)) fun z m 𝕜 has => ⟨Sec 𝕜 (region _ R₀) 1, 1,
    fun k => ⟨(Integral 𝕜 _).one_mem, ?_, le_rfl, 0, fun w i => ?_⟩, le_mul_of_one_le_right' (le_add_right Submodule.one_eq_span.le), one_le_pow_of_one_le' one_le_sec _⟩
  · exact span_family_le_iff.2 fun i => (Integral 𝕜 _).sub_mem (scaled_mem i) (const_mem_integral (value_mem (scaled_mem i) m has))
  · obtain ⟨f, t, e⟩ := (hs k w).1 i
    obtain ⟨f', t', e'⟩ := (hs k w).2 i
    have v := value_mem (t 𝕜).1 m has
    exact ⟨⟨_, v⟩, _, Submodule.mul_mem_mul (Integral 𝕜 _).one_mem (sub_mem (t' 𝕜).1 (const_mem_integral v)), by simp [e], fun x => by simp [e, e']; ring⟩

end SteinbergRankThree.CoordinateGeneration
