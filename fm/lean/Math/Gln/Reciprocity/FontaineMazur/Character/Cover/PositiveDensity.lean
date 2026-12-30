import Gln.Reciprocity.FontaineMazur.Character.Cover.Sheets.Defs
import Gln.Reciprocity.FontaineMazur.Character.Means

open Filter Real

namespace FontaineMazurTheory.Character

theorem IsList.isThick {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {Q : Type} [Group Q] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
    {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) :
    Monodromy.IsThick (nearOne σ bad w list) := by
  refine ⟨fun s ⟨U, _, ε, pos, sub⟩ => ?_⟩
  have := h.finite.to_subtype
  choose H _ ar _ using fun τ : list => h.member τ τ.2
  obtain ⟨δ, hδ, share⟩ := exists_share ar σ U.mem_nhds_one pos
  refine ⟨δ, hδ, fun c hc => ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually (share _ (one_lt_exp_iff.2 hc)),
    (eventually_all_finset bad).2 fun p _ => tendsto_exp_atTop.eventually_gt_atTop (p : ℝ)] with x hx large
  rw [log_exp, ← exp_add, add_comm, Finset.sum_filter] at hx
  refine hx.trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨prime, ge, -⟩ := Primes.mem_between.1 hp
  split_ifs with near
  · rw [Set.indicator_of_mem (sub ⟨prime, fun mem => (large p mem).not_ge ge,
      fun φ hφ => (near φ hφ.3).imp_right fun h τ hτ => h ⟨τ, hτ⟩⟩), Pi.one_apply, mul_one]
  · exact mul_nonneg (Primes.weight_nonneg p) (Set.indicator_nonneg (fun _ _ => zero_le_one) p)

end FontaineMazurTheory.Character
