import Gln.Reciprocity.FontaineMazur.Traces.Growth.MostPrimes

open Real Filter NumberField Finset

namespace FontaineMazurTheory.Traces.Rep

open Traces.Growth

variable {R : Rep} {E : Type} [Field E] [NumberField E] {ι : E →+* ℚ_[R.ℓ]}

theorem IntegralTraces.exists_isModerate (h : R.IntegralTraces ι) :
    ∃ (ι' : 𝓞 E →+* ℤ_[R.ℓ]) (ex : Set ℕ), (∀ x : 𝓞 E, ι' x = ι x) ∧ IsModerate ι' ex := by
  classical
  obtain ⟨ι', eq⟩ : ∃ ι' : 𝓞 E →+* ℤ_[R.ℓ], ∀ x : 𝓞 E, ι' x = ι x := by
    refine ⟨(ι.comp (algebraMap (𝓞 E) E)).codRestrict (PadicInt.subring R.ℓ) fun x => ?_, fun _ => rfl⟩
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[R.ℓ])).1
      ((RingOfIntegers.isIntegral_coe x).map ι.toIntAlgHom).tower_top
    exact (congrArg norm hy).ge.trans y.2
  obtain ⟨ex, ⟨c, lt, few⟩, small⟩ := h
  obtain ⟨p₁, crude⟩ := eventually_atTop.1 (small 1 one_pos)
  refine ⟨ι', ex ∪ Set.Iio p₁, eq, ?_, fun A pos => ?_⟩
  · obtain ⟨ε, pos, rfl⟩ : ∃ ε, 0 < ε ∧ c = 1 - 3 * ε := ⟨(1 - c) / 3, by linarith, by ring⟩
    have shift : Tendsto (fun x : ℝ => 2 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    refine ⟨ε, pos, ?_⟩
    filter_upwards [(tendsto_exp_atTop.comp shift).eventually few,
      tendsto_exp_atTop.eventually_ge_atTop (p₁ : ℝ),
      shift.eventually (isLittleO_pow_exp_pos_mul_atTop 1 pos).eventuallyLE,
      (tendsto_id.const_mul_atTop pos).eventually_ge_atTop 2] with x few far slow two
    simp only [Function.comp, id, pow_one, norm_eq_abs, abs_exp] at few slow two
    rw [lostWeight, weight, filter_congr_decidable]
    refine (sum_le_card_nsmul _ (fun p : ℕ => log p / p) (exp (ε * (2 + x)) / exp x)
      fun p hp => ?_).trans ?_
    · obtain ⟨prime, ge, lt⟩ := mem_window.1 (mem_of_mem_filter p hp)
      gcongr
      exact ((log_le_iff_le_exp (mod_cast prime.pos)).2 (exp_add .. ▸ lt.le)).trans (le_of_abs_le slow)
    rw [nsmul_eq_mul, ← Set.ncard_coe_finset]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Set.ncard_le_ncard (fun p hp => ?_)
      ((Set.finite_Iic ⌊exp (2 + x)⌋₊).subset fun p hp => Nat.le_floor hp.2))).trans few)
      (by positivity)).trans ?_
    · simp only [mem_coe, mem_filter, mem_window, ← exp_add] at hp
      exact ⟨hp.2.resolve_right (Nat.not_lt.2 (Nat.cast_le.1 (far.trans hp.1.2.1))), hp.1.2.2.le⟩
    · rw [← exp_mul, ← exp_sub, ← exp_add, exp_le_exp]
      linarith
  obtain ⟨p₂, fine⟩ := eventually_atTop.1 (small A⁻¹ (inv_pos.2 pos))
  filter_upwards [eventually_ge_atTop (p₂ : ℝ), eventually_gt_atTop 0] with Λ large Λ_pos p good out le
  obtain ⟨t, ⟨a, ha, house⟩, le⟩ :
      ∃ t, (∃ a : 𝓞 E, ι a = R.trace p 1 ∧ house (a : E) ≤ exp t) ∧ t ≤ Λ := by
    obtain low | high := le_total p p₂
    · exact ⟨_, crude p (not_lt.1 (out ∘ .inr)) good.1 (out ∘ .inl), by grw [rpow_one, low, large]⟩
    · refine ⟨_, fine p high good.1 (out ∘ .inl), ?_⟩
      rwa [rpow_le_iff_le_log (mod_cast good.1.pos) Λ_pos, inv_mul_le_iff₀ pos]
  exact ⟨a, Subtype.ext ((eq a).trans ha), (houseLE_iff.2 house).mono le⟩

theorem IntegralTraces.exists_growth (h : R.IntegralTraces ι) :
    ∃ G : R.Growth E, (∀ x : 𝓞 E, G.ι x = ι x) ∧
      ∀ κ : ℝ, 0 ≤ κ → (∀ p, R.Good p → RootsLE (G.poly p) ((p : ℝ) ^ κ)) → G.κ ≤ κ := by
  obtain ⟨ι', ex, eq, moderate⟩ := h.exists_isModerate
  obtain ⟨G⟩ := moderate.nonempty_companions
  have power {p} (good : R.Good p) (κ : ℝ) : (p : ℝ) ^ κ = exp (κ * log p) := by
    rw [rpow_def_of_pos (mod_cast good.1.pos), mul_comm]
  exact ⟨{
    ι := ι', poly := fun p => (G.M p).charpoly, κ := G.κ, κ_nonneg := G.κ_nonneg
    map_poly := fun good => by simpa using G.charpoly good 1
    rootsLE := fun good => power good _ ▸ G.least.1.2 _ good
    nearly := fun pos _ => G.frequently_ncard_good_rootsLE_le_exp moderate pos }, eq,
    fun κ nonneg le => G.least.2 ⟨nonneg, fun p good => power good _ ▸ le p good⟩⟩

theorem IntegralTraces.nonempty_growth (h : R.IntegralTraces ι) : Nonempty (R.Growth E) :=
  h.exists_growth.nonempty

end FontaineMazurTheory.Traces.Rep
