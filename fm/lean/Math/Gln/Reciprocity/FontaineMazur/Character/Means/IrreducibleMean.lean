import Gln.Reciprocity.FontaineMazur.Character.Means.Primes
import Gln.Reciprocity.FontaineMazur.Character.Galois
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Main
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Main
import Gln.Reciprocity.FontaineMazur.Character.Lattice.Trace

open Filter Topology

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ}

omit [IsAlgClosed Ω] in
theorem AdicBase.IsTraceOf.frequently_isSplit {W : Boxes.FrobeniusSetting Gal(Ω/ℚ)} (frob : W.IsFrob = IsGoodFrobenius bad)
    {B : AdicBase ℓ} {c : B.E} {T : Boxes.Trace W B.toBase} (h : B.IsTraceOf bad ⊤ w τ c T)
    {σ : PadicAlgCl ℓ →+* ℂ} {ι} (emb : B.embedding ι = σ.comp B.j) : ∃ᶠ q in atTop, T.IsSplit ι q := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨φ, ⟨q, hφ'⟩, neat, mem⟩ := (dense_goodFrobenius (Ω := Ω) (bad := bad ∪ .range N)).inter_nhds_nonempty
    (h.isArithmetic.induce.eventually_isNeat_eigenvalues.and ((h.isOpen_level 1).mem_nhds (one_mem _)))
  have hφ := hφ'.anti Finset.subset_union_left
  have root {z} (hz : (T.complexPoly ι q).IsRoot z) : ∃ α ∈ eigenvalues (ind ⊤ τ) φ, z = σ α := by
    rw [Boxes.Trace.complexPoly, emb, ← Polynomial.map_map, Polynomial.map_map _ B.j, h.map_poly hφ] at hz
    simpa [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, sub_eq_zero] using hz
  refine ⟨q, not_lt.1 fun lt => hφ'.good (by simp [lt]), ⟨φ, frob ▸ hφ⟩, fun φ' h' => ?_, fun z hz hz' => ?_⟩
  · obtain ⟨γ, i, hi, rfl⟩ := hφ.exists_eq (h.good h')
    exact mul_mem (Subgroup.Normal.conj_mem' inferInstance φ mem γ) (h.inertia_le_level 1 hi)
  · obtain ⟨α, hα, e⟩ := root hz
    obtain ⟨β, hβ, e'⟩ := root hz'
    obtain rfl := neat α hα β hβ 2 two_pos (σ.injective (by rw [map_pow, map_pow, ← e, ← e', neg_sq]))
    linear_combination (e - e') / 2

theorem IsArithmetic.hasMean_zero (h : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ) (hχ : IsTate χ)
    (σ : PadicAlgCl ℓ →+* ℂ)
    (noTate : ∀ β, w = 2 * β → ∀ f ∈ translates τ, (∀ᶠ g in 𝓝 1, ∀ x, f (g * x) = χ g ^ β * f x) → f = 0) :
    HasMean (normalTrace σ w τ) 0 := by
  obtain ⟨W, -, frob, stages⟩ := Boxes.exists_frobeniusSetting_stage Ω bad
  obtain ⟨B, ι, c, T, hT, emb, -⟩ := h.exists_isTraceOf (fun e => irr.one_ne_zero (congrFun e 1)) σ
    ⊥ (θ := 0) one_pos W fun hφ => frob ▸ hφ
  have ne : σ (B.j c) ≠ 0 := by simpa using hT.ne_zero
  have setting : T.MeanSetting ι fun p => if p.Prime ∧ p ∉ bad then normalTrace σ w τ p * σ (B.j c) else 0 := by
    refine ⟨⟨‖σ (τ 1)‖ * ‖σ (B.j c)‖, fun p => ?_⟩, fun {p φ} hφ => ?_, fun n => ?_, hT.frequently_isSplit frob emb⟩
    · split_ifs with hp
      · refine norm_mul_le_of_le ?_ le_rfl
        rw [normalTrace, norm_div]
        exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (by
          simpa [abs_of_nonneg] using h.norm_le σ (isGoodFrobenius_frob Ω hp.1 hp.2) 1)
      · rw [norm_zero]; positivity
    · have good := hT.good hφ
      have value := hT.emb_value_pow emb hφ 1
      rw [h.apply_pow_eq good (isGoodFrobenius_frob Ω good.prime good.good), pow_one, pow_one] at value
      have pos : ((√p : ℝ) : ℂ) ≠ 0 := by simp [good.prime.ne_zero]
      rw [value, if_pos ⟨good.prime, good.good⟩, normalTrace, hT.w_eq, Complex.real_smul, Complex.ofReal_pow]
      field_simp
    · exact (stages _ ⟨inferInstance, hT.isOpen_level n, hT.inertia_le_level n⟩).imp fun _ hS => ⟨hS.1.le, hS.2⟩
  have same (g) : B.toCl (T.χ g) = χ g := congrFun (hT.isTate.isArithmetic.continuous.ext_on
    (dense_goodFrobenius (Ω := Ω) (bad := {ℓ})) hχ.isArithmetic.continuous
    fun _ ⟨_, hφ⟩ => (hT.isTate.apply hφ).trans (hχ.apply hφ).symm) g
  have mean := (setting.hasMean_zero fun β even ⟨n, mem⟩ => by
    have := noTate β (hT.w_eq ▸ even) _ (hT.span_translates.le (Submodule.subset_span ⟨_, mem, rfl⟩))
      (.of_forall fun g x => by simp [Boxes.Trace.tate, same]; ring)
    simpa [Boxes.Trace.tate, norm_pos_iff.1 B.norm_gen_pos] using congrFun this 1).mul_const (σ (B.j c))⁻¹
  rw [zero_mul] at mean
  exact mean.congr bad fun p good prime => by rw [if_pos ⟨prime, good⟩, mul_inv_cancel_right₀ ne]

end FontaineMazurTheory.Character
