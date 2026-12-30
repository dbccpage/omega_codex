import Gln.Reciprocity.FontaineMazur.Character.Means.IrreducibleMean
import Gln.Reciprocity.FontaineMazur.Character.Means.Average
import Gln.Reciprocity.FontaineMazur.Character.Constituents

noncomputable section

open Filter Topology Finset FontaineMazurTheory.Primes
open scoped ComplexConjugate

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {p w w' : ℕ}
  {H : Subgroup Gal(Ω/ℚ)} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} {φ : Gal(Ω/ℚ)}

theorem good_frob (good : p ∉ bad) (hp : p.Prime) : IsGoodFrobenius bad p (frob Ω p) :=
  ⟨hp, good, isFrobenius_frob Ω hp⟩

theorem exists_ker_subset {U : Set Gal(Ω/ℚ)} (hU : U ∈ 𝓝 1) : ∃ (F : Type) (_ : Field F) (_ : NumberField F)
    (_ : IsGalois ℚ F) (_ : Algebra F Ω), ∀ g ∈ (AlgEquiv.restrictNormalHom F).ker, g ∈ U := by
  obtain ⟨E, sub⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 hU
  exact ⟨E, inferInstance, .of_module_finite ℚ _, E.isGalois, inferInstance, fun g hg => sub (E.restrictNormalHom_ker.le hg)⟩

theorem HasAverage.hasMean_of_finite {m : PadicAlgCl ℓ} (h : HasAverage τ m) (σ : PadicAlgCl ℓ →+* ℂ)
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] (central : ∀ γ g, τ (γ * g * γ⁻¹) = τ g)
    (inv : ∀ g ∈ (AlgEquiv.restrictNormalHom F).ker, ∀ x, τ (g * x) = τ x) :
    HasMean (fun p => σ (τ (frob Ω p))) (σ m) := by
  obtain ⟨ψ, rfl⟩ := (Function.factorsThrough_iff (f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Ω) F) τ).1
    fun x y e => by simpa using inv (x * y⁻¹) (by simp [e]) y
  rw [h.unique (hasAverage_comp (AlgEquiv.restrictNormalHom_surjective Ω) ψ)]
  convert (HasMean.sum (fun g => (hasDensity_law F g).hasMean.mul_const (σ (ψ g))) univ).congr (ramified F) _ using 1
  · simp
  intro p good hp
  rw [← one_mul (σ _), ← Complex.ofReal_one, ← sum_law F hp, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  obtain zero | pos := (law_nonneg F p g).eq_or_lt
  · simp [← zero]
  obtain ⟨γ, rfl⟩ := (isFrobenius_frob Ω hp).exists_conj_eq good pos
  rw [← central γ]
  rfl

theorem sqrt_pow_two_mul (p β : ℕ) : ((√p : ℝ) : ℂ) ^ (2 * β) = p ^ β := by
  rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt p.cast_nonneg, Complex.ofReal_natCast]

theorem IsPureTrace.normalTrace_eq (h : IsPureTrace bad ⊤ w τ) (σ : PadicAlgCl ℓ →+* ℂ) (hφ : IsGoodFrobenius bad p φ) :
    normalTrace σ w τ p = σ (τ φ) / (√p : ℝ) ^ w := by
  rw [normalTrace, ← pow_one φ, h.apply_pow_eq hφ (good_frob hφ.good hφ.prime), pow_one]

theorem normalTrace_sum {ι : Type} (σ : PadicAlgCl ℓ →+* ℂ) (s : Finset ι) (τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ) :
    normalTrace σ w (∑ i ∈ s, τ i) = fun p => ∑ i ∈ s, normalTrace σ w (τ i) p := by
  ext p
  simp [normalTrace, sum_div]

omit [IsGalois ℚ Ω] in
theorem IsPureTrace.map_dual (h : IsPureTrace bad H w τ) (hχ : IsTate χ) (σ : PadicAlgCl ℓ →+* ℂ)
    (hφ : IsGoodFrobenius bad p φ) : σ (χ φ ^ w * τ φ⁻¹) = conj (σ (τ φ)) := by
  rw [hχ.apply ⟨hφ.prime, fun e => hφ.good (mem_singleton.1 e ▸ h.ell_mem), hφ.isFrobenius⟩]
  simpa using (h.conj_eq σ hφ 1).symm

variable [IsAlgClosed Ω]

theorem IsArithmetic.hasMean_of_irreducible {β : ℕ} {m : PadicAlgCl ℓ} (h : IsArithmetic bad ⊤ (2 * β) τ)
    (irr : IsIrreducibleTrace ⊤ τ) (hχ : IsTate χ) (σ : PadicAlgCl ℓ →+* ℂ)
    (avg : HasAverage (fun g => τ g * (χ ^ β) g⁻¹) m) : HasMean (normalTrace σ (2 * β) τ) (σ m) := by
  by_cases! tate : ∀ f ∈ translates τ, (∀ᶠ g in 𝓝 1, ∀ x, f (g * x) = χ g ^ β * f x) → f = 0
  · have := tate _ avg.smul_mem_translates (.of_forall fun g x => by simp; ring)
    obtain rfl : m = 0 := by simpa using congrFun this 1
    rw [map_zero]
    exact h.hasMean_zero irr hχ σ fun β' e => by rwa [show β' = β by omega]
  obtain ⟨f, mem, eigen, ne⟩ := tate
  obtain ⟨F, _, _, _, _, sub⟩ := exists_ker_subset eigen
  have all := irr.eigen_of_mem_translates (MonoidHom.normal_ker _) (χ ^ β) mem ne sub
  have unit (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  refine (avg.hasMean_of_finite σ F (fun γ g => ?_) fun g hg x => ?_).congr {ℓ} fun p good hp => ?_
  · simpa only [Pi.mul_apply, inv_inv] using (h.isTrace.mul (isTrace_monoidHom (χ ^ β)).dual).conj γ⁻¹ trivial g
  · have := unit g
    simp [all g hg, mul_pow]
    field_simp
  · simp [normalTrace, sqrt_pow_two_mul, hχ.apply (good_frob good hp), div_eq_mul_inv]

theorem IsArithmetic.hasMean_even {β : ℕ} {m : PadicAlgCl ℓ} (h : IsArithmetic bad ⊤ (2 * β) τ) (hχ : IsTate χ)
    (σ : PadicAlgCl ℓ →+* ℂ) (avg : HasAverage (fun g => τ g * (χ ^ β) g⁻¹) m) :
    HasMean (normalTrace σ (2 * β) τ) (σ m) := by
  obtain ⟨n, θ, irr, rfl⟩ := h.isTrace.exists_eq_sum
  choose c hc using fun i => ((irr i).1.isTrace.mul (isTrace_monoidHom (χ ^ β)).dual).exists_average
  have := HasAverage.sum hc univ
  rw [← sum_mul] at this
  rw [avg.unique this, normalTrace_sum, map_sum]
  exact .sum (fun i => (h.of_isSummand (irr i).2).hasMean_of_irreducible (irr i).1 hχ σ (hc i)) _

theorem IsArithmetic.hasMean_odd (h : IsArithmetic bad ⊤ w τ) (odd : Odd w) (σ : PadicAlgCl ℓ →+* ℂ) :
    HasMean (normalTrace σ w τ) 0 := by
  obtain ⟨n, θ, irr, rfl⟩ := h.isTrace.exists_eq_sum
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  simpa [normalTrace_sum] using
    HasMean.sum (fun i => (h.of_isSummand (irr i).2).hasMean_zero (irr i).1 hχ σ fun β e => by grind) univ

theorem IsArithmetic.exists_hasMean (h : IsArithmetic bad ⊤ w τ) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ m : ℕ, HasMean (normalTrace σ w τ) m := by
  obtain ⟨β, rfl | e⟩ := w.even_or_odd'
  · obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
    obtain ⟨m, avg⟩ := (h.isTrace.mul (isTrace_monoidHom (χ ^ β)).dual).exists_average_nat
    exact ⟨m, by simpa using h.hasMean_even hχ σ avg⟩
  · exact ⟨0, by simpa using h.hasMean_odd ⟨β, e⟩ σ⟩

theorem IsArithmetic.exists_hasMean_mul_conj (h : IsArithmetic bad ⊤ w τ) (h' : IsArithmetic bad ⊤ w' τ')
    (σ : PadicAlgCl ℓ →+* ℂ) : ∃ m : ℕ, HasMean (fun p => normalTrace σ w τ p * conj (normalTrace σ w' τ' p)) m := by
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  refine ((h.mul (h'.dual hχ)).exists_hasMean σ).imp fun m hm => hm.congr bad fun p good hp => ?_
  rw [normalTrace, Pi.mul_apply, map_mul, h'.map_dual hχ σ (good_frob good hp)]
  simp [normalTrace, pow_add, div_mul_div_comm]

theorem IsArithmetic.hasMean_norm_sq (h : IsArithmetic bad H w τ) (irr : IsIrreducibleTrace H τ) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ a, HasMean a 1 ∧ ∀ p φ, IsGoodFrobenius bad p φ → a p = ind H (fun g => (‖σ (τ g)‖ ^ 2 : ℂ)) φ / p ^ w := by
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  have := h.finiteIndex
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  have hT := (h.mul (h.dual hχ)).induce
  rw [← two_mul] at hT
  rw [← map_one σ]
  refine ⟨_, hT.hasMean_even hχ σ ?_, fun p φ hφ => ?_⟩
  · convert irr.hasAverage_ind using 1
    ext g
    simp only [ind, finsum_eq_sum_of_fintype, sum_mul, Pi.mul_apply, (isTrace_monoidHom χ).conj _ trivial]
    refine sum_congr rfl fun x _ => ?_
    have := ((Group.isUnit g).map χ).ne_zero
    rw [map_inv, MonoidHom.pow_apply]
    field_simp
  · rw [hT.normalTrace_eq σ hφ, sqrt_pow_two_mul]
    simp only [ind, finsum_eq_sum_of_fintype, map_sum, Pi.mul_apply]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, h.map_dual hχ σ ⟨hφ.prime, hφ.good, by simpa using hφ.isFrobenius.conj x.out⁻¹⟩, Complex.mul_conj']

theorem IsArithmetic.hasMean_mul_conj_self (h : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ)
    (σ : PadicAlgCl ℓ →+* ℂ) : HasMean (fun p => normalTrace σ w τ p * conj (normalTrace σ w τ p)) 1 := by
  obtain ⟨a, mean, eq⟩ := h.hasMean_norm_sq irr σ
  refine mean.congr bad fun p good hp => ?_
  have one : IsTransversal (G := Gal(Ω/ℚ)) ⊤ ⊤ fun _ : Unit => 1 := ⟨le_rfl, by simp, by simp⟩
  rw [eq p _ (good_frob good hp), one.ind_eq fun γ mem g => by rw [h.isTrace.conj γ mem], ← sqrt_pow_two_mul]
  simp [normalTrace, div_mul_div_comm, Complex.mul_conj', two_mul, pow_add]

end FontaineMazurTheory.Character
