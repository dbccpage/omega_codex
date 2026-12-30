import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.CongruenceFreeTuples
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.CompanionMatrix
import Gln.ForMathlib.Elimination.Root.PrimitiveElement
import Gln.ForMathlib.Elimination.Integral.Denominator

noncomputable section

open Set Size IntermediateField Module

namespace FontaineMazurTheory.DeRham.Algebraic.Stage

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} {t : ι → ℤ_[ℓ]} {σ : GrowthScale} {s H N M D : ℕ} {a b γ : ℤ_[ℓ]}
  {G : Set ℤ_[ℓ]}

local notation "up" => algebraMap ℤ_[ℓ] ℚ_[ℓ]

theorem up_injective : Function.Injective up := IsFractionRing.injective _ _

abbrev baseField (t : ι → ℤ_[ℓ]) : IntermediateField ℚ ℚ_[ℓ] := adjoin ℚ (range (up ∘ t))

theorem range_subset_baseField (t : ι → ℤ_[ℓ]) : range (up ∘ t) ⊆ range (algebraMap (baseField t) ℚ_[ℓ]) :=
  fun x hx => ⟨⟨x, subset_adjoin _ _ hx⟩, rfl⟩

theorem aeval_mem_baseField (t : ι → ℤ_[ℓ]) (P : MvPolynomial ι ℤ) : up (MvPolynomial.aeval t P) ∈ baseField t := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, map_mul, MvPolynomial.aeval_X]; exact mul_mem hP (subset_adjoin _ _ ⟨i, rfl⟩)

theorem up_mem_smallRoots : up a ∈ smallRoots H (range (up ∘ t)) ↔ a ∈ smallRoots H (range t) := by
  rw [range_comp, map_mem_smallRoots_iff up_injective]

theorem degree_le (h : a ∈ smallRoots H (range t)) :
    IsIntegral (baseField t) (up a) ∧ (minpoly (baseField t) (up a)).natDegree ≤ H :=
  natDegree_minpoly_le_of_mem_smallRoots (smallRoots_mono le_rfl (range_subset_baseField t) (up_mem_smallRoots.2 h))

theorem independent_up (h : AlgebraicIndependent ℤ t) : AlgebraicIndependent ℚ (up ∘ t) :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (h.map' (f := (up).toIntAlgHom) up_injective).extendScalars ℚ

theorem Free.exists_generator (free : Free t (σ (s + 24)) N) (hM : σ (s + 1) ≤ 2 ^ M)
    (near : ∀ a ∈ boundedFractions (M * (D + 2 * M + 1)) G, ∃ b ∈ smallRoots (σ s) (range t), (ℓ : ℤ_[ℓ]) ^ N ∣ a - b) :
    ∃ g ∈ smallRoots (σ s) (range t), ∀ a ∈ boundedFractions D G, ∃ b ∈ smallRoots (σ s) (range t),
      (ℓ : ℤ_[ℓ]) ^ N ∣ a - b ∧ up b ∈ (baseField t)⟮up g⟯ := by
  by_contra! none
  have all m (hm : m ≤ M) : ∃ a ∈ boundedFractions (m * (D + 2 * M + 1)) G, ∃ g ∈ smallRoots (σ s) (range t),
      (ℓ : ℤ_[ℓ]) ^ N ∣ a - g ∧ 2 ^ m ≤ finrank (baseField t) (baseField t)⟮up g⟯ := by
    induction m with
    | zero =>
      refine ⟨0, mem_boundedFractions_of_mem_smallPolyValues zero_mem_smallPolyValues, 0, zero_mem_smallRoots, by simp, ?_⟩
      rw [map_zero, adjoin_zero, IntermediateField.finrank_bot]; rfl
    | succ m ih =>
      obtain ⟨a, ha, g, hg, dvd, degree⟩ := ih (by omega)
      obtain ⟨a', ha', new⟩ := none g hg
      obtain ⟨b, hb, dvd'⟩ := near a' (boundedFractions_mono (by nlinarith) le_rfl ha')
      obtain ⟨c, hc, root, eq⟩ := exists_primitive_element_mem_smallRoots (y := ![up g, up b]) (range_subset_baseField t)
        (σ.two_le_dim s) (Fin.forall_fin_two.2 ⟨up_mem_smallRoots.2 hg, up_mem_smallRoots.2 hb⟩)
      have sum : ∑ i, c i * ![up g, up b] i = up (c 0 * g + c 1 * b) := by simp
      have mem : c 0 * a + c 1 * a' ∈ boundedFractions ((m + 1) * (D + 2 * M + 1)) G :=
        boundedFractions_mono (by linarith) le_rfl (add_fraction (mul_fraction (natCast_fraction ((hc 0).trans hM)) ha)
          (mul_fraction (natCast_fraction ((hc 1).trans hM)) ha'))
      obtain ⟨g', hg', dvd''⟩ := near _ (boundedFractions_mono (by gcongr) le_rfl mem)
      rw [sum] at root eq
      rw [free.eq_of_near (up_mem_smallRoots.1 root) (mem_smallRoots_of_le hg' (by omega)) (by
        convert (dvd.mul_left (c 0)).add (dvd'.mul_left (c 1)) using 1; ring) dvd''] at eq
      refine ⟨_, mem, g', hg', dvd'', ?_⟩
      have := adjoin.finiteDimensional (degree_le hg').1
      have le : (baseField t)⟮up g⟯ ≤ (baseField t)⟮up g'⟯ := adjoin_simple_le_iff.2 (eq ▸ subset_adjoin _ _ ⟨0, rfl⟩)
      obtain ⟨k, hk⟩ := finrank_dvd_of_le_right le
      rw [hk, pow_succ]
      refine Nat.mul_le_mul degree (not_lt.1 fun lt => new b hb dvd' ?_)
      rw [eq_of_le_of_finrank_le le (hk.trans_le (mul_le_of_le_one_right' (by omega))), eq]
      exact subset_adjoin _ _ ⟨1, rfl⟩
  obtain ⟨-, -, g, hg, -, le⟩ := all M le_rfl
  rw [adjoin.finrank (degree_le hg).1] at le
  exact (σ.strictMono s.lt_add_one).not_ge (hM.trans (le.trans (degree_le hg).2))

theorem exists_integral_multiple (h : a ∈ smallRoots (σ s) (range t)) : ∃ γ ∈ smallRoots (σ (s + 11)) (range t),
    IntegralGrowth (σ (s + 11)) (σ (s + 11)) t γ ∧ (baseField t)⟮up a⟯ ≤ (baseField t)⟮up γ⟯ := by
  obtain ⟨P, hP, ne, root⟩ := id h
  have lead : P.leadingCoeff ∈ _ := polynomial_coeff_mem_smallPolyValues hP _
  refine ⟨_, mul_mem_smallRoots (mem_smallRoots_of_mem_smallPolyValues lead) (mem_smallRoots_of_le h (by omega)),
    (integralGrowth_leadingCoeff_mul ne hP root).mono (by small) (by small), adjoin_simple_le_iff.2 ?_⟩
  obtain ⟨Q, -, eq⟩ := mem_smallPolyValues_range.1 lead
  convert div_mem (mem_adjoin_simple_self (baseField t) (up (P.leadingCoeff * a)))
    (IntermediateField.algebraMap_mem _ (⟨_, aeval_mem_baseField t Q⟩ : baseField t))
  change _ = _ / up (MvPolynomial.aeval t Q)
  rw [eq, map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ up_injective).2 (by simpa))]

theorem fraction_of_mem_adjoin [Fintype ι] (independent : AlgebraicIndependent ℤ t) (card : Fintype.card ι + 2 ≤ σ.dim s)
    (hγ : γ ∈ smallRoots (σ s) (range t)) (hb : b ∈ smallRoots (σ s) (range t)) (mem : up b ∈ (baseField t)⟮up γ⟯) :
    b ∈ boundedFractions (σ (s + 62)) (insert γ (range t)) := by
  have family : IsSmallFamily σ s (∅ : Set ℚ) (insert (up b) (insert (up γ) (range (up ∘ t)))) := by
    refine .of_algebraicIndepOn_of_subset (B := range (up ∘ t)) (independent_up independent).to_subtype_range
      (fun _ h => .inr (.inr h)) (toFinite _) ?_ ?_
    · grw [ncard_insert_le, ncard_insert_le, ncard_range_le_card]; exact card
    · rw [image_empty, empty_union, insert_subset_iff, insert_subset_iff, up_mem_smallRoots, up_mem_smallRoots]
      exact ⟨hb, hγ, fun _ => mem_smallRoots_of_mem⟩
  obtain ⟨p, hp, q, hq, ne, eq⟩ := family.mem_smallFractions_of_mem_adjoin subset_rfl
    factorCoeffs_subset_smallPolyValues subset_rfl (by rwa [← union_singleton, ← adjoin_adjoin_left])
  rw [image_empty, empty_union, range_comp, ← image_insert_eq, ← image_smallPolyValues] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨p, hp, q, hq, ne_zero_of_map ne, up_injective eq⟩

theorem root_of_value (hγ : γ ∈ smallRoots (σ s) (range t)) (ha : a ∈ smallPolyValues (σ s) (insert γ (range t))) :
    a ∈ smallRoots (σ (s + 11)) (range t) :=
  mem_smallRoots_insert_trans (mem_smallRoots_of_mem_smallPolyValues ha) (mem_smallRoots_of_le hγ (by omega))

theorem exists_denominator {κ : Type} [Fintype κ] (card : Fintype.card κ ≤ σ s) (hγ : γ ∈ smallRoots (σ s) (range t))
    {b : κ → ℤ_[ℓ]} (hb : ∀ i, b i ∈ boundedFractions (σ s) (insert γ (range t))) :
    ∃ y ∈ smallPolyValues (σ (s + 17)) (range t), y ≠ 0 ∧ ∀ i, y * b i ∈ smallPolyValues (σ (s + 17)) (insert γ (range t)) := by
  obtain ⟨q, hq, ne, h⟩ := exists_mul_mem_smallPolyValues_of_mem_boundedFractions card hb
  obtain ⟨c, hc, c0, eq⟩ := exists_eq_mul_sum (root_of_value (mem_smallRoots_of_le hγ (by omega)) hq) ne
  refine ⟨c 0, mem_smallPolyValues_of_le (hc 0) (by omega), c0, fun i => ?_⟩
  rw [eq, mul_right_comm]
  refine mul_mem_smallPolyValues (mem_smallPolyValues_of_le (h i) (by omega)) (neg_mem_smallPolyValues ?_)
  refine sum_mem_smallPolyValues (by rw [Finset.card_range]; small) fun k hk => mul_mem_smallPolyValues ?_ ?_
  · exact smallPolyValues_mono (σ.mono (by omega)) (subset_insert _ _) (hc _)
  · exact pow_mem_smallPolyValues (mem_smallPolyValues_of_le hq (by omega)) (Finset.mem_range.1 hk).le

theorem exists_equation [Fintype ι] (independent : AlgebraicIndependent ℤ t) (card : Fintype.card ι ≤ σ s)
    (hγ : γ ∈ smallRoots (σ s) (range t)) (growth : IntegralGrowth (σ s) (σ s) t γ) :
    ∃ n, 0 < n ∧ n ≤ σ s ∧ (∀ v : Fin n → MvPolynomial ι ℤ, ∑ i, MvPolynomial.aeval t (v i) * γ ^ i.1 = 0 → v = 0) ∧
      ∃ v : Fin n → ℤ_[ℓ], (∀ i, v i ∈ smallPolyValues (σ (s + 5)) (range t)) ∧ ∑ i, v i * γ ^ i.1 = γ ^ n := by
  obtain ⟨integral, le⟩ := degree_le hγ
  refine ⟨_, minpoly.natDegree_pos integral, le, fun v zero => funext fun i => ?_, ?_⟩
  · have := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := baseField t) (up γ))
      (fun i => ⟨_, aeval_mem_baseField t (v i)⟩) (by
        have := congr(up $zero)
        rwa [map_sum] at this) i
    exact independent.eq_zero_of_aeval_eq_zero _ (up_injective congr(($this).1))
  have coeff i : ∃ c ∈ smallPolyValues (σ (s + 5)) (range t), up c = (minpoly (baseField t) (up γ)).coeff i := by
    have := ((IntegralGrowth.coeff_minpoly (E := baseField t) (t := fun i => ⟨up (t i), subset_adjoin _ _ ⟨i, rfl⟩⟩)
      (growth.map up) le i).map (algebraMap (baseField t) ℚ_[ℓ])).mem_smallPolyValues (t := up ∘ t)
      (independent_up independent) (SetLike.coe_mem _)
    rw [← mem_image, image_smallPolyValues, ← range_comp]
    exact smallPolyValues_mono (by small) le_rfl this
  choose c hc eq using coeff
  refine ⟨fun i => -c i, fun i => neg_mem_smallPolyValues (hc i), up_injective ?_⟩
  have := minpoly.aeval (baseField t) (up γ)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic integral).coeff_natDegree, one_smul,
    Finset.sum_range] at this
  simp only [map_sum, map_mul, map_neg, map_pow, eq, neg_mul, Finset.sum_neg_distrib]
  exact neg_eq_of_add_eq_zero_right this

end FontaineMazurTheory.DeRham.Algebraic.Stage
