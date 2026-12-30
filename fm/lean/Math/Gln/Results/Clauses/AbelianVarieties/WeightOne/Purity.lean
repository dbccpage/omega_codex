import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter Matrix Polynomial
open scoped Classical

namespace FPure

theorem exists_extend {M k : Type} [Field M] [Field k] [IsAlgClosed k] (ψ : M →+* k) :
    ∃ φ : AlgebraicClosure M →+* k, φ.comp (algebraMap M _) = ψ := by
  let : Algebra M k := ψ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure M →ₐ[M] k).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift : AlgebraicClosure M →ₐ[M] k).commutes x

theorem mem_roots_map {M k : Type} [Field M] [Field k] (φ : AlgebraicClosure M →+* k) (P : M[X]) (z : k) :
    z ∈ (P.map (φ.comp (algebraMap M _))).roots ↔ ∃ w ∈ (P.map (algebraMap M (AlgebraicClosure M))).roots, φ w = z := by
  rw [← Polynomial.map_map, (IsAlgClosed.splits _).roots_map, Multiset.mem_map]

theorem roots_sum {M k : Type} [Field M] [Field k] [IsAlgClosed k] (ψ : M →+* k) {P : M[X]} (h : P.Monic) :
    (P.map ψ).roots.sum = ψ (-P.nextCoeff) := by
  rw [map_neg, ← nextCoeff_map ψ.injective, (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (h.map ψ), neg_neg]

theorem sum_embeddings {M k : Type} [Field M] [NumberField M] [Field k] [CharZero k] [IsAlgClosed k] (s : M) :
    ∑ ψ : M →+* k, ψ s = (Algebra.trace ℚ M s : ℚ) := by
  have := trace_eq_sum_embeddings k (K := ℚ) (L := M) (x := s)
  rw [eq_ratCast] at this
  rw [this]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom M k) _ _ fun _ => rfl

theorem polynomial_monic {K : Type} [Field K] [NumberField K] (α : System K) (a : ℕ) (v : Place K) : (polynomial α a v).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem polynomial_sum {K : Type} [Field K] [NumberField K] {r : ℕ} (β : Fin r → System K) (a : ℕ) (v : Place K) :
    polynomial (fun v => ∑ i, β i v) a v = ∏ i, polynomial (β i) a v := by
  unfold polynomial
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]

theorem exists_compositum {r : ℕ} (E : Fin r → Subfield ℂ) (h : ∀ i, NumberField (E i)) : ∃ F : Subfield ℂ, NumberField F ∧ ∀ i, E i ≤ F := by
  let E' : Fin r → IntermediateField ℚ ℂ := fun i => (E i).toIntermediateField fun x => SubfieldClass.ratCast_mem _ x
  have : ∀ i, FiniteDimensional ℚ (E' i) := fun i => (h i).to_finiteDimensional
  have hf : FiniteDimensional ℚ (⨆ i, E' i : IntermediateField ℚ ℂ) := inferInstance
  refine ⟨(⨆ i, E' i).toSubfield, { to_finiteDimensional := hf }, fun i x hx => ?_⟩
  exact (le_iSup E' i : E' i ≤ _) hx

end FPure
open FPure

theorem pure : St_pure := by
  intro K _ _ α M P hM hP
  obtain ⟨φ₀, h₀⟩ := exists_extend M.subtype
  constructor
  · rintro ⟨E, -, hE⟩
    filter_upwards [hP, hE] with v hv ⟨_, hr⟩
    refine ⟨monic_of_injective M.subtype.injective (hv ▸ polynomial_monic α 1 v), fun c z hz => ?_⟩
    obtain ⟨φ, rfl⟩ := exists_extend c
    obtain ⟨w, hw, rfl⟩ := (mem_roots_map _ _ _).1 hz
    obtain ⟨h1, h2⟩ := hr (φ₀ w) (by rw [← hv, ← h₀]; exact (mem_roots_map _ _ _).2 ⟨w, hw, rfl⟩)
    have hi : IsIntegral ℤ w := (isIntegral_algHom_iff φ₀.toIntAlgHom φ₀.injective).1 h1
    refine ⟨hi.map φ.toIntAlgHom, ?_⟩
    have := h2 (φ w) (by
      rw [show φ₀ w = φ₀.toRatAlgHom w from rfl, minpoly.algHom_eq _ φ₀.injective, mem_aroots]
      refine ⟨minpoly.ne_zero hi.tower_top, ?_⟩
      rw [show φ w = φ.toRatAlgHom w from rfl, aeval_algHom_apply, minpoly.aeval, map_zero])
    rwa [pow_one] at this
  · intro h
    refine ⟨M, hM, ?_⟩
    filter_upwards [hP, h] with v hv ⟨_, hr⟩
    refine ⟨fun i => by rw [← hv, coeff_map]; exact Subtype.prop _, fun z hz => ⟨(hr _ z (hv ▸ hz)).1, fun z' hz' => ?_⟩⟩
    rw [← hv, ← h₀] at hz
    obtain ⟨w, hw, rfl⟩ := (mem_roots_map _ _ _).1 hz
    rw [show φ₀ w = φ₀.toRatAlgHom w from rfl, minpoly.algHom_eq _ φ₀.injective] at hz'
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure M) := Algebra.IsAlgebraic.trans ℚ M _
    have : z' ∈ Set.range fun ψ : AlgebraicClosure M →ₐ[ℚ] ℂ => ψ w := by
      rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly, mem_rootSet]
      exact mem_aroots.1 hz'
    obtain ⟨φ, rfl⟩ := this
    rw [pow_one]
    exact (hr _ _ ((mem_roots_map φ.toRingHom _ _).2 ⟨w, hw, rfl⟩)).2

theorem trace_bound : St_trace_bound := by
  intro K M k _ _ _ _ _ _ _ m P hP
  refine ⟨Fintype.card (M →+* ℂ) * m, ?_⟩
  filter_upwards [hP] with v ⟨hm, hr⟩ hd
  obtain ⟨c₀⟩ : Nonempty (M →+* ℂ) := inferInstance
  refine ⟨?_, fun ψ z hz j hj hzj => ?_⟩
  · have hi : IsIntegral ℤ (-(P v).nextCoeff) := by
      refine (isIntegral_algHom_iff c₀.toIntAlgHom c₀.injective).1 ?_
      change IsIntegral ℤ (c₀ _)
      rw [← roots_sum c₀ hm]
      exact IsIntegral.multiset_sum fun z hz => (hr c₀ z hz).1
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hi)
    rw [eq_intCast] at ha
    refine ⟨a, ?_, ?_⟩
    · simp only [fun ψ : M →+* k => roots_sum ψ hm]
      rw [sum_embeddings, ← ha, Rat.cast_intCast]
    · have h1 : (a : ℂ) = ∑ c : M →+* ℂ, ((P v).map c).roots.sum := by
        simp only [fun ψ : M →+* ℂ => roots_sum ψ hm]
        rw [sum_embeddings, ← ha, Rat.cast_intCast]
      have h2 : ∀ c : M →+* ℂ, ‖((P v).map c).roots.sum‖ ≤ m * √(ResidueFieldCard₂ v : ℝ) := fun c => by
        refine (norm_multiset_sum_le _).trans ?_
        refine (Multiset.sum_le_card_nsmul _ √(ResidueFieldCard₂ v : ℝ) ?_).trans ?_
        · intro x hx
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
          exact (hr c z hz).2.le
        · rw [Multiset.card_map, nsmul_eq_mul]
          gcongr
          exact (card_roots' _).trans (natDegree_map_le.trans hd)
      rw [← Complex.norm_intCast, h1, mul_assoc, ← nsmul_eq_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h2 c)
  · obtain ⟨φ, rfl⟩ := exists_extend ψ
    obtain ⟨φ₀, rfl⟩ := exists_extend c₀
    obtain ⟨w, hw, rfl⟩ := (mem_roots_map _ _ _).1 hz
    have h1 := (hr _ _ ((mem_roots_map φ₀ _ _).2 ⟨w, hw, rfl⟩)).2
    have h2 : w ^ j = 1 := φ.injective (by rw [map_pow, hzj, map_one])
    have h3 : √(ResidueFieldCard₂ v : ℝ) ^ j = 1 := by rw [← h1, ← norm_pow, ← map_pow, h2, map_one, norm_one]
    have h4 : 1 < √(ResidueFieldCard₂ v : ℝ) := Real.lt_sqrt_of_sq_lt (by
      rw [one_pow]
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    exact (one_lt_pow₀ h4 hj.ne').ne' h3

theorem sums (h₁ : St_block_sum) : St_sums := by
  intro K _ _ r β m h
  choose E P hE hP hc using fun i => (h i).2
  obtain ⟨F, hF, hle⟩ := exists_compositum E hE
  have hQ : ∀ᶠ v in cofinite, (∏ i, (P i v).map (Subfield.inclusion (hle i))).map F.subtype = polynomial (fun v => ∑ i, β i v) 1 v := by
    filter_upwards [eventually_all.2 hP] with v hv
    rw [polynomial_sum, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_map, ← hv i]
    rfl
  refine ⟨⟨F, hF, ?_⟩, F, _, hF, hQ, fun ℓ _ ψ => ?_⟩
  · choose E' _ hW using fun i => (h i).1
    filter_upwards [hQ, eventually_all.2 hW] with v hv hw
    refine ⟨fun i => by rw [← hv, coeff_map]; exact Subtype.prop _, fun z hz => ?_⟩
    rw [polynomial_sum, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (polynomial_monic _ _ _).ne_zero), Multiset.mem_bind] at hz
    obtain ⟨i, -, hi⟩ := hz
    exact (hw i).2 z hi
  · choose s hs using fun i => hc i ℓ (ψ.comp (Subfield.inclusion (hle i)))
    obtain ⟨hex, hkeep⟩ := h₁ (GaloisGroup K) (PadicAlgCl ℓ) (Fin r) m
    obtain ⟨R, hR⟩ := hex s
    obtain ⟨-, -, -, hg⟩ := hkeep _ _ _ hR
    refine ⟨R, ?_⟩
    filter_upwards [eventually_all.2 hs] with v hv 𝔓 h𝔓 hl σ
    refine ⟨fun hσ => (hg σ).2.2.2 fun i => (hv i 𝔓 h𝔓 hl σ).1 hσ, fun hσ => ?_⟩
    rw [(hg σ).1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_map]
    exact (hv i 𝔓 h𝔓 hl σ).2 hσ

end MainClauses.AbelianCuspForms
