import Gln.Reciprocity.FontaineMazur.Character.Galois
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ElementarySymmetric

noncomputable section

open Polynomial NumberField IsDedekindDomain Finset Filter FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Traces.Purity

variable {ℓ : ℕ} [Fact ℓ.Prime] {α : PadicAlgCl ℓ} {R : ℝ}

def HasModulus (R : ℝ) (α : PadicAlgCl ℓ) : Prop := ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ = R

theorem aeval_embedding (σ : PadicAlgCl ℓ →+* ℂ) (P : ℚ[X]) : aeval (σ α) P = σ (aeval α P) :=
  aeval_algHom_apply σ.toRatAlgHom α P

theorem exists_embedding (integral : IsIntegral ℤ α) {z : ℂ} (root : aeval z (minpoly ℚ α) = 0) :
    ∃ σ : PadicAlgCl ℓ →+* ℂ, σ α = z := by
  have := Fact.mk (minpoly.irreducible (integral.tower_top (A := ℚ)))
  obtain ⟨σ, h⟩ := exists_complexEmbedding (AdjoinRoot.lift _ α (minpoly.aeval ℚ α)) (AdjoinRoot.lift _ z root)
  exact ⟨σ, by simpa using congr($h (AdjoinRoot.root _))⟩

theorem exists_one_le_norm (integral : IsIntegral ℤ α) (ne : α ≠ 0) :
    ∃ σ : PadicAlgCl ℓ →+* ℂ, 1 ≤ ‖σ α‖ := by
  have := Fact.mk (minpoly.irreducible (integral.tower_top (A := ℚ)))
  obtain ⟨j, hj⟩ : ∃ j : AdjoinRoot (minpoly ℚ α) →+* PadicAlgCl ℓ, j (AdjoinRoot.root _) = α :=
    ⟨AdjoinRoot.lift _ α (minpoly.aeval ℚ α), AdjoinRoot.lift_root _⟩
  obtain ⟨a, ha⟩ := exists_integer_eq j ⟨_, hj⟩ integral
  obtain ⟨ι, le⟩ := exists_conjugate_one_le_norm (α := a) (by rintro rfl; exact ne (by simpa using ha))
  obtain ⟨σ, rfl⟩ := exists_complexEmbedding j ι
  exact ⟨σ, le.trans_eq congr(‖σ $ha‖).symm⟩

theorem hasModulus_of_le (integral : IsIntegral ℤ α) (pos : 0 < R) {k n : ℕ} (hk : k ≠ 0) (power : R ^ k = n)
    (le : ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ ≤ R) {σ₀ : PadicAlgCl ℓ →+* ℂ} (ge : R ≤ ‖σ₀ α‖) :
    HasModulus R α := by
  have root : aeval (conj (σ₀ α)) (minpoly ℚ α) = 0 := by
    simpa using aeval_embedding (α := α) ((starRingEnd ℂ).comp σ₀) (minpoly ℚ α)
  obtain ⟨β, hβ⟩ : conj (σ₀ α) ∈ σ₀.range :=
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ (PadicAlgCl ℓ)))).mem_range_of_isRoot
      (Polynomial.map_ne_zero (minpoly.ne_zero integral.tower_top)) (by
        rwa [Polynomial.map_map, Subsingleton.elim (σ₀.comp _) (algebraMap ℚ ℂ), IsRoot, eval_map_algebraMap])
  rw [← hβ, aeval_embedding, map_eq_zero] at root
  have product : (α * β) ^ k = n ^ 2 := σ₀.injective <| by
    rw [map_pow, map_mul, hβ, Complex.mul_conj', (le σ₀).antisymm ge, pow_right_comm, ← Complex.ofReal_pow, power]
    simp
  intro σ
  obtain ⟨σ', same⟩ := exists_embedding integral (z := σ β) (by rw [aeval_embedding, root, map_zero])
  have : ‖σ α‖ * ‖σ' α‖ = R ^ 2 := (pow_left_inj₀ (by positivity) (by positivity) hk).1 <| by
    rw [pow_right_comm, power, same]
    simpa using congr(‖σ $product‖)
  nlinarith [le σ, le σ', norm_nonneg (σ α)]

variable {E : IntermediateField ℚ (PadicAlgCl ℓ)}

theorem sum_pow_mem {I : Type} [Fintype I] {α : I → PadicAlgCl ℓ} (integral : ∀ i, IsIntegral ℤ (α i))
    (mem : ∀ j, ∑ i, α i ^ j ∈ E) {S : Finset I} (hS : ∀ i, i ∈ S ↔ HasModulus R (α i)) (j : ℕ) :
    ∑ i ∈ S, α i ^ j ∈ E := by
  classical
  obtain ⟨u, v, one⟩ : IsCoprime (∏ i ∈ Sᶜ, minpoly ℚ (α i)) (∏ i ∈ S, minpoly ℚ (α i)) := by
    refine .prod_left fun i hi => .prod_right fun i' hi' =>
      (minpoly.irreducible (integral i).tower_top).coprime_iff_not_dvd.2 fun dvd =>
        mem_compl.1 hi ((hS i).2 fun σ => ?_)
    obtain ⟨σ', same⟩ := exists_embedding (integral i') (z := σ (α i))
      (by rw [aeval_embedding, minpoly.dvd_iff.1 dvd, map_zero])
    exact same ▸ (hS i').1 hi' σ'
  have all (P : ℚ[X]) : ∑ i, aeval (α i) P ∈ E := by
    simp only [aeval_eq_sum_range]
    rw [sum_comm]
    exact sum_mem fun j _ => by rw [← Finset.smul_sum]; exact E.smul_mem (mem j)
  have zero {T : Finset I} {i} (hi : i ∈ T) : aeval (α i) (∏ i ∈ T, minpoly ℚ (α i)) = 0 :=
    minpoly.dvd_iff.1 (dvd_prod_of_mem _ hi)
  convert all ((u * ∏ i ∈ Sᶜ, minpoly ℚ (α i)) * X ^ j) using 1
  refine sum_subset_zero_on_sdiff (subset_univ S) (fun i hi => ?_) fun i hi => ?_
  · rw [map_mul, map_mul, zero (T := Sᶜ) hi]; simp
  · rw [eq_sub_of_add_eq one, map_mul, map_sub, map_mul, zero hi]; simp

theorem prod_mem_of_sum_pow_mem {I : Type} {α : I → PadicAlgCl ℓ} {S : Finset I}
    (mem : ∀ j, ∑ i ∈ S, α i ^ j ∈ E) : ∏ i ∈ S, α i ∈ E := by
  rw [← prod_coe_sort, ← Deficiency.elem_card]
  exact Deficiency.elem_mem E.toSubalgebra (fun j _ => sum_coe_sort S (α · ^ j) ▸ mem j) _

theorem exists_conjugation (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ c : Gal(F/ℚ), ∃ h ≠ 0, ∀ {p N : ℕ} {ψ : F}, 0 < Primes.law F p c → IsIntegral ℤ ψ →
      (∀ σ : F →+* ℂ, ‖σ ψ‖ = p ^ N) → (ψ / p ^ N) ^ h = 1 := by
  have ι : F →+* ℂ := Classical.arbitrary _
  obtain ⟨c, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) ι ((starRingEnd ℂ).comp ι)
    (Subsingleton.elim _ _)
  have finite : {x : F | IsIntegral ℤ x ∧ ∀ σ : F →+* ℂ, ‖σ x‖ = 1}.Finite :=
    (Embeddings.finite_of_norm_le F ℂ 1).subset fun x h => ⟨h.1, fun σ => (h.2 σ).le⟩
  refine ⟨c, ∏ x ∈ finite.toFinset, orderOf x, prod_ne_zero_iff.2 fun x hx => ?_,
    fun {p N ψ} law integral modulus => orderOf_dvd_iff_pow_eq_one.1 (dvd_prod_of_mem _ ?_)⟩
  · obtain ⟨integral, one⟩ := finite.mem_toFinset.1 hx
    obtain ⟨n, pos, eq⟩ := Embeddings.pow_eq_one_of_norm_eq_one F ℂ integral one
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, eq⟩).orderOf_pos.ne'
  have prime := Primes.prime_of_law_ne_zero law.ne'
  have one (σ : F →+* ℂ) : ‖σ (ψ / p ^ N)‖ = 1 := by simp [modulus, prime.ne_zero]
  refine finite.mem_toFinset.2 ⟨?_, one⟩
  suffices ∀ 𝔭 : HeightOneSpectrum (𝓞 F), ∃ n d : 𝓞 F, d ∉ 𝔭.asIdeal ∧ ψ / p ^ N * d = n by
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (ψ / p ^ N) fun 𝔭 => by
      obtain ⟨n, d, hd, eq⟩ := this 𝔭
      have : 𝔭.valuation F (n : F) ≤ 1 := 𝔭.valuation_le_one n
      rwa [← eq, map_mul, show 𝔭.valuation F (d : F) = 1 from 𝔭.valuation_eq_one_iff_notMem.2 hd,
        mul_one] at this
    exact ha ▸ a.2
  intro 𝔭
  by_cases char : 𝔭.residueChar = p
  swap
  · exact ⟨⟨ψ, integral⟩, p ^ N, fun h => char ((𝔭.residueChar_eq_iff prime).2 (𝔭.isPrime.mem_of_pow_mem _ h)),
      by simp [prime.ne_zero]; rfl⟩
  generalize ψ / p ^ N = x at one
  obtain ⟨𝔮, char', acts⟩ := Primes.law_pos_iff.1 law
  obtain ⟨τ, moved⟩ := Primes.exists_smul_eq_of_residueChar_eq (char'.trans char.symm)
  replace acts := moved ▸ (actsAsPow_conj_iff (τ := τ)).2 acts
  have inverse : x * (τ * c⁻¹ * τ⁻¹) x = 1 := (ι.comp (τ.symm : F →+* F)).injective <| by
    have h₁ : ι (c.symm (τ.symm x)) = conj (ι (τ.symm x)) := congr($hc (τ.symm x))
    have h₂ : ‖ι (τ.symm x)‖ = 1 := one (ι.comp τ.symm)
    simp [h₁, Complex.mul_conj', h₂]
  generalize τ * c⁻¹ * τ⁻¹ = c' at acts inverse
  obtain ⟨n, ⟨d, hd⟩, eq | eq⟩ := 𝔭.exists_primeCompl_mul_eq_or_mul_eq x
  · exact ⟨n, d, hd, eq⟩
  refine ⟨d, n, fun mem => ?_, eq⟩
  have same : d * c' • d = n * c' • n := by
    ext
    change algebraMap _ F d * c' (algebraMap _ F d) = algebraMap _ F n * c' (algebraMap _ F n)
    rw [← eq, map_mul, mul_mul_mul_comm, inverse, one_mul]
  have := (𝔭.isPrime.mem_or_mem (same ▸ Ideal.mul_mem_right _ _ mem)).resolve_left hd
  exact hd (𝔭.isPrime.mem_of_pow_mem p ((Submodule.sub_mem_iff_right _ this).1 (acts d)))

variable (E) [FiniteDimensional ℚ E]

theorem exists_open_of_conjugation (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] :
    ∃ U : Set Gal(Ω/ℚ), IsOpen U ∧ U.Nonempty ∧ ∃ h ≠ 0, ∀ φ ∈ U, ∀ {p N : ℕ}, p.Prime →
      Primes.IsFrobenius p φ → ∀ ψ ∈ E, IsIntegral ℤ ψ → HasModulus (p ^ N) ψ → (ψ / p ^ N) ^ h = 1 := by
  have : NumberField E := {}
  let F := IntermediateField.normalClosure ℚ E Ω
  have : NumberField F := {}
  have : IsGalois ℚ F := IsGalois.normalClosure ℚ E Ω
  have e : E →+* F := ((normalClosure.algHomEquiv ℚ E Ω).symm IsAlgClosed.lift).toRingHom
  obtain ⟨c, h, ne, root⟩ := exists_conjugation F
  refine ⟨Galois.restrict Ω F ⁻¹' {c}, (isOpen_discrete _).preimage ?_, Galois.restrict_surjective Ω F c, h, ne, ?_⟩
  · refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, nhds_discrete Gal(F/ℚ), tendsto_pure, map_one]
    exact (isOpen_ker_restrict Ω F).mem_nhds (one_mem _)
  rintro φ rfl p N prime frobenius ψ mem integral modulus
  lift ψ to E using mem
  have : (ψ / p ^ N) ^ h = 1 := e.injective <| by
    simpa using root (ψ := e ψ) (frobenius.law_pos F prime)
      (((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E (PadicAlgCl ℓ)).injective).1 integral).map e.toIntAlgHom) fun ι => by
        obtain ⟨σ, same⟩ := exists_complexEmbedding (algebraMap E (PadicAlgCl ℓ)) (ι.comp e)
        exact congr(‖$same ψ‖).symm.trans (modulus σ)
  simpa using congr(algebraMap E (PadicAlgCl ℓ) $this)

theorem exists_mul_den_eq {w : ℚ} (nonneg : 0 ≤ w) : ∃ a : ℕ, (w : ℝ) * w.den = a := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 nonneg)
  exact ⟨a, by exact_mod_cast ha ▸ w.mul_den_eq_num⟩

theorem exists_bad_weight (σ : PadicAlgCl ℓ →+* ℂ) : ∃ bad : Finset ℕ, ∀ p ∉ bad, p.Prime →
    ∀ w : ℚ, 0 ≤ w → ∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → conj (σ a) = ((p : ℝ) ^ (w : ℝ) : ℝ) * σ b → ∃ n : ℕ, w = n := by
  let F := E.map ((starRingEnd ℂ).comp σ).toRatAlgHom ⊔ E.map σ.toRatAlgHom
  have (f : PadicAlgCl ℓ →ₐ[ℚ] ℂ) : FiniteDimensional ℚ (E.map f) := (E.equivMap f).toLinearEquiv.finiteDimensional
  have : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  refine ⟨Primes.ramified F, fun p good prime w nonneg a ha b hb ne eq => ?_⟩
  have mem : (((p : ℝ) ^ (w : ℝ) : ℝ) : ℂ) ∈ F := by
    rw [eq_div_of_mul_eq (fun zero => ne (by simpa [zero] using eq)) eq.symm]
    exact div_mem ((le_sup_left : _ ≤ F) ⟨a, ha, rfl⟩) ((le_sup_right : _ ≤ F) ⟨b, hb, rfl⟩)
  obtain ⟨m, hm⟩ := exists_mul_den_eq nonneg
  have power : (⟨_, mem⟩ : F) ^ w.den = p ^ m := by
    ext
    simp [← Complex.ofReal_pow, ← Real.rpow_mul_natCast p.cast_nonneg, hm]
    simp
  have := Fact.mk prime
  obtain ⟨v, rfl⟩ := exists_residueChar_eq F p
  have unramified : v.asIdeal.ramificationIdx ℤ = 1 := by_contra fun h =>
    Primes.not_dvd_discr prime good ((dvd_discr_iff_exists_ramificationIdx_ne_one F prime).2 ⟨v, rfl, h⟩)
  have order := congr(v.ord $power)
  rw [v.ord_pow, v.ord_pow, v.ord_residueChar, unramified, Nat.cast_one, mul_one] at order
  obtain ⟨n, rfl⟩ : w.den ∣ m := Int.natCast_dvd_natCast.1 ⟨_, order.symm⟩
  refine ⟨n, mul_right_cancel₀ (Nat.cast_ne_zero.2 w.den_ne_zero) ?_⟩
  rw [mul_comm (n : ℚ)]
  exact_mod_cast hm

end FontaineMazurTheory.Traces.Purity
