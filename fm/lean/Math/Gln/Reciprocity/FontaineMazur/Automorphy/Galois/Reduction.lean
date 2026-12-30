import Gln.Reciprocity.FontaineMazur.Automorphy.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Realisation
import Gln.Reciprocity.FontaineMazur.Character.Reduction

open NumberField IsDedekindDomain Polynomial Filter

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

theorem exists_equiv_comp {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [NumberField E] (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) :
    ∃ σ : PadicAlgCl ℓ ≃+* ℂ, σ.toRingHom.comp j = ι := by
  have le := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans (Cardinal.mk_le_of_injective (algebraMap _ (PadicAlgCl ℓ)).injective)
  obtain ⟨σ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (Cardinal.aleph0_lt_continuum.trans_le le)
    (Cardinal.eq.1 ((Cardinal.mk_le_of_injective (nonempty_complexEmbedding ℓ).some.injective).antisymm (Cardinal.mk_complex.trans_le le)))
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨e, he⟩ := Complex.exists_ringEquiv_apply_eq (σ.toRingHom.comp j) ι
  exact ⟨σ.trans e, RingHom.ext he⟩

theorem exists_constituents {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] {H : Subgroup G} {τ : G → k} {r : ℕ}
    (ρ : H →* Matrix (Fin r) (Fin r) k) (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = (ρ h).trace) :
    ∃ (n : ℕ) (χ : Fin n → G → k), (∀ i, IsIrreducibleTrace H (χ i) ∧ IsSummand H (χ i) τ) ∧ τ = ∑ i, χ i ∧
      (n = 1 ↔ 0 < r ∧ ∀ W : Submodule k (Fin r → k), (∀ h, ∀ v ∈ W, (ρ h).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) := by
  rcases r.eq_zero_or_pos with rfl | pos
  · exact ⟨0, Fin.elim0, (·.elim0), funext fun g => (em (g ∈ H)).elim (fun h => eq ⟨g, h⟩) (zero g), by simp⟩
  by_cases irr : ∀ W : Submodule k (Fin r → k), (∀ h, ∀ v ∈ W, (ρ h).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
  · have h := isIrreducibleTrace_of_irreducible pos ρ irr zero eq
    exact ⟨1, fun _ => τ, fun _ => ⟨h, h.isTrace.isSummand⟩, by simp, iff_of_true rfl ⟨pos, irr⟩⟩
  simp only [irr, and_false, iff_false]
  obtain ⟨τ₁, τ₂, h₁, h₂, n₁, n₂, rfl⟩ : ∃ τ₁ τ₂, IsTrace H τ₁ ∧ IsTrace H τ₂ ∧ τ₁ 1 ≠ 0 ∧ τ₂ 1 ≠ 0 ∧ τ = τ₁ + τ₂ := by
    push Not at irr
    obtain ⟨W, stable, bot, top⟩ := irr
    have one {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k H V) (_ : Nontrivial V) :
        Linear.traceOf ρ 1 ≠ 0 := by
      rw [Linear.traceOf, dif_pos H.one_mem]
      exact ρ.char_one.trans_ne (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
    exact ⟨_, _, Linear.isTrace_traceOf _, Linear.isTrace_traceOf _, one _ (Submodule.nontrivial_iff_ne_bot.2 bot),
      one _ (Submodule.Quotient.nontrivial_iff.2 top),
      (Linear.eq_traceOf (Linear.onColumns ρ) zero (by simpa using eq)).trans (Linear.traceOf_eq_add _ W stable)⟩
  obtain ⟨a, χ, hχ, e₁⟩ := h₁.exists_eq_sum
  obtain ⟨b, ψ, hψ, e₂⟩ := h₂.exists_eq_sum
  have : a ≠ 0 := by rintro rfl; simp [e₁] at n₁
  have : b ≠ 0 := by rintro rfl; simp [e₂] at n₂
  refine ⟨a + b, Fin.append χ ψ, Fin.addCases (fun i => ?_) fun i => ?_, by simp [Fin.sum_univ_add, e₁, e₂], by omega⟩
  · rw [Fin.append_left]; exact ⟨(hχ i).1, (hχ i).2.trans ⟨h₁, by simpa⟩⟩
  · rw [Fin.append_right]; exact ⟨(hψ i).1, (hψ i).2.trans ⟨h₂, by simpa⟩⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem exists_isRational {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) {bad w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsArithmetic bad ⊤ w τ) {n : ℕ}
    (rank : τ 1 = n) : ∃ a : ℕ → Fin n → ℂ, (∀ p i, ‖a p i‖ = 1) ∧ IsRational σ w τ (ofFn a) := by
  have each (p : ℕ) : ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∀ φ, IsGoodFrobenius bad p φ → ∀ j : ℕ, σ (τ (φ ^ j)) / (√p : ℝ) ^ (j * w) = ∑ i, a i ^ j := by
    by_cases good : ∃ φ : Gal(Ω/ℚ), IsGoodFrobenius bad p φ
    swap; · exact ⟨1, by simp, fun φ k => (good ⟨φ, k⟩).elim⟩
    obtain ⟨φ, hφ⟩ := good
    obtain ⟨⟨Y⟩, unit, hY⟩ := exists_unitary_eigenvalues (σ := σ) (f := 1) h.1 hφ trivial
    obtain rfl : n = Y.length := by simpa [rank] using hY 0
    refine ⟨fun i => Y[i.1], fun i => unit _ (List.getElem_mem _), fun ψ hψ j => ?_⟩
    rw [h.apply_pow_eq hψ hφ, Fin.sum_univ_fun_getElem Y (· ^ j)]
    simpa using hY j
  choose a unit eq using each
  exact ⟨a, unit, ⟨bad, h⟩, bad.eventually_cofinite_notMem.mono fun p good hp φ hφ j => by
    rw [eq p φ ⟨hp, good, hφ⟩, sums, ofFn, Multiset.map_map]; rfl⟩

theorem automorphic_of_irreducible (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (H : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) bad w τ, IsArithmetic bad (inclusion Ω F).range w τ → IsIrreducibleTrace (inclusion Ω F).range τ →
      ∃ (f : RamanujanSelberg.Form F) (Z : System F), Matches σ.toRingHom w τ Z ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v)) :
    PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  intro E _ _ ℓ _ j ι w r ρ S P hρ polynomials integral pure
  simp only [absNorm_rpow] at pure ⊢
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  replace polynomials := HasPolynomials.comp polynomials e
  have arithmetic := polynomials.isArithmetic (hρ.comp (Euler.continuous_autCongr e)) integral pure
  obtain ⟨σ, rfl⟩ := exists_equiv_comp j ι
  obtain ⟨n, χ, hχ, sum, one⟩ := exists_constituents (rangeRep (ρ.comp e.autCongr.toMonoidHom)) (extendedTrace_of_notMem _) (extendedTrace_eq _)
  choose f Z hZ sat using fun i => H ℓ σ _ _ _ (arithmetic.of_isSummand (hχ i).2) (hχ i).1
  refine ⟨⟨n, f, 0⟩, fun _ => rfl, fun i => ((sat i).and (hZ i).eventually_unitary).mono fun v k => ⟨_, k.1, k.2.2⟩, ?_,
    one.trans (and_congr_right' (forall_congr' fun W => imp_congr_left ⟨fun h g => ?_, ?_⟩))⟩
  · filter_upwards [eventually_all.2 sat, eventually_all.2 fun i => (hZ i).2,
      tendsto_residueChar.eventually (badPrimes ℓ S).eventually_cofinite_notMem] with v sat eq good
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Gal(Ω/ℚ), IsFrobeniusOver v ψ := exists_isFrobeniusOver ..
    have pos := residueDegree_pos v
    refine ⟨(Z · v), sat, Linear.eq_of_powerSums fun m => ?_⟩
    rw [← powerSum_mul pos, ← Polynomial.map_map, (IsAlgClosed.splits _).roots_map, Complex.ofReal_pow, powerSum_map_div _ pos,
      ← polynomials.extendedTrace_pow good hψ, sum, Finset.sum_apply, map_sum, Finset.sum_div]
    simp only [eq _ ψ hψ, powerSum_mul pos, Pi.zero_apply, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ m)) _ _).symm
  · obtain ⟨g, rfl⟩ := e.autCongr.surjective g
    have := h ⟨_, g, rfl⟩
    rwa [rangeRep_apply] at this
  · rintro h ⟨_, g, rfl⟩
    rw [rangeRep_apply]
    exact h _

end FontaineMazurTheory.Automorphy.Completion
