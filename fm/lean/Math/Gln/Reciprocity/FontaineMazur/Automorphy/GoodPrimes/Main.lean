import Gln.Reciprocity.FontaineMazur.Automorphy.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.RegularPrimes
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Unramified

open NumberField IsDedekindDomain Polynomial Filter

namespace FontaineMazurTheory

namespace Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem exists_isExact {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) {bad w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsArithmetic bad ⊤ w τ) {n : ℕ}
    (rank : τ 1 = n) : ∃ a : ℕ → Fin n → ℂ, (∀ p i, ‖a p i‖ = 1) ∧ IsExact σ bad w τ (ofFn a) := by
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
  exact ⟨a, unit, fun hφ j => by rw [eq _ _ hφ, sums, ofFn, Multiset.map_map]; rfl⟩

def MatchesExactly {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (π : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  ∀ (v : Place F) φ (Z : Multiset ℂ), IsGoodFrobenius bad v.residueChar φ →
    (∀ i : ℕ, σ (τ (φ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = (Z.map (· ^ i)).sum) → π.HasIsobaricSatakeParameters v Z

theorem exists_exact_sum [Borrowed] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {bad w n} {χ : Fin n → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (h : ∀ i, IsArithmetic bad ⊤ w (χ i)) (irr : ∀ i, IsIrreducibleTrace ⊤ (χ i)) :
    ∃ f : Fin n → RamanujanSelberg.Form ℚ, (∀ i, (f i).IsTemperedAtAlmostAllPlaces) ∧ MatchesExactly σ.toRingHom bad w (∑ i, χ i) ⟨n, f, 0⟩ := by
  choose r pos rank _ using fun i => (irr i).exists_rank
  choose a unit eq using fun i => exists_isExact σ.toRingHom (h i) (rank i)
  have rational (i) : IsRational σ.toRingHom w (χ i) (ofFn (a i)) :=
    ⟨⟨bad, h i⟩, bad.eventually_cofinite_notMem.mono fun p good hp φ hφ => eq i ⟨hp, good, hφ⟩⟩
  choose φ cusp sat using fun i => (rational i).exists_exact (pos i) (unit i) ((rational i).isCuspidal (irr i) (pos i) (unit i))
  replace sat (i) (v : Place ℚ) (good) := sat i v (IsExact.isRegular (eq i) (h i) (irr i) v.residueChar_prime good)
  refine ⟨fun i => ⟨r i, pos i, φ i, cusp i⟩, fun i => (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono fun v good =>
    ⟨_, sat i v good, Multiset.forall_mem_map_iff.2 fun _ _ => unit ..⟩,
    fun v ψ Z hψ hZ => ⟨_, (sat · v hψ.good), Linear.eq_of_powerSums fun m => ?_⟩⟩
  rw [← hZ, Finset.sum_apply, map_sum, Finset.sum_div]
  simp only [eq _ hψ, sums, Pi.zero_apply, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ m)) (fun i => ofFn (a i) v.residueChar) .univ).symm

private theorem match_of_sums (F : Type) [Field F] [NumberField F] [Algebra F Ω] (top : (inclusion Ω F).range = ⊤)
    (degree : ∀ v : Place F, residueDegree v = 1) (good : ∀ (ℓ : ℕ) (S : Finset (Place F)), ∀ v ∉ S,
      (ℓ : 𝓞 F) ∉ v.asIdeal → v.residueChar ∉ badPrimes (F := F) ℓ S)
    (H : ∀ {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {bad w n} {χ : Fin n → Gal(Ω/ℚ) → PadicAlgCl ℓ}, (∀ i, IsArithmetic bad ⊤ w (χ i)) →
      (∀ i, IsIrreducibleTrace ⊤ (χ i)) → ∃ f : Fin n → RamanujanSelberg.Form F, (∀ i, (f i).IsTemperedAtAlmostAllPlaces) ∧ MatchesExactly σ.toRingHom bad w (∑ i, χ i) ⟨n, f, 0⟩) :
    PureRepresentationsMatchAtGoodPrimes F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  intro E _ _ ℓ _ j ι w r ρ S P hρ polynomials integral pure
  simp only [absNorm_rpow] at pure ⊢
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  replace polynomials := HasPolynomials.comp polynomials e
  have arithmetic := polynomials.isArithmetic (hρ.comp (Euler.continuous_autCongr e)) integral pure
  obtain ⟨σ, rfl⟩ := exists_equiv_comp j ι
  obtain ⟨n, χ, hχ, sum, one⟩ := exists_constituents (rangeRep (ρ.comp e.autCongr.toMonoidHom)) (extendedTrace_of_notMem _) (extendedTrace_eq _)
  obtain ⟨f, tempered, sat⟩ := H σ (χ := χ) (fun i => top ▸ arithmetic.of_isSummand (hχ i).2) fun i => top ▸ (hχ i).1
  refine ⟨⟨n, f, 0⟩, fun _ => rfl, tempered, fun v hv hℓ => ?_,
    one.trans (and_congr_right' (forall_congr' fun W => imp_congr_left ⟨fun h g => ?_, ?_⟩))⟩
  · have good := good ℓ S v hv hℓ
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Gal(Ω/ℚ), IsFrobeniusOver v ψ := exists_isFrobeniusOver ..
    have pos := residueDegree_pos v
    refine sat v ψ _ ⟨v.residueChar_prime, good, hψ.imp fun _ h => ⟨h.1, residueChar_mem h.2.1, h.2.2⟩⟩ fun m => ?_
    rw [← powerSum_mul pos, ← Polynomial.map_map, (IsAlgClosed.splits _).roots_map, Complex.ofReal_pow, powerSum_map_div _ pos,
      ← polynomials.extendedTrace_pow good hψ, sum, degree, one_mul]
  · obtain ⟨g, rfl⟩ := e.autCongr.surjective g
    have := h ⟨_, g, rfl⟩
    rwa [rangeRep_apply] at this
  · rintro h ⟨_, g, rfl⟩
    rw [rangeRep_apply]
    exact h _

variable (Ω) in
include Ω in
theorem match_rat [Borrowed] : PureRepresentationsMatchAtGoodPrimes ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  refine match_of_sums (Ω := Ω) ℚ ((Subgroup.eq_top_iff' _).2 fun g => mem_range_inclusion g.commutes) Descent.residueDegree_rat
    (fun ℓ S v hv hℓ => ?_) exists_exact_sum
  simp only [badPrimes, Finset.mem_insert, Finset.mem_union, Finset.mem_Iic, Finset.mem_image, Rat.numberField_discr]
  rintro (e | le | ⟨u, hu, e⟩)
  · exact hℓ ((natCast_mem_iff v ℓ).2 e.dvd)
  · exact v.residueChar_prime.one_lt.not_ge le
  · exact hv ((Descent.under_eq_iff.2 rfl).symm.trans (Descent.under_eq_iff.2 e) ▸ hu)

end Automorphy.Completion

theorem pureRepresentationsMatchAtGoodPrimes [Automorphy.Borrowed] : PureRepresentationsMatchAtGoodPrimes ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces :=
  @Automorphy.Completion.match_rat (AlgebraicClosure ℚ) _ _ (@IsAlgClosure.isGalois ℚ _ _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _) _ _

end FontaineMazurTheory
