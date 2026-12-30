import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.BaseChange
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Traces
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Hecke
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Algebraic

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters Serre.Tate

theorem exists_isolating_shift {ι : Type} [Fintype ι] (A B : ι → Multiset ℤ) (j : ι) : ∃ C > 0, ∀ k : ι → ℤ, (∀ i ≠ j, k i + C ≤ k j) →
    ∑ i, (A i).map (· + k i) = ∑ i, (B i).map (· + k i) → A j = B j := by
  obtain ⟨R, le⟩ : ∃ R : ℕ, ∀ i, ∀ x ∈ A i + B i, x.natAbs ≤ R := ⟨((∑ i, (A i + B i)).map Int.natAbs).sup, fun i x h =>
    Multiset.le_sup (Multiset.mem_map_of_mem _ (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, h⟩))⟩
  refine ⟨2 * R + 1, by omega, fun k far eq => Multiset.ext' fun x => ?_⟩
  by_cases mem : x ∈ A j + B j
  swap
  · rw [Multiset.mem_add, not_or] at mem
    simp [mem]
  have count (D : ι → Multiset ℤ) (sub : ∀ i, D i ⊆ A i + B i) : (∑ i, (D i).map (· + k i)).count (x + k j) = (D j).count x := by
    rw [Multiset.count_sum', Fintype.sum_eq_single j, Multiset.count_map_eq_count' _ _ (add_left_injective (k j))]
    refine fun i ne => Multiset.count_eq_zero.2 fun h => ?_
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
    have := le i y (sub i hy); have := le j x mem; have := far i ne
    omega
  rw [← count A fun _ => Multiset.subset_add_left, eq, count B fun _ => Multiset.subset_add_right]

theorem exists_extension_embedding {K Ω L : Type} [Field K] [Field Ω] [Field L] [IsAlgClosed L] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (φ : K →+* L) :
    ∃ e : Ω →+* L, e.comp (algebraMap K Ω) = φ :=
  let _ := φ.toAlgebra
  ⟨_, (IsAlgClosed.lift : Ω →ₐ[K] L).comp_algebraMap⟩

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

theorem AreAttached.twist {π : Fin n → AutomorphicRepresentationsGL.UC F} (h : AreAttached σ.toRingHom w (res (galois F) τ) π) {k m z T} {ψ : Gal(CharactersWithLocalConditions.Qb/F) →* _}
    (twist : IsAlgebraicTwist σ.toRingHom k m ψ z T) : AreAttached σ.toRingHom (w + 2 * m) (τ * extendedTrace ψ) fun i => T (π i) := by
  obtain ⟨Z, h, sat⟩ := h
  have same : res (galois F) τ * extendedTrace ψ = τ * extendedTrace ψ := funext fun g => by
    by_cases mem : g ∈ galois F
    · exact congrArg (· * _) (Set.indicator_of_mem mem τ)
    · simp only [Pi.mul_apply, extendedTrace_of_notMem ψ g mem, mul_zero]
  refine ⟨fun i v => (Z i v).map (z v * ·), same ▸ (h.product twist.values).congr (.of_forall fun v => ?_),
    fun i => ((twist.satake (π i)).and (sat i)).mono fun v k => k.1 _ k.2⟩
  simp only [product, Multiset.map_singleton, Multiset.bind_singleton, map_finset_sum, mul_comm]

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

theorem AreAttached.angles_eq [cm : IsCMField F] {π : Fin n → AutomorphicRepresentationsGL.UC F} (h : AreAttached σ.toRingHom w (res (galois F) τ) π) (deRham : HasDeRhamTranslates τ)
    {W : (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) → Multiset ℤ} (weights : ∀ e, HasWeightsAt τ e (W e)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) :
    (∑ i, (π i).1.2.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map Prod.fst = (W e).map fun a : ℤ => w - 2 * a := by
  classical
  generalize base : σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = φ₀
  have extension (φ : F →+* ℂ) : ∃ f : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, σ.toRingHom.comp (f.comp (algebraMap F CharactersWithLocalConditions.Qb)) = φ ∧ (φ = φ₀ → f = e) := by
    rcases eq_or_ne φ φ₀ with rfl | ne
    · exact ⟨e, base, fun _ => rfl⟩
    obtain ⟨f, eq⟩ := exists_extension_embedding (Ω := CharactersWithLocalConditions.Qb) (σ.symm.toRingHom.comp φ)
    exact ⟨f, eq ▸ RingHom.ext fun _ => σ.apply_symm_apply _, fun k => (ne k).elim⟩
  choose f lifts same using extension
  have each : Function.Bijective fun φ => (f φ).comp (algebraMap F CharactersWithLocalConditions.Qb) :=
    Function.bijective_iff_has_inverse.2 ⟨σ.toRingHom.comp, lifts, fun _ => (RingHom.cancel_left σ.toRingHom.injective).1 (lifts _)⟩
  obtain ⟨C, pos, isolates⟩ := exists_isolating_shift (fun φ => (∑ i, (π i).1.2.parameterAtEmbedding φ).map Prod.fst) (fun φ => (W (f φ)).map fun a : ℤ => w - 2 * a) φ₀
  obtain ⟨k, odd, here, other⟩ : ∃ k : (F →+* ℂ) → ℤ, (∀ φ, k (ComplexEmbedding.conjugate φ) = -k φ) ∧ k φ₀ = C ∧ ∀ φ ≠ φ₀, k φ ≤ 0 := by
    have complex : ComplexEmbedding.conjugate φ₀ ≠ φ₀ := IsTotallyComplex.complexEmbedding_not_isReal φ₀
    refine ⟨fun φ => (if φ = φ₀ then C else 0) - if ComplexEmbedding.conjugate φ = φ₀ then C else 0, fun φ => by simp, by simp [complex], fun φ ne => ?_⟩
    simp only [if_neg ne]
    split_ifs <;> omega
  obtain ⟨N, hN, m, ψ, z, T, twist⟩ := exists_isAlgebraicTwist σ odd
  obtain ⟨P, belongs, angles⟩ := (h.twist twist).exists_angles (.inr cm)
  obtain ⟨_, ⟨⟨bad, arithmetic⟩, -⟩, -⟩ := h.twist twist
  have total := angles.symm.trans (angles_eq_sum isComplete arithmetic (deRham.mul twist.continuous twist.deRham) belongs each fun φ =>
    hasWeightsAt_mul (weights (f φ)) (twist.weights (f φ)))
  rw [← same φ₀ rfl]
  refine isolates (fun φ => 2 * (N * k φ)) (fun φ ne => by rw [here]; nlinarith [other φ ne]) (.trans ?_ (total.trans ?_))
  · simp only [map_finset_sum, twist.parE, Multiset.map_map, Function.comp_def]
  · simp only [lifts, Multiset.map_map, Function.comp_def]
    exact Finset.sum_congr rfl fun φ _ => Multiset.map_congr rfl fun a _ => by push_cast; ring

theorem IsAttached.matchesWeights {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {π : AutomorphicRepresentationsGL.UC F} (h : IsAttached σ.toRingHom w (extendedTrace ρ) π)
    (hF : IsTotallyReal F ∨ IsCMField F) (cont : Continuous ρ) (deRham : HasDeRhamCoefficients ρ) : MatchesWeights σ.toRingHom ρ w π := fun e => by
  choose W weights splits using exists_tateWeights cont deRham
  obtain ⟨E, _, le, n, π', cm, attached, restricts⟩ := h.exists_baseChange hF
  have angles : (π.1.2.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map Prod.fst = _ :=
    (congrArg _ (restricts _)).symm.trans (attached.angles_eq (hasDeRhamTranslates deRham) weights e)
  have exponents := (h.isAlgebraicAtInfinity hF).exponents (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))
  generalize π.1.2.parameterAtEmbedding _ = A at angles exponents ⊢
  have nonneg (a) (mem : a ∈ W e) : 0 ≤ a := by
    obtain ⟨x, hx, eq⟩ := Multiset.mem_map.1 (angles ▸ Multiset.mem_map_of_mem _ mem : (w - 2 * a : ℤ) ∈ A.map Prod.fst)
    obtain ⟨b, -, rfl⟩ := exponents x hx
    dsimp only at eq
    omega
  have unshifted : A = (A.map Prod.fst).map (·, 0) := by
    rw [Multiset.map_map]
    exact A.map_id.symm.trans (Multiset.map_congr rfl fun x hx => by obtain ⟨b, -, rfl⟩ := exponents x hx; rfl)
  refine ⟨_, splits e nonneg, unshifted.trans ?_⟩
  rw [angles, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a mem => by simp [nonneg a mem]

end FontaineMazurTheory.Automorphy.CMFields
