import Gln.Results.Clauses.Motives.TraceMap.SpecialisationLimit

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties IsLocalRing
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Special

theorem trace_eq (ℓ : ℕ) [Fact ℓ.Prime] {κ : Type} [Field κ] {d : ℕ} {Z : Scheme.{0}} (t : Z ⟶ Sp κ) [Fintype (irreducibleComponents Z)] (h) :
    trace ℓ d t = Cycle.trace ℓ (d := d) (t := t) { I := irreducibleComponents Z, Z := _, ι := fun C => component C, prime := h } :=
  finsum_eq_sum_of_fintype fun C : irreducibleComponents Z => primeTrace ℓ d (component C ≫ t) ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (component C) (2 * d)

section words

variable (ℓ : ℕ) [Fact ℓ.Prime] {κ : Type} [Field κ] {P P₁ P₂ Z : Scheme.{0}}

def Acyclic (f : Z ⟶ P) (n : ℕ) : Prop := Function.Bijective (pull (ℓ := ℓ) f n)

def Specialises (m₁ : P₁ ⟶ P) (m₂ : P₂ ⟶ P) (n : ℕ) (u : H ℓ P₁ n) (v : H ℓ P₂ n) : Prop := ∀ x, pull m₁ n x = u → pull m₂ n x = v

def traceOf (d : ℕ) (t : Z ⟶ Sp κ) (y : H ℓ Z (2 * d)) : H ℓ (Space κ d) (2 * d) := trace ℓ d t y

def cycleTraceOf {d : ℕ} {t : Z ⟶ Sp κ} (C : Cycle d t) (y : H ℓ Z (2 * d)) : H ℓ (Space κ d) (2 * d) := C.trace ℓ y

theorem traceOf_eq {d : ℕ} (t : Z ⟶ Sp κ) [Fintype (irreducibleComponents Z)] (h) (y : H ℓ Z (2 * d)) :
    traceOf ℓ d t y = cycleTraceOf ℓ (d := d) (t := t) { I := irreducibleComponents Z, Z := _, ι := fun C => component C, prime := h } y :=
  LinearMap.congr_fun (trace_eq ℓ t h) y

end words

theorem exists_theta {P P₁ P₂ : Scheme.{0}} (m₁ : P₁ ⟶ P) (m₂ : P₂ ⟶ P) (n : ℕ) (Q : ℕ → Prop)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Q ℓ → Acyclic ℓ m₁ n ∧ Acyclic ℓ m₂ n) : ∃ θ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], H ℓ P₁ n →ₗ[ℚ_[ℓ]] H ℓ P₂ n,
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], Q ℓ → Function.Bijective (θ ℓ)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Q ℓ → ∀ u v, Specialises ℓ m₁ m₂ n u v → θ ℓ u = v := by
  choose θ hθ using fun (ℓ : ℕ) (_ : Fact ℓ.Prime) => exists_compare (p₁ := pull (ℓ := ℓ) m₁ n) (p₂ := pull (ℓ := ℓ) m₂ n) (Q ℓ) (h ℓ)
  exact ⟨θ, fun ℓ i q => (hθ ℓ i q).1, fun ℓ i q => (hθ ℓ i q).2⟩

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : EtaleCohomologyTheory.Trait O K] {d : ℕ}
  {mη : Space K d ⟶ Space O d} (hη : IsChange (algebraMap O K) mη) {ms : Space (ResidueField O) d ⟶ Space O d} (hs : IsChange (residue O) ms)

include hη in
theorem nonempty_generic (V : (Space O d).Opens) (ne : (V : Set (Space O d)).Nonempty) : Nonempty (mη ⁻¹ᵁ V) := by
  have := hO.dom
  have : IsIntegral (Space O d) := DeRhamComparison.integral_proj O d
  have : IsIntegral (Space K d) := DeRhamComparison.integral_proj K d
  have : IsOpenImmersion mη := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hη.1.flip hO.op
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := nonempty_preirreducible_inter mη.isOpenEmbedding.isOpen_range V.isOpen (Set.range_nonempty _) ne
  exact ⟨⟨q, hq⟩⟩

include hη hs in
theorem core (cup : Cup) (sheets : SheetsOfFiniteMap) (generic : All Generic) (prime : St_prime) {ϖ : O} (hϖ : residue O ϖ = 0) (h0 : ϖ ≠ 0)
    {R : Type} [CommRing R] [IsLocalRing R] {ψ : R →+* O} (loc : IsLocalHom ψ) {Y Z Zη Zs : Scheme.{0}} {φ : Y ⟶ Space R d} (fin : IsFinite φ)
    (proj : IsProjective (φ ≫ Space.π R d)) {t : Z ⟶ Sp O} {tη : Zη ⟶ Sp K} {ts : Zs ⟶ Sp (ResidueField O)} {g : Z ⟶ Y} {gη : Zη ⟶ Z} {gs : Zs ⟶ Z}
    (s : IsPullback g t (φ ≫ Space.π R d) (spectrumMap₂ ψ)) (sη : IsPullback gη tη t (spectrumMap₂ (algebraMap O K))) (ss : IsPullback gs ts t (spectrumMap₂ (residue O)))
    (V : (Space R d).Opens) (e : Etale (φ ∣_ V)) (ne : ∃ p ∈ V, Space.π R d p = closedPoint R) {g' : Zη ⟶ Y} (hg : gη ≫ g = g')
    (dense : Dense (((g' ≫ φ) ⁻¹ᵁ V : Zη.Opens) : Set Zη)) :
    ∃ C : Cycle d ts, ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : O) → ∀ y : H ℓ Z (2 * d),
      Specialises ℓ mη ms (2 * d) (traceOf ℓ d tη (pull gη (2 * d) y)) (cycleTraceOf ℓ C (pull gs (2 * d) y)) := by
  obtain ⟨m, hm, -⟩ := Space.exists_isPullback ψ d
  have pη := isProjective (isProjective proj s) sη
  have ps := isProjective (isProjective proj s) ss
  obtain ⟨φ', rfl, q⟩ := exists_map s hm
  obtain ⟨φη, rfl, qη⟩ := exists_map sη hη.1
  obtain ⟨φs, rfl, qs⟩ := exists_map ss hs.1
  have f' : IsFinite φ' := MorphismProperty.of_isPullback (P := @IsFinite) q fin
  have fη : IsFinite φη := MorphismProperty.of_isPullback (P := @IsFinite) qη f'
  have fs : IsFinite φs := MorphismProperty.of_isPullback (P := @IsFinite) qs f'
  have e' := etale_restrict q V e
  have e1 : spectrumMap₂ (residue O) (closedPoint (ResidueField O)) = closedPoint O := comap_closedPoint (residue O)
  have e2 : spectrumMap₂ ψ (closedPoint O) = closedPoint R := comap_closedPoint ψ
  obtain ⟨p, hp, cl⟩ := ne
  obtain ⟨p, rfl, hq⟩ := Scheme.exists_preimage_of_isPullback hm p (closedPoint O) (cl.trans e2.symm)
  have neη := nonempty_generic hη (m ⁻¹ᵁ V) ⟨p, hp⟩
  obtain ⟨p, rfl, -⟩ := Scheme.exists_preimage_of_isPullback hs.1 p (closedPoint (ResidueField O)) (hq.trans e1.symm)
  have ne : Nonempty (ms ⁻¹ᵁ m ⁻¹ᵁ V) := ⟨⟨p, hp⟩⟩
  obtain ⟨C, hC⟩ := ((sheets (ResidueField O) d Zs).1 φs _ ps fs ne (etale_restrict qs _ e')).1
  rw [← hg, Category.assoc, q.w, ← Category.assoc, qη.w, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage] at dense
  obtain ⟨_, pr, hD⟩ := ((sheets K d Zη).1 φη _ pη fη neη (etale_restrict qη _ e')).2 dense
  refine ⟨C, fun ℓ _ hl y x hx => ?_⟩
  have := cycles hη hs hl (cup ℓ) generic prime hϖ h0 qη qs _ e' ne neη hD hC y x (hx.trans (traceOf_eq ℓ _ pr _))
  exact this

include hη hs in
theorem acyclic (cup : Cup) (ℓ : ℕ) [Fact ℓ.Prime] (hl : IsUnit (ℓ : O)) : Acyclic ℓ mη (2 * d) ∧ Acyclic ℓ ms (2 * d) :=
  ⟨bijective (cup ℓ) fun n => bij_η hη hl n _, bijective (cup ℓ) fun n => bij_s K hs hl n _⟩

theorem exists_mem {k : CharactersWithLocalConditions.Fld} {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) : ∃ ϖ : UnitarySimilitudeShimura.ClosureValuationRing v.P, residue _ ϖ = 0 ∧ ϖ ≠ 0 := by
  have loc : IsLocalHom v.toO := Localization.isLocalHom_localRingHom _ _ _ _
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  refine ⟨v.toO (algebraMap _ _ a), (residue_eq_zero_iff _).2 (map_nonunit _ _ ?_), fun e => a0 ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.LocalizedIntegers w) w.asIdeal a).2 ha
  · have := congrArg (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) e
    rw [map_zero, ← RingHom.comp_apply, EtaleCohomologyTheory.Van.toQ_comp, UnitarySimilitudeShimura.LocalizedIntegers.toQ, RingHom.comp_apply, map_eq_zero, UnitarySimilitudeShimura.LocalizedIntegers.toK, IsLocalization.lift_eq] at this
    exact (map_eq_zero_iff _ RingOfIntegers.coe_injective).1 this

end Special

end MainClauses.ArithmeticGeometry.Chow
