import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Local
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Invariants
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Main
import Gln.Reciprocity.FontaineMazur.Local.Periods.DeRhamExtension

open Filter Matrix FontaineMazurTheory.Character FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Hodge
open FontaineMazurTheory.DeRham.Kummer (action decomposition)
open FontaineMazurTheory.Local.Periods (deRhamAlgClosure)

namespace FontaineMazurTheory.Automorphy.Serre.Tate

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p}
  {𝒮 : Set (Parameter 𝔔)} {P Q : Parameter 𝔔} {σ : PadicAlgCl ℓ →+* ℂ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

local notation "𝕜" => PadicAlgCl ℓ

variable (τ) in
def IsDeRhamTrace : Prop := ∀ γ, (fun g => τ (γ * g)) ∈ deRhamAlgClosure ℓ Ω

theorem IsDeRhamTrace.of_isSummand (h : IsDeRhamTrace τ) (sum : IsSummand ⊤ τ' τ) : IsDeRhamTrace τ' := fun γ =>
  (Submodule.span_le (p := (deRhamAlgClosure ℓ Ω).comap (LinearMap.funLeft 𝕜 𝕜 (γ * ·)))).2 (Set.range_subset_iff.2 fun δ =>
    show (fun g => τ (δ * (γ * g))) ∈ deRhamAlgClosure ℓ Ω by simpa only [mul_assoc] using h (δ * γ)) sum.mem_translates

theorem IsDeRhamTrace.entry_mem (h : IsDeRhamTrace fun g => (ρ g).val.trace) (hρ : IsIrreducibleArithmetic ρ w) (i j) :
    (fun g => (ρ g).val i j) ∈ deRhamAlgClosure ℓ Ω := by
  have : NeZero r := ⟨hρ.pos.ne'⟩
  have span := Linear.span_range_comp (Linear.IsSimple.span_eq_top (ρ := Linear.onColumns ((Units.coeHom _).comp ρ)) hρ.irreducible) toLinAlgEquiv'.symm
  let S := (deRhamAlgClosure ℓ Ω).comap (.pi fun g => traceLinearMap (Fin r) 𝕜 𝕜 ∘ₗ .mulRight _ (ρ g).val)
  have iff X : X ∈ S ↔ (fun g => (X * (ρ g).val).trace) ∈ deRhamAlgClosure ℓ Ω := .rfl
  have all : ⊤ ≤ S := span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun γ => (iff _).2 (by simpa [Linear.onColumns] using h γ)))
  simpa [trace_single_mul] using (iff (single j i 1)).1 (all trivial)

theorem isAdmissible_of_entries {R : Gal(Ω/ℚ) → Matrix (Fin r) (Fin r) 𝕜} (h : ∀ i j, (fun g => R g i j) ∈ deRhamAlgClosure ℓ Ω) (e : Ω →+* 𝕜) :
    IsAdmissible (action ℓ) (fun g => R (decomposition e g)) ⊤ := fun φ => by
  have mem : (fun g => φ (R g)) ∈ DeRham.Kummer.deRham (ℓ := ℓ) Ω ⊤ := by
    convert Subalgebra.sum_mem _ (t := .univ) fun i _ => Subalgebra.sum_mem _ (t := .univ) fun j _ => h i j (φ ∘ₗ singleLinearMap ℚ_[ℓ] i j) using 2 with g
    conv_lhs => rw [matrix_eq_sum_single (R g)]
    simp
  have := DeRham.Kummer.mem_admissibleAlong.1 (DeRham.Kummer.mem_deRham.1 mem e)
  exact this

theorem span_invariants (cont : Continuous ρ) (h : ∀ i j, (fun g => (ρ g).val i j) ∈ deRhamAlgClosure ℓ Ω) (e : Ω →+* 𝕜) :
    Submodule.span (DeRhamPeriods ℓ) (invariants ρ e) = ⊤ := by
  obtain ⟨E, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ (Units.continuous_val.comp cont)
  rw [Polygon.invariants_eq]
  exact span_fixedPeriods (((Units.coeHom _).comp ρ).comp (decomposition e)) (LinearMap.range (E.val.toLinearMap.mapMatrix (m := Fin r) (n := Fin r)))
    (fun g => ⟨.of fun i j => ⟨_, mem (decomposition e g) i j⟩, rfl⟩) (isAdmissible_of_entries h e)

theorem angles_eq_of_classOf {R S : Arch.Rep} (eq : Arch.classOf R = Arch.classOf S) : R.bind (·.1.angles) = S.bind (·.1.angles) :=
  eq_of_sum_map (C := ℂ) fun f => by
    obtain ⟨L, value⟩ : ∃ L : LaurentPolynomial ℂ →ₗ[ℂ] ℂ, ∀ k, L (.T k) = f k := ⟨_, (AddMonoidAlgebra.basis ℤ ℂ).constr_basis ℂ f⟩
    have sum (R : Arch.Rep) : ((R.bind (·.1.angles)).map f).sum = L (Arch.classOf R 0).1 := by
      simp [Arch.classOf, Arch.typeClass, Multiset.fst_sum, map_multiset_sum, value, Multiset.map_bind]
    rw [sum, sum, eq]

variable [IsAlgClosed Ω] [Inputs.EllipticCurves]

theorem angles_eq (sys : IsComplete σ 𝒮) (ar : IsArithmetic bad ⊤ w τ) (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w τ Q) : P.angles = Q.angles := by
  obtain ⟨_, _, gaussian⟩ := Arch.exists_isGaussian Ω ℓ
  have hP := sys.isBounded a.mem
  have hQ := sys.isBounded b.mem
  have same : P.SameFactors Q := Parameter.sameFactors_of_trace hP hQ <| by
    filter_upwards [a.traces, b.traces] with p a b j φ deg
    rw [a j φ deg, b j φ deg]
  exact angles_eq_of_classOf <| (sys.tempered gaussian ar a).classOf_eq (sys.tempered gaussian ar b) <|
    same.gamma_eq (sys.exists_equation a.mem).choose_spec (sys.exists_equation b.mem).choose_spec hP hQ fun μ m =>
      (Multiset.mem_add.1 m).elim (Arch.lt_re_of_mem hP.shift_real) (Arch.lt_re_of_mem hQ.shift_real)

variable (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮) (e : Ω →+* PadicAlgCl ℓ)
include sys

open Science.ChevalleyTensorSemisimple in
theorem exists_weights_of_irreducible (hρ : IsIrreducibleArithmetic ρ w) (deRham : IsDeRhamTrace fun g => (ρ g).val.trace) (mem : P ∈ 𝒮)
    (same : P.MatchesAlmostEverywhere σ ρ w) :
    ∃ h : Multiset ℕ, HasWeightsAt (fun g => (ρ g).val.trace) e (h.map Nat.cast) ∧ P.angles = h.map fun a : ℕ => (2 * a - w : ℤ) := by
  have span := span_invariants hρ.continuous (deRham.entry_mem hρ)
  obtain ⟨h, jumps, angles⟩ := matchesWeights sys hρ mem same span e
  have ss : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation := semisimple_iff.2 fun W stable => by
    rcases hρ.irreducible W stable with rfl | rfl
    exacts [⟨⊤, by simp, isCompl_bot_top⟩, ⟨⊥, by simp, isCompl_top_bot⟩]
  have eff := Polygon.isEffective (e := e) (R := (Units.coeHom _).comp ρ) (Units.continuous_val.comp hρ.continuous) ss hρ.isArithmetic
    (isAdmissible_of_entries (deRham.entry_mem hρ) e)
  exact ⟨h, hasWeightsAt_of_jumps jumps eff (span e), angles⟩

theorem exists_weights (ar : IsArithmetic bad ⊤ w τ) (deRham : IsDeRhamTrace τ) (belongs : Belongs σ 𝒮 w τ P) :
    ∃ h : Multiset ℕ, HasWeightsAt τ e (h.map Nat.cast) ∧ P.angles = h.map fun a : ℕ => (2 * a - w : ℤ) := by
  obtain ⟨n, χ, part, rfl⟩ := ar.isTrace.exists_eq_sum
  choose Q mem traces using fun i => (sys σ).exists_mem (ar.of_isSummand (part i).2) (part i).1
  have each i : ∃ h : Multiset ℕ, HasWeightsAt (χ i) e (h.map Nat.cast) ∧ (Q i).angles = h.map fun a : ℕ => (2 * a - w : ℤ) := by
    obtain ⟨r, ρ, irr, eq⟩ := exists_isIrreducibleArithmetic (ar.of_isSummand (part i).2) (part i).1
    have same := traces i
    have deRham := deRham.of_isSummand (part i).2
    rw [← eq] at same deRham ⊢
    exact exists_weights_of_irreducible sys e irr deRham (mem i) same
  choose h weights angles using each
  have sum (f : ℕ → ℤ) : (∑ i, h i).map f = ∑ i, (h i).map f := map_sum (Multiset.mapAddMonoidHom f) h _
  refine ⟨∑ i, h i, sum _ ▸ .sum weights, ?_⟩
  rw [sum, angles_eq (Q := ∑ i, Q i) (sys σ) ar belongs
    ⟨sum_mem fun i _ => AddSubmonoid.subset_closure (mem i), (eventually_all.2 traces).mono fun _ => Parameter.hasTraces_sum _⟩]
  exact (map_sum (⟨⟨Parameter.angles, rfl⟩, Parameter.angles_add⟩ : Parameter 𝔔 →+ Multiset ℤ) Q _).trans (Fintype.sum_congr _ _ angles)

end FontaineMazurTheory.Automorphy.Serre.Tate
