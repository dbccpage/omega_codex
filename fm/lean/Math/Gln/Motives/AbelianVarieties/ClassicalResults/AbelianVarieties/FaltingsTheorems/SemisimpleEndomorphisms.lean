import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.FaltingsTheorems.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TraceForm
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open CategoryTheory AlgebraicGeometry MonObj

namespace Ring
section
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {E : Submonoid (Module.End k V)}

theorem exists_multiple (hz : ∀ (c : ℤ), ∀ f ∈ E, ∀ g ∈ E, c • f + g ∈ E) {n : ℕ} (s : Finset (Fin n)) (q : Fin n → ℚ)
    (f : Fin n → E) : ∃ m : ℤ, m ≠ 0 ∧ m • ∑ j ∈ s, (q j : k) • (f j).1 ∈ E := by
  have h0 : (0 : Module.End k V) ∈ E := by simpa using hz (-1) 1 E.one_mem 1 E.one_mem
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simpa using h0⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨(q a).den * m, mul_ne_zero (by exact_mod_cast (q a).den_ne_zero) hm, ?_⟩
    have := hz (m * (q a).num) _ (f a).2 _ (hz (q a).den _ h _ h0)
    have hd : ((q a).den : k) ≠ 0 := Nat.cast_ne_zero.2 (q a).den_ne_zero
    have e : (((q a).den * m : ℤ) : k) * (q a : k) = ((m * (q a).num : ℤ) : k) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    rw [Finset.sum_insert ha, smul_add, ← Int.cast_smul_eq_zsmul k _ (_ • (f a).1), smul_smul, e, Int.cast_smul_eq_zsmul, mul_smul _ m]
    rwa [add_zero] at this

theorem eq_zero (hz : ∀ (c : ℤ), ∀ f ∈ E, ∀ g ∈ E, c • f + g ∈ E) (hq : ∀ f ∈ E, ∃ t : ℚ, LinearMap.trace k V f = t)
    (hn : ∀ f ∈ E, f ≠ 0 → ∃ g ∈ E, LinearMap.trace k V (f * g) ≠ 0) {x : Module.End k V}
    (hx : x ∈ Submodule.span k (E : Set (Module.End k V))) (h : ∀ g ∈ E, LinearMap.trace k V (x * g) = 0) : x = 0 := by
  classical
  obtain ⟨n, c, f, rfl⟩ := Submodule.mem_span_set'.1 hx
  have key (l : k →ₗ[ℚ] ℚ) : ∑ j, (l (c j) : k) • (f j).1 = 0 := by
    obtain ⟨m, hm, hy⟩ := exists_multiple hz Finset.univ (fun j => l (c j)) f
    have hm' : (m : k) ≠ 0 := Int.cast_ne_zero.2 hm
    rw [← Int.cast_smul_eq_zsmul k] at hy
    by_contra ne
    obtain ⟨g, hg, t0⟩ := hn _ hy (smul_ne_zero hm' ne)
    choose t ht using fun j => hq _ (E.mul_mem (f j).2 hg)
    have a := congrArg l (h g hg)
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, ht, smul_eq_mul, map_zero] at a t0
    have b : ∑ j, l (c j) * t j = 0 := by
      rw [← a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (c j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    refine t0 (mul_eq_zero_of_right _ ?_)
    exact_mod_cast b
  let b := Module.Basis.ofVectorSpace ℚ k
  let s := Finset.univ.biUnion fun j => (b.repr (c j)).support
  have hc (j) : c j = ∑ i ∈ s, b i * (b.coord i (c j) : k) := by
    conv_lhs => rw [← b.linearCombination_repr (c j), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (s := s) (Finset.subset_biUnion_of_mem (fun j => (b.repr (c j)).support) (Finset.mem_univ j))
      (fun i (a : ℚ) => a • b i) fun i _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm, Module.Basis.coord_apply]
  calc ∑ j, c j • (f j).1 = ∑ j, ∑ i ∈ s, b i • (b.coord i (c j) : k) • (f j).1 :=
        Finset.sum_congr rfl fun j _ => by
          conv_lhs => rw [hc j, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => by rw [← Finset.smul_sum, key, smul_zero]

omit [CharZero k] in
theorem semisimple [FiniteDimensional k V] (R : Subalgebra k (Module.End k V))
    (h : ∀ x ∈ R, (∀ g ∈ R, LinearMap.trace k V (x * g) = 0) → x = 0) : IsSemisimpleRing R := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => Subtype.ext (h _ x.2 fun g hg => ?_))
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have m : (⟨g, hg⟩ * x) ^ n ∈ Ring.jacobson R ^ n := Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) n
  rw [hn] at m
  have z : IsNilpotent (g * x.1) := ⟨n, congrArg Subtype.val (show ((⟨g, hg⟩ : R) * x) ^ n = 0 from m)⟩
  rw [LinearMap.trace_mul_comm]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent z).eq_zero
end

open MainClauses.AbelianCuspForms Rosati.TraceForm
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  [AddCommGroup W] [Module ℚ_[ℓ] W] {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} {τ : Representation ℚ_[ℓ] (GaloisGroup K) W}
  {A : AbelianVariety K}

theorem exists_compare (S : TateModule A ρ) (S' : TateModule A τ) : ∃ p : V →ₗ[ℚ_[ℓ]] W, ∀ a, S.point a = S'.point (p a) := by
  obtain ⟨T, e, he, -⟩ := (coordinates K ℓ A).2 V ρ S
  obtain ⟨T', e', he', -⟩ := (coordinates K ℓ A).2 W τ S'
  obtain ⟨M, hM, -⟩ := (induced K ℓ A A T T' (𝟙 _) inferInstance).1
  refine ⟨e'.symm.toLinearMap ∘ₗ M.toLin' ∘ₗ e.toLinearMap, fun a => ?_⟩
  rw [← Category.comp_id (S.point a), he, he', ← hM]
  simp

theorem trace_rational [FiniteDimensional ℚ_[ℓ] V] (S : TateModule A ρ) (φ : A.X ⟶ A.X) [IsMonHom φ] (f : Module.End ℚ_[ℓ] V)
    (hf : S.Induces S φ f) : ∃ t : ℚ, LinearMap.trace _ _ f = t := by
  obtain ⟨g, r, -, H⟩ := homology_and_weil_holds.homology K A
  obtain ⟨τ, S', -, hr⟩ := H ℓ
  obtain ⟨p, hp⟩ := exists_compare S S'
  obtain ⟨q, hq⟩ := exists_compare S' S
  have e₁ : f = q ∘ₗ (((r φ).map Int.cast).toLin' ∘ₗ p) := (existsUnique_induces S φ).unique hf fun a => by
    rw [hp, hr φ inferInstance, hq]
    rfl
  have e₂ : p ∘ₗ q = LinearMap.id := (existsUnique_induces S' (𝟙 _)).unique
    (fun a => by rw [Category.comp_id, hq, hp]; rfl) fun a => Category.comp_id _
  refine ⟨(r φ).trace, ?_⟩
  rw [e₁, LinearMap.trace_comp_comm', LinearMap.comp_assoc, e₂, LinearMap.comp_id, Matrix.trace_toLin'_eq]
  simp [Matrix.trace]

end Ring

theorem ring' : StRing := by
  intro K _ _ A ℓ _ n ρ S
  have : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  let E : Submonoid (Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])) :=
    { carrier := ends S
      one_mem' := ⟨𝟙 _, inferInstance, fun a => Category.comp_id _⟩
      mul_mem' := by
        rintro f g ⟨φ, _, hf⟩ ⟨θ, _, hg⟩
        exact ⟨θ ≫ φ, inferInstance, fun a => by rw [← Category.assoc, hg, hf, Module.End.mul_apply]⟩ }
  let p : Multiplicative (Fin n → ℚ_[ℓ]) →* _ := MonoidHom.mk' (fun a => S.point a.toAdd) fun _ _ => S.point_add _ _
  refine Ring.semisimple _ fun x hx h => Ring.eq_zero (E := E) ?_ ?_ ?_ ?_ fun g hg => h g (Algebra.subset_adjoin hg)
  · rintro c f ⟨φ, _, hf⟩ g ⟨θ, _, hg⟩
    have := MainClauses.AbelianCuspForms.EndomorphismRing.isMonHom_zpow φ c
    refine ⟨φ ^ c * θ, MainClauses.AbelianCuspForms.EndomorphismRing.isMonHom_mul _ _, fun a => ?_⟩
    rw [MonObj.comp_mul, GrpObj.comp_zpow, hf, hg, LinearMap.add_apply, S.point_add, LinearMap.smul_apply]
    exact congrArg (· * _) (map_zpow p (.ofAdd (f a)) c).symm
  · rintro f ⟨φ, hφ, hf⟩
    exact @Ring.trace_rational K _ _ _ _ _ _ _ _ (MainClauses.AbelianCuspForms.Bridge.toCol A) _ (MainClauses.AbelianCuspForms.Bridge.tateToCol S) φ hφ f hf
  · rintro f ⟨φ, hφ, hf⟩ h0
    obtain ⟨θ, g, hθ, hg, ne⟩ := Rosati.traceForm K A ℓ n ρ S φ f hφ hf h0
    exact ⟨g, ⟨θ, hθ, hg⟩, ne⟩
  · have e := Algebra.adjoin_eq_span ℚ_[ℓ] (E : Set (Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])))
    rw [Submonoid.closure_eq] at e
    rw [← e]
    exact hx

theorem ring : StInduced → StRing := fun _ => ring'

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
