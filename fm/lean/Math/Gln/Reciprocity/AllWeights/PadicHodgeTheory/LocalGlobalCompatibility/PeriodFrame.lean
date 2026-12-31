import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Existence
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Twists

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

open PeriodRingTheory Topology FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Local.Parameters

variable (F) in
theorem range_inclusion : (inclusion CharactersWithLocalConditions.Qb F).range = CharactersWithLocalConditions.Gal F :=
  Subgroup.ext fun g => ⟨fun ⟨h, e⟩ => e ▸ h.commutes, fun h => mem_range_inclusion h⟩

variable (R) in
theorem matrixOf_apply (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf R (inclusion CharactersWithLocalConditions.Qb F g) = (R g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

variable (R) in
theorem isExtended_matrixOf : Above.IsExtended (CharactersWithLocalConditions.Gal F) (matrixOf R) := by
  rw [← range_inclusion]
  refine ⟨fun _ no => Function.extend_apply' _ _ _ no, (matrixOf_apply R 1).trans (by simp), ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, matrixOf_apply, matrixOf_apply, matrixOf_apply, map_mul, Units.val_mul]

variable (F e) in
theorem eventually_mem : ∀ᶠ g in 𝓝 1, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F :=
  (F.fixingSubgroup_isOpen.preimage (continuous_restrict e)).mem_nhds ((CharactersWithLocalConditions.Gal F).comap (Periods.restrict e)).one_mem

set_option synthInstance.maxHeartbeats 200000 in
theorem nonempty_frame (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) :
    Nonempty (Frame fun g => matrixOf R (Periods.restrict e g)) := by
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F) := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal F)
  have hM := isExtended_matrixOf R
  have a : AtEll.IsAdmissible hM.induced := fun y z => Above.entry_mem (f := (matrixOf R · y.2 z.2)) cont dR
    (fun g => congrFun₂ (matrixOf_apply R g) _ _) (fun g no => congrFun₂ (hM.zero g (range_inclusion F ▸ no)) _ _) y.1.out⁻¹ z.1.out
  obtain ⟨A⟩ := a.nonempty_frame e
  refine ⟨⟨A.ι, up (Above.onto (CharactersWithLocalConditions.Gal F) (matrixOf R) 1) * A.U, A.V * up (Above.into (CharactersWithLocalConditions.Gal F) (matrixOf R) 1), ?_,
    (A.left.and (eventually_mem F e)).mono fun g h => h.1.mul_left (hM.onto_mul_induced h.2),
    (A.right.and (eventually_mem F e)).mono fun g h => ?_⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.U, A.mul_eq, Matrix.one_mul, ← up_mul, hM.onto_mul_into 1, up_one]
  · have into := hM.induced_mul_into (x := 1) (g := Periods.restrict e g)
    rw [inv_one, one_mul, mul_one] at into
    rw [FixesRows, map_mul_alg, map_up, h.1, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, ← up_mul]
    exact congrArg (A.V * up ·) (into h.2)

theorem exists_lift {x : WeilDeligneTheory.Pt} (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) : ∃ lift : x.W →* GalK ℚ_[ℓ],
    (∀ φ, Periods.restrict e (lift φ) = φ) ∧ ∀ {j} {φ : x.W}, (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) → IsWeil j (lift φ) := by
  have := x.max
  obtain ⟨I, -, mem, iff⟩ := exists_ideal e
  let 𝔓 : PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, (mem_iff _).2 ((iff _).1 mem)⟩
  let E : Embedding ℓ 𝔓 := ⟨e, rfl, mem_iff⟩
  have le : x.W ≤ 𝔓.group := fun _ m => (WeilDeligneTheory.weilGroup_le_loc m).1
  exact ⟨E.lift.toMonoidHom.comp (Subgroup.inclusion le), fun _ => E.restrict_lift _, fun h => E.isWeil h⟩

theorem fixed_of_mem {n : Type} [Fintype n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {H : Subgroup (GalK ℚ_[ℓ])} {ι d}
    (mem : d ∈ weilDeligne ρ H ι) {g} (hg : g ∈ H) : weilAction ρ 0 g d = d :=
  (Submodule.span_le (p := LinearMap.eqLocus (weilAction ρ 0 g) .id)).2 (fun _ k => k.1 g hg) mem

theorem fixes_iff {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {g d} :
    weilAction ρ 0 g d = d ↔ Fixes ρ g (replicateCol Unit d) := by
  rw [Fixes, ← weil_zero, ← Summand.col_action, replicateCol_inj]

section

variable {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} (A : Frame ρ) {d : n → PeriodRing ℓ}
  (near : ∀ᶠ g in 𝓝 1, weilAction ρ 0 g d = d)
include near

theorem weilAction_eq_mulVec {j g} (w : IsWeil j g) : weilAction ρ j g d = (up (ρ g) * A.theta j g) *ᵥ d :=
  replicateCol_injective (ι := Unit) (by
    rw [Summand.col_action, replicateCol_mulVec, Matrix.mul_assoc, A.theta_mul w (near.mono fun _ => fixes_iff.1)])

theorem monodromy_eq_mulVec : monodromy ℓ n d = (A.U.map (der ℓ) * A.V) *ᵥ d := by
  have zero (a) : der ℓ ((A.V *ᵥ d) a) = 0 := der_constant (A.mul_mem (near.mono fun _ => fixes_iff.1) a ())
  have eq : d = A.U *ᵥ (A.V *ᵥ d) := by rw [mulVec_mulVec, A.mul_eq, one_mulVec]
  rw [← mulVec_mulVec]
  generalize A.V *ᵥ d = c at zero eq
  funext a
  change der ℓ (d a) = ∑ i, der ℓ (A.U a i) * c i
  rw [congrFun eq a]
  change der ℓ (∑ i, A.U a i * c i) = _
  simp only [map_sum, der_mul, zero, mul_zero, add_zero]

end

end ReciprocityAllWeights.LocalGlobalCompatibility
