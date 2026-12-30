import Gln.Results.AllFields.NonSemisimple.IwahoriFixedVectors
import Gln.Results.AllFields.Rationality.Main

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter

namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.Model (Geometric Isobaric Matching)
open ReciprocityAllWeights.GaloisConjugates (mem_of_fixed extension fixes_adjoin map_eq_self_iff)
open AutomorphicRepresentationsGL (plE)

namespace Rational

section
variable {x : LF} {n : ℕ} {U : LocalCorrespondence.WD x n} {γ : ℂ ≃+* ℂ}

theorem roots_map (γ : ℂ ≃+* ℂ) (p : Polynomial ℂ) : (p.map γ.toRingHom).roots = p.roots.map γ := (IsAlgClosed.splits p).roots_map _

theorem roots_fixed (h : ∀ w, γ (U.tr w) = U.tr w) (w) : (U.ρ w).charpoly.roots = (U.ρ w).charpoly.roots.map γ := by
  rw [← roots_map, ← charpoly_map]
  exact roots_congr (b := (γ.toRingHom.mapMatrix (m := Fin n)).toMonoidHom.comp U.ρ) (fun g => (h g).symm.trans (AddMonoidHom.map_trace γ _)) w

theorem tr_of_fixed : IsFixedBy γ U → ∀ w, γ (U.tr w) = U.tr w := fun ⟨X, _, h⟩ w => by
  rw [LocalCorrespondence.WD.tr, AddMonoidHom.map_trace, (Units.eq_inv_mul_iff_mul_eq X).2 (h w).symm, trace_mul_comm, Units.mul_inv_cancel_right]

theorem fixed_of_iso {E : Type} [Field E] {i : E ≃+* ℂ} {V : WeilDeligne x E n} : V.IsoAfter i.toRingHom 1 U → V.IsoAfter (i.trans γ).toRingHom 1 U → IsFixedBy γ U :=
  fun ⟨X, a, b⟩ ⟨Y, c, d⟩ => by
  let Z := GeneralLinearGroup.map γ.toRingHom X
  have key {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) E} (p : A * X.val = X.val * B.map i.toRingHom) (q : A * Y.val = Y.val * B.map (i.trans γ).toRingHom) :
      A * (Y * Z⁻¹).val = (Y * Z⁻¹).val * A.map γ := by
    have p : A.map γ * Z.val = Z.val * B.map (i.trans γ).toRingHom := Matrix.map_mul.symm.trans ((congrArg (·.map γ) p).trans Matrix.map_mul)
    rw [Units.val_mul, ← mul_assoc, q, (Units.eq_inv_mul_iff_mul_eq Z).2 p.symm, mul_assoc, mul_assoc, Units.mul_inv_cancel_right, mul_assoc]
  exact ⟨Y * Z⁻¹, key a c, fun w => key (by simpa using b w) (by simpa using d w)⟩
end

theorem heckeField {k : CharactersWithLocalConditions.Fld} [NumberField k] {A : AutomorphicTensorProduct.Isob k} (h : IsLAlgebraic A) :
    FiniteDimensional ℚ (RationalityOfParameters.heckeField A) ∧ (IsTotallyReal (RationalityOfParameters.heckeField A) ∨ IsCMField (RationalityOfParameters.heckeField A)) := by
  by_cases z : A = 0
  · have e : RationalityOfParameters.heckeField A = ⊥ := le_bot_iff.1 fun a m => mem_of_fixed extension ⊥ fun γ _ => fixes_adjoin γ (by
      rintro _ ⟨v, j, -, rfl⟩
      exact (map_eq_self_iff γ _).1 (by rw [z]; rfl) j) a m
    rw [e]
    exact ⟨inferInstance, .inl inferInstance⟩
  obtain ⟨B, rfl, -⟩ := (RationalityOfParameters.result.2.1 k A z).1.onto
  obtain ⟨c, s⟩ := RationalityOfParameters.result.2.1 k B (mt Multiset.map_eq_zero.2 z)
  exact ⟨(s (c.algebraic.1.2 h)).finite, (s (c.algebraic.1.2 h)).realOrCM⟩

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {ψ : Fam F r} {γ : ℂ ≃+* ℂ}

theorem fixes_iff {S} : (∀ a ∈ traceField ψ S, γ a = a) ↔ ∀ v ∉ S, ∀ w, γ ((ψ.fin v).tr w) = (ψ.fin v).tr w :=
  ⟨fun h v m w => h _ (IntermediateField.subset_adjoin _ _ ⟨v, m, w, rfl⟩), fun h => fixes_adjoin γ fun _ ⟨v, m, w, e⟩ => e ▸ h v m w⟩

theorem matching_trans (h : ∀ᶠ v in cofinite, ∀ Φ, deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = ((ψ.fin v).ρ Φ).charpoly.roots.map γ) :
    Matching ι ρ ψ → Matching (ι.trans γ) ρ ψ := fun ⟨b, f, e⟩ => by
  refine ⟨b, f, ?_⟩
  filter_upwards [h, f, e] with v h f e P m o g d
  obtain ⟨Φ, z⟩ := (Place.result.1 F).1 v
  rw [RingEquiv.toRingHom_trans, ← Polynomial.map_map, roots_map, e P m o g d, ← f.2 Φ z, ← h Φ z]

theorem satake {k : CharactersWithLocalConditions.Fld} [NumberField k] {σ : k ≃+* F} {A} (h : Model.Has σ ψ A) {v} (s : AutomorphicTensorProduct.SphI A (plE σ v)) :
    ∀ Φ, deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = AutomorphicTensorProduct.satI A (plE σ v) :=
  ((TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (h.1 v) _).2 ⟨(RationalityOfParameters.GhChoices.sph_iff A _).1 s, RationalityOfParameters.IsobaricRationality.sat_recF s⟩).2

end Rational
open Rational

theorem st_rational (models : St_models) : St_rational := fun a ε rec L F _ _ ℓ r _ ι ρ ψ geo iso mat same => by
  have C := (Place.result.2 a ε rec L F).1 ℓ r
  have R := modelsAdic.2 a ε rec L F ℓ r ι
  obtain ⟨⟨ψ₀, iso₀, alg, one⟩, -⟩ := Field.geometric F Field.inputs Field.st_galois L ℓ r ι ρ geo
  obtain ⟨ρ', geo', ss, mat'⟩ := R.galois ψ₀ iso₀ alg
  replace mat' := (R.form_unique ρ' ψ₀ ψ iso₀ iso mat').2 ((one ψ iso).1 mat)
  replace alg := (R.cuspidal ρ' ψ geo' ss iso mat').1
  have down {γ} (m : Matching (ι.trans γ) ρ ψ) : ∀ a ∈ traceField ψ ∅, γ a = a := fixes_iff.2 fun v _ w => by
    obtain ⟨⟨V, h⟩, t⟩ := (C ι ρ ψ geo iso mat).character v
    exact (congrArg γ (t V h w)).symm.trans (((C _ ρ ψ geo iso m).character v).2 V h w)
  have up {γ S ρ} (f : Set.Finite S) (h : ∀ a ∈ traceField ψ S, γ a = a) : Matching ι ρ ψ → Matching (ι.trans γ) ρ ψ :=
    matching_trans (f.eventually_cofinite_notMem.mono fun v m Φ _ => roots_fixed (fixes_iff.1 h v m) Φ)
  have sub {E E' : IntermediateField ℚ ℂ} (le : E ≤ E') (_ : FiniteDimensional ℚ E') : FiniteDimensional ℚ E :=
    .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have hecke (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) (A) (h : Model.Has σ ψ A) : traceField ψ ∅ = RationalityOfParameters.heckeField A := by
    have fin := (heckeField ((Model.algebraic_iff transfers_holds.2.1 h).1 alg)).1
    have le : traceField ψ ∅ ≤ RationalityOfParameters.heckeField A := fun z m => mem_of_fixed extension _ fun γ fix => down (matching_trans
      (((Model.eventually_equiv (plE σ) _).2 (RationalityOfParameters.GhChoices.sph_ae A)).mono fun v s Φ d => by
        rw [satake h s Φ d]
        exact (map_eq_self_iff γ _).2 fun j => fix _ (IntermediateField.subset_adjoin _ _ ⟨_, j, s, rfl⟩)) mat) z m
    have := sub le fin
    refine le.antisymm fun z m => mem_of_fixed extension _ fun γ fix => fixes_adjoin γ ?_ z m
    rintro _ ⟨v, j, s, rfl⟩
    obtain ⟨v, rfl⟩ := (plE σ).surjective v
    obtain ⟨Φ, d⟩ := (Place.result.1 F).1 v
    exact (map_eq_self_iff γ _).1 (satake h s Φ d ▸ roots_fixed (fixes_iff.1 fix v id) Φ) j
  have fin : FiniteDimensional ℚ (traceField ψ ∅) ∧ (IsTotallyReal (traceField ψ ∅) ∨ IsCMField (traceField ψ ∅)) := by
    obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
    obtain ⟨A, h⟩ := ((Field.forms Field.inputs L σ).isobaric r ψ).2.1.1 iso
    rw [hecke k σ A h]
    exact heckeField ((Model.algebraic_iff transfers_holds.2.1 h).1 alg)
  refine ⟨fin, fun S f => ?_, hecke, fun γ => ?_, fun P φ p m => ?_⟩
  · have le : traceField ψ S ≤ traceField ψ ∅ := IntermediateField.adjoin.mono _ _ _ fun _ ⟨v, _, h⟩ => ⟨v, id, h⟩
    have := sub le fin.1
    exact le.antisymm fun z m => mem_of_fixed extension _ fun γ fix => down (up f fix mat) z m
  · tfae_have 1 → 2 := fun h v => by
      obtain ⟨V, w⟩ := ((C ι ρ' ψ geo' iso mat').character v).1
      exact fixed_of_iso ((C ι ρ' ψ geo' iso mat').semisimple ss v V w) ((C _ ρ' ψ geo' iso (up Set.finite_empty h mat')).semisimple ss v V w)
    tfae_have 2 → 3 := fun h => up Set.finite_empty (fixes_iff.2 fun v _ => tr_of_fixed (h v)) mat
    tfae_have 3 → 1 := down
    tfae_finish
  · have M (v) := (models _ r (φ.fin v) (traceField ψ ∅)).2 fin.1 fun w => IntermediateField.subset_adjoin _ _ ⟨v, id, w, congrFun (same P φ p m v) w⟩
    choose K finK mod using fun v => (M v).1
    have : Finite {v // ¬ (φ.fin v).Unr} := (eventually_cofinite.1 (unr_ae L p)).to_subtype
    have := fin.1
    refine ⟨⟨traceField ψ ∅ ⊔ ⨆ v : {v // ¬ (φ.fin v).Unr}, K v, inferInstance, fun v => ?_⟩, fun v => (M v).2⟩
    by_cases u : (φ.fin v).Unr
    · exact (models _ r _ _).1 _ le_sup_left ((M v).2 u)
    · exact (models _ r _ _).1 _ (le_sup_of_le_right (le_iSup (fun v : {v // ¬ (φ.fin v).Unr} => K v) ⟨v, u⟩)) (mod v)

end SectionsAndComplements.Close.Gs
