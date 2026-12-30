import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.GoodReductionLemmas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix
open scoped Classical

section residue
variable {K : Type} [Field K] [NumberField K] (v : Place K)

def toRing : 𝓞 K →+* ringAt v := (algebraMap (𝓞 K) K).codRestrict (ringAt v).toSubring fun x => v.valuation_le_one (K := K) x
def toResidue : 𝓞 K →+* IsLocalRing.ResidueField (ringAt v) := (IsLocalRing.residue _).comp (toRing v)

theorem toResidue_eq_zero (x : 𝓞 K) : toResidue v x = 0 ↔ x ∈ v.asIdeal := by
  rw [toResidue, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← v.valuation_lt_one_iff_mem (K := K)]
  rfl

theorem toResidue_surjective : Function.Surjective (toResidue v) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer (K := K) (x := (x : K)) x.2 1
  refine ⟨a, ?_⟩
  rw [toResidue, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact ha

theorem card_residue : Nat.card (IsLocalRing.ResidueField (ringAt v)) = ResidueFieldCard₂ v := by
  have h : RingHom.ker (toResidue v) = v.asIdeal := Ideal.ext fun x => toResidue_eq_zero v x
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective (toResidue_surjective v)).toEquiv, h]
  rfl

theorem residueFieldCard_pos : 0 < ResidueFieldCard₂ v := Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem finite_residue : Finite (IsLocalRing.ResidueField (ringAt v)) :=
  Nat.finite_of_card_ne_zero (by rw [card_residue]; exact (residueFieldCard_pos v).ne')

theorem cast_zero (ℓ : ℕ) : (ℓ : AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) = 0 ↔ (ℓ : 𝓞 K) ∈ v.asIdeal := by
  rw [← toResidue_eq_zero, map_natCast, ← map_natCast (algebraMap (IsLocalRing.ResidueField (ringAt v)) (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))),
    map_eq_zero]

omit [NumberField K] in
theorem pow_notMem {ℓ : ℕ} (h : (ℓ : 𝓞 K) ∉ v.asIdeal) (m : ℕ) : ((ℓ ^ m : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h' =>
  h (v.isPrime.mem_of_pow_mem m (by rwa [Nat.cast_pow] at h'))
end residue

theorem exists_power (k R : Type) [Field k] [Finite k] [CommRing R] [Algebra k R] : ∃ τ : R →+* R, ∀ x, τ x = x ^ Nat.card k := by
  let _ := Fintype.ofFinite k
  exact ⟨(FiniteField.frobeniusAlgHom k R).toRingHom, fun x => by rw [Nat.card_eq_fintype_card]; rfl⟩

theorem eq_one_of_bounded {ℓ n : ℕ} [Fact ℓ.Prime] (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (h : ∀ x i, ‖(M *ᵥ x - x) i‖ ≤ 1) : M = 1 := by
  have key : ∀ x, M *ᵥ x = x := fun x => by
    funext i
    by_contra hne
    have hc : (M *ᵥ x - x) i ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
    have h1 := h ((a / (M *ᵥ x - x) i) • x) i
    rw [Matrix.mulVec_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc] at h1
    exact absurd ha (not_lt.2 h1)
  exact Matrix.ext_of_mulVec_single fun i => by rw [key, Matrix.one_mulVec]

theorem torsion_surjective {M M' : Type} [Group M] [Group M'] (hc : ∀ a b : M, a * b = b * a) (r : M →* M') (n N : ℕ) (hN : N ≠ 0) (hi : ∀ y, y ^ n = 1 → r y = 1 → y = 1)
    (h : Nat.card {y : M // y ^ n = 1} = N) (h' : Nat.card {y : M' // y ^ n = 1} = N) (z : M') (hz : z ^ n = 1) : ∃ y, y ^ n = 1 ∧ r y = z := by
  have : Finite {y : M' // y ^ n = 1} := Nat.finite_of_card_ne_zero (h' ▸ hN)
  let f : {y : M // y ^ n = 1} → {y : M' // y ^ n = 1} := fun y => ⟨r y.1, by rw [← map_pow, y.2, map_one]⟩
  have hf : Function.Injective f := fun a b e => by
    have e' : r a.1 = r b.1 := congrArg Subtype.val e
    refine Subtype.ext (mul_inv_eq_one.1 (hi _ ?_ ?_))
    · rw [Commute.mul_pow (hc _ _), inv_pow, a.2, b.2, inv_one, _root_.mul_one]
    · rw [map_mul, map_inv, e', mul_inv_cancel]
  obtain ⟨y, hy⟩ := (hf.bijective_of_nat_card_le (by rw [h, h'])).2 ⟨z, hz⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

theorem isMonHom_mul {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] {X Y : C} [GrpObj X] [GrpObj Y] [IsCommMonObj Y] (φ ψ : X ⟶ Y)
    [IsMonHom φ] [IsMonHom ψ] : IsMonHom (φ * ψ) :=
  isMonHom_of_mul _ fun T x y => by
    simp only [MonObj.comp_mul, MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _

theorem exists_up {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y] {pr : Y.left ⟶ X.left}
    (h : IsBaseChange f X Y pr) : ∃ u : (X ⟶ X) → (Y ⟶ Y), (∀ φ, (u φ).left ≫ pr = pr ≫ φ.left) ∧ (∀ φ, IsMonHom φ → IsMonHom (u φ)) ∧
      (∀ φ ψ, u (φ * ψ) = u φ * u ψ) ∧ (∀ φ ψ, u (φ ≫ ψ) = u φ ≫ u ψ) ∧ u (𝟙 X) = 𝟙 Y := by
  obtain ⟨-, h1, h2⟩ := base_hom R S f X X Y Y pr pr h h
  choose u hu _ using h1
  refine ⟨u, hu, fun φ => (h2 φ _ (hu φ)).1, fun φ ψ => h.hom_ext ?_, fun φ ψ => h.hom_ext ?_, h.hom_ext ?_⟩
  · rw [hu, (h2 φ _ (hu φ)).2.2 ψ _ (hu ψ)]
  · rw [hu, Over.comp_left, Over.comp_left, Category.assoc, hu, ← Category.assoc, ← Category.assoc, hu]
  · rw [hu, Over.id_left, Over.id_left, Category.comp_id, Category.id_comp]

end MainClauses.AbelianCuspForms.GoodReductionLemmas
