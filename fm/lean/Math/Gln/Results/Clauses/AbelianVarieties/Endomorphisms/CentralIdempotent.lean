import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.TateModules.HomologyLattice
import Gln.Results.Clauses.AbelianVarieties.TateModules.Centre
import Gln.Results.Clauses.AbelianVarieties.TateModules.FrobeniusTraceField
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.ArtinianAlgebras

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter

namespace CentralIdempotent

theorem exists_int {N : Type} [Field N] [NumberField N] (𝔓 : Place N) (h : (ResidueFieldCard₂ 𝔓).Prime) (x : 𝓞 N) : ∃ n : ℤ, x - n ∈ 𝔓.asIdeal := by
  have : Fact (ResidueFieldCard₂ 𝔓).Prime := ⟨h⟩
  have hc : Nat.card (𝓞 N ⧸ 𝔓.asIdeal) = ResidueFieldCard₂ 𝔓 := by rw [ResidueFieldCard₂, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have := 𝔓.isPrime
  obtain ⟨n, hn⟩ := mem_zmultiples_of_prime_card hc (g := (1 : 𝓞 N ⧸ 𝔓.asIdeal)) (g' := Ideal.Quotient.mk _ x) one_ne_zero
  refine ⟨n, Ideal.Quotient.eq.1 ?_⟩
  rw [← hn, map_intCast]
  simp

theorem order {R N I : Type} [CommRing R] [Module.Finite ℤ R] [Field N] [NumberField N] [Finite I] (hI : St_idempotent) (f : I → (R →+* 𝓞 N))
    (hf : Function.Injective f) (i₀ : I) : ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime → ∀ M : ℕ, ∃ a c : R, a * (1 - a) = (ResidueFieldCard₂ 𝔓 : R) ^ M * c ∧
      f i₀ (1 - a) ∈ 𝔓.asIdeal ∧ ∀ i, i ≠ i₀ → f i a ∈ 𝔓.asIdeal := by
  have h : ∀ i, ∀ᶠ 𝔓 : Place N in cofinite, i ≠ i₀ → ∃ x, f i x - f i₀ x ∉ 𝔓.asIdeal := by
    intro i
    by_cases hi : i = i₀
    · exact .of_forall fun _ h => (h hi).elim
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 (hf.ne hi)
    have h0 : Ideal.span {f i x - f i₀ x} ≠ 0 := fun h => hx (sub_eq_zero.1 (Ideal.span_singleton_eq_bot.1 h))
    refine (Ideal.finite_factors h0).eventually_cofinite_notMem.mono fun 𝔓 h𝔓 _ => ⟨x, fun hm => h𝔓 ?_⟩
    exact Ideal.dvd_span_singleton.2 hm
  filter_upwards [eventually_all.2 h] with 𝔓 h𝔓 hp M
  have := 𝔓.isPrime
  have hmem : ∀ i, (ResidueFieldCard₂ 𝔓 : R) ∈ 𝔓.asIdeal.comap (f i) := fun i => by
    rw [Ideal.mem_comap, map_natCast]
    exact Ideal.absNorm_mem _
  have hmax : ∀ i, (𝔓.asIdeal.comap (f i)).IsMaximal := fun i => IArtinian.isMaximal_of_mem hp _ (hmem i)
  obtain ⟨a, c, h1, h2, h3⟩ := hI R (ResidueFieldCard₂ 𝔓) M _ hp (hmax i₀) (hmem i₀)
  refine ⟨a, c, h1, h2, fun i hi => h3 _ (hmax i) (hmem i) fun e => ?_⟩
  obtain ⟨x, hx⟩ := h𝔓 i hi
  obtain ⟨n, hn⟩ := exists_int 𝔓 hp (f i₀ x)
  have h4 : x - n ∈ 𝔓.asIdeal.comap (f i₀) := by rwa [Ideal.mem_comap, map_sub, map_intCast]
  rw [← e, Ideal.mem_comap, map_sub, map_intCast] at h4
  exact hx (by simpa using 𝔓.asIdeal.sub_mem h4 hn)

theorem subring {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N] (hI : St_idempotent) (R : Subring E) [Module.Finite ℤ R]
    (hR : ∀ φ φ' : E →+* N, (∀ x ∈ R, φ x = φ' x) → φ = φ') (φ₀ : E →+* N) : ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime → ∀ M : ℕ, ∃ a ∈ R, ∃ c ∈ R,
      a * (1 - a) = (ResidueFieldCard₂ 𝔓 : E) ^ M * c ∧ 𝔓.valuation N (φ₀ a - 1) < 1 ∧ 𝔓.valuation N (φ₀ a - 1) ≤ 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ M ∧
      ∀ φ : E →+* N, φ ≠ φ₀ → 𝔓.valuation N (φ a) < 1 := by
  let f : (E →+* N) → (R →+* 𝓞 N) := fun φ => (φ.comp R.subtype).codRestrict (integralClosure ℤ N) fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).map (φ.comp R.subtype).toIntAlgHom
  have hf : ∀ φ x, algebraMap (𝓞 N) N (f φ x) = φ x := fun _ _ => rfl
  have hinj : Function.Injective f := fun φ φ' h => hR φ φ' fun x hx => by rw [← hf φ ⟨x, hx⟩, h, hf]
  filter_upwards [order hI f hinj φ₀] with 𝔓 h hp M
  obtain ⟨a, c, h1, h2, h3⟩ := h hp M
  have e : (a : E) * (1 - a) = (ResidueFieldCard₂ 𝔓 : E) ^ M * c := by exact_mod_cast congrArg Subtype.val h1
  have h4 : 𝔓.valuation N (φ₀ a - 1) < 1 := by
    have := (𝔓.valuation_lt_one_iff_mem (K := N) _).2 h2
    rw [Valuation.map_sub_swap]
    simpa [hf] using this
  refine ⟨a, a.2, c, c.2, e, h4, ?_, fun φ hφ => (𝔓.valuation_lt_one_iff_mem (K := N) _).2 (h3 φ hφ)⟩
  have h5 : 𝔓.valuation N (φ₀ a) = 1 := by
    simpa using (𝔓.valuation N).map_one_add_of_lt h4
  have h6 := congrArg (fun x => 𝔓.valuation N (φ₀ x)) e
  simp only [map_mul, map_pow, map_sub, map_one, map_natCast, h5, _root_.one_mul] at h6
  rw [Valuation.map_sub_swap, h6]
  exact mul_le_of_le_one_right' (𝔓.valuation_le_one (f φ₀ c))

variable {K : Type} [Field K] [NumberField K] (P : Pair K ℂ) (Λ : HomologyLattice P.A)

def image : Subring P.E where
  carrier := Set.range P.toImageField
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_mul Λ a b
    exact ⟨c, Subtype.ext (P.map_mul a b c hc)⟩
  one_mem' := by
    obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_one Λ
    exact ⟨c, Subtype.ext (P.map_one c hc)⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_add Λ a b
    exact ⟨c, Subtype.ext (P.map_add a b c hc)⟩
  zero_mem' := by
    obtain ⟨e, -⟩ := EndomorphismAlgebraCentre.exists_one Λ
    obtain ⟨c, hc⟩ := EndomorphismAlgebraCentre.exists_nsmul Λ e 0
    exact ⟨c, Subtype.ext ((EndomorphismAlgebraCentre.phi_nsmul P Λ e 0 c hc).trans (by simp))⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    let b : P.A.Centre := ⟨a.1⁻¹, HomologyLatticeEndomorphisms.hom_inv a.2.1, fun f hf => by rw [GrpObj.inv_comp, GrpObj.comp_inv, a.2.2 f hf]⟩
    obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_add Λ a b
    have h0 := EndomorphismAlgebraCentre.phi_nsmul P Λ a 0 c (by rw [hc, mul_inv_cancel, EndomorphismAlgebraCentre.R_zero, zero_smul])
    rw [P.map_add a b c hc, Nat.cast_zero, zero_mul] at h0
    exact ⟨b, Subtype.ext (eq_neg_of_add_eq_zero_right h0)⟩

theorem image_finite (z : P.E →+* Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ) (hz : ∀ e, z (P.toImageField e) = (Λ.r e.1).map Int.cast) : Module.Finite ℤ (image P Λ) := by
  have hs : ∀ x : image P Λ, ∃ e, P.toImageField e = x := fun x => x.2
  choose s hs using hs
  have hq : ∀ x, HomologyLatticeEndomorphisms.intMatrixToRat _ (Λ.r (s x).1) = z x := fun x => by rw [← hs, hz]; rfl
  let g : image P Λ →+ Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ := AddMonoidHom.mk' (fun x => Λ.r (s x).1) fun x y =>
    HomologyLatticeEndomorphisms.toQ_injective _ (by rw [map_add, hq, hq, hq, Subring.coe_add, map_add])
  refine Module.Finite.of_injective g.toIntLinearMap fun x y h => Subtype.ext ?_
  rw [← hs, ← hs, Subtype.ext (Λ.inj _ _ (s x).2.1 (s y).2.1 h)]

end CentralIdempotent
open CentralIdempotent

theorem centre_idempotent (h₁ : St_idempotent) (h₂ : St_lattice) (h₃ : St_centre_field) : St_centre_idempotent := by
  intro K _ _ P N _ _ φ₀
  obtain ⟨Λ⟩ := h₂ K P.A
  obtain ⟨hE, z, hz, -⟩ := (h₃ K).1 P Λ
  have := image_finite P Λ z.toRingHom hz
  have hz' : ∀ e : P.A.Centre, EndomorphismAlgebraCentre.R Λ e.1 = z (P.toImageField e) := fun e => (hz e).symm
  filter_upwards [subring h₁ (image P Λ) (fun φ φ' h => FrobeniusTraceField.ext_lam P φ φ' fun e => h _ ⟨e, rfl⟩) φ₀] with 𝔓 h hp M
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, h1, h2, h3, h4⟩ := h hp M
  obtain ⟨b, hb⟩ : 1 - P.toImageField a ∈ image P Λ := sub_mem (one_mem _) ⟨a, rfl⟩
  refine ⟨a, b, c, EndomorphismAlgebraCentre.R_inj Λ (HomologyLatticeEndomorphisms.hom_mul a.2.1 b.2.1) HomologyLatticeEndomorphisms.hom_id ?_,
    EndomorphismAlgebraCentre.R_inj Λ (HomologyLatticeEndomorphisms.hom_comp a.2.1 b.2.1) (HomologyLatticeEndomorphisms.hom_pow c.2.1 _) ?_, h2, h3, h4⟩
  · rw [EndomorphismAlgebraCentre.R_add Λ a.2.1 b.2.1, EndomorphismAlgebraCentre.R_one, hz', hz', ← map_add, hb, add_sub_cancel, map_one]
  · have e : EndomorphismAlgebraCentre.R Λ (c.1 ^ ResidueFieldCard₂ 𝔓 ^ M) = ResidueFieldCard₂ 𝔓 ^ M • EndomorphismAlgebraCentre.R Λ c.1 :=
      (congrArg (HomologyLatticeEndomorphisms.intMatrixToRat _) (HomologyLatticeEndomorphisms.r_pow Λ c.2.1 _)).trans (map_nsmul _ _ _)
    rw [EndomorphismAlgebraCentre.R_comp Λ a.2.1 b.2.1, e, hz', hz', hz', ← map_mul, mul_comm (P.toImageField b), hb, h1, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow]

end MainClauses.AbelianCuspForms
