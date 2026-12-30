import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.ScalarMatrices
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChevalleyCongruenceTheorem

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.Main.Top (s_Ra_adelesLocallyCompact converseParameterLists_xt_holds)

theorem split {A Γ : Type} [CommGroup A] [Group Γ] (z : A →* Γ) {φ : Γ → ℂ} (φ0 : φ ≠ 0) (H : Subgroup A) [H.FiniteIndex]
    (h : ∀ a ∈ H, ∃ c : Circle, ∀ g, φ (z a * g) = c * φ g) : ∃ (r : ℕ) (ψ : Fin r → Γ → ℂ) (η : Fin r → A →* ℂ), φ = ∑ i, ψ i ∧ ∀ i,
      ψ i ∈ Submodule.span ℂ (Set.range fun a g => φ (z a * g)) ∧ (∀ a, ‖η i a‖ = 1) ∧ (∀ a g, ψ i (z a * g) = η i a * ψ i g) ∧ ∀ a ∈ H, ∀ g, φ (z a * g) = η i a * φ g := by
  choose c hc using h
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 φ0
  let f : H →* Circle := .mk' (fun a => c a.1 a.2) fun a b => Circle.ext (mul_right_cancel₀ hg (by
    rw [← hc, Circle.coe_mul, mul_assoc, ← hc, ← hc, Subgroup.coe_mul, map_mul, mul_assoc]))
  obtain ⟨e, he, -⟩ := converseParameterLists_xt_holds A H ⊥ f fun x hx => by rw [show x = 1 from Subtype.ext hx, map_one]
  have hH (a : H) (g) : φ (z a * g) = e a * φ g := by
    rw [he]
    exact hc _ _ _
  have := Fintype.ofFinite (A ⧸ H)
  let Φ (q : A ⧸ H) (g : Γ) : ℂ := (e q.out : ℂ)⁻¹ * φ (z q.out * g)
  have key (a : A) (g) : Φ a g = (e a : ℂ)⁻¹ * φ (z a * g) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H a
    simp only [Φ]
    rw [hk, mul_comm a, map_mul z, mul_assoc, hH, map_mul, Circle.coe_mul]
    field_simp [(e k).coe_ne_zero]
  have move (q : A ⧸ H) (a : A) (g) : Φ q (z a * g) = e a * Φ (q * a) g := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, key, key, map_mul, map_mul, mul_assoc, Circle.coe_mul]
    field_simp [(e a).coe_ne_zero]
  let ψ (ξ : AddChar (Additive (A ⧸ H)) ℂ) : Γ → ℂ := ∑ q, ((Fintype.card (A ⧸ H) : ℂ)⁻¹ * ξ (.ofMul q)) • Φ q
  let η (ξ : AddChar (Additive (A ⧸ H)) ℂ) : A →* ℂ := ⟨⟨fun a => e a * ξ (-.ofMul (a : A ⧸ H)), by simp⟩, fun a b => by
    simp only [map_mul, Circle.coe_mul, QuotientGroup.mk_mul, ofMul_mul, neg_add, AddChar.map_add_eq_mul]
    ring⟩
  let E := (Fintype.equivFin (AddChar (Additive (A ⧸ H)) ℂ)).symm
  refine ⟨_, ψ ∘ E, η ∘ E, ?_, fun i => ⟨?_, fun a => ?_, fun a g => ?_, fun a ha g => ?_⟩⟩
  · rw [show ∑ i, (ψ ∘ E) i = ∑ ξ, ψ ξ from E.sum_comp ψ, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    rw [Finset.sum_eq_single 1 (fun q _ hq => by simp [hq]) (by simp)]
    funext g
    have := key 1 g
    simp only [QuotientGroup.mk_one] at this
    simp [this]
  · exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ (e q.out : ℂ)⁻¹ (Submodule.subset_span ⟨q.out, rfl⟩))
  · show ‖(e a : ℂ) * E i _‖ = 1
    rw [norm_mul, Circle.norm_coe, AddChar.norm_apply, one_mul]
  · show ψ (E i) _ = e a * E i _ * ψ (E i) g
    simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, move]
    rw [← Equiv.sum_comp (Equiv.mulRight (a : A ⧸ H)) fun q => (Fintype.card (A ⧸ H) : ℂ)⁻¹ * E i (.ofMul q) * Φ q g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Equiv.coe_mulRight, show E i (.ofMul q) = E i (-.ofMul (a : A ⧸ H)) * E i (.ofMul (q * a)) by rw [← AddChar.map_add_eq_mul, ofMul_mul, neg_add_cancel_comm_assoc]]
    ring
  · show _ = e a * E i _ * φ g
    rw [(QuotientGroup.eq_one_iff a).2 ha, ofMul_one, neg_zero, AddChar.map_zero_eq_one, mul_one]
    exact hH ⟨a, ha⟩ g

variable {F : Type} [Field F] [NumberField F]

theorem root_eq_one {ζ : 𝓞 F} {M : ℕ} (hM : 0 < M) (h : ζ ^ M = 1) (d : ((2 * M : ℕ) : 𝓞 F) ∣ ζ - 1) : ζ = 1 := by
  by_contra ne
  have s : ∑ i ∈ Finset.range M, ζ ^ i = 0 := (mul_eq_zero.1 ((geom_sum_mul ζ M).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 ne)
  have : ((2 * M : ℕ) : 𝓞 F) ∣ ∑ i ∈ Finset.range M, (ζ ^ i - 1) := Finset.dvd_sum fun i _ => d.trans (sub_one_dvd_pow_sub_one ζ i)
  rw [Finset.sum_sub_distrib, s, zero_sub, dvd_neg, Finset.sum_const, Finset.card_range, nsmul_one, Nat.cast_mul] at this
  have u : IsUnit (algebraMap ℤ (𝓞 F) 2) := isUnit_of_dvd_one (by
    rw [← mul_dvd_mul_iff_right (c := (M : 𝓞 F)) (Nat.cast_ne_zero.2 hM.ne'), one_mul]
    simpa using this)
  exact absurd ((isUnit_map_iff _ _).1 u) (by decide)

theorem units {n N : ℕ} (hn : 0 < n) (hN : N ≠ 0) (ω : (𝓞 F)ˣ →* Circle) (hω : ∀ u, IsOfFinOrder (ω u)) :
    ∃ M ≠ 0, N ∣ M ∧ ∀ d : (𝓞 F)ˣ, (M : 𝓞 F) ∣ d.val - 1 → ∃ u : (𝓞 F)ˣ, u ^ n = d ∧ (N : 𝓞 F) ∣ u.val - 1 ∧ ω u = 1 := by
  have := s_Ra_adelesLocallyCompact F
  obtain ⟨M, M0, hM⟩ := GeneralLinearForms.Pairs.s_chevalley F
  obtain ⟨p, p0, pp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
  have : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have : Finite ω.range := CommGroup.finite_of_fg_isMulTorsion _ fun ⟨_, u, rfl⟩ => (ω.range.subtype_injective.isOfFinOrder_iff).1 (hω u)
  obtain ⟨L, L0, hL⟩ := exists_exponent (F := F) (mul_ne_zero hN (mul_ne_zero two_ne_zero M0.ne'))
  have C0 : 0 < Nat.card ω.range := Nat.card_pos
  obtain ⟨T, -, hT⟩ := hM ⟨p, pp, p0⟩ (Nat.card ω.range * L * n * M) (by positivity)
  refine ⟨N * (2 * M) * ∏ v ∈ T, Ideal.absNorm v.asIdeal, mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.2 fun v _ => Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot),
    (dvd_mul_right _ _).mul_right _, fun d hd => ?_⟩
  obtain ⟨x, hx⟩ := hT (algebraMap (𝓞 F) F d) ⟨by simp, fun v _ => (v.valuation_eq_one_iff_notMem).2 fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h d.isUnit)⟩ fun v hv => by
    rw [← map_one (algebraMap (𝓞 F) F), ← map_sub]
    exact (v.valuation_lt_one_iff_mem _).2 (Ideal.mem_of_dvd _ ((Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem _ hv).mul_left _)).trans hd) (Ideal.absNorm_mem _))
  obtain ⟨x, rfl⟩ : ∃ o : 𝓞 F, algebraMap (𝓞 F) F o = x := ⟨⟨x, IsIntegral.of_pow (n := Nat.card ω.range * L * n * M) (by positivity) (by rw [hx]; exact d.val.isIntegral_coe.pow M)⟩, rfl⟩
  have hx' : x ^ (Nat.card ω.range * L * n * M) = d.val ^ M := RingOfIntegers.coe_injective (by simpa using hx)
  lift x to (𝓞 F)ˣ using (isUnit_pow_iff (n := Nat.card ω.range * L * n * M) (by positivity)).1 (by rw [hx']; exact d.isUnit.pow M)
  have hu := hL (x ^ Nat.card ω.range)
  refine ⟨(x ^ Nat.card ω.range) ^ L, ?_, (Nat.cast_dvd_cast (dvd_mul_right _ _)).trans hu, ?_⟩
  · refine mul_inv_eq_one.1 (Units.ext (root_eq_one M0 ?_ ?_))
    · rw [← Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, show x ^ _ = d ^ M from Units.ext hx', ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    · rw [Units.val_mul, ← d.mul_inv, ← sub_mul, ← sub_sub_sub_cancel_right _ _ 1]
      exact Dvd.dvd.mul_right (dvd_sub (((Nat.cast_dvd_cast (dvd_mul_left _ _)).trans hu).trans (sub_one_dvd_pow_sub_one _ n))
        ((Nat.cast_dvd_cast ((dvd_mul_left _ _).mul_right _)).trans hd)) _
  · rw [map_pow, map_pow, show ω x ^ _ = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨ω x, x, rfl⟩ : ω.range))), one_pow]

end MainClauses.ArithmeticGeometry.Congruence.Slicing
