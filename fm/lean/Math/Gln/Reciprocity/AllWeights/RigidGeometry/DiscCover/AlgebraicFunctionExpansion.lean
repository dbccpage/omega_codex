import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.IntegralClosure
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.MeromorphicLemmas

noncomputable section

open DeRhamLocal IntermediateField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "𝕂" => PadicAlgCl p

namespace Expand

def cst : 𝕂 →+* Tate p := (algebraMap ℂ_[p] (Tate p)).comp (algebraMap 𝕂 ℂ_[p])

theorem cst_apply (c : 𝕂) : cst c = algebraMap ℂ_[p] (Tate p) (algebraMap 𝕂 ℂ_[p] c) := rfl

theorem norm_cst (c : 𝕂) : ‖cst c‖ = ‖c‖ := by
  rw [cst_apply, norm_algebraMap']
  exact PadicComplex.norm_extends p c

def term (b : Tate p) (f : PowerSeries 𝕂) (n : ℕ) : Tate p := cst (PowerSeries.coeff n f) * b ^ n

theorem summable_norm {b : Tate p} (hb : ‖b‖ < 1) (f : Bounded p) : Summable fun n => ‖term b f.1 n‖ := by
  obtain ⟨c, hc⟩ := (show IsBounded f.1 from f.2).2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left c)
  rw [term, norm_mul, norm_pow, norm_cst]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg b) n)

theorem tsum_C (b : Tate p) (c : 𝕂) : ∑' n, term b (PowerSeries.C c) n = cst c := by
  rw [tsum_eq_single 0 fun n hn => by rw [term, PowerSeries.coeff_C, if_neg hn, map_zero, zero_mul]]
  rw [term, PowerSeries.coeff_zero_C, pow_zero, mul_one]

theorem tsum_X (b : Tate p) : ∑' n, term b PowerSeries.X n = b := by
  rw [tsum_eq_single 1 fun n hn => by rw [term, PowerSeries.coeff_X, if_neg hn, map_zero, zero_mul]]
  rw [term, PowerSeries.coeff_one_X, map_one, pow_one, one_mul]

def value {b : Tate p} (hb : ‖b‖ < 1) : Bounded p →+* Tate p where
  toFun f := ∑' n, term b f.1 n
  map_one' := by
    have h := tsum_C b 1
    rwa [map_one, map_one] at h
  map_zero' := by
    have h := tsum_C b 0
    rwa [map_zero, map_zero] at h
  map_add' f g := by
    rw [← (summable_norm hb f).of_norm.tsum_add (summable_norm hb g).of_norm]
    refine tsum_congr fun n => ?_
    rw [term, term, term, Subalgebra.coe_add, map_add, map_add, add_mul]
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm hb f) (summable_norm hb g)]
    refine tsum_congr fun n => ?_
    rw [term, Subalgebra.coe_mul, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl mem => ?_
    rw [term, term, map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 mem, pow_add]
    ring

theorem map_value {B : Type} [NormedCommRing B] (F : Tate p →+* B) (le : ∀ f, ‖F f‖ ≤ ‖f‖) {b : Tate p} (hb : ‖b‖ < 1)
    (f : Bounded p) : F (value hb f) = ∑' n, F (term b f.1 n) := by
  have cont : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 fun g => by rw [one_mul]; exact le g
  exact ((summable_norm hb f).of_norm.hasSum.map F cont).tsum_eq.symm

theorem norm_gen : ‖(p : Tate p) * (Tate.T p - 1)‖ < 1 := by
  have h := Tate.norm_T_sub (p := p) (c := 1) norm_one.le
  rw [map_one] at h
  rw [norm_mul, h, mul_one, ← map_natCast (cst (p := p)) p, norm_cst, ← map_natCast (algebraMap ℚ_[p] 𝕂) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω]

open Polynomial in
theorem exists_equation {τ : Ω} (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω] (x : Ω) :
    ∃ Q : k[X][X], (∀ a : k, Q.map (evalRingHom a) ≠ 0) ∧ Q.eval₂ (aeval (R := k) τ).toRingHom x = 0 := by
  classical
  letI : Algebra k[X] Ω := (aeval τ).toRingHom.toAlgebra
  obtain ⟨Q, hQ, hQ'⟩ := (Taylor.structure_poly out).2 x
  have ne : Q ≠ 0 := by
    rintro rfl
    exact hQ' (by rw [map_zero, map_zero])
  replace hQ : Q.eval₂ (aeval (R := k) τ).toRingHom x = 0 := hQ
  refine ⟨Q.primPart, fun a z => ?_, ?_⟩
  · refine not_isUnit_X_sub_C a (Q.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun i => dvd_iff_isRoot.2 ?_))
    have h := congrArg (coeff · i) z
    simpa using h
  · rw [Q.eq_C_content_mul_primPart, eval₂_mul, eval₂_C, mul_eq_zero] at hQ
    refine hQ.resolve_left fun z => ne (content_eq_zero_iff.1 ?_)
    exact transcendental_iff_injective.1 (Taylor.transcendental out) (z.trans (map_zero _).symm)

theorem exists_rat (τ₀ : ℚ_[p]) (m : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (q : ℚ) (c : ℚ_[p]), ‖c - 1‖ ≤ δ ∧ ‖c‖ ≤ 1 ∧ τ₀ + (p : ℚ_[p]) ^ m * (p * (c - 1)) = q := by
  have ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have ne : (p : ℚ_[p]) ^ (m + 1) ≠ 0 := pow_ne_zero _ ne0
  obtain ⟨q, hq⟩ := Padic.rat_dense p τ₀ (mul_pos (lt_min pos one_pos) (norm_pos_iff.2 ne))
  have le : ‖((q : ℚ_[p]) - τ₀) / (p : ℚ_[p]) ^ (m + 1)‖ ≤ min δ 1 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ne), norm_sub_rev]
    exact hq.le
  refine ⟨q, (q - τ₀) / (p : ℚ_[p]) ^ (m + 1) + 1, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact le.trans (min_le_left _ _)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le.trans (min_le_right _ _)) norm_one.le)
  · rw [add_sub_cancel_right, ← mul_assoc, ← pow_succ, mul_div_cancel₀ _ ne, add_sub_cancel]

open Polynomial in
theorem exists_extension {τ : Ω} (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω] {A : Subalgebra k Ω}
    (mem : τ ∈ A) {M : Type} [Field M] [IsAlgClosed M] (e : A →+* M) (inj : Function.Injective e) :
    ∃ j : Ω →+* M, ∀ z : A, j z.1 = e z := by
  letI : Algebra A M := e.toAlgebra
  haveI : FaithfulSMul A M := (faithfulSMul_iff_algebraMap_injective A M).2 inj
  have comp : (algebraMap A Ω).comp (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom = (aeval (R := k) τ).toRingHom :=
    RingHom.ext fun r => (aeval_algebraMap_apply Ω (⟨τ, mem⟩ : A) r).symm
  have inj' : Function.Injective (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom := fun r s h =>
    transcendental_iff_injective.1 (Taylor.transcendental out)
      ((RingHom.congr_fun comp r).symm.trans ((congrArg (algebraMap A Ω) h).trans (RingHom.congr_fun comp s)))
  haveI : Algebra.IsAlgebraic A Ω := ⟨fun x => by
    obtain ⟨Q, ne, root⟩ := exists_equation out x
    refine ⟨Q.map (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom, (Polynomial.map_ne_zero_iff inj').2 ?_, ?_⟩
    · rintro rfl
      exact ne 0 (Polynomial.map_zero _)
    · rw [aeval_def, eval₂_map, comp, root]⟩
  exact ⟨(IsAlgClosed.lift : Ω →ₐ[A] M).toRingHom, fun z => (IsAlgClosed.lift : Ω →ₐ[A] M).commutes z⟩

open Polynomial in
theorem mem_range {τ : Ω} (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω] {A : Subalgebra k Ω}
    (mem : τ ∈ A) {M : Type} [Field M] (ψ : A →+* M) {a : k} (val : ψ ⟨τ, mem⟩ = ψ (algebraMap k A a)) (z : A) :
    ∃ w : k, ψ (algebraMap k A w) = ψ z := by
  letI : Algebra k M := (ψ.comp (algebraMap k A)).toAlgebra
  have hk : ∀ w, algebraMap k M w = ψ (algebraMap k A w) := fun _ => rfl
  obtain ⟨Q, ne, root⟩ := exists_equation out z.1
  have comp : (algebraMap A Ω).comp (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom = (aeval (R := k) τ).toRingHom :=
    RingHom.ext fun r => (aeval_algebraMap_apply Ω (⟨τ, mem⟩ : A) r).symm
  have rootA : Q.eval₂ (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom z = 0 := by
    apply FaithfulSMul.algebraMap_injective A Ω
    rw [hom_eval₂, comp, map_zero]
    exact root
  have comp' : (algebraMap k M).comp (evalRingHom a) = ψ.comp (aeval (R := k) (⟨τ, mem⟩ : A)).toRingHom :=
    Polynomial.ringHom_ext (fun w => by simp [hk]) (by simp [hk, val])
  by_contra h
  refine Taylor.transcendental (k := k) (τ := ψ z) h ⟨_, ne a, ?_⟩
  rw [aeval_def, eval₂_map, comp', ← hom_eval₂, rootA, map_zero]

end Expand

theorem exists_eval : ∃ E : Bounded p →+* Tate p, (∀ c : 𝕂, E ⟨_, isBounded_C c⟩ = algebraMap ℂ_[p] _ (algebraMap 𝕂 ℂ_[p] c)) ∧
    E ⟨_, isBounded_X_sub 0⟩ = p * (Tate.T p - 1) ∧
    (∀ x : Tate p →ₐ[ℂ_[p]] ℂ_[p], x (Tate.T p) = 1 → ∀ f, x (E f) = algebraMap 𝕂 ℂ_[p] (PowerSeries.constantCoeff f.1)) ∧
    ∀ (g : PadicAbsoluteGaloisGroup₃ p) (f f' : Bounded p), f'.1 = PowerSeries.map (g : 𝕂 →+* 𝕂) f.1 → E f' = g • E f := by
  refine ⟨Expand.value Expand.norm_gen, fun c => Expand.tsum_C _ c, ?_, fun x hx f => ?_, fun g f f' e => ?_⟩
  · change ∑' n, Expand.term _ (PowerSeries.X - PowerSeries.C 0) n = _
    rw [map_zero, sub_zero, Expand.tsum_X]
  · have zero : x ((p : Tate p) * (Tate.T p - 1)) = 0 := by rw [map_mul, map_sub, hx, map_one, sub_self, mul_zero]
    refine (Expand.map_value x.toRingHom (Tate.norm_point x) _ f).trans ((tsum_eq_single 0 fun n hn => ?_).trans ?_)
    · change x _ = 0
      rw [Expand.term, map_mul, map_pow, zero, zero_pow hn, mul_zero]
    · change x _ = _
      rw [Expand.term, pow_zero, mul_one, Expand.cst_apply, x.commutes, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rfl
  · refine Eq.symm ((Expand.map_value (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (Tate p) g) (fun f => (Tate.norm_act g f).le) _ f).trans
      (tsum_congr fun n => ?_))
    rw [Expand.term, Expand.term, e, PowerSeries.coeff_map, map_mul, map_pow, map_mul, map_natCast, map_sub, map_one,
      MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, Tate.act_T, Expand.cst_apply, Tate.act_const,
      padicComplexGalois_algebraMap]
    rfl

variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω]

theorem exists_expansion (ι : Ω →+* 𝕂) {τ : Ω} {τ₀ : ℚ_[p]} (rational : ι τ = algebraMap ℚ_[p] 𝕂 τ₀) (out : τ ∉ Set.range (algebraMap k Ω))
    [Algebra.IsAlgebraic k⟮τ⟯ Ω] (S : Finset Ω) :
    ∃ (e : Algebra.adjoin k (insert τ (S : Set Ω)) →+* Tate p) (j : Ω →+* TateFractionAlgebraicClosure p), (∀ z, j z.1 = algebraMap _ _ (e z)) ∧
      (∀ x : Tate p →ₐ[ℂ_[p]] ℂ_[p], x (Tate.T p) = 1 → ∀ z, x (e z) = algebraMap 𝕂 ℂ_[p] (ι z.1)) ∧
      (∀ (g : PadicAbsoluteGaloisGroup₃ p) (γ : Ω ≃+* Ω) (γ₀ : k ≃+* k), (∀ x, ι (γ x) = g (ι x)) → (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) →
        ∀ z, γ z.1 = z.1 → g • e z = e z) ∧
      ∀ δ > 0, ∃ (c : ℚ_[p]) (y : Tate p →ₐ[ℂ_[p]] ℂ_[p]), ‖c - 1‖ ≤ δ ∧ y (Tate.T p) = algebraMap ℚ_[p] ℂ_[p] c ∧
        ∀ z, ∃ w : k, y (e z) = algebraMap 𝕂 ℂ_[p] (ι (algebraMap k Ω w)) := by
  classical
  obtain ⟨E, EC, EX, Ex, Eg⟩ := exists_eval (p := p)
  obtain ⟨m, θ, hθ, bd⟩ := Disc.exists_isTaylor_bounded (k := k) ι out (insert τ S)
  have mem : τ ∈ Algebra.adjoin k (insert τ (S : Set Ω)) := Algebra.subset_adjoin (Set.mem_insert _ _)
  have bdd : ∀ z ∈ Algebra.adjoin k (insert τ (S : Set Ω)), θ z ∈ Bounded p := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact bd x (by simpa using hx)
    | algebraMap r => rw [hθ.const]; exact isBounded_C _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  generalize Algebra.adjoin k (insert τ (S : Set Ω)) = A at mem bdd
  obtain ⟨η, hη⟩ : ∃ η : A →+* Bounded p, ∀ z, (η z).1 = θ z.1 :=
    ⟨(θ.comp A.val.toRingHom).codRestrict (Bounded p) fun z => bdd z.1 z.2, fun _ => rfl⟩
  have one : ∀ x : Tate p →ₐ[ℂ_[p]] ℂ_[p], x (Tate.T p) = 1 → ∀ z, x (E.comp η z) = algebraMap 𝕂 ℂ_[p] (ι z.1) :=
    fun x hx z => by rw [RingHom.comp_apply, Ex x hx, hη, hθ.zero]
  have inj : Function.Injective (E.comp η) := fun z z' h => by
    obtain ⟨x, hx⟩ := Tate.exists_point (p := p) (c := 1) norm_one.le
    refine Subtype.ext (ι.injective ((algebraMap 𝕂 ℂ_[p]).injective ?_))
    rw [← one x hx, ← one x hx, h]
  have inj' : Function.Injective (algebraMap (Tate p) (TateFractionAlgebraicClosure p)) := by
    rw [IsScalarTower.algebraMap_eq (Tate p) (Frac p) (TateFractionAlgebraicClosure p)]
    exact (algebraMap (Frac p) (TateFractionAlgebraicClosure p)).injective.comp (IsFractionRing.injective (Tate p) (Frac p))
  obtain ⟨j, hj⟩ := Expand.exists_extension out mem ((algebraMap (Tate p) (TateFractionAlgebraicClosure p)).comp (E.comp η)) (inj'.comp inj)
  refine ⟨E.comp η, j, hj, one, fun g γ γ₀ above base z fix => ?_, fun δ pos => ?_⟩
  · refine (Eg g (η z) (η z) ?_).symm
    have h := Disc.equivariant rational out hθ above base z.1
    have h' := Disc.map_symm_map g.symm (θ z.1)
    rw [fix] at h
    rw [h] at h'
    rw [hη]
    exact h'.symm
  · obtain ⟨q, c, near, le, eq⟩ := Expand.exists_rat τ₀ m pos
    obtain ⟨y, hy⟩ := Tate.exists_point (p := p) (c := algebraMap ℚ_[p] ℂ_[p] c) (by rwa [norm_algebraMap'])
    have const : ∀ w : k, y (E (η (algebraMap k A w))) = algebraMap 𝕂 ℂ_[p] (ι (algebraMap k Ω w)) := fun w => by
      have e : η (algebraMap k A w) = ⟨_, isBounded_C (ι (algebraMap k Ω w))⟩ := Subtype.ext ((hη _).trans (hθ.const w))
      rw [e, EC, y.commutes]
      rfl
    have gen : y (E (η ⟨τ, mem⟩)) = y (E (η (algebraMap k A (q : k)))) := by
      have e : η ⟨τ, mem⟩ = ⟨_, isBounded_C (ι τ)⟩ + ⟨_, isBounded_C ((p : 𝕂) ^ m)⟩ * ⟨_, isBounded_X_sub 0⟩ :=
        Subtype.ext ((hη _).trans (hθ.gen.trans (by simp)))
      haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
      have h := congrArg (algebraMap ℚ_[p] ℂ_[p]) eq
      rw [const, e, map_add, map_mul, EC, EC, EX, rational, ← IsScalarTower.algebraMap_apply ℚ_[p] 𝕂 ℂ_[p],
        map_ratCast, map_ratCast, map_ratCast, map_add, map_mul, map_mul, map_sub, hy, y.commutes, y.commutes]
      simpa using h
    refine ⟨c, y, near, hy, fun z => ?_⟩
    obtain ⟨w, hw⟩ := Expand.mem_range out mem (y.toRingHom.comp (E.comp η)) gen z
    exact ⟨w, hw.symm.trans (const w)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
