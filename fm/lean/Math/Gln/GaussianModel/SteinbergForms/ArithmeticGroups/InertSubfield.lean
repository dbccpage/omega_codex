import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Ideal.Norm.RelNorm

noncomputable section

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Finset Function

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

theorem frob_pow_n : frob ^ n = 1 := orderOf_frob ▸ pow_orderOf_eq_one _

theorem frob_bijective : Bijective fun i : Fin n => frob ^ i.1 := (Nat.bijective_iff_injective_and_card _).2
  ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (i.2.trans_eq orderOf_frob.symm) (j.2.trans_eq orderOf_frob.symm) e), by
    rw [IsGalois.card_aut_eq_finrank, finrank_M, Nat.card_fin]⟩

theorem norm_eq_prod_frob (c : M) : algebraMap F M (Algebra.norm F c) = ∏ i ∈ range n, (frob ^ i) c := by
  rw [Algebra.norm_eq_prod_automorphisms, ← frob_bijective.prod_comp, prod_range]

theorem trace_eq_sum_frob (c : M) : algebraMap F M (Algebra.trace F M c) = ∑ i ∈ range n, (frob ^ i) c := by
  rw [trace_eq_sum_automorphisms, ← frob_bijective.sum_comp, sum_range]

@[simp] theorem reducedNorm_ofSubfield_eq_norm (c : M) : baseReducedNorm (ofM c : B) = Algebra.norm F c := (algebraMap F M).injective <| by
  rw [← det_eq_map_reducedNorm (matM (B := B)).toRingHom _ fun a => (matM.commutes a).trans (IsScalarTower.algebraMap_apply F M _ a), norm_eq_prod_frob, prod_range]
  simp [matM_ofM]

namespace Cyclic

theorem gen_ne_zero : (gen : B) ≠ 0 := fun e => param_ne_zero (B := B) (by simpa [e] using (gen_pow (B := B)).symm)

theorem gen_pow_mul (k : ℕ) (c) : (gen : B) ^ k * ofM c = ofM ((frob ^ k) c) * gen ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ', mul_assoc, h, ← mul_assoc, gen_mul, pow_succ' frob, mul_assoc]; rfl

theorem exists_sum (x : B) : ∃ c : Fin n → M, ∑ i, ofM (c i) * gen ^ i.1 = x := by
  let f : (Fin n → M) →ₗ[F] B := ⟨⟨fun c => ∑ i, ofM (c i) * gen ^ i.1, by simp [add_mul, sum_add_distrib]⟩, by simp [smul_sum]⟩
  have e (i : Fin n) : (matM (gen : B) ^ i.1) 0 = Pi.single i 1 := by
    induction i using Fin.induction with
    | zero => ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    | succ i h =>
      rw [Fin.val_succ, pow_succ, Matrix.mul_apply_eq_vecMul, ← Fin.val_castSucc i, h]
      ext j; simp +contextual [matM_gen, Pi.single_apply]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by simp [Module.finrank_pi_fintype, finrank_M, finrank_eq, sq])).1
    (LeftInverse.injective (g := fun x => matM x 0) fun c => funext fun j => by simp [f, Matrix.sum_apply, matM_ofM, e, Pi.single_apply]) x

end Cyclic

namespace Inert

variable (v : Place F)

def abv : AbsoluteValue F ℝ := (NormedField.toAbsoluteValue (v.adicCompletion F)).comp (algebraMap F (v.adicCompletion F)).injective

theorem abv_apply (a) : abv v a = ‖algebraMap F (v.adicCompletion F) a‖ := rfl

abbrev ideal : Ideal (𝓞 M) := v.asIdeal.map (algebraMap (𝓞 F) (𝓞 M))

theorem mem_ideal {a : 𝓞 F} : algebraMap _ (𝓞 M) a ∈ ideal v ↔ abv v a < 1 := by
  rw [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]; exact (norm_int_lt_iff v a).symm

variable {v} (h : pnorm v = ℓ)
include h

local notation "red" => Ideal.Quotient.mk (ideal v)

theorem red_frob (k : ℕ) (c : 𝓞 M) : red (frob ^ k • c) = red c ^ ℓ ^ k := by
  have e (c : 𝓞 M) : red (frob • c) = red c ^ ℓ := by
    have l : (ℓ : 𝓞 M) ∈ ideal v := by simpa [← h] using Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 M)) v.asIdeal.absNorm_mem
    rw [← map_pow, Ideal.Quotient.eq]
    have : (ℓ : 𝓞 M) ∣ frob • c - c ^ ℓ := ⟨⟨_, frob_spec c c.2⟩, RingOfIntegers.ext (mul_div_cancel₀ (frob c - c ^ ℓ) (NeZero.ne (ℓ : M))).symm⟩
    exact Ideal.mem_of_dvd _ this l
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ', mul_smul, e, h, ← pow_mul, pow_succ]

theorem red_norm (c : 𝓞 M) : red (algebraMap _ _ (RingOfIntegers.norm F c)) = ∏ i ∈ range n, red c ^ ℓ ^ i := by
  simp only [← red_frob h, ← map_prod]
  exact congrArg _ (RingOfIntegers.ext ((norm_eq_prod_frob c).trans (map_prod (algebraMap (𝓞 M) M) (fun i => frob ^ i • c) _).symm))

theorem mem_iff {c : 𝓞 M} : c ∈ ideal v ↔ abv v (Algebra.norm F (c : M)) < 1 := by
  refine .trans ?_ (mem_ideal v (a := RingOfIntegers.norm F c))
  simp only [← Ideal.Quotient.eq_zero_iff_mem, red_norm h]
  refine ⟨fun e => prod_eq_zero (i := 0) (by simp) (by simp [e]), fun e => ?_⟩
  rw [← one_smul Gal(M/F) c, ← frob_pow_n, red_frob h]
  exact pow_eq_zero_of_le (Nat.geomSum_lt (Fact.out : ℓ.Prime).two_le fun _ => mem_range.1).le ((prod_pow_eq_pow_sum ..).symm.trans e)

theorem isMaximal : (ideal v).IsMaximal := by
  refine Ideal.IsPrime.isMaximal ⟨fun e => by simpa using (mem_iff h (c := 1)).1 (e ▸ trivial), fun {a b} => ?_⟩ (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
  simp only [mem_iff h, map_mul]
  contrapose!; exact fun k => one_le_mul_of_one_le_of_one_le k.1 k.2

theorem card : Nat.card (𝓞 M ⧸ ideal v) = ℓ ^ n := by
  refine (Ideal.absNorm_algebraMap (𝓞 F) (𝓞 M) v.asIdeal).trans (congrArg₂ _ h ?_)
  rw [← finrank_M]; exact (IsFractionRing.finrank_eq ..).symm

open Polynomial in
theorem exists_sum (a : ℕ → 𝓞 M) (z : a 0 ∉ ideal v) : ∃ θ : 𝓞 M, ∑ i ∈ range n, a i * frob ^ i • θ ∉ ideal v := by
  have := isMaximal h
  have l := (Fact.out : ℓ.Prime).one_lt
  have := Nat.finite_of_card_ne_zero ((card h).trans_ne (by positivity))
  have := Fintype.ofFinite (𝓞 M ⧸ ideal v)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sum, map_mul, red_frob h] at z ⊢
  by_contra! k
  have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∑ i ∈ range n, monomial (ℓ ^ i) (red (a i))) injective_id
    (Ideal.Quotient.mk_surjective.forall.2 (by simpa [eval_finsetSum] using k)) <| by
      rw [← Nat.card_eq_fintype_card, card h]
      exact (natDegree_sum_le_of_forall_le _ _ fun i p => (natDegree_monomial_le _).trans (Nat.pow_le_pow_right l.le (mem_range_succ_iff.1 p))).trans_lt
        (Nat.pow_lt_pow_succ l)
  exact z (by simpa [coeff_monomial, l.ne'] using congrArg (·.coeff 1) this)

theorem exists_norm (b : 𝓞 F) : ∃ c : M, abv v (Algebra.norm F c - b) < 1 := by
  have := isMaximal h
  let := Ideal.Quotient.field (ideal v)
  let := Ideal.Quotient.field v.asIdeal
  have := Nat.finite_of_card_ne_zero ((card h).trans_ne (NeZero.ne _))
  obtain ⟨c, e⟩ := ((FiniteField.norm_surjective (𝓞 F ⧸ v.asIdeal) (𝓞 M ⧸ ideal v)).comp Ideal.Quotient.mk_surjective) (Ideal.Quotient.mk _ b)
  have := FiniteField.algebraMap_norm_eq_prod_pow (𝓞 F ⧸ v.asIdeal) (𝓞 M ⧸ ideal v) (red c)
  have d := Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 M ⧸ ideal v)
  rw [show Nat.card (𝓞 F ⧸ v.asIdeal) = ℓ from h] at this d
  rw [← Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le ((card h).symm.trans d), ← red_norm h] at this
  refine ⟨c, (mem_ideal v (a := RingOfIntegers.norm F c - b)).1 ?_⟩
  rw [map_sub, ← Ideal.Quotient.eq, ← this]; exact congrArg (algebraMap _ (𝓞 M ⧸ ideal v)) e

end Inert

end SteinbergForms
