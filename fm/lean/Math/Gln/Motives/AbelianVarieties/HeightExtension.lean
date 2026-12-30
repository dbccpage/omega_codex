import Mathlib

namespace ShtukaTheory.HeightExtension.Uniform
open NumberField Height Module Finset

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {ι : Type}

theorem prod_infinitePlace (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult = ∏ e : K →+* ℂ, ⨆ i, ‖e (x i)‖ := by
  classical
  rw [← prod_fiberwise univ InfinitePlace.mk]
  refine prod_congr rfl fun v _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← prod_const]
  refine prod_congr rfl fun e h => ?_
  rw [← (mem_filter.1 h).2]
  rfl

variable [Algebra K L]

theorem prod_embeddings (f : (K →+* ℂ) → ℝ) :
    ∏ e : L →+* ℂ, f (e.comp (algebraMap K L)) = (∏ e : K →+* ℂ, f e) ^ finrank K L := by
  classical
  rw [← prod_fiberwise univ fun e : L →+* ℂ => e.comp (algebraMap K L), ← prod_pow]
  refine prod_congr rfl fun e _ => ?_
  rw [prod_congr rfl fun e' h => congrArg f (mem_filter.1 h).2, prod_const]
  congr 1
  let _ := e.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ⟨fun a => { a.1 with commutes' := fun r => RingHom.congr_fun a.2 r }, fun a => ⟨a, a.comp_algebraMap⟩,
      fun _ => rfl, fun _ => rfl⟩

variable [Finite ι]

theorem mulHeight_algebraMap (x : ι → K) : mulHeight (fun i => algebraMap K L (x i)) = mulHeight x ^ finrank K L := by
  have key (y : ι → 𝓞 K) (h : y ≠ 0) :
      mulHeight (fun i => algebraMap K L (y i)) = mulHeight (fun i => (y i : K)) ^ finrank K L := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    have hK : (y j : K) ≠ 0 := by simpa using hj
    have hL : algebraMap K L (y j) ≠ 0 := by simpa using hj
    have a := absNorm_mul_finprod_finitePlace_eq_one h
    have b := absNorm_mul_finprod_finitePlace_eq_one (x := fun i => algebraMap (𝓞 K) (𝓞 L) (y i))
      (Function.ne_iff.2 ⟨j, fun e => hL (congrArg (fun z : 𝓞 L => (z : L)) e)⟩)
    have c : Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 L) (y i)) =
        (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [c, Ideal.absNorm_algebraMap, ← Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 K) K (𝓞 L) L, Nat.cast_pow] at b
    rw [NumberField.mulHeight_eq (Function.ne_iff.2 ⟨j, hL⟩), NumberField.mulHeight_eq (Function.ne_iff.2 ⟨j, hK⟩),
      prod_infinitePlace, prod_infinitePlace, mul_pow, ← prod_embeddings, eq_inv_of_mul_eq_one_right a, inv_pow,
      ← eq_inv_of_mul_eq_one_right b]
    rfl
  rcases eq_or_ne x 0 with rfl | h
  · simp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  have b0 : ((b : 𝓞 K) : K) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero b
  have e : (fun i => (y i : K)) = ((b : 𝓞 K) : K) • x := funext fun i => (hy i).trans (Algebra.smul_def _ _)
  have := key y fun z => smul_ne_zero b0 h (by rw [← e, z]; rfl)
  rw [e, mulHeight_smul_eq_mulHeight _ b0] at this
  rw [← this, ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).2 b0)]
  congr 1
  ext i
  rw [congrFun e i]
  exact (map_mul _ _ _).symm

omit [Algebra K L] in
theorem logHeight_map (φ : K →+* L) (x : ι → K) :
    logHeight (fun i => φ (x i)) / finrank ℚ L = logHeight x / finrank ℚ K := by
  let _ := φ.toAlgebra
  have pos : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have := congrArg Real.log (mulHeight_algebraMap (L := L) x)
  rw [Real.log_pow] at this
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm, ← mul_div_mul_left (logHeight x) _ pos]
  exact congrArg (· / _) this

end ShtukaTheory.HeightExtension.Uniform
