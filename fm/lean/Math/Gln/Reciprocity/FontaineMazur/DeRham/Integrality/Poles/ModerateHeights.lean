import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.HeightGrowth
import Gln.Reciprocity.FontaineMazur.Traces.Size.TraceField

noncomputable section

open Real Finset NumberField Matrix FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth FontaineMazurTheory.Traces.Size

namespace FontaineMazurTheory.DeRham.Integral.Poles

section

open MvPolynomial

variable {σ κ K : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] [Field K] [CharZero K]
  {θ : MvPolynomial σ ℤ →+* K} {e : κ → K} {a : K} {y : MvPolynomial σ ℤ} {D : ℕ}

theorem eval₂_charpoly_eq_zero_iff {A : Type} [CommRing A] (f : A →+* K) (V : Matrix κ κ A) :
    V.charpoly.eval₂ f a = 0 ↔ ∃ v ≠ 0, V.map f *ᵥ v = a • v := by
  rw [← Polynomial.eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, eq_comm]

theorem aeval_charpoly_eq_zero (inj : Function.Injective θ) (ne : e ≠ 0) (alg : IsAlgebraic ℤ a)
    {V : Matrix κ κ (MvPolynomial σ ℤ)} (h : V.map θ *ᵥ e = (θ y * a) • e) (x : σ → ℤ) :
    Polynomial.aeval (eval x y * a) (V.map (eval x)).charpoly = 0 := by
  let A := Subalgebra.algebraicClosure ℤ K
  let F := V.charpoly.eval₂ (MvPolynomial.map (algebraMap ℤ A)) (MvPolynomial.map (algebraMap ℤ A) y * C ⟨a, alg⟩)
  have value (f : MvPolynomial σ ℤ →+* K) : aeval (f ∘ X) F = V.charpoly.eval₂ f (f y * a) := by
    have : (aeval (R := A) (f ∘ X)).toRingHom.comp (MvPolynomial.map (algebraMap ℤ A)) = f := by ext <;> simp
    refine (Polynomial.hom_eval₂ _ _ (aeval (R := A) (f ∘ X)).toRingHom _).trans ?_
    rw [map_mul, ← RingHom.comp_apply, this]
    simp
  have independent : AlgebraicIndependent ℤ (θ ∘ X) := by
    have : (aeval (R := ℤ) (θ ∘ X)).toRingHom = θ := by ext <;> simp
    rwa [← this] at inj
  have zero := independent.subalgebraAlgebraicClosure.eq_zero_of_aeval_eq_zero F
    ((value θ).trans ((eval₂_charpoly_eq_zero_iff ..).2 ⟨e, ne, h⟩))
  rw [charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map]
  exact (value ((algebraMap ℤ K).comp (eval x))).symm.trans (by rw [zero, map_zero])

theorem exists_eval_ne_zero (ne : y ≠ 0) (h : Bounded y D D) : ∃ x : σ → ℤ, eval x y ≠ 0 ∧
    ∀ f, Bounded f D D → |(eval x f : ℝ)| ≤ exp (D + Fintype.card σ * (D * D)) := by
  obtain ⟨x, mem, hx⟩ : ∃ x : σ → ℤ, (∀ i, x i ∈ Icc 0 (D : ℤ)) ∧ eval x y ≠ 0 := by
    contrapose! ne
    exact eq_zero_of_eval_zero_at_prod_finset y _ (fun i => by have := h.1 i; simp; omega) ne
  refine ⟨x, hx, fun f hf => ?_⟩
  have small (i) : |(x i : ℝ)| ≤ exp D := by
    have := mem_Icc.1 (mem i); rify at this
    rw [abs_of_nonneg this.1]; linarith [add_one_le_exp D]
  rw [eval_eq']; push_cast
  calc _ ≤ ∑ m ∈ f.support, |((f.coeff m : ℤ) : ℝ)| * ∏ _i : σ, exp D ^ D := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
        rw [abs_mul, abs_prod]
        gcongr _ * ∏ i, ?_ with i
        grw [abs_pow, small]
        exact pow_le_pow_right₀ (by simp) (degreeOf_le_iff.1 (hf.1 i) m hm)
    _ = length f * exp (Fintype.card σ * (D * D)) := by simp [length, sum_mul, exp_nat_mul]
    _ ≤ _ := by grw [hf.2, exp_add, Nat.cast_pow, Nat.cast_two, exp_one_gt_two.le, exp_one_pow]

theorem norm_root_le {V : Matrix κ κ ℤ} {z : ℂ} {B : ℝ} (h : Polynomial.aeval z V.charpoly = 0)
    (le : ∀ i j, |(V i j : ℝ)| ≤ exp B) : ‖z‖ ≤ exp (Fintype.card κ + B) := by
  obtain ⟨v, ne, eq⟩ := (eval₂_charpoly_eq_zero_iff _ V).1 h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 ne)
  rw [← norm_smul, ← eq, pi_norm_le_iff_of_nonneg (by positivity)]
  refine fun i => (norm_sum_le_of_le (n := fun _ => exp B * ‖v‖) _ fun j _ =>
    norm_mul_le_of_le (by simpa using le i j) (norm_le_pi_norm v j)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, exp_add, mul_assoc]
  gcongr; linarith [add_one_le_exp (Fintype.card κ)]

variable (θ e) in
def multipliers : Subalgebra ℚ K where
  carrier := {a | ∃ (y : _) (V : Matrix κ κ (MvPolynomial σ ℤ)), y ≠ 0 ∧ V.map θ *ᵥ e = (θ y * a) • e}
  mul_mem' := fun ⟨y, V, ne, h⟩ ⟨y', V', ne', h'⟩ => ⟨y * y', V * V', mul_ne_zero ne ne', by
    rw [Matrix.map_mul, ← mulVec_mulVec, h', mulVec_smul, h, map_mul]; module⟩
  add_mem' := fun ⟨y, V, ne, h⟩ ⟨y', V', ne', h'⟩ => ⟨y * y', y' • V + y • V', mul_ne_zero ne ne', by
    rw [show (y' • V + y • V').map θ = θ y' • V.map θ + θ y • V'.map θ by ext; simp, add_mulVec, smul_mulVec,
      smul_mulVec, h, h', map_mul]; module⟩
  algebraMap_mem' q := ⟨q.den, diagonal fun _ => q.num, by simp, by
    have : (q.den : K) * q = q.num := mod_cast q.den_mul_eq_num
    simp [this]⟩

theorem natDegree_minpoly_le (inj : Function.Injective θ) (ne : e ≠ 0) (mem : a ∈ multipliers θ e)
    (alg : IsAlgebraic ℚ a) : (minpoly ℚ a).natDegree ≤ Fintype.card κ := by
  obtain ⟨y, V, y0, h⟩ := mem
  obtain ⟨D, hD⟩ := (eventually_bounded y).exists
  obtain ⟨x, hx, -⟩ := exists_eval_ne_zero y0 hD
  have root := aeval_charpoly_eq_zero inj ne ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 alg) h x
  generalize V.map (eval x) = W, eval x y = d at root hx
  have hd : (d : ℚ) ≠ 0 := mod_cast hx
  have := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ a
    (p := (W.charpoly.map (algebraMap ℤ ℚ)).comp (Polynomial.C (d : ℚ) * Polynomial.X))
    (by rw [Polynomial.aeval_comp, Polynomial.aeval_map_algebraMap]; simpa using root))
    ((Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hd)).not.2 (W.charpoly_monic.map _).ne_zero)
  rwa [Polynomial.natDegree_comp, W.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim,
    Polynomial.natDegree_C_mul_X _ hd, mul_one] at this

theorem finiteDimensional_of_degrees {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {n : ℕ} (h : ∀ a : F, (minpoly k a).natDegree ≤ n) : FiniteDimensional k F := by
  by_contra infinite
  obtain ⟨L, _, lt⟩ := IntermediateField.exists_lt_finrank_of_infinite_dimensional infinite n
  have b := Field.powerBasisOfFiniteOfSeparable k L
  rw [b.finrank, ← b.natDegree_minpoly, IntermediateField.minpoly_eq] at lt
  exact lt.not_ge (h _)

theorem finiteDimensional_adjoin {k : Type} [Field k] [CharZero k] [Algebra k K] {T : Subalgebra k K} {S : Set K}
    {n : ℕ} (h : ∀ a ∈ T, IsAlgebraic k a → (minpoly k a).natDegree ≤ n) (sub : S ⊆ T)
    (alg : ∀ a ∈ S, IsAlgebraic k a) : FiniteDimensional k (IntermediateField.adjoin k S) := by
  have := IntermediateField.isAlgebraic_adjoin fun a ha => (alg a ha).isIntegral
  refine finiteDimensional_of_degrees (n := n) fun a => ?_
  rw [IntermediateField.minpoly_eq]
  exact h _ (Algebra.adjoin_le sub ((IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg).le a.2))
    (IntermediateField.isAlgebraic_iff.1 (this.isAlgebraic a))

theorem exists_numberField (inj : Function.Injective θ) (ne : e ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* K),
      ∀ a ∈ multipliers θ e, IsAlgebraic ℤ a → ∃ b, ι b = a := by
  let S := {a | a ∈ multipliers θ e ∧ IsAlgebraic ℚ a}
  have finite := finiteDimensional_adjoin (S := S) (fun _ => natDegree_minpoly_le inj ne) (fun _ h => h.1) fun _ h => h.2
  exact ⟨IntermediateField.adjoin ℚ S, inferInstance, { to_finiteDimensional := finite }, algebraMap _ K,
    fun a mem alg => ⟨⟨a, IntermediateField.subset_adjoin ℚ S ⟨mem, (IsFractionRing.isAlgebraic_iff ℤ ℚ K).1 alg⟩⟩, rfl⟩⟩

end

set_option maxHeartbeats 400000 in
theorem exists_heights {R : Rep} (sizes : ∃ (O : Size.Order ℤ_[R.ℓ]) (C : ℕ), ∀ x, R.SizesLE O x ((x + 2) ^ C))
    (algebraic : ∀ q j, R.Good q → 1 ≤ j → IsAlgebraic ℤ (R.trace q j)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι' : E →+* ℚ_[R.ℓ]) (ι : 𝓞 E →+* ℤ_[R.ℓ]) (a : ℝ),
      (∀ z : 𝓞 E, ι' z = ι z) ∧ 1 ≤ a ∧ Heights ι R.Good R.trace a := by
  classical
  obtain ⟨O, C, sizes⟩ := sizes
  let θ := PadicInt.Coe.ringHom.comp O.θ
  let e (i) : ℚ_[R.ℓ] := O.e i
  have inj : Function.Injective θ := Subtype.val_injective.comp
    ((injective_iff_map_eq_zero O.θ).2 fun _ => not_imp_not.1 O.θ_ne_zero)
  have ne : e ≠ 0 := fun h => right_ne_zero_of_mul (O.θ_mul_e_ne_zero one_ne_zero (Classical.arbitrary _))
    (Subtype.ext (congrFun h _))
  have matrix {a D} (h : O.HasSize a D) : ∃ (y : _) (V : Matrix O.ι O.ι O.Poly),
      (y ≠ 0 ∧ V.map θ *ᵥ e = (θ y * a) • e) ∧ Bounded y D D ∧ ∀ i j, Bounded (V i j) D D := by
    obtain ⟨y, y0, hy, h⟩ := h
    choose V eq hV using h
    refine ⟨y, V, ⟨y0, funext fun i => ?_⟩, hy, hV⟩
    have := congrArg PadicInt.Coe.ringHom (eq i)
    rwa [O.val_apply, map_sum, ← mul_assoc] at this
  replace algebraic (q j good hj) : IsAlgebraic ℤ (R.trace q j : ℚ_[R.ℓ]) :=
    (algebraic q j good hj).algHom PadicInt.Coe.ringHom.toIntAlgHom
  obtain ⟨E, _, field, ι', onto⟩ := exists_numberField inj ne
  let f := ι'.comp (algebraMap (𝓞 E) E)
  obtain ⟨ι, hι⟩ : ∃ ι : 𝓞 E →+* ℤ_[R.ℓ], ∀ z : 𝓞 E, ι' z = ι z :=
    ⟨f.codRestrict (PadicInt.subring R.ℓ) fun z => by
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[R.ℓ])).1
        ((RingOfIntegers.isIntegral z).map f.toIntAlgHom).tower_top
      exact (show (y : ℚ_[R.ℓ]) = f z from hy) ▸ y.2, fun _ => rfl⟩
  refine ⟨E, inferInstance, field, _, ι, max 1 (C * 2 : ℕ), hι, le_max_left .., .mono ?_ (le_max_right ..)⟩
  refine ⟨(log R.r + Fintype.card O.ι + 1 + Fintype.card O.σ) * 5 ^ (C * 2), by positivity, fun q j x good one le => ?_⟩
  obtain ⟨n, lower, upper⟩ : ∃ n : ℕ, 2 * x ≤ n ∧ n + 2 ≤ 5 * x :=
    ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := 2 * x) (by linarith)]⟩
  refine IsQuotient.enlarge (h := (log R.r + Fintype.card O.ι + 1 + Fintype.card O.σ) * ((n + 2) ^ C : ℕ) ^ 2) ?_
    (by rw [rpow_natCast, mul_assoc, ← mul_pow, pow_mul]; push_cast; gcongr)
  have D1 : (1 : ℝ) ≤ ((n + 2) ^ C : ℕ) := Nat.one_le_cast.2 (Nat.one_le_pow' ..)
  specialize sizes n q j good
  generalize (n + 2) ^ C = D at *
  have D2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ D1
  refine IsQuotient.enlarge (h := log R.r + (Fintype.card O.ι + (D + Fintype.card O.σ * (D * D)))) ?_
    (by linear_combination (log R.r + Fintype.card O.ι) * D2 + (D : ℝ) * D1)
  obtain rfl | hj := j.eq_zero_or_pos
  · rw [show R.trace q 0 = ι R.r by simp [Rep.trace]]
    exact (isQuotient_map (houseLE_natCast _)).mono (by positivity) (le_add_of_nonneg_right (by positivity))
  obtain ⟨y, V, ⟨y0, h⟩, hy, hV⟩ := matrix (sizes hj (by
    have := good.1.pos
    rify; rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]; nlinarith [log_two_gt_d9]))
  obtain ⟨t, ht, bound⟩ := exists_eval_ne_zero y0 hy
  obtain ⟨b, hb⟩ : ∃ b, ι' b = MvPolynomial.eval t y * (R.trace q j : ℚ_[R.ℓ]) :=
    let ⟨b, hb⟩ := onto _ ⟨y, V, y0, h⟩ (algebraic q j good hj)
    ⟨(MvPolynomial.eval t y : ℤ) * b, by rw [map_mul, map_intCast, hb]⟩
  have root := aeval_charpoly_eq_zero inj ne (algebraic q j good hj) h t
  rw [← hb] at root
  replace root := (map_eq_zero ι').1 ((Polynomial.aeval_algHom_apply ι'.toIntAlgHom b _).symm.trans root)
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, z = b := ⟨⟨b, _, charpoly_monic _, root⟩, rfl⟩
  refine .enlarge ⟨MvPolynomial.eval t y, z, mod_cast ht, PadicInt.ext ?_,
    .mono (h := D + Fintype.card O.σ * (D * D)) (fun σ => by simpa using bound y hy) (by simp), fun σ => ?_⟩
    (le_add_of_nonneg_left (by positivity))
  · rw [← hι z, hz, hb, map_intCast, mul_comm]; rfl
  · exact hz ▸ norm_root_le ((Polynomial.aeval_algHom_apply σ.toIntAlgHom b _).trans
      ((congrArg σ root).trans σ.map_zero)) fun i j => bound _ (hV i j)

end FontaineMazurTheory.DeRham.Integral.Poles
