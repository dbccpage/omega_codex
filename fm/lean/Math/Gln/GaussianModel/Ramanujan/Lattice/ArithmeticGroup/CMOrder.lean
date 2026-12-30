import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Krasner
import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FreeModule.PID

noncomputable section
namespace RamanujanBound.Arith
open Polynomial Module
variable (p : ℕ) [hp : Fact p.Prime]

def Z : Subring ℚ where
  carrier := {x | ∃ (a : ℕ) (k : ℤ), p ^ a * x = k}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨a, k, e⟩ => ⟨a, -k, by simpa⟩
  add_mem' := fun ⟨a, k, e⟩ ⟨b, l, f⟩ => ⟨a + b, p ^ b * k + p ^ a * l, by push_cast [← e, ← f]; ring⟩
  mul_mem' := fun ⟨a, k, e⟩ ⟨b, l, f⟩ => ⟨a + b, k * l, by push_cast [← e, ← f]; ring⟩

theorem Z.isUnit : IsUnit (p : Z p) :=
  .of_mul_eq_one ⟨(p : ℚ)⁻¹, 1, 1, by simp [hp.1.ne_zero]⟩ (Subtype.ext (by simp [hp.1.ne_zero]))

instance : Algebra.IsAlgebraic ℤ (Z p) := ⟨fun x =>
  (isAlgebraic_algHom_iff (Z p).subtype.toIntAlgHom Subtype.val_injective).1 (IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ) |>.1 x.1)⟩

instance : Ring.HasFiniteQuotients (Z p) := ⟨fun {I} ne => by
  obtain ⟨y, m, ne⟩ := I.ne_bot_iff.1 ne
  have := Ring.HasFiniteQuotients.finiteQuotient (Ideal.under_ne_bot_of_algebraic_mem ne m (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) y))
  let f := Ideal.quotientMap (I := I.under ℤ) I (algebraMap ℤ _) le_rfl
  refine .of_surjective f (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
  obtain ⟨a, k, e⟩ := x.2
  have e : p ^ a * x = k := Subtype.ext (by simpa)
  have u : IsUnit (p ^ a : Z p ⧸ I) := ((Z.isUnit p).map (Ideal.Quotient.mk I)).pow a
  obtain ⟨z, h⟩ := Finite.surjective_of_injective (f := fun z : ℤ ⧸ I.under ℤ => p ^ a * z)
    (fun z w e => Ideal.quotientMap_injective (u.mul_left_cancel (by simpa [f] using congr(f $e)))) k
  exact ⟨z, u.mul_left_cancel (.trans (b := (k : Z p ⧸ I)) (by simpa using congr(f $h)) (by simpa using congr(Ideal.Quotient.mk I $e.symm)))⟩⟩

theorem Z.finite (B C : ℝ) : {x : Z p | ‖(x.1 : ℚ_[p])‖ ≤ B ∧ |(x.1 : ℝ)| ≤ C}.Finite := by
  have := hp.1.pos
  obtain ⟨e, l⟩ := pow_unbounded_of_one_lt B (Nat.one_lt_cast.2 hp.1.one_lt)
  refine (((isCompact_closedBall (0 : ℤ) (p ^ e * C)).finite_of_discrete.image fun k : ℤ => (k / p ^ e : ℚ)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro ⟨x, a, k, h⟩ ⟨u, v⟩
  obtain ⟨t, ht⟩ : (p ^ a : ℤ) ∣ p ^ e * k := (Padic.norm_int_le_pow_iff_dvd ..).1 (by
    have : (k : ℚ_[p]) = p ^ a * x := mod_cast h.symm
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, this, norm_mul]
    grw [u, l]
    simp [field])
  have : (t : ℚ) = p ^ e * x := mul_left_cancel₀ (a := (p ^ a : ℚ)) (by positivity) (by rw [mul_left_comm, h]; exact mod_cast ht.symm)
  refine ⟨t, ?_, by simp [this, field]⟩
  have : (t : ℝ) = p ^ e * x := mod_cast this
  rw [mem_closedBall_zero_iff, Int.norm_eq_abs, this, abs_mul, abs_of_pos (by positivity)]
  gcongr

variable {p} (O K : Type) [CommRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [Field K] [Algebra O K]

section
variable [Algebra ℤ_[p] K] [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] O K] [IsScalarTower ℤ_[p] ℚ_[p] K]

variable {K} in
theorem exists_bound (φ : K →ₗ[ℚ_[p]] ℚ_[p]) : ∃ B, ∀ x, ‖φ (algebraMap O K x)‖ ≤ B := by
  obtain ⟨k, s, e⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := O)
  refine ⟨∑ i, ‖φ (algebraMap O K (s i))‖, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (x := x) trivial)
  simp only [map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← Algebra.linearMap_apply, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Algebra.smul_def, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c i).2

variable (p) in
theorem exists_real [CharZero K] [FiniteDimensional ℚ_[p] K] : ∃ (P : Type) (_ : CommRing P) (_ : Algebra (Z p) P)
    (b : Basis (Fin (finrank ℚ_[p] K)) (Z p) P) (ι : P →+* K) (σ : Fin (finrank ℚ_[p] K) → P →+* ℝ),
    Function.Injective ι ∧ (∀ i, IsIntegral ℤ (ι (b i))) ∧ ∀ C, {y | ι y ∈ (algebraMap O K).range ∧ ∀ i, |σ i y| ≤ C}.Finite := by
  obtain ⟨f, θ, m, min, x, inj, root⟩ := exists_generator p K
  have hθ : aeval θ f = 0 := by rw [← aeval_map_algebraMap ℚ_[p], ← min, minpoly.aeval]
  have li := linearIndependent_pow (K := ℚ_[p]) θ
  rw [min, (monic_map m _).natDegree_eq] at li
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li (Fintype.card_fin _)
  have mZ := monic_map m (algebraMap ℤ (Z p))
  let b := (AdjoinRoot.powerBasis' mZ.monic).basis.reindex (finCongr mZ.natDegree_eq)
  have lift {F : Type} [Field F] [CharZero F] {t : F} (h : aeval t f = 0) :
      ∃ φ : _ →+* F, (∀ i, φ (b i) = t ^ i.1) ∧ ∀ y, φ y = ∑ i, (b.equivFun y i).1 * t ^ i.1 := by
    let φ := AdjoinRoot.lift (f := f.map (algebraMap ℤ _)) ((Rat.castHom F).comp (Z p).subtype) t (by
      rw [eval₂_map, Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ F)]; exact h)
    have e (i) : φ (b i) = t ^ i.1 := by
      rw [show b i = _ from (Basis.reindex_apply ..).trans (PowerBasis.basis_eq_pow ..), map_pow]
      exact congrArg (· ^ _) (AdjoinRoot.lift_root _)
    refine ⟨φ, e, fun y => ?_⟩
    conv_lhs => rw [← b.sum_equivFun y]
    simp only [map_sum, Algebra.smul_def, map_mul, e]
    simp [φ]
  obtain ⟨ι, hb, hι⟩ := lift hθ
  choose σ _ hσ using fun i => lift (root i)
  have coord (y i) : B.coord i (ι y) = (b.equivFun y i).1 := by
    have : ι y = ∑ i, ((b.equivFun y i).1 : ℚ_[p]) • B i := by simp [hι, B, Algebra.smul_def]
    rw [this, B.coord_apply, B.repr_sum_self]
  refine ⟨_, _, _, b, ι, σ, fun y z e => b.equivFun.injective (funext fun i => ?_), fun i => hb i ▸ .pow ⟨f, m.monic, hθ⟩ _, fun C => ?_⟩
  · exact Subtype.ext (Rat.cast_injective (α := ℚ_[p]) (by rw [← coord, ← coord, e]))
  choose c hc using fun i => exists_bound O (B.coord i)
  let V := Matrix.vandermonde x
  refine ((Set.Finite.pi' fun i => Z.finite p (c i) (∑ j, |V⁻¹ i j| * C)).preimage b.equivFun.injective.injOn).subset ?_
  rintro y ⟨⟨z, e⟩, l⟩ i
  refine ⟨by rw [← coord, ← e]; exact hc .., ?_⟩
  have := V.invertibleOfIsUnitDet (Matrix.det_vandermonde_ne_zero_iff.2 inj).isUnit
  have : V⁻¹.mulVec (σ · y) = fun i => ((b.equivFun y i).1 : ℝ) :=
    Matrix.inv_mulVec_eq_vec (funext fun j => (hσ j y).trans (dotProduct_comm ..))
  rw [← congrFun this i, Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by grw [abs_mul, ← l j])

end

@[simps] def extend {P A : Type} [CommRing P] [CommRing A] (f : P →+* A) {D : ℕ} (w : A) (h : w * w = -D) :
    QuadraticAlgebra P (-D) 0 →+* A where
  toFun x := f x.re + f x.im * w
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by simp; linear_combination -f x.im * f y.im * h

variable (p) [IsDomain O] [CharZero O]

omit [Module.Finite ℤ_[p] O] in
theorem faithful : FaithfulSMul ℤ_[p] O := (faithfulSMul_iff_algebraMap_injective ..).2 <| (injective_iff_map_eq_zero _).2 fun x z => by
  by_contra ne
  rw [PadicInt.unitCoeff_spec ne, map_mul, ((Units.isUnit _).map _).mul_right_eq_zero] at z
  simp [hp.1.ne_zero] at z

theorem card_le : Nat.card (O ⧸ Ideal.span {(p : O)}) ≤ p ^ finrank ℤ_[p] O := by
  have := faithful p O
  let b := finBasis ℤ_[p] O
  refine (Nat.card_le_card_of_surjective (fun c : _ → Fin p => ∑ i, (c i).1 * Ideal.Quotient.mk _ (b i))
    (Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨fun i => ⟨_, (b.repr x i).zmodRepr_lt_p⟩, ?_⟩)).trans (by simp)
  conv_rhs => rw [← b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← map_natCast (Ideal.Quotient.mk _), eq_comm]
  have := (b.repr x i).sub_zmodRepr_mem
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  exact congrArg (· * _) (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by simpa using map_dvd (algebraMap _ O) this)))

theorem nonempty_cm [IsIntegrallyClosed O] [IsFractionRing O K] : Nonempty (CMFieldOrder p O K) := by
  have := faithful p O
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  let := ((algebraMap O K).comp (algebraMap ℤ_[p] O)).toAlgebra
  have : IsScalarTower ℤ_[p] O K := .of_algebraMap_eq' rfl
  have := FaithfulSMul.trans ℤ_[p] O K
  let : Algebra ℚ_[p] K := (IsFractionRing.lift (FaithfulSMul.algebraMap_injective ℤ_[p] K)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K := .of_algebraMap_eq fun _ => (IsFractionRing.lift_algebraMap ..).symm
  have rank := IsFractionRing.finrank_eq ℤ_[p] ℚ_[p] O K
  have pos : 0 < finrank ℚ_[p] K := rank ▸ finrank_pos
  have := Module.finite_of_finrank_pos pos
  have := NeZero.of_pos pos
  obtain ⟨P, _, _, b, ι, σ, inj, int, fin⟩ := exists_real p O K
  have := inj.isDomain
  have := ι.charZero
  have := Module.Finite.of_basis b
  have := Algebra.IsAlgebraic.trans ℤ (Z p) P
  obtain ⟨D, w, hD, hw⟩ := exists_imaginary p
  let Λ := QuadraticAlgebra P (-D) 0
  have z (x : Λ) (h : x.norm = 0) : x = 0 := by
    have : σ 0 x.re ^ 2 + D * σ 0 x.im ^ 2 = 0 := by simpa [QuadraticAlgebra.norm_def, sq, mul_assoc] using congr(σ 0 $h)
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at this
    simp [hD, map_eq_zero_iff _ (injective_of_algebraic (σ 0))] at this
    exact QuadraticAlgebra.ext this.1 this.2
  have : NoZeroDivisors Λ := ⟨fun {x y} h => (mul_eq_zero.1 (by rw [← map_mul, h, QuadraticAlgebra.norm_zero])).imp (z x) (z y)⟩
  have := NoZeroDivisors.to_isDomain Λ
  have := Module.Finite.trans (R := Z p) P Λ
  have := Ring.HasFiniteQuotients.of_module_finite (Z p) Λ
  obtain ⟨w, mw, hw⟩ : ∃ w ∈ (algebraMap O K).range, w * w = -D := ⟨algebraMap _ _ w, ⟨_, rfl⟩, by simp [← map_mul, hw]⟩
  have mb (i) : ι (b i) ∈ (algebraMap O K).range := IsIntegrallyClosed.isIntegral_iff.1 (int i).tower_top
  let τ (i) : Λ →+* ℂ := extend (Complex.ofRealHom.comp (σ i)) ⟨0, √D⟩ (by simp [Complex.ext_iff])
  refine ⟨{
    Λ, d := finrank ℚ_[p] K, ι := extend ι w hw, σ := τ, b := b.smulTower (QuadraticAlgebra.basis _ _)
    σ_star i x := by simp [τ, Λ, Complex.ext_iff]
    isUnit := by simpa using (Z.isUnit p).map (algebraMap _ Λ)
    alg := by convert Algebra.IsAlgebraic.trans ℤ (Z p) Λ; exact Subsingleton.elim ..
    finite C := ?_
    indep := (Basis.linearIndependent _).restrict_scalars' ℤ
    b_mem := fun (i, j) => ?_
    not_isUnit := fun u => PadicInt.p_nonunit (p := p) ((isUnit_map_iff (algebraMap _ O) _).1 (by simpa using u))
    card_le := rank ▸ card_le p O }⟩
  · refine (((fin (2 * C)).prod (fin (2 * √D * C))).preimage (f := fun x : Λ => (2 * x.re, 2 * D * x.im))
      fun x _ y _ e => by simpa [hD, QuadraticAlgebra.ext_iff, Λ] using e).subset fun x ⟨u, v, l⟩ => ⟨⟨?_, fun i => ?_⟩, ?_, fun i => ?_⟩
    · convert add_mem u v using 1; simp [Λ, map_ofNat]; ring
    · grw [← l i, ← Complex.abs_re_le_norm]; simp [τ, Λ, map_ofNat]
    · convert mul_mem mw (sub_mem v u) using 1; simp [Λ, map_ofNat]; linear_combination 2 * ι x.im * hw
    · grw [← l i, ← Complex.abs_im_le_norm]
      simp [τ, Λ, map_ofNat, abs_of_nonneg (Real.sqrt_nonneg _)]
      linear_combination -2 * |σ i x.im| * Real.mul_self_sqrt D.cast_nonneg
  · fin_cases j <;> simp [Λ, -RingHom.mem_range, QuadraticAlgebra.basis, mb, mul_mem (mb i) mw]

end RamanujanBound.Arith
