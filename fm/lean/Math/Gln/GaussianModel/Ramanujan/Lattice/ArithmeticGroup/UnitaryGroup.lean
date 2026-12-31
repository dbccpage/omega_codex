import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Minkowski
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RamanujanBound.Arith
open IsLocalRing Filter Matrix Lat
open scoped MatrixGroups
variable {p n : ℕ}

theorem exists_colour {G R : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R] (H : G → Matrix (Fin n) (Fin n) R)
    (ne : ∀ g, (H g).det ≠ 0) (fin : (Set.range fun g => (H g).det).Finite) {M : R} (M0 : M ≠ 0) :
    ∃ (T : Type) (_ : Finite T) (c : G → T), ∀ g g', c g' = c g →
      ∃ γ : SL(n, R), γ.1 * H g = H g' ∧ Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (.span {M})) γ = 1 := by
  let I := Ideal.span {M * ∏ x ∈ fin.toFinset, x}
  have := Ring.HasFiniteQuotients.finiteQuotient (I := I) (by simpa [I, M0, Finset.prod_eq_zero_iff])
  have := fin.to_subtype
  refine ⟨(Set.range fun g => (H g).det) × (Fin n → Fin n → R ⧸ I), inferInstance, fun g => (⟨_, g, rfl⟩, fun i j => H g i j), fun g g' e => ?_⟩
  have h (i j) : M * (H g).det ∣ H g' i j - H g i j := (mul_dvd_mul_left M (Finset.dvd_prod_of_mem (·) (by simp))).trans
    (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($e.2 i j)))
  choose X hX using h
  have mul : (1 + M • (of X * (H g).adjugate)) * H g = H g' := by
    ext i j; simp [add_mul, Matrix.mul_assoc, adjugate_mul, ← mul_assoc M, ← hX]
  refine ⟨⟨_, mul_right_cancel₀ (ne g) ?_⟩, mul, ?_⟩
  · rw [← det_mul, mul, one_mul]; exact congr($e.1.1)
  · ext i j; change Ideal.Quotient.mk _ ((1 + M • _ : Matrix _ _ R) i j) = _; simp [one_apply]

namespace CMFieldOrder
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] (E : CMFieldOrder p O K)

variable (n) in
def Γ (M : E.Λ) : Subgroup SL(n, K) := .map (Matrix.SpecialLinearGroup.map E.ι) <|
  (unitarySubgroup (GL (Fin n) E.Λ)).comap Matrix.SpecialLinearGroup.toGL ⊓ (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (.span {M}))).ker

theorem algebraic {M γ} (h : γ ∈ E.Γ n M) (i j) : IsAlgebraic ℤ (γ i j) := by
  obtain ⟨γ, -, rfl⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic (γ i j)).algHom E.ι.toIntAlgHom

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K]

theorem cocompact [Finite (ResidueField O)] {M} (M0 : M ≠ 0) :
    ∃ S : Set (Lat O K n), S.Finite ∧ ∀ g : SL(n, K), ∃ γ ∈ E.Γ n M, γ • g • std O K n ∈ S := by
  obtain ⟨C, h⟩ := E.exists_frame n
  choose H u v ne l hu hv using h
  have du (g) : algebraMap O K (u g).det = E.ι (H g).det := by simp [RingHom.map_det, hu, det_adjugate]
  have dv (g) : algebraMap O K (v g).det = E.ι (star (H g).det) := by rw [← det_conjTranspose]; simp [RingHom.map_det, hv, -det_conjTranspose]
  have fin : (Set.range fun g => (H g).det).Finite := (E.finite_R _).subset <| Set.range_subset_iff.2 fun g =>
    And.intro ⟨⟨_, du g⟩, _, dv g⟩ fun s => (E.σ s).map_det (H g) ▸ det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (l g s)
  have gram (g i j) : E.ι (((H g)ᴴ * H g) i j) ∈ (algebraMap O K).range := by
    have : (v g * u g).map (algebraMap O K) = ((H g)ᴴ * H g).map E.ι := by
      simp only [Matrix.map_mul, hu, hv, Matrix.mul_assoc, ← g.1.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
    exact ⟨_, congr($this i j)⟩
  have : Finite (Set.range fun g => (H g)ᴴ * H g) := (Set.Finite.pi' fun _ => .pi' fun _ => E.finite_R (∑ _ : Fin n, C * C)).subset <|
    Set.range_subset_iff.2 fun g i j => ⟨⟨gram g i j, by simpa [mul_apply, starRingEnd_apply, mul_comm] using gram g j i⟩, fun s => by
      rw [mul_apply, map_sum]
      exact norm_sum_le_of_le _ fun k _ => map_mul (E.σ s) .. ▸ norm_mul_le_of_le (by simp [l]) (l ..)⟩
  have : Ring.HasFiniteQuotients O := ⟨fun ne => by
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible ne (irreducible_unif O)
    have : Finite (O ⧸ maximalIdeal O) := ‹Finite (ResidueField O)›
    rw [← Ideal.span_singleton_pow, ← (irreducible_unif O).maximalIdeal_eq]
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) a⟩
  obtain ⟨T, _, c, hc⟩ := exists_colour H ne fin M0
  obtain ⟨T', _, c', hc'⟩ := exists_colour u (fun g z => ne g (injective_of_algebraic E.ι (by simp [← du, z])))
    (((fin.image E.ι).preimage (IsFractionRing.injective O K).injOn).subset (by simp [Set.range_subset_iff, du])) one_ne_zero
  let f (g) := (c g, c' g, Set.rangeFactorization (fun g => (H g)ᴴ * H g) g)
  refine ⟨_, Set.finite_range fun t => f.invFun t • std O K n, fun g => ?_⟩
  have e := Function.apply_invFun_apply (f := f) (a := g)
  set g' := f.invFun (f g)
  obtain ⟨γ, hγ, cong⟩ := hc g g' congr($e.1)
  obtain ⟨k, hk, -⟩ := hc' g g' congr($e.2.1)
  have reg {R : Type} [CommRing R] [IsDomain R] {A : Matrix (Fin n) (Fin n) R} (h : A.det ≠ 0) : IsRegular A :=
    isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero h).1
  have key : Matrix.SpecialLinearGroup.map E.ι γ * g = g' * Matrix.SpecialLinearGroup.map (algebraMap O K) k := by
    have this (g : SL(n, K)) : g.1 * (u g).map (algebraMap O K) = (H g).map E.ι := by simp [hu, ← mul_assoc, mul_adjugate]
    refine Subtype.ext ((reg (A := (u g).map (algebraMap O K)) ?_).2 ?_)
    · exact ((algebraMap O K).map_det _).symm.trans_ne (du g ▸ (map_ne_zero_iff _ (injective_of_algebraic _)).2 (ne g))
    · change γ.1.map E.ι * g.1 * _ = g'.1 * k.1.map (algebraMap O K) * _
      rw [mul_assoc, this, ← Matrix.map_mul, hγ, mul_assoc, ← Matrix.map_mul, hk, this]
  refine ⟨_, ⟨γ, ⟨?_, cong⟩, rfl⟩, f g, ?_⟩
  · have e : (H g')ᴴ * H g' = (H g)ᴴ * H g := congr($e.2.2.1)
    refine (Group.isUnit _).mem_unitary_of_star_mul_self (Units.ext ((reg (ne g)).2 ((reg (ne g)).star.1 ?_)))
    simpa [← hγ, mul_assoc, star_eq_conjTranspose] using e
  · rw [← mul_smul, key, mul_smul]
    rw [show Matrix.SpecialLinearGroup.map (algebraMap O K) k • std O K n = std O K n from smul_std_eq.2 ⟨k.toGL, Units.ext rfl⟩]

omit [IsFractionRing O K] in
theorem exists_deep (N : ℕ) : ∃ M ≠ 0, ∀ γ ∈ E.Γ n M,
    unif O ^ N • γ.1.trace ∈ (algebraMap O K).range → unif O ^ N • γ⁻¹.1.trace ∈ (algebraMap O K).range → γ = 1 := by
  have := E.ι.charZero
  have p0 : 0 < p := Nat.pos_of_ne_zero (by simpa using E.isUnit.ne_zero)
  obtain ⟨k, hk⟩ := eventually_atTop.1 <| ((((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).pow 2).const_mul (n * n : ℝ)).const_mul
    (p ^ N : ℝ)).eventually_lt_const (u := 1) (by simp)
  obtain ⟨M, u, l⟩ : ∃ M : ℕ, IsUnit (M : O) ∧ k < M := ⟨1 + p * k, by
    simpa using isUnit_one_sub_self_of_mem_nonunits (p * -k : O) (mul_mem_nonunits_left E.not_isUnit), by nlinarith⟩
  have M0 : M ≠ 0 := by omega
  refine ⟨M, by simpa, ?_⟩
  rintro _ ⟨γ, ⟨un, cong⟩, rfl⟩ t t'
  have un : γ.1ᴴ * γ.1 = 1 := congr($(un.1).1)
  have h (i j) : (M : E.Λ) ∣ γ i j - (1 : Matrix _ _ _) i j :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [one_apply] using congr($(MonoidHom.mem_ker.1 cong) i j)))
  choose X hX using h
  have z := eq_zero_of_short (x := fun x : _ × _ => X x.2 x.1) (p ^ N) (E.isUnit.pow N).ne_zero ?_ (ε := 2 / M) (fun s ⟨j, i⟩ => ?_)
    (by simpa using hk M l.le)
  · rw [show γ = 1 by ext i j; simpa [show X i j = 0 from congrFun z (j, i), sub_eq_zero] using hX i j, map_one]
  · suffices m : E.ι (p ^ N * ∑ x : _ × _, star (X x.2 x.1) * X x.2 x.1) ∈ (algebraMap O K).range from
      ⟨m, by simpa [starRingEnd_apply, mul_comm] using m⟩
    have inv : γ.1ᴴ = γ⁻¹.1 := left_inv_eq_right_inv un congr($(mul_inv_cancel γ).1)
    have e : M ^ 2 * ∑ x : _ × _, star (X x.2 x.1) * X x.2 x.1 = ((γ.1 - 1)ᴴ * (γ.1 - 1)).trace := by
      simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Matrix.sub_apply, hX, Fintype.sum_prod_type, Finset.mul_sum, star_mul', star_natCast]
      congr! 2; ring
    rw [conjTranspose_sub, sub_mul, mul_sub, un, inv] at e
    generalize ∑ x : _ × _, star (X x.2 x.1) * X x.2 x.1 = y at e
    rw [← map_inv] at t'
    have tr (γ : SL(n, E.Λ)) : (Matrix.SpecialLinearGroup.map E.ι γ).1.trace = E.ι γ.1.trace := (AddMonoidHom.map_trace E.ι _).symm
    rw [tr] at t t'
    obtain ⟨a, ne, w, hp⟩ := E.exists_ramification
    obtain ⟨c, hc⟩ : (M : O) ^ 2 * unif O ^ N ∣ p ^ N :=
      (u.pow 2).mul_left_dvd.2 (pow_dvd_pow_of_dvd (hp ▸ (dvd_pow_self _ ne).mul_left _) N)
    convert mul_mem ((algebraMap O K).mem_range_self c) (sub_mem ((algebraMap O K).mem_range_self (unif O ^ N * (n + n))) (add_mem t t')) using 1
    replace e := congr(E.ι $e)
    replace hc := congr(algebraMap O K $hc)
    simp [Algebra.smul_def] at e hc ⊢
    linear_combination E.ι y * hc + algebraMap O K c * algebraMap O K (unif O) ^ N * e
  · have e := σ_sum (γ · j) s
    rw [show ∑ i, star (γ i j) * γ i j = 1 by simpa [mul_apply] using congr($un j j), map_one, eq_comm, Complex.ofReal_eq_one] at e
    have le : ‖E.σ s (γ i j)‖ ^ 2 ≤ 1 := e ▸ Finset.single_le_sum (f := fun i => ‖E.σ s (γ i j)‖ ^ 2) (by simp) (Finset.mem_univ i)
    have : ‖E.σ s (M * X i j)‖ ≤ 1 + 1 := by
      rw [← hX, map_sub]; exact norm_sub_le_of_le (by simpa using le) (by rw [one_apply]; split_ifs <;> simp)
    exact (le_div_iff₀' (by positivity)).2 (by simpa [one_add_one_eq_two] using this)

end CMFieldOrder
end RamanujanBound.Arith
