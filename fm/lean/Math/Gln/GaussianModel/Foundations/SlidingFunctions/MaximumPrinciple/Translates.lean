import Gln.GaussianModel.Foundations.Flow.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open Polynomial Finset Real Matrix
variable {Z : Flow} {Φ f : Z → ℝ} {β : ℝ}

def translate (z : Z) : Module.End ℝ (Z → ℝ) := LinearMap.funLeft ℝ ℝ (· * z)

@[simp] theorem translate_apply (z ζ : Z) : translate z f ζ = f (ζ * z) := rfl

@[simp] theorem translate_pow (z ζ : Z) (i : ℕ) : (translate z ^ i) f ζ = f (ζ * z ^ i) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih => simp [pow_succ, ih, mul_assoc]

def translates (Φ : Z → ℝ) : Submodule ℝ (Z → ℝ) := .span ℝ (Set.range (translate · Φ))

theorem translate_mem (z : Z) : translate z Φ ∈ translates Φ := Submodule.subset_span ⟨z, rfl⟩

def Grows (β : ℝ) (f : Z → ℝ) : Prop := ∃ C, ∀ ζ, |f ζ| ≤ C * exp (β * Z.pos ζ)

theorem Grows.eventually (h : Grows β f) : ∀ᶠ C in .atTop, ∀ ζ, |f ζ| ≤ C * exp (β * Z.pos ζ) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [Filter.eventually_ge_atTop C] with C' l ζ using (h ζ).trans (by gcongr)

theorem Grows.of_mem (h : Grows β Φ) (m : f ∈ translates Φ) : Grows β f := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨⟨z, rfl⟩, C, h⟩ := And.intro m h
    exact ⟨C * exp (β * Z.pos z), fun ζ => (h _).trans_eq (by rw [Z.pos_mul, mul_add, exp_add]; ring)⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨⟨C, a⟩, C', b⟩ := And.intro a b
    exact ⟨C + C', fun ζ => (abs_add_le _ _).trans (by linarith [a ζ, b ζ])⟩
  | smul t f _ a =>
    obtain ⟨C, a⟩ := a
    exact ⟨|t| * C, fun ζ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]; gcongr; exact a ζ⟩

structure Chart (Φ : Z → ℝ) where
  d : ℕ
  pt : Fin d → Z
  φ : Fin d → Z → ℝ
  mem (j) : φ j ∈ translates Φ
  expand (z ζ) : Φ (ζ * z) = ∑ j, Φ (pt j * z) * φ j ζ

theorem nonempty_chart [FiniteDimensional ℝ (translates Φ)] : Nonempty (Chart Φ) := by
  let ev (ζ : Z) : translates Φ →ₗ[ℝ] ℝ := LinearMap.proj ζ ∘ₗ (translates Φ).subtype
  obtain ⟨S, h⟩ := Finset.exists_inf_eq_iInf fun ζ => LinearMap.ker (ev ζ)
  let pt (j) : Z := S.equivFin.symm j
  obtain ⟨g, e⟩ := (LinearMap.pi fun j => ev (pt j)).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun f e => by
    have : f ∈ S.inf fun ζ => LinearMap.ker (ev ζ) := Submodule.mem_finsetInf.2 fun ζ m => by simpa [pt] using congrFun e (S.equivFin ⟨ζ, m⟩)
    ext ζ; exact (Submodule.mem_iInf _).1 (h ▸ this) ζ
  refine ⟨_, pt, fun j => g fun i => if j = i then 1 else 0, fun j => Subtype.prop _, fun z ζ => ?_⟩
  have := LinearMap.congr_fun e ⟨_, translate_mem z⟩
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
  simpa [ev] using congr($(this.symm).1 ζ)

theorem charpoly_bounded (d : ℕ) (C : ℝ) : ∃ K, ∀ A : Matrix (Fin d) (Fin d) ℝ, (∀ j k, |A j k| ≤ C) → ∀ i ∈ range (d + 1), |A.charpoly.coeff i| ≤ K := by
  have c : Continuous fun A : Fin d × Fin d → ℝ => ∑ i ∈ range (d + 1), |MvPolynomial.eval A ((charpoly.univ ℝ (Fin d)).coeff i)| :=
    continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).abs
  obtain ⟨K, h⟩ := (isCompact_Icc (a := fun _ => -C) (b := fun _ => C)).bddAbove_image c.continuousOn
  refine ⟨K, fun A l i m => le_trans ?_ (h ⟨fun x => A x.1 x.2, ⟨fun x => (abs_le.1 (l _ _)).1, fun x => (abs_le.1 (l _ _)).2⟩, rfl⟩)⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => abs_nonneg _) m)
  exact congrArg _ (charpoly.univ_coeff_eval₂Hom (Fin d) (RingHom.id ℝ) (fun x => A x.1 x.2) i).symm

theorem Chart.exists_kills (E : Chart Φ) (g : Grows β Φ) : ∃ K, ∀ θ : Z, ∃ W : ℝ[X], W.natDegree ≤ E.d ∧ W.coeff 0 = 1 ∧
    (∀ i, |W.coeff i| ≤ K * exp (-(β * Z.pos θ)) ^ i) ∧ aeval (translate θ) W Φ = 0 := by
  obtain ⟨C, hC⟩ := (Filter.eventually_all.2 fun j => (g.of_mem (E.mem j)).eventually).exists
  obtain ⟨C', hC'⟩ := Finite.exists_le fun j => C * exp (β * Z.pos (E.pt j))
  obtain ⟨K, hK⟩ := charpoly_bounded E.d C'
  refine ⟨|K|, fun θ => ?_⟩
  set ρ := exp (-(β * Z.pos θ))
  have ρ0 : 0 < ρ := exp_pos _
  let A : Matrix (Fin E.d) (Fin E.d) ℝ := .of fun j k => E.φ k (E.pt j * θ⁻¹) / ρ
  have eA (j k) : A j k = E.φ k (E.pt j * θ⁻¹) / ρ := rfl
  have small := hK A fun j k => by
    rw [eA, abs_div, abs_of_pos ρ0, div_le_iff₀ ρ0]
    refine (hC k _).trans ?_
    rw [Z.pos_mul, Z.pos_inv, mul_add, exp_add, mul_neg, ← mul_assoc]; gcongr; exact hC' j
  have deg : A.charpoly.natDegree = E.d := by simp
  have pow (i : ℕ) (z : Z) : A ^ i *ᵥ (fun j => Φ (E.pt j * (θ ^ i * z))) = fun j => Φ (E.pt j * z) / ρ ^ i := by
    induction i generalizing z with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' A, ← mulVec_mulVec, pow_succ θ, mul_assoc, ih]
      ext j
      rw [show E.pt j * z = E.pt j * θ⁻¹ * (θ * z) by group, E.expand, sum_div, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [eA]; field_simp; ring
  have zero (j) : ∑ i ∈ range (E.d + 1), A.charpoly.coeff (E.d - i) * ρ ^ i * Φ (E.pt j * θ ^ i) = 0 := by
    have := congr(ρ ^ E.d * ($(A.aeval_self_charpoly) *ᵥ fun j => Φ (E.pt j * θ ^ E.d)) j)
    rw [aeval_eq_sum_range, deg, sum_mulVec, Finset.sum_apply, mul_sum, ← sum_range_reflect, zero_mulVec, Pi.zero_apply, mul_zero] at this
    refine .trans (sum_congr rfl fun i m => ?_) this
    have l := mem_range_succ_iff.1 m
    rw [Nat.add_sub_cancel, smul_mulVec, ← pow_sub_mul_pow θ l, pow, ← pow_sub_mul_pow ρ l, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨∑ i ∈ range (E.d + 1), monomial i (A.charpoly.coeff (E.d - i) * ρ ^ i),
    natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 m), ?_, fun i => ?_, ?_⟩
  · simpa [coeff_monomial] using A.charpoly_monic.coeff_natDegree
  · simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq']
    split_ifs
    · rw [abs_mul, abs_of_pos (pow_pos ρ0 i)]
      gcongr ?_ * _; exact (small _ (mem_range_succ_iff.2 (Nat.sub_le _ _))).trans (le_abs_self _)
    · rw [abs_zero]; positivity
  · ext ζ
    simp only [map_sum, aeval_monomial, ← Algebra.smul_def, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      translate_pow, smul_eq_mul, E.expand _ ζ, mul_sum, ← mul_assoc]
    rw [sum_comm]; simp [← sum_mul, zero]

theorem abs_coeff_mul_le {V W : ℝ[X]} {K K' ρ : ℝ} (v : ∀ i, |V.coeff i| ≤ K * ρ ^ i) (w : ∀ i, |W.coeff i| ≤ K' * ρ ^ i) (i : ℕ) :
    |(V * W).coeff i| ≤ (i + 1) * (K * K' * ρ ^ i) := by
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (K * K' * ρ ^ i) fun x m => ?_).trans (by simp))
  rw [abs_mul, ← mem_antidiagonal.1 m]
  exact (mul_le_mul (v _) (w _) (abs_nonneg _) ((abs_nonneg _).trans (v _))).trans_eq (by ring)

theorem coeff_of_roots {Q : ℤ[X]} {t : ℝ} (m : Q.Monic) (t0 : 0 < t) (h : ∀ z ∈ Q.aroots ℂ, ‖z‖ = t) :
    |(Q.coeff 0 : ℝ)| = t ^ Q.natDegree ∧ ∀ i, |(Q.coeff i : ℝ)| ≤ 2 ^ Q.natDegree * t ^ Q.natDegree * t⁻¹ ^ i := by
  have s := IsAlgClosed.splits (Q.map (algebraMap ℤ ℂ))
  refine ⟨?_, fun i => ?_⟩
  · have := congrArg (normHom (α := ℂ)) (s.coeff_zero_eq_prod_roots_of_monic (m.map _))
    rw [map_mul, map_multiset_prod, Multiset.map_congr rfl (g := fun _ => t) (by exact h), Multiset.map_const', ← s.natDegree_eq_card_roots, m.natDegree_map] at this
    simpa using this
  · rcases le_or_gt i Q.natDegree with l | l
    · have := coeff_le_of_roots_le i m s fun z k => (h z k).le
      rw [coeff_map, eq_intCast, Complex.norm_intCast, pow_sub₀ _ t0.ne' l, mul_comm, ← inv_pow, ← mul_assoc] at this
      exact this.trans (by gcongr; exact_mod_cast Nat.choose_le_two_pow _ _)
    · rw [coeff_eq_zero_of_natDegree_lt l, Int.cast_zero, abs_zero]; positivity

structure Relation (Φ : Z → ℝ) (β : ℝ) (m : ℕ) (K : ℝ) (θ : Z) (Q : ℤ[X]) (U : ℕ → ℝ) : Prop where
  zero : U 0 = 1
  le {i} : i ≤ m → |U i| ≤ K * exp (-(β * Z.pos (θ ^ i)))
  kills (ζ) : ∑ i ∈ range (m + 1), U i * Φ (ζ * θ ^ i) = 0
  round (a : ℝ) : ∃ B, Q ∣ B ∧ B.natDegree ≤ m ∧ ∀ i ≤ m, |B.coeff i - a * U i| ≤ K * exp (K * |Z.pos θ|)

theorem Chart.exists_relation (E : Chart Φ) (g : Grows β Φ) (r : ℕ) : ∃ m, ∃ K ≥ 1, ∀ (θ : Z) (Q : ℤ[X]), Q.Monic → Q.natDegree = r →
    (∀ z ∈ Q.aroots ℂ, ‖z‖ = exp (β * Z.pos θ)) → ∃ U, Relation Φ β m K θ Q U := by
  obtain ⟨K₀, h⟩ := E.exists_kills g
  set m := E.d + r
  obtain ⟨K, k1, k2, k3, k4⟩ : ∃ K : ℝ, 1 ≤ K ∧ (m + 1) * (K₀ * 2 ^ r) ≤ K ∧ (m + 1) * 2 ^ r ≤ K ∧ (r + m) * |β| ≤ K := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨m, K, k1, fun θ Q mon deg roots => ?_⟩
  obtain ⟨W, dW, W0, lW, kW⟩ := h θ
  obtain ⟨Q0, lQ⟩ := coeff_of_roots mon (exp_pos _) roots
  rw [deg] at Q0 lQ
  rw [← exp_neg] at lQ
  have K0 : 0 ≤ K₀ := by simpa using (abs_nonneg _).trans (lW 0)
  have ne : (Q.coeff 0 : ℝ) ≠ 0 := abs_pos.1 (by rw [Q0]; positivity)
  let Q' := Q.map (Int.castRingHom ℝ)
  let U := W * (C (Q.coeff 0 : ℝ)⁻¹ * Q')
  have dU : U.natDegree ≤ m := natDegree_mul_le_of_le dW ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans deg.le))
  refine ⟨U.coeff, by simp [U, Q', W0, ne], fun {i} l => ?_, fun ζ => ?_, fun a => ?_⟩
  · refine (abs_coeff_mul_le (K' := 2 ^ r) lW (fun i => ?_) i).trans ?_
    · rw [coeff_C_mul, abs_mul, abs_inv, Q0, inv_mul_le_iff₀ (by positivity), coeff_map]
      exact (lQ i).trans_eq (by ring)
    · rw [← mul_assoc, ← exp_nat_mul, Z.pos_pow, mul_neg, mul_left_comm β]
      gcongr ?_ * _; exact le_trans (by gcongr) k2
  · have : aeval (translate θ) U Φ = 0 := by simp only [U]; rw [mul_comm, map_mul, Module.End.mul_apply, kW, map_zero]
    simpa [aeval_eq_sum_range' (Nat.lt_succ_of_le dU)] using congrFun this ζ
  · let V : ℤ[X] := ∑ i ∈ range (E.d + 1), monomial i ⌊a / Q.coeff 0 * W.coeff i⌋
    have cV (i) : V.coeff i = ⌊a / Q.coeff 0 * W.coeff i⌋ := by
      simp only [V, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
      split_ifs with l
      · rfl
      · simp [coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega)]
    refine ⟨V * Q, dvd_mul_left _ _, natDegree_mul_le_of_le
      (natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 m)) deg.le, fun i l => ?_⟩
    have e : (V * Q).map (Int.castRingHom ℝ) - C a * U = (V.map (Int.castRingHom ℝ) - C (a / Q.coeff 0) * W) * Q' := by
      simp only [U, Q', Polynomial.map_mul, div_eq_mul_inv, C_mul]; ring
    have one : 1 ≤ exp |β * Z.pos θ| := one_le_exp (abs_nonneg _)
    have := abs_coeff_mul_le (V := V.map (Int.castRingHom ℝ) - C (a / Q.coeff 0) * W) (W := Q') (K := 1) (K' := 2 ^ r * exp |β * Z.pos θ| ^ r)
      (ρ := exp |β * Z.pos θ|) (fun i => by
        rw [coeff_sub, coeff_map, coeff_C_mul, cV, eq_intCast, abs_sub_comm, Int.self_sub_floor, Int.abs_fract, one_mul]
        exact (Int.fract_lt_one _).le.trans (one_le_pow₀ one))
      (fun i => by rw [coeff_map]; exact (lQ i).trans (by gcongr; exacts [le_abs_self _, neg_le_abs _])) i
    rw [← e, coeff_sub, coeff_map, coeff_C_mul] at this
    calc _ ≤ (m + 1) * (1 * (2 ^ r * exp |β * Z.pos θ| ^ r) * exp |β * Z.pos θ| ^ m) := this.trans (by gcongr)
      _ = (m + 1) * 2 ^ r * exp ((r + m) * |β| * |Z.pos θ|) := by rw [mul_assoc _ |β|, ← abs_mul, add_mul (r : ℝ), exp_add, exp_nat_mul, exp_nat_mul]; ring
      _ ≤ _ := by gcongr

end GaussianFoundations.SlidingFunctions.Max
