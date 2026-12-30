import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Lagrange

noncomputable section

namespace SteinbergRankThree.Coordinates
open Real MvPolynomial Finset

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {z : Fin 3 → F} {m d k k' : ℕ} {M r : ℝ}
  {f g χ : Pol F} {S : Type} {a : S → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]}

structure ProductDegreeSizeBoundCost (z : Fin 3 → F) (m d : ℕ) (M : ℝ) (k : ℕ) (f : Pol F) : Prop where
  degree (j) : f.degreeOf j ≤ k * d
  size : size z m 1 f ≤ M ^ k

namespace ProductDegreeSizeBoundCost

theorem one : ProductDegreeSizeBoundCost z m d M 0 1 := ⟨by simp, by simp⟩

omit [IsUltrametricDist F] in
theorem mono (h : ProductDegreeSizeBoundCost z m d M k f) (c : 1 ≤ M) (l : k ≤ k') : ProductDegreeSizeBoundCost z m d M k' f :=
  ⟨fun j => by grw [h.degree, l], h.size.trans (pow_le_pow_right₀ c l)⟩

theorem mul (h : ProductDegreeSizeBoundCost z m d M k f) (h' : ProductDegreeSizeBoundCost z m d M k' g) : ProductDegreeSizeBoundCost z m d M (k + k') (f * g) :=
  ⟨fun j => by grw [degreeOf_mul_le, h.degree, h'.degree, add_mul],
    size_mul_le.trans (pow_add M k k' ▸ mul_le_mul h.size h'.size size_nonneg (size_nonneg.trans h.size))⟩

theorem sub (h : ProductDegreeSizeBoundCost z m d M k f) (h' : ProductDegreeSizeBoundCost z m d M k g) : ProductDegreeSizeBoundCost z m d M k (f - g) :=
  ⟨fun j => (degreeOf_sub_le ..).trans (max_le (h.degree j) (h'.degree j)), size_sub_le.trans (max_le h.size h'.size)⟩

theorem prod (s : Finset S) {k : S → ℕ} {f : S → Pol F} (h : ∀ i, ProductDegreeSizeBoundCost z m d M (k i) (f i)) : ProductDegreeSizeBoundCost z m d M (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ H => rw [sum_cons, prod_cons]; exact (h i).mul H

theorem pow (h : ProductDegreeSizeBoundCost z m d M k f) (n : ℕ) : ProductDegreeSizeBoundCost z m d M (n * k) (f ^ n) := by simpa using prod (range n) fun _ => h

theorem sum (p : 1 ≤ M) {s : Finset S} {c : S → F} {f : S → Pol F} (l : ∀ i, ‖c i‖ ≤ 1) (h : ∀ i ∈ s, ProductDegreeSizeBoundCost z m d M k (f i)) :
    ProductDegreeSizeBoundCost z m d M k (∑ i ∈ s, c i • f i) :=
  ⟨fun j => (degreeOf_sum_le ..).trans (Finset.sup_le fun i u => by grw [smul_eq_C_mul, degreeOf_C_mul_le, (h i u).degree]),
    size_sum_le (by positivity) fun i u => (size_smul _).trans_le ((mul_le_of_le_one_left size_nonneg (l i)).trans (h i u).size)⟩

omit [IsUltrametricDist F] in
theorem of_below (b : f ∈ below F (k * d + 1 : ℕ)) (l : Coordinates.size z m 1 f ≤ M ^ k) : ProductDegreeSizeBoundCost z m d M k f :=
  ⟨fun j => degreeOf_le_iff.2 fun n s => Nat.le_of_lt_succ (Nat.cast_lt.1 (mem_below.1 b n (mem_support_iff.1 s) j)), l⟩

theorem shifted (h : ProductDegreeSizeBoundCost z m d M k f) {a} (c : a ∈ matricesWithRowsInSubgroup m) : ProductDegreeSizeBoundCost z m d M k (shifted (site z a) f) :=
  of_below (shifted_mem_below (mem_below_of_degreeOf fun j => Nat.cast_lt.2 (Nat.lt_succ_of_le (h.degree j))) _) ((size_shifted_site c).trans_le h.size)

end ProductDegreeSizeBoundCost

structure IsPeak (z : Fin 3 → F) (m d : ℕ) (M r : ℝ) (χ : Pol F) : Prop where
  productDegreeSizeBound₂Cost : ProductDegreeSizeBoundCost z m d M 1 χ
  decay (j) : ProductDegreeSizeBoundCost z m d M 1 (X j * χ)
  one : eval 0 χ = 1
  small : ∀ a ∈ matricesWithRowsInSubgroup m, (∃ j, r ≤ ‖a j‖) → ‖eval (site z a) χ‖ ≤ 1 / 2

private theorem one_lt_ell : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 Datum.prime.out.one_lt

theorem exists_peak (B : ℝ) (p : 0 < r) : ∃ M ≥ (1 : ℝ), ∃ d : ℕ,
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (z : Fin 3 → F), HasBoundedDistortion z B →
    ∀ m, ∃ χ, IsPeak z m (d * ℓ ^ (3 * m)) M r χ := by
  have L := one_lt_ell
  obtain ⟨C, c, H⟩ := exists_lagrange_le (le_refl B)
  obtain ⟨s, l⟩ := pow_unbounded_of_one_lt (max B (2 * C ^ 3 * B ^ 2 / r)) L
  rw [max_lt_iff] at l
  obtain ⟨M, o, H'⟩ := exists_lagrange_le l.1.le
  refine ⟨M ^ 3, one_le_pow₀ o, ℓ ^ (3 * s), fun F _ _ _ z h m => ?_⟩
  have b := h.pos
  have zero : node m 0 = 0 := by ext; simp [node]
  replace H := H F z h m s 0 (NeZero.pos _)
  replace H' := H' F z h m s 0 (NeZero.pos _)
  have D := natDegree_lagrange_lt z (m := m) (s := s) (NeZero.pos _)
  have one : (lagrange z m s 0).eval (dot z (node m 0)) = 1 :=
    Lagrange.eval_basis_self (v := fun i => dot z (node m i)) (h.injective.comp (node_injective m)).injOn (mem_range.2 (NeZero.pos _))
  simp only [zero, sub_zero, map_zero, div_self (by positivity : (ℓ : ℝ) ^ s ≠ 0), one_pow, mul_one] at H H' one
  generalize lagrange z m s 0 = q at H H' D one
  have K (e : Fin 3 → ℕ) (l : ∀ j, e j ≤ 1) : ProductDegreeSizeBoundCost z m (ℓ ^ (3 * s) * ℓ ^ (3 * m)) (M ^ 3) 1 (pure₃ fun j => .X ^ e j * q) := by
    refine .of_below (pure₃_mem_below fun j => Nat.cast_lt.2 ?_) (size_one_le_iff.2 fun a A n => ?_)
    · rw [mul_add, pow_add] at D
      grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_X_pow, l]; linarith
    rw [shifted_pure₃, coeff_pure₃, norm_prod, pow_one, ← Fin.prod_const]
    gcongr with j
    have u (n) : ‖(q.taylor (dot z (a j))).coeff n‖ ≤ M := by grw [← H' _ (A j) n, ← le_max_left, one_mul]
    obtain k | k := Nat.le_one_iff_eq_zero_or_eq_one.1 (l j)
    · rw [k, pow_zero, one_mul]; exact u _
    grw [k, pow_one, Polynomial.taylor_mul, Polynomial.taylor_X, add_mul, Polynomial.coeff_add, IsUltrametricDist.norm_add_le_max, site_apply]
    refine max_le ?_ (by grw [Polynomial.coeff_C_mul, norm_mul, ← H' _ (A j) (n j), ← le_max_right])
    cases n j
    · rw [Polynomial.coeff_X_mul_zero, norm_zero]; positivity
    · rw [Polynomial.coeff_X_mul]; exact u _
  have V (v : Fin 3 → F) : eval v (pure₃ fun _ => q) = ∏ j, q.eval (v j) := by
    rw [← coeff_zero_shifted, shifted_pure₃, coeff_pure₃]; simp
  refine ⟨pure₃ fun _ => q, by simpa using K 0 (by simp), fun j => ?_, by simp only [V, Pi.zero_apply, one, prod_const_one], fun a A ⟨j, far⟩ => ?_⟩
  · convert K (fun i => if i = j then 1 else 0) fun i => by split_ifs <;> simp
    simp only [pure₃, map_mul, map_pow, prod_mul_distrib]; simp
  · replace H (j) := H _ (A j) 0
    simp only [pow_zero, mul_one, Polynomial.taylor_coeff_zero] at H
    have u (j) : ‖q.eval (dot z (a j))‖ ≤ C := le_of_mul_le_mul_right (by grw [← H j, ← le_max_left, mul_comm]) (by positivity : 0 < B / ℓ ^ s)
    have v : ‖q.eval (dot z (a j))‖ ≤ B * (C * (B / ℓ ^ s)) / r := by grw [le_div_iff₀' p, ← H j, ← le_max_right, far, (h _).2, mul_assoc]
    rw [V, norm_prod, Fin.prod_univ_succAbove _ j, Fin.prod_univ_two]
    simp only [site_apply]
    grw [v, u, u, ← l.2]; exact le_of_eq (by field_simp)

theorem finite_of_separated (p : 0 < r) (A : ∀ s, a s ∈ matricesWithRowsInSubgroup m) (sep : Pairwise fun s t => ∃ j, r ≤ ‖a s j - a t j‖) : Finite S := by
  have L := one_lt_ell
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (ℓ ^ m / r) L
  choose k c e using fun s j => exists_node (A s j) n
  refine .of_injective (fun s j => Fin.mk _ (c s j)) fun s t q => sep.eq fun ⟨j, far⟩ => far.not_gt ?_
  refine lt_of_le_of_lt ?_ ((div_lt_comm₀ p (by positivity)).1 l)
  convert (IsUltrametricDist.norm_add_le_max ..).trans (max_le (e s j) ((norm_neg _).trans_le (e t j))) using 2
  rw [Fin.mk.inj (congrFun q j)]; abel

namespace IsPeak
variable (P : IsPeak z m d M r χ) (o : 1 ≤ M) (A : ∀ s, a s ∈ matricesWithRowsInSubgroup m) (sep : Pairwise fun s t => ∃ j, r ≤ ‖a s j - a t j‖)
  [Fintype S] [DecidableEq S]
include P o A sep

theorem exists_values {y : S → F} (l : ‖y‖ ≤ 1) : ∃ f, ProductDegreeSizeBoundCost z m d M 1 f ∧ ∀ s, eval (site z (a s)) f = y s := by
  let T : Matrix S S F := .of fun s t => eval (site z (a s - a t)) χ
  have u (s t) : ‖(1 - T) s t‖ ≤ 1 / 2 := by
    obtain rfl | n := eq_or_ne s t
    · simp only [T, Matrix.sub_apply, Matrix.of_apply, sub_self, map_zero, P.one]; simp
    · rw [Matrix.sub_apply, Matrix.one_apply_ne n, zero_sub, norm_neg]; exact P.small _ (sub_mem (A s) (A t)) (sep n)
  have K (c : S → F) : ‖c‖ ≤ ‖T.mulVec c‖ := by
    have : ‖c‖ ≤ max ‖T.mulVec c‖ (1 / 2 * ‖c‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => by
      have e : c s = T.mulVec c s + (1 - T).mulVec c s := by simp [Matrix.sub_mulVec]
      grw [e, IsUltrametricDist.norm_add_le_max]
      exact max_le_max (norm_le_pi_norm ..) (Maass.Adic.norm_dotProduct_le (by positivity) (norm_nonneg _) (u s) (norm_le_pi_norm c))
    rcases le_max_iff.1 this with k | k <;> linarith [norm_nonneg (T.mulVec c)]
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective (f := T.mulVecLin)).1
    ((injective_iff_map_eq_zero _).2 fun c (e : T.mulVec c = 0) => by simpa [e] using K c) y
  refine ⟨_, .sum o (s := univ) (fun s => (norm_le_pi_norm c s).trans ((K c).trans l)) fun s _ => P.productDegreeSizeBound₂Cost.shifted (neg_mem (A s)), fun s => ?_⟩
  simp [eval_shifted, T, Matrix.mulVec, dotProduct, mul_comm, sub_eq_add_neg]

theorem exists_jet (n : ℕ) (s : S) (e : Fin 3 →₀ ℕ) (l : e.degree < n) : ∃ f, ProductDegreeSizeBoundCost z m d M (4 * n) f ∧
    ∀ t e', e'.degree < n → (shifted (site z (a t)) f).coeff e' = if s = t ∧ e = e' then 1 else 0 := by
  obtain ⟨ψ, c, V⟩ := P.exists_values o A sep (y := Pi.single s 1) (by simp [Pi.norm_single])
  let τ := shifted (site z (-a s))
  let φ := τ χ * ψ
  have v (t) : eval (site z (a t)) φ = if s = t then 1 else 0 := by
    split_ifs with q
    · simp only [φ, τ, map_mul, eval_shifted, V, q, map_neg, add_neg_cancel, P.one, Pi.single_eq_same, mul_one]
    · simp [φ, V, q]
  have b : ProductDegreeSizeBoundCost z m d M 2 φ := (P.productDegreeSizeBound₂Cost.shifted (neg_mem (A s))).mul c
  let U := ∑ k ∈ range (n + 1), ((n + n).choose (n + k) : F) • (φ ^ k * (1 - φ) ^ (n - k))
  have u : ProductDegreeSizeBoundCost z m d M (2 * n) U := .sum o (fun _ => IsUltrametricDist.norm_natCast_le_one ..) fun k l =>
    ((b.pow k).mul (((ProductDegreeSizeBoundCost.one.mono o zero_le_two).sub b).pow _)).mono o (by rw [mem_range] at l; omega)
  have dvd : (1 - φ) ^ n ∣ 1 - φ ^ n * U := by
    have E := add_pow φ (1 - φ) (n + n)
    rw [add_sub_cancel, one_pow, add_assoc, sum_range_add] at E
    convert_to _ ∣ ∑ k ∈ range n, φ ^ k * (1 - φ) ^ (n + n - k) * ((n + n).choose k : Pol F)
    · refine sub_eq_of_eq_add (E.trans (congrArg _ ?_))
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [Nat.add_sub_add_left, Nat.cast_smul_eq_nsmul]; ring
    · exact dvd_sum fun k l => ((pow_dvd_pow _ (by rw [mem_range] at l; omega)).mul_left _).mul_right _
  refine ⟨τ (monomial e 1) * (φ ^ n * U), ?_, fun t e' l => ?_⟩
  · have k := (((((ProductDegreeSizeBoundCost.prod univ fun j => (P.decay j).pow (e j)).mul (P.productDegreeSizeBound₂Cost.pow (n - e.degree))).shifted (neg_mem (A s))).mul (c.pow n)).mul u)
    simp only [mul_one, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' l.le] at k
    convert k using 1
    · ring
    · simp [φ, τ, monomial_eq, mul_pow, mul_assoc]
  have Z {g f : Pol F} (v : eval (site z (a t)) g = 0) (d : g ^ n ∣ f) : (shifted (site z (a t)) f).coeff e' = 0 := by
    refine (mem_pow_idealOfVars_iff' n _).1 (Ideal.mem_of_dvd _ (map_dvd _ d) ?_) e' l
    rw [map_pow, ← pow_one (idealOfVars _ _)]
    refine Ideal.pow_mem_pow ((mem_pow_idealOfVars_iff' 1 _).2 fun x k => ?_) n
    rwa [(Finsupp.degree_eq_zero_iff x).1 (Nat.lt_one_iff.1 k), coeff_zero_shifted]
  obtain rfl | q := eq_or_ne s t
  · have := Z (by simp [v]) (dvd.mul_left (τ (monomial e 1)))
    rw [mul_sub, map_sub, coeff_sub, sub_eq_zero] at this
    rw [← this]; simp [τ, shifted_shifted]
  · rw [Z (g := φ) (by simp [v, q]) ((dvd_mul_right ..).mul_left _)]; simp [q]

end IsPeak

theorem exists_interpolate (B : ℝ) {r : ℝ} (p : 0 < r) : ∃ C ≥ (1 : ℝ),
    ∀ (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (z : Fin 3 → F), HasBoundedDistortion z B →
    ∀ (m n : ℕ) {S : Type} (a : S → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]), (∀ s, a s ∈ matricesWithRowsInSubgroup m) → (Pairwise fun s t => ∃ j, r ≤ ‖a s j - a t j‖) →
    ∃ L : (S × (Fin 3 →₀ ℕ) → F) →ₗ[F] Pol F, ∀ y, L y ∈ below F (C * n * ℓ ^ (3 * m)) ∧
      (∀ s e, e.degree < n → (shifted (site z (a s)) (L y)).coeff e = y (s, e)) ∧
      ∀ t ≥ 0, (∀ s e, e.degree < n → ‖y (s, e)‖ ≤ t) → size z m 1 (L y) ≤ exp (C * n) * t := by
  obtain ⟨C, c, D, H⟩ := exists_peak B p
  refine ⟨4 * C + 4 * D, by linarith [D.cast_nonneg (α := ℝ)], fun F _ _ _ z h m n S a A sep => ?_⟩
  classical
  obtain ⟨χ, P⟩ := H F z h m
  have := finite_of_separated p A sep
  have := Fintype.ofFinite S
  choose! f t J using P.exists_jet c A sep n
  obtain ⟨T, mem⟩ : ∃ T : Finset (Fin 3 →₀ ℕ), ∀ e, e ∈ T ↔ e.degree < n := (Finsupp.finite_of_degree_lt n).exists_finset
  refine ⟨∑ s, ∑ e ∈ T, (LinearMap.proj (s, e)).smulRight (f s e), fun y => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  refine ⟨sum_mem fun s _ => sum_mem fun e l => Submodule.smul_mem _ _ (mem_below_of_degreeOf fun j => ?_), fun s e l => ?_,
    fun u q b => size_sum_le (by positivity) fun s _ => size_sum_le (by positivity) fun e l => ?_⟩
  · rw [mem] at l
    have := Nat.zero_lt_of_lt l; have := NeZero.pos ℓ
    have : 0 < C * n * ℓ ^ (3 * m) := by positivity
    grw [(t s e l).degree j]; push_cast; linarith
  · simp only [map_sum, map_smul, coeff_sum, coeff_smul]
    rw [sum_congr rfl fun s' _ => sum_congr rfl fun e' k => by rw [J s' e' ((mem _).1 k) s e l]]
    simp [ite_and, mem, l]
  · rw [mem] at l
    rw [size_smul, mul_comm]
    refine mul_le_mul ((t s e l).size.trans ?_) (b s e l) (norm_nonneg _) (exp_nonneg _)
    calc _ ≤ exp C ^ (4 * n) := by gcongr; linarith [add_one_le_exp C]
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith [show (0 : ℝ) ≤ D * n by positivity]

end SteinbergRankThree.Coordinates
