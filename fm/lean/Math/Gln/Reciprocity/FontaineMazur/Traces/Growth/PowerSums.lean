import Gln.Reciprocity.FontaineMazur.Traces.Growth.House
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Growth

noncomputable section

open Real Filter NumberField Polynomial Asymptotics Finset

namespace FontaineMazurTheory.Traces.Growth

variable {n : Type} [Fintype n]

theorem norm_le_of_powerSums {K : Type} [NormedField K] [CharZero K] {α : n → K} {B : ℝ} (pos : 0 < B)
    (h : ∀ᶠ j : ℕ in atTop, ‖∑ i, α i ^ j‖ ≤ B ^ j) (i₀ : n) : ‖α i₀‖ ≤ B := by
  classical
  have key (t : Finset K) : (fun j : ℕ => ∑ i, α i ^ j * ∏ β ∈ t, (α i - β)) =O[atTop] (B ^ ·) := by
    induction t using Finset.cons_induction with
    | empty => exact .of_bound' (by simpa [abs_of_pos pos] using h)
    | cons β t _ ih =>
      have shift := ih.comp_tendsto (tendsto_add_atTop_nat 1)
      simp only [Function.comp_def, pow_succ'] at shift
      refine (shift.of_const_mul_right.sub (ih.const_mul_left β)).congr_left fun j => ?_
      simp only [prod_cons, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
  let t := (univ.image α).erase (α i₀)
  have eq (j : ℕ) : ∑ i, α i ^ j * ∏ β ∈ t, (α i - β) =
      (#{i | α i = α i₀} * ∏ β ∈ t, (α i₀ - β)) * α i₀ ^ j := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with same
    · rw [same, mul_comm]
    · rw [prod_eq_zero (i := α i) (by simp [t, same]) (sub_self _), mul_zero]
  have := (isBigO_const_mul_left_iff (mul_ne_zero (by simp)
    (prod_ne_zero_iff.2 fun β mem => sub_ne_zero.2 (ne_of_mem_erase mem).symm))).1 ((key t).congr_left eq)
  by_contra! lt
  exact (isLittleO_pow_pow_of_lt_left pos.le lt).not_isBigO (.of_forall fun _ => by positivity)
    (by simpa using this.norm_left)

theorem coeff_mem_of_powerSums {K : Type} [Field K] [CharZero K] {S : Subfield K} {α : n → K}
    (h : ∀ j, ∑ i, α i ^ j ∈ S) (k : ℕ) : (∏ i, (X - C (α i))).coeff k ∈ S := by
  have sign (k : ℕ) : (-1 : K) ^ k ∈ S := pow_mem (neg_mem (one_mem _)) _
  have key (k : ℕ) : MvPolynomial.aeval α (MvPolynomial.esymm n K k) ∈ S := by
    induction k using Nat.strong_induction_on with | _ k ih =>
    obtain rfl | ne := eq_or_ne k 0
    · simp
    have := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum n K k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
      MvPolynomial.aeval_X] at this
    rw [(eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 ne)).2 this]
    exact mul_mem (inv_mem (natCast_mem ..)) (mul_mem (sign _)
      (sum_mem fun a ha => mul_mem (mul_mem (sign _) (ih _ (mem_filter.1 ha).2)) (h _)))
  obtain le | lt := le_or_gt k (Fintype.card n)
  · have := Multiset.prod_X_sub_C_coeff (univ.val.map α) (k := k) (by simpa)
    rw [Multiset.map_map, ← MvPolynomial.aeval_esymm_eq_multiset_esymm n K] at this
    exact Eq.mpr (congrArg (· ∈ S) this) (mul_mem (sign _) (key _))
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa)]
    exact zero_mem _

theorem isIntegral_of_powerSums {F : Type} [Field F] [NumberField F] {α : n → F}
    (h : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∃ d : ℕ, 0 < d ∧ d ≤ exp (ε * j) ∧ IsIntegral ℤ (d * ∑ i, α i ^ j))
    (i₀ : n) : IsIntegral ℤ (α i₀) := by
  suffices ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (α i₀)‖ ≤ 1 by
    obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F
      (α i₀) fun v => (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).1
        (by simpa [FinitePlace.norm_embedding'] using this v)
    exact hx ▸ x.2
  refine fun v => le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  have := (FinitePlace.embedding (K := F) v).charZero_iff (RingHom.injective _) |>.1 inferInstance
  refine norm_le_of_powerSums (α := fun i => FinitePlace.embedding v (α i)) (by linarith) ?_ i₀
  filter_upwards [h _ (div_pos (log_pos hB) (degree_pos F))] with j ⟨d, pos, le, integral⟩
  have ne : (d : 𝓞 F) ≠ 0 := mod_cast pos.ne'
  have norm : Ideal.absNorm (v.maxPowDividing (.span {(d : 𝓞 F)})) ≤ d ^ Module.finrank ℚ F := by
    refine Nat.le_of_dvd (by positivity) ((Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.iInf_maxPowDividing_eq (by simpa using ne)).ge.trans (iInf_le _ v))).trans ?_)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have one := HeightOneSpectrum.embedding_mul_absNorm F v ne
  have small : ‖FinitePlace.embedding v (d * ∑ i, α i ^ j)‖ ≤ 1 :=
    FinitePlace.norm_le_one F v (⟨_, integral⟩ : 𝓞 F)
  simp only [map_mul, norm_mul, map_natCast, map_sum, map_pow] at one small
  replace small := mul_le_mul small ((Nat.cast_le (α := ℝ)).2 norm) (by positivity) zero_le_one
  rw [mul_right_comm, one, one_mul, one_mul, Nat.cast_pow] at small
  grw [small, le, ← exp_nat_mul, ← degree, ← mul_assoc, mul_div_cancel₀ _ (degree_pos F).ne', mul_comm,
    exp_nat_mul, exp_log (by linarith)]

variable [DecidableEq n] {E : Type} [Field E] [NumberField E]

theorem trace_map_pow {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix n n A) (j : ℕ) :
    (M.map f ^ j).trace = f (M ^ j).trace := by
  rw [← Matrix.map_pow, AddMonoidHom.map_trace]

theorem exists_map_eq_charpoly {ℓ : ℕ} [Fact ℓ.Prime] {ι : 𝓞 E →+* ℤ_[ℓ]} {N : Matrix n n ℤ_[ℓ]}
    (rational : ∀ j : ℕ, ∃ z z', z ≠ 0 ∧ (N ^ j).trace * ι z = ι z')
    (small : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∃ z z', z ≠ 0 ∧ (N ^ j).trace * ι z = ι z' ∧
      HouseLE z (ε * j)) : ∃ P : (𝓞 E)[X], P.map ι = N.charpoly := by
  obtain ⟨K, _, _, _, f, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K)
      (f : ℤ_[ℓ] →+* K), Function.Injective f :=
    ⟨AlgebraicClosure ℚ_[ℓ], inferInstance, inferInstance, inferInstance,
      (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom, (algebraMap ℚ_[ℓ] _).injective.comp Subtype.val_injective⟩
  let _ : Algebra E K := (IsFractionRing.lift (Eigenvalues.injective_of_charZero (f.comp ι))).toAlgebra
  have comm (x : 𝓞 E) : algebraMap E K x = f (ι x) := IsFractionRing.lift_algebraMap _ x
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (N.map f)
  have sums (j : ℕ) : ∑ i, α i ^ j = f (N ^ j).trace := by
    rw [← Eigenvalues.trace_pow hα, trace_map_pow]
  have coeff := coeff_mem_of_powerSums (S := (algebraMap E K).fieldRange) (α := α) fun j => by
    obtain ⟨z, z', ne, eq⟩ := rational j
    refine ⟨z' / z, ?_⟩
    rw [map_div₀, div_eq_iff (by simpa), sums, comm, comm, ← eq, map_mul]
  obtain ⟨P, hP, -, monic⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap E K) _).2 coeff) (monic_prod_X_sub_C α univ)
  let F := IntermediateField.adjoin E (Set.range α)
  have : FiniteDimensional E F := IntermediateField.finiteDimensional_adjoin <| Set.forall_mem_range.2
    fun i => ⟨P, monic, by rw [← eval_map, hP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)⟩
  have : NumberField F := .of_module_finite E F
  have integral (i) : IsIntegral ℤ (α i) := by
    refine (isIntegral_of_powerSums (F := F)
      (α := fun i => ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun ε pos => ?_) i).map
      (algebraMap F K).toIntAlgHom
    filter_upwards [small _ (div_pos pos (degree_pos E))] with j ⟨z, z', ne, eq, hz⟩
    obtain ⟨d, d_pos, ⟨y, hy⟩, le⟩ := hz.exists_dvd ne
    obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
    refine ⟨d, d_pos, ?_, ?_⟩
    · grw [le σ, hz σ, ← exp_add]
      exact le_of_eq (congrArg exp (by field [(degree_pos E).ne']))
    · refine (isIntegral_algHom_iff (algebraMap F K).toIntAlgHom (algebraMap F K).injective).1 ?_
      convert (RingOfIntegers.isIntegral (z' * y)).map (f.comp ι).toIntAlgHom using 1
      have : (d : K) = f (ι z) * f (ι y) := by simpa using congrArg (f.comp ι) hy
      simp [sums, this, ← eq]
      ring
  refine (lifts_iff_coeff_lifts (f := ι) _).2 fun k => ?_
  obtain ⟨c, hc⟩ := coeff k
  have : IsIntegral ℤ (algebraMap E K c) := hc ▸ isIntegral_coeff_prod _ _ (fun i _ k => by
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> apply_rules [IsIntegral.sub, isIntegral_one, isIntegral_zero]) k
  refine ⟨⟨c, (isIntegral_algHom_iff (algebraMap E K).toIntAlgHom (algebraMap E K).injective).1 this⟩,
    inj ((comm _).symm.trans (hc.trans ?_))⟩
  rw [← hα, Matrix.charpoly_map, coeff_map]

variable {M : Matrix n n (𝓞 E)} {t : ℝ}

theorem rootsLE_of_traces (h : ∀ᶠ j : ℕ in atTop, HouseLE (M ^ j).trace (j * t)) :
    RootsLE M.charpoly (exp t) := fun σ a root => by
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (M.map (σ.comp (algebraMap (𝓞 E) E)))
  rw [← Matrix.charpoly_map, hα, isRoot_prod] at root
  obtain ⟨i, -, root⟩ := root
  rw [← root_X_sub_C.1 root]
  refine norm_le_of_powerSums (exp_pos t) (h.mono fun j hj => ?_) i
  rw [← Eigenvalues.trace_pow hα, trace_map_pow, ← exp_nat_mul]
  exact hj σ

theorem rootsLE_pow (h : RootsLE M.charpoly (exp t)) (j : ℕ) :
    RootsLE (M ^ j).charpoly (exp (j * t)) := fun σ a root => by
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (M.map (σ.comp (algebraMap (𝓞 E) E)))
  rw [← Matrix.charpoly_map, Matrix.map_pow, Eigenvalues.charpoly_pow hα, isRoot_prod] at root
  obtain ⟨i, -, root⟩ := root
  rw [← root_X_sub_C.1 root, norm_pow, exp_nat_mul]
  refine pow_le_pow_left₀ (norm_nonneg _) (h σ _ ?_) j
  rw [← Matrix.charpoly_map, hα, isRoot_prod]
  exact ⟨i, mem_univ i, by simp⟩

theorem houseLE_coeff (h : RootsLE M.charpoly (exp t)) (i : ℕ) :
    HouseLE (M.charpoly.coeff i) ((Fintype.card n - i : ℕ) * t + Fintype.card n) := fun σ => by
  have := coeff_le_of_roots_le i M.charpoly_monic (IsAlgClosed.splits _)
    fun z hz => h σ z (isRoot_of_mem_roots hz)
  rw [coeff_map, M.charpoly_natDegree_eq_dim] at this
  refine this.trans ?_
  grw [exp_add, exp_nat_mul, Nat.choose_le_two_pow, ← exp_one_pow, ← exp_one_gt_two.le]
  simp

theorem houseLE_trace [Nonempty n] (h : RootsLE M.charpoly (exp t)) :
    HouseLE M.trace (t + Fintype.card n) := by
  simpa [M.trace_eq_neg_charpoly_coeff, Nat.sub_sub_self (Fintype.card_pos (α := n))] using
    (houseLE_coeff h (Fintype.card n - 1)).neg

end FontaineMazurTheory.Traces.Growth
