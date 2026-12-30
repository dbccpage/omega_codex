import Gln.Reciprocity.FontaineMazur.Local.Parameters.Separation
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

open NumberField Polynomial Filter Topology MeasureTheory FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters.Artin

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]

theorem exists_equiv_rootSet {F ι : Type} [NormedField F] [Fintype ι] (e : Ω →+* F) {g : ℚ[X]} (monic : g.Monic)
    (deg : g.natDegree = Fintype.card ι) {α : ι → Ω} {ε : ℝ} (nonneg : 0 ≤ ε) (apart : Pairwise fun i k => 2 * ε ≤ dist (e (α i)) (e (α k)))
    (small : ∀ i, ‖e (aeval (α i) g)‖ < ε ^ Fintype.card ι) :
    ∃ β : ι ≃ g.rootSet Ω, ∀ ψ : Gal(Ω/ℚ), (∀ x, ‖e (ψ x)‖ = ‖e x‖) → ∀ i k, ψ (α i) = α k → ψ • β i = β k := by
  have close (i) : ∃ x : g.rootSet Ω, ‖e (α i - x)‖ < ε := by
    by_contra! far
    refine (small i).not_ge ?_
    rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots_of_monic monic, ← deg, ← IsAlgClosed.card_aroots_eq_natDegree (B := Ω)]
    replace far (x) (hx : x ∈ g.aroots Ω) : ε ≤ ‖e (α i - x)‖ := far ⟨x, mem_rootSet.2 (mem_aroots.1 hx)⟩
    generalize g.aroots Ω = s at far
    induction s using Multiset.induction with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.forall_mem_cons] at far
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul]
      exact mul_le_mul far.1 (ih far.2) (by positivity) (norm_nonneg _)
  choose β near using close
  have unique {i k} (h : ‖e (α i - β k)‖ < ε) : i = k := by_contra fun ne => by
    have h' := near k
    rw [map_sub, ← dist_eq_norm] at h h'
    linarith [apart ne, dist_triangle_right (e (α i)) (e (α k)) (e (β k))]
  have bij : Function.Bijective β := Function.Injective.bijective_of_nat_card_le (fun i k h => unique (h ▸ near i))
    ((g.ncard_rootSet_le Ω).trans (by simp [deg]))
  refine ⟨.ofBijective β bij, fun ψ iso i k move => ?_⟩
  obtain ⟨l, hl⟩ := bij.2 (ψ • β i)
  obtain rfl : k = l := unique (by rw [hl, ← move, rootSet.coe_smul, AlgEquiv.smul_def, ← map_sub, iso]; exact near i)
  exact hl.symm

noncomputable def spread {d : ℕ} (c : Fin d → ℚ) (L : ℕ) : ℚ[X] := ∏ i : Fin d, (X - C (L * i : ℚ)) + ∑ k, C (c k) * X ^ k.val

theorem spread_monic {d : ℕ} (c : Fin d → ℚ) (L : ℕ) : (spread c L).Monic ∧ (spread c L).natDegree = d := by
  have monic := monic_prod_of_monic .univ _ fun (i : Fin d) _ => monic_X_sub_C (L * i : ℚ)
  have deg := (natDegree_finsetProd_X_sub_C_eq_card .univ fun i : Fin d => (L * i : ℚ)).trans (Finset.card_fin d)
  have lt := (degree_sum_fin_lt c).trans_eq ((degree_eq_iff_natDegree_eq monic.ne_zero).2 deg).symm
  exact ⟨monic.add_of_left lt, (natDegree_add_eq_left_of_degree_lt lt).trans deg⟩

omit [IsAlgClosed Ω] in
theorem map_aeval_spread {F : Type} [Field F] (e : Ω →+* F) {d : ℕ} (c : Fin d → ℚ) (L : ℕ) (x : Ω) :
    e (aeval x (spread c L)) = ∏ i : Fin d, (e x - L * i) + ∑ k, c k * e x ^ k.val := by
  simp [spread]

theorem eventually_real {d : ℕ} (c : Fin d → ℚ) :
    ∀ᶠ L in atTop, ∀ (σ : Ω →+* ℂ) (ψ : Gal(Ω/ℚ)), ComplexEmbedding.IsConj σ ψ → ∀ x : (spread c L).rootSet Ω, ψ • x = x := by
  have lim (i : Fin d) : Tendsto (fun L : ℝ => (∑ k, c k * (L * i) ^ k.val) / L ^ d) atTop (𝓝 0) := by
    simp only [Finset.sum_div, mul_comm _ (i : ℝ), mul_pow, ← mul_assoc, mul_div_assoc]
    simpa using tendsto_finsetSum .univ fun (k : Fin d) _ => (tendsto_pow_div_pow_atTop_zero k.2).const_mul (c k * (i : ℝ) ^ k.val)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i =>
    (lim i).norm.eventually_lt_const (u := (2 ^ d)⁻¹) (by simp)))] with L ⟨pos, small⟩ σ ψ conj
  refine (exists_equiv_rootSet σ (spread_monic c L).1 (α := fun i : Fin d => L * i) (ε := L / 2) (by simp [spread_monic]) (by positivity)
    (fun i k ne => ?_) fun i => ?_).elim fun β h => β.surjective.forall.2 fun i => h ψ (fun x => by simp [conj.eq]) i i (by simp)
  · have : (1 : ℝ) ≤ ‖((i : ℕ) - (k : ℕ) : ℂ)‖ :=
      (Nat.pairwise_one_le_dist (Fin.val_ne_of_ne ne)).trans_eq ((Complex.isometry_ofReal.dist_eq i k).symm.trans (dist_eq_norm ..))
    simp only [map_mul, map_natCast, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_natCast]
    nlinarith
  · have := small i
    rw [norm_div, norm_pow, Real.norm_natCast, div_lt_iff₀' (by positivity), ← Complex.norm_real] at this
    rw [map_aeval_spread, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), div_pow, div_eq_mul_inv]
    simpa using this

variable [IsGalois ℚ Ω]

theorem exists_real_polynomial {ℓ : ℕ} [prime : Fact ℓ.Prime] (e : Ω →+* PadicAlgCl ℓ) {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ))) :
    ∃ g : ℚ[X], (∀ (σ : Ω →+* ℂ) (ψ : Gal(Ω/ℚ)), ComplexEmbedding.IsConj σ ψ → ∀ x : g.rootSet Ω, ψ • x = x) ∧
      ∀ ψ : Gal(Ω/ℚ), (∀ x, ‖e (ψ x)‖ = ‖e x‖) → fixedCount H ψ = Nat.card {x : g.rootSet Ω // ψ • x = x} := by
  have := H.quotient_finite_of_isOpen hH
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  obtain ⟨a, rfl, deg⟩ : ∃ a : Ω, H = MulAction.stabilizer Gal(Ω/ℚ) a ∧ (minpoly ℚ a).natDegree = H.index := by
    obtain ⟨K, rfl⟩ : ∃ K : IntermediateField ℚ Ω, K.fixingSubgroup = H :=
      ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩⟩
    have := (InfiniteGalois.isOpen_iff_finite K).1 hH
    obtain ⟨a, rfl⟩ : ∃ a : Ω, .adjoin ℚ {a} = K :=
      let ⟨a, ha⟩ := @Field.exists_primitive_element ℚ K _ _ K.algebra' this (IntermediateField.isSeparable_tower_bot ℚ K)
      ⟨a, (IntermediateField.lift_adjoin_simple ℚ K a).symm.trans ((congrArg _ ha).trans (IntermediateField.lift_top ℚ K))⟩
    exact ⟨a, Subgroup.ext fun g => (IntermediateField.mem_fixingSubgroup_iff _ g).trans
      ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ g).trans (by simp)),
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).symm.trans (IntermediateField.finrank_eq_fixingSubgroup_index _ _)⟩
  let α := MulAction.ofQuotientStabilizer Gal(Ω/ℚ) a
  let c (k : Fin (minpoly ℚ a).natDegree) := (minpoly ℚ a).coeff k
  have root (x) : aeval (α x) (spread c 0) = 0 := by
    have : spread c 0 = minpoly ℚ a :=
      Eq.trans (by simp [spread, c, Finset.sum_range]) (minpoly.monic (Algebra.IsIntegral.isIntegral a)).as_sum.symm
    induction x using QuotientGroup.induction_on with
    | H g => rw [this]; exact minpoly.aeval_algHom ℚ g.toAlgHom a
  obtain ⟨ε, pos, apart⟩ : ∃ ε > 0, Pairwise fun x y => 2 * ε ≤ dist (e (α x)) (e (α y)) :=
    Eventually.exists_gt <| eventually_all.2 fun x => eventually_all.2 fun y => eventually_imp_distrib_left.2 fun ne =>
      ((continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)).eventually_le_const
        (dist_pos.2 (e.injective.ne ((MulAction.injective_ofQuotientStabilizer _ a).ne ne)))
  have lim (x) : Tendsto (fun N => e (aeval (α x) (spread c (ℓ ^ N)))) atTop (𝓝 0) := by
    have small : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    rw [← map_zero e, ← root x]
    simp only [map_aeval_spread, Nat.cast_pow, Nat.cast_zero]
    exact (tendsto_finsetProd _ fun i _ => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const _).const_sub _).add_const _
  obtain ⟨N, real, small⟩ := (((tendsto_pow_atTop_atTop_of_one_lt prime.out.one_lt).eventually (eventually_real (Ω := Ω) c)).and
    (eventually_all.2 fun x => (lim x).norm.eventually_lt_const (norm_zero.trans_lt (pow_pos pos (Fintype.card (_ ⧸ MulAction.stabilizer Gal(Ω/ℚ) a)))))).exists
  obtain ⟨β, hβ⟩ := exists_equiv_rootSet e (spread_monic c _).1 ((spread_monic c _).2.trans (deg.trans Nat.card_eq_fintype_card)) pos.le apart small
  exact ⟨_, real, fun ψ iso => Nat.card_congr (β.subtypeEquiv fun x => by
    rw [hβ ψ iso x (ψ • x) (MulAction.ofQuotientStabilizer_smul _ a ψ x).symm, β.apply_eq_iff_eq])⟩

theorem exists_constituents (Γ Y : Type) [Group Γ] [Finite Y] [MulAction Γ Y] :
    ∃ (r : ℕ) (n : Fin r → ℕ) (B : ∀ i, Γ →* Matrix (Fin (n i)) (Fin (n i)) ℂ),
      (∀ i, 0 < n i ∧ Submodule.span ℂ (.range (B i)) = ⊤ ∧ ∀ g, (∀ y : Y, g • y = y) → B i g = 1) ∧
      ∀ g, Nat.card {y : Y // g • y = y} = ∑ i, (B i g).trace := by
  classical
  let := Fintype.ofFinite Y
  let π := MulAction.toPermHom Γ Y
  let e := Fintype.equivFin Y
  let M : Equiv.Perm Y →* Matrix Y Y ℂ := Matrix.permMatrixHom
  have trace : Character.IsTrace π.range fun g => if g ∈ π.range then (M g).trace else 0 := ⟨fun _ => (if_neg ·), _,
    ((Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp M).comp π.range.subtype, fun g => (if_pos g.2).trans (e.symm.sum_comp _).symm⟩
  obtain ⟨r, χ, hχ, sum⟩ := trace.exists_eq_sum
  choose n pos ρ span eq using fun i => (hχ i).1.exists_rep
  refine ⟨r, n, fun i => (ρ i).comp π.rangeRestrict, fun i => ⟨pos i, (congrArg _ (π.rangeRestrict_surjective.range_comp _)).trans (span i),
    fun g fix => (congrArg (ρ i) (Subtype.ext (Equiv.ext fix))).trans (map_one _)⟩, fun g => ?_⟩
  simp only [MonoidHom.comp_apply, ← eq]
  rw [← Finset.sum_apply, ← sum]
  refine ((if_pos (π.rangeRestrict g).2).trans ((Matrix.trace_permutation (π g)⁻¹).trans (congrArg _ ?_))).symm
  exact Nat.card_congr (.subtypeEquivRight fun y => Equiv.Perm.inv_eq_iff_eq.trans eq_comm)

structure IsEven {n : ℕ} (B : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℂ) : Prop where
  pos : 0 < n
  span : Submodule.span ℂ (.range B) = ⊤
  smooth : ∀ᶠ g in 𝓝 1, B g = 1
  conj : ∀ (σ : Ω →+* ℂ) c, ComplexEmbedding.IsConj σ c → B c = 1

theorem isLocallyConstant_of_smooth {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] [Monoid M] {B : Γ →* M}
    (smooth : ∀ᶠ g in 𝓝 1, B g = 1) : IsLocallyConstant B :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g => (((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually smooth).mono
    fun y h => by rw [← mul_inv_cancel_left g y, map_mul, h, mul_one]

theorem exists_isometric {p : Nat.Primes} [Fact (p : ℕ).Prime] (𝔓 : PrimeAbove Ω p) :
    ∃ e : Ω →+* PadicAlgCl p, ∀ (φ : 𝔓.group) x, ‖e (φ.val x)‖ = ‖e x‖ := by
  obtain ⟨E⟩ : Nonempty (AtEll.Embedding p 𝔓) := AtEll.nonempty_embedding (𝔓 := 𝔓) rfl
  refine ⟨E.e, fun φ x => ?_⟩
  obtain ⟨g, eq⟩ := E.exists_restrict_eq φ
  rw [← eq, Local.Periods.restrict_apply, AtEll.norm_galois]

theorem integral_fixedCount_eq {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {j : ℕ} {t t' : 𝔓.group → ℂ} (cont : Continuous t) (cont' : Continuous t')
    (h : ∀ n (B : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℂ), IsEven B → ∫ φ, t φ * (B φ).trace ∂𝔓.measure j = ∫ φ, t' φ * (B φ).trace ∂𝔓.measure j)
    {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ))) :
    ∫ φ, t φ * fixedCount H φ.val ∂𝔓.measure j = ∫ φ, t' φ * fixedCount H φ.val ∂𝔓.measure j := by
  have := Fact.mk p.2
  obtain ⟨e, iso⟩ := exists_isometric 𝔓
  obtain ⟨g, real, count⟩ := exists_real_polynomial e hH
  obtain ⟨r, n, B, hB, sum⟩ := exists_constituents Gal(Ω/ℚ) (g.rootSet Ω)
  have even (i) : IsEven (B i) := ⟨(hB i).1, (hB i).2.1, (eventually_all.2 fun x : g.rootSet Ω =>
    ((stabilizer_isOpen_of_isIntegral (K := ℚ) x.1).eventually_mem (one_mem _)).mono fun ψ k => show ψ • x = x from Subtype.ext k).mono (hB i).2.2,
    fun σ c conj => (hB i).2.2 c (real σ c conj)⟩
  have int {t : 𝔓.group → ℂ} (cont : Continuous t) (i) (_ : i ∈ Finset.univ) : Integrable (fun φ => t φ * (B i φ).trace) (𝔓.measure j) :=
    PrimeAbove.integrable (cont.mul ((isLocallyConstant_of_smooth (even i).smooth).continuous.comp continuous_subtype_val).matrix_trace)
  simp only [count _ (iso _), sum, Finset.mul_sum, integral_finsetSum _ (int cont), integral_finsetSum _ (int cont'), h _ _ (even _)]

end FontaineMazurTheory.Automorphy.Parameters.Artin
