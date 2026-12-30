import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.CauchyProducts

noncomputable section

namespace DeRhamLocal.ExpansionAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_tau {n : ℕ} {c : ℕ → CyclotomicLayerField₂ p (n + 1) →ₗ[ℚ_[p]] ExtendedRobbaField p} {C δ : ℝ} (h1 : 1 ≤ C) (h2 : 0 < δ) (h3 : C * δ < 1)
    (c0 : ∀ a, c 0 a = a) (bd : ∀ i a, ‖c i a‖ ≤ C ^ i * ‖a‖)
    (hs : ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a, HasSum (fun i => cyclotomicCharSubOne g ^ i • c i a) (g • a.1))
    {X : ExtendedRobbaField p} (hX : ‖X‖ ≤ δ) : ∃ τ : CyclotomicLayerField₂ p (n + 1) →ₐ[ℚ_[p]] ExtendedRobbaField p, Continuous τ ∧
      (∀ a, HasSum (fun i => X ^ i * c i a) (τ a)) ∧ (∀ a, ‖τ a - a‖ ≤ C * ‖X‖ * ‖a‖) ∧
      τ ⟨_, res_period_mem_cyclotomicLayerField n⟩ = (1 + X) * res p (tI p) := by
  have hC : 0 ≤ C := zero_le_one.trans h1
  have hx : C * ‖X‖ < 1 := (mul_le_mul_of_nonneg_left hX hC).trans_lt h3
  have bd' : ∀ a i, ‖c i a‖ ≤ ‖a‖ * C ^ i := fun a i => mul_comm (C ^ i) ‖a‖ ▸ bd i a
  have sm : ∀ a, HasSum (fun i => X ^ i • c i a) (∑' i, X ^ i • c i a) := fun a =>
    (summable_norm_term (bd' a) hC hx).of_norm.hasSum
  have two : ∀ (a : CyclotomicLayerField₂ p (n + 1)) (m : ℚ_[p]), ‖m‖ ≤ 1 → (∀ g : PadicAbsoluteGaloisGroup₃ p, g • a.1 = (1 + cyclotomicCharSubOne g * m) • a.1) →
      ∑' i, X ^ i • c i a = a.1 + X * m • a.1 := fun a m hm ha => by
    let b : ℕ → ExtendedRobbaField p := fun i => if i = 0 then a.1 else if i = 1 then m • a.1 else 0
    have hb : ∀ (k : Type) [NormedField k] [NormedAlgebra k (ExtendedRobbaField p)] (x : k),
        HasSum (fun i => x ^ i • b i) (a.1 + x • m • a.1) := fun k _ _ x => by
      have := hasSum_sum_of_ne_finset_zero (f := fun i => x ^ i • b i) (s := {0, 1})
        (L := SummationFilter.unconditional ℕ) (fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [b, hi.1, hi.2])
      simpa [b] using this
    have e : ∀ i, c i a - b i = 0 := eq_zero_of_hasSum (p := p) (A := ‖a‖ + ‖a‖) (C := C) (fun i => by
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add (bd' a i) (le_trans ?_ (le_mul_of_one_le_right (norm_nonneg a) (one_le_pow₀ h1)))
      simp only [b]
      split_ifs
      · exact le_rfl
      · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg a) hm
      · simp) h2 fun g hg => by
        have := (hs g hg a).sub (hb _ (cyclotomicCharSubOne g))
        rw [ha, add_smul, one_smul, mul_smul, sub_self] at this
        exact hasSum_of_eq this fun i => smul_sub ..
    exact (hasSum_of_eq (hb _ X) fun i => by rw [sub_eq_zero.1 (e i)]).tsum_eq
  let τ₀ : CyclotomicLayerField₂ p (n + 1) →ₗ[ℚ_[p]] ExtendedRobbaField p :=
    { toFun a := ∑' i, X ^ i • c i a
      map_add' a b := (hasSum_of_eq ((sm a).add (sm b)) fun i => by rw [map_add, smul_add]).tsum_eq
      map_smul' r a := (hasSum_of_eq ((sm a).const_smul r) fun i => by
        rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul, Algebra.mul_smul_comm]).tsum_eq }
  have near : ∀ a, ‖τ₀ a - a‖ ≤ C * ‖X‖ * ‖a‖ := fun a => by
    have h := (hasSum_nat_add_iff' 1).2 (sm a)
    rw [Finset.sum_range_one, pow_zero, one_smul, c0] at h
    refine le_of_eq_of_le (congrArg norm h.tsum_eq.symm)
      (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => ?_)
    refine (norm_term_le (bd' a) X (i + 1)).trans ?_
    rw [mul_comm, pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hx.le)) (norm_nonneg _)
  refine ⟨AlgHom.ofLinearMap τ₀ ?_ fun a b => ?_, ?_, sm, near, ?_⟩
  · have := two 1 0 (by simp) (fun g => by simp)
    exact this.trans (by simp)
  · refine (hasSum_of_eq (hasSum_cauchy (bd' a) (bd' b) hC hx (sm a) (sm b)) fun i => ?_).tsum_eq
    rw [coeff_eq_of_mul (p := p) (bd' a) (bd' b) (bd' (a * b)) hC h2 h3 (fun g hg =>
      ⟨_, _, hs g hg a, hs g hg b, smul_mul' g a.1 b.1 ▸ hs g hg (a * b)⟩) i]
  · refine AddMonoidHomClass.continuous_of_bound τ₀ (C * ‖X‖ + 1) fun a => ?_
    calc ‖τ₀ a‖ ≤ ‖τ₀ a - a‖ + ‖a.1‖ := norm_le_norm_sub_add _ _
      _ ≤ C * ‖X‖ * ‖a‖ + ‖a‖ := add_le_add (near a) le_rfl
      _ = _ := by ring
  · have := two ⟨_, res_period_mem_cyclotomicLayerField n⟩ 1 (by simp) (fun g => by
      have := congrArg (res p) (smul_period g)
      rw [smul_eq_robbaIntervalMap, res_robbaIntervalMap, ← smul_eq_robbaMap] at this
      rw [mul_one]
      exact this.trans ((res p).toLinearMap.map_smul _ _))
    rw [one_smul] at this
    rw [add_mul, one_mul]
    exact this

theorem taylor (n : ℕ) : ∃ (c : ℕ → ExtendedRobbaField p → ExtendedRobbaField p) (C δ : ℝ) (S : Finset (PadicAlgClIntegers₃ p)), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
    (∀ i, ∀ a ∈ CyclotomicLayerField₂ p (n + 1), ‖c i a‖ ≤ C ^ i * ‖a‖) ∧
    (∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => cyclotomicCharSubOne g ^ i • c i a) (g • a)) ∧
    ∀ e : Isom p, e.Fixes S → ∀ X : ExtendedRobbaField p, ‖X‖ ≤ δ → robbaMap e (res p (tI p)) = (1 + X) * res p (tI p) →
      ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => X ^ i * c i a) (robbaMap e a) := by
  classical
  obtain ⟨c, C, δ, h1, h2, h3, c0, bd, hs⟩ := exists_coeff (p := p) n
  have hC : 0 < C := one_pos.trans_le h1
  obtain ⟨S, hS⟩ := exists_fixes_norm_robbaMap_sub_le (CyclotomicTeichmullerRobba p (n + 1)) (pow_pos (q_pos (p := p)) 2)
  refine ⟨fun i a => if h : a ∈ CyclotomicLayerField₂ p (n + 1) then c i ⟨a, h⟩ else 0, C, min δ (𝐪 ^ 2 / C), S, h1,
    lt_min h2 (div_pos (pow_pos q_pos 2) hC), (mul_le_mul_of_nonneg_left (min_le_left ..) hC.le).trans_lt h3,
    fun i a ha => ?_, fun g hg a ha => ?_, fun e he X hX ht a ha => ?_⟩
  · simp only [dif_pos ha]; exact bd i ⟨a, ha⟩
  · simp only [dif_pos ha]; exact hs g (hg.trans (min_le_left ..)) ⟨a, ha⟩
  · simp only [dif_pos ha]
    obtain ⟨τ, cτ, sτ, nτ, tτ⟩ := exists_tau h1 h2 h3 c0 bd hs (hX.trans (min_le_left ..))
    have : τ = (robbaMap e).comp (CyclotomicLayerField₂ p (n + 1)).val := by
      refine cyclotomicLevel_algHom_ext_of_period_t cτ ((continuous_robbaMap e).comp continuous_subtype_val) ((nτ _).trans ?_) (hS e he)
        (tτ.trans ht.symm)
      change C * ‖X‖ * ‖CyclotomicTeichmullerRobba p (n + 1)‖ ≤ _
      rw [norm_cyclotomicTeichmullerRobba₂, mul_one]
      exact (le_div_iff₀' hC).1 (hX.trans (min_le_right ..))
    subst this
    exact sτ ⟨a, ha⟩

theorem res_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : res p (g • b) = g • res p b := res_robbaIntervalMap _ b
theorem frob_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : frob p (g • b) = g • frob p b := frob_robbaIntervalMap _ b

theorem smul_mem_Lam (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) : g • b ∈ Lam p (n + 1) :=
  ⟨show res p _ ∈ CyclotomicLayerField₂ p _ from res_smul g b ▸ smul_mem_cyclotomicLayerField g h.1,
    show frob p _ ∈ CyclotomicLayerField₂ p _ from frob_smul g b ▸ smul_mem_cyclotomicLayerField g h.2⟩

theorem smul_eq_of_mem_Lam {g : PadicAbsoluteGaloisGroup₃ p} (hg : g ∈ (chi p).ker) {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) :
    g • b = b := by
  rw [← sub_eq_zero, ← norm_eq_zero, norm_robbaInterval_eq_max, map_sub, map_sub, res_smul, frob_smul,
    smul_eq_of_mem_cyclotomicLimit hg (a := res p b) (cyclotomicLevel_le_cyclotomicLimit _ h.1),
    smul_eq_of_mem_cyclotomicLimit hg (a := frob p b) (cyclotomicLevel_le_cyclotomicLimit _ h.2)]
  simp

theorem isClosed_Lam (n : ℕ) : IsClosed (Lam p n : Set (ExtendedRobbaInterval p)) :=
  ((isClosed_cyclotomicLayerField₂ _).preimage continuous_res).inter ((isClosed_cyclotomicLayerField₂ _).preimage continuous_frob)

theorem eventually_smul_Lam (n : ℕ) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ g in 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p), ∀ b ∈ Lam p (n + 1), ‖g • b - b‖ ≤ η * ‖b‖ := by
  filter_upwards [eventually_norm_smul_sub_le_cyclotomicLayerField (p := p) n pos, eventually_norm_smul_sub_le_cyclotomicLayerField (p := p) (n + 1) pos] with g h h' b hb
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_smul, frob_smul, norm_robbaInterval_eq_max b]
  exact max_le ((h' _ hb.1).trans (mul_le_mul_of_nonneg_left (le_max_left ..) pos.le))
    ((h _ hb.2).trans (mul_le_mul_of_nonneg_left (le_max_right ..) pos.le))

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

def span (n : ℕ) (Q : Matrix d d (ExtendedRobbaInterval p)) : Submodule ℚ_[p] (Matrix d d (ExtendedRobbaInterval p)) where
  carrier := {Z | ∀ i j, (Z * Q) i j ∈ Lam p (n + 1)}
  add_mem' ha hb i j := by rw [add_mul]; exact add_mem (ha i j) (hb i j)
  zero_mem' i j := by rw [zero_mul]; exact zero_mem _
  smul_mem' c Z h i j := by rw [Matrix.smul_mul]; exact Subalgebra.smul_mem _ (h i j) c

theorem isClosed_span (n : ℕ) (Q : Matrix d d (ExtendedRobbaInterval p)) : IsClosed (span n Q : Set (Matrix d d (ExtendedRobbaInterval p))) := by
  change IsClosed {Z : Matrix d d (ExtendedRobbaInterval p) | ∀ i j, (Z * Q) i j ∈ Lam p (n + 1)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_Lam _).preimage ((continuous_id.matrix_mul continuous_const).matrix_elem i j)

variable {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)}

theorem star_eq (inv : Q * Y = 1) (g : PadicAbsoluteGaloisGroup₃ p) (Z : Matrix d d (ExtendedRobbaInterval p)) :
    star ρ g Z = (Z * Q).map (g • ·) * star ρ g Y := by
  rw [← star_mul_left, mul_assoc, inv, mul_one]

theorem star_mem (inv : Q * Y = 1) (hY : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) (g : PadicAbsoluteGaloisGroup₃ p)
    {Z : Matrix d d (ExtendedRobbaInterval p)} (h : Z ∈ span n Q) : star ρ g Z ∈ span n Q := fun i j => by
  rw [star_eq inv, mul_assoc, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (smul_mem_Lam g (h i k)) (hY g k j)

def analyticVectorsAction (inv : Q * Y = 1) (hY : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) :
    PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] (span n Q) where
  toFun g :=
    { toFun a := ⟨star ρ g a.1, star_mem inv hY g a.2⟩
      map_add' a b := Subtype.ext <| by
        change star ρ g (a.1 + b.1) = star ρ g a.1 + star ρ g b.1
        simp only [DeRhamLocal.star]
        rw [← add_mul]
        congr 1
        ext i j
        exact smul_add g (a.1 i j) (b.1 i j)
      map_smul' c a := Subtype.ext <| by
        change star ρ g (c • a.1) = c • star ρ g a.1
        simp only [DeRhamLocal.star]
        rw [← Matrix.smul_mul]
        congr 1
        ext i j
        exact (robbaIntervalMap (.gal g)).toLinearMap.map_smul c (a.1 i j) }
  map_one' := LinearMap.ext fun a => Subtype.ext (star_one' a.1)
  map_mul' g g' := LinearMap.ext fun a => Subtype.ext (star_mul' g g' a.1)

theorem eventually_star (cont : Continuous ρ) (inv : Q * Y = 1) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ g in 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p), ∀ Z ∈ span n Q, ‖star ρ g Z - Z‖ ≤ η * ‖Z‖ := by
  have hK : 0 < ‖Q‖ * (‖Y‖ + 1) + 1 := by positivity
  have pos' := div_pos pos hK
  have hη : η / (‖Q‖ * (‖Y‖ + 1) + 1) * (‖Q‖ * (‖Y‖ + 1)) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]; nlinarith
  generalize η / (‖Q‖ * (‖Y‖ + 1) + 1) = ε at pos' hη
  have h := (continuous_star cont Y).tendsto 1
  rw [star_one'] at h
  filter_upwards [Metric.tendsto_nhds.1 h _ pos', eventually_smul_Lam (p := p) n pos'] with g hg hg' Z hZ
  rw [dist_eq_norm] at hg
  have e : star ρ g Z - Z = ((Z * Q).map (g • ·) - Z * Q) * star ρ g Y + Z * Q * (star ρ g Y - Y) := by
    rw [sub_mul, mul_sub, ← star_eq inv, mul_assoc Z Q Y, inv, mul_one, sub_add_sub_cancel]
  have n1 : ‖(Z * Q).map (g • ·) - Z * Q‖ ≤ ε * ‖Z * Q‖ := (mat_norm_le_iff (by positivity)).2 fun i j =>
    (hg' _ (hZ i j)).trans (mul_le_mul_of_nonneg_left (mat_norm_entry_le _ i j) pos'.le)
  have n2 : ‖Z * Q‖ ≤ ‖Z‖ * ‖Q‖ := norm_mul_le _ _
  calc ‖star ρ g Z - Z‖ ≤ ‖(Z * Q).map (g • ·) - Z * Q‖ * ‖star ρ g Y‖ + ‖Z * Q‖ * ‖star ρ g Y - Y‖ := by
        rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ε * (‖Z‖ * ‖Q‖) * ‖Y‖ + ‖Z‖ * ‖Q‖ * ε := by
        rw [norm_star]
        exact add_le_add (mul_le_mul_of_nonneg_right (n1.trans (by gcongr)) (norm_nonneg _)) (by gcongr)
    _ = ε * (‖Q‖ * (‖Y‖ + 1)) * ‖Z‖ := by ring
    _ ≤ _ := by gcongr

theorem exists_nabla_span (cont : Continuous ρ) (inv : Q * Y = 1) (fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y)
    (hY : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) :
    ∃ (N : Module.End ℚ_[p] (span n Q)) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
      (∀ i v, ‖(bin p N i v).1‖ ≤ C ^ i * ‖v.1‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i v).1) (star ρ g v.1) := by
  have : CompleteSpace (span n Q) := (isClosed_span n Q).completeSpace_coe
  obtain ⟨N, C, δ, h1, h2, h3, h4, h5⟩ := @exists_nabla p _ (span n Q) _ _ this _ (analyticVectorsAction inv hY)
    (fun h hh => LinearMap.ext fun a => Subtype.ext <| by
      change star ρ h a.1 = a.1
      have : (a.1 * Q).map (h • ·) = a.1 * Q := Matrix.ext fun i j => smul_eq_of_mem_Lam hh (a.2 i j)
      rw [star_eq inv, fix h hh, this, mul_assoc, inv, mul_one])
    (fun v => (continuous_star cont v.1).subtype_mk _)
    ((eventually_star cont inv (pow_pos q_pos 2)).mono fun g hg v => hg v.1 v.2)
  exact ⟨N, C, δ, h1, h2, h3, h4, fun g hg v => (h5 g hg v).map (span n Q).subtype continuous_subtype_val⟩

end DeRhamLocal.ExpansionAux
