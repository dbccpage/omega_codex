import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.GeneralLinearLemmas

open MeasureTheory Filter Topology Polynomial

namespace FontaineMazurTheory.Automorphy.Spectral

variable {K : Type} [Field K] [NumberField K] {n N m : ℕ} {M : ℝ} {F : G K n → ℂ} {β : Place K → Fin n → ℂ}

theorem isCombination_heckeAt (v : Place K) (t : GL (Fin n) (v.adicCompletion K)) :
    ∃ C, IsCombination {r : G K n | displacement r = 0} C (heckeAt v t) :=
  ⟨_, _, (Facts.finite_orbit v t).toFinset, fun _ => 1, fun h => single v h.out, fun _ _ => Facts.displacement_single ..,
    le_rfl, by ext F g; simp only [heckeAt, one_mul, finsum_mem_eq_finite_toFinset_sum _ (Facts.finite_orbit v t)]⟩

theorem exists_esymm_eq (n : ℕ) {c : ℕ → ℂ} (one : c 0 = 1) :
    ∃ β : Fin n → ℂ, ∀ i ≤ n, (Finset.univ.val.map β).esymm i = c i := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], ∀ j, p.coeff j = if j ≤ n then (-1) ^ (n - j) * c (n - j) else 0 :=
    ⟨∑ j ∈ Finset.Iic n, monomial j ((-1) ^ (n - j) * c (n - j)), fun j => by simp [coeff_monomial]⟩
  have deg : p.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun j h => by simp [hp, h]) (by simp [hp, one])
  have card := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, p.roots = l := ⟨_, p.roots.coe_toList.symm⟩
  obtain rfl : l.length = n := by rw [← deg, ← card, hl]; rfl
  refine ⟨l.get, fun i hi => ?_⟩
  have := coeff_eq_esymm_roots_of_card card (Nat.sub_le _ i)
  simpa [leadingCoeff, deg, hp, one, Nat.sub_sub_self hi, hl] using this.symm

theorem exists_isEigenAt {v : Place K} (sph : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, F (g * single v k) = F g)
    (eigen : ∀ t, ∃ c : ℂ, heckeAt v t F = c • F) : ∃ β, IsEigenAt v β F := by
  by_cases h : ∃ ϖ, RamanujanSelberg.Unif v ϖ
  swap
  · exact ⟨0, sph, fun ϖ k => (h ⟨ϖ, k⟩).elim⟩
  obtain ⟨ϖ, hϖ⟩ := h
  choose c hc using fun i => eigen (RamanujanSelberg.blockScalarDiagonal i ϖ)
  have q : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by simpa [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff] using v.ne_bot
  obtain ⟨β, hβ⟩ := exists_esymm_eq n (c := fun i => if i = 0 then 1 else c i / √(RamanujanSelberg.q v) ^ (i * (n - i))) rfl
  refine ⟨β, sph, fun ϖ' hϖ' i hi g => ?_⟩
  rw [hβ i hi]
  split_ifs with h0
  · have one : (RamanujanSelberg.blockScalarDiagonal 0 ϖ' : GL (Fin n) _) = 1 := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
    have orbit : MulAction.orbit (RamanujanSelberg.KO v n) ((1 : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n) =
        {((1 : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n)} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, fun _ ⟨k, e⟩ =>
        e ▸ QuotientGroup.eq.2 (by simp)⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) 1
    rw [h0, heckeAt, one, orbit, finsum_mem_singleton, hk, one_mul, sph _ k.2]
    simp
  · have mem {x y : (v.adicCompletion K)ˣ} (hx : RamanujanSelberg.Unif v x) (hy : RamanujanSelberg.Unif v y) :
        (x⁻¹ * y).val ∈ v.adicCompletionIntegers K := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_mul, Units.val_inv_eq_inv_val,
        map_mul, map_inv₀, hx, hy, inv_mul_cancel₀ WithZero.exp_ne_zero]
    have same : ((RamanujanSelberg.blockScalarDiagonal i ϖ' : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO v n) = (RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) _) := by
      refine QuotientGroup.eq.2 ⟨RamanujanSelberg.blockScalarDiagonal i (Units.mkOfMulEqOne ⟨_, mem hϖ' hϖ⟩ ⟨_, mem hϖ hϖ'⟩
        (Subtype.ext (by simp [mul_assoc]))), eq_inv_mul_of_mul_eq (Units.ext ?_)⟩
      change Matrix.diagonal _ * (Matrix.diagonal _).map _ = Matrix.diagonal _
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
      congr 1; ext1 j
      split_ifs <;> simp
    rw [mul_div_cancel₀ _ (pow_ne_zero _ q), heckeAt, same]
    exact congrFun (hc i) g

theorem Bounded.exists_unitary (h : Bounded F) {z : G K n} {c : ℂ} (e : ∀ g, F (z * g) = c * F g) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, F (z * g) = c * F g := by
  by_cases one : ‖c‖ = 1
  · exact ⟨c, one, e⟩
  suffices F = 0 from ⟨1, by simp [this]⟩
  rcases lt_or_gt_of_ne one with lt | lt
  · exact h.eq_zero (norm_nonneg c) lt fun M hM g => by grw [← mul_inv_cancel_left z g, e, norm_mul, hM]
  · refine h.eq_zero (by positivity) (inv_lt_one_of_one_lt₀ lt) fun M hM g => ?_
    rw [le_inv_mul_iff₀ (one_pos.trans lt), ← norm_mul, ← e]
    exact hM _

theorem isForm_combination {T C} (hT : IsCombination {u : G K n | ∀ v, component v u = 1} C T) (h : IsForm N β F)
    (hF : Bounded F) : IsForm N β (T F) := by
  have conv := hT.isConvolution
  refine ⟨conv.continuous hF, fun γ => conv.invariant (h.automorphic γ), fun k h0 lt => ?_,
    fun z => (h.central z).imp fun c hc => ⟨hc.1, fun g => ?_⟩, fun v hv => ⟨fun k hk g => hT.congr fun u hu => ?_,
      fun ϖ hϖ i hi g => ?_⟩⟩
  · refine (conv.integral _ (Facts.measurable_radical k) hF).symm.trans ((congrArg T (h.cuspidal k h0 lt)).trans ?_)
    simpa using conv.smul 0 0
  · rw [← conv.left, funext hc.2]
    exact congrFun (conv.smul c F) g
  · rw [mul_assoc, Facts.comm hu (Facts.displacement_single ..), ← mul_assoc, (h.eigen v hv).spherical k hk]
  · obtain ⟨ι, s, w, r, mem, -, rfl⟩ := hT
    simp only [Finset.mul_sum, mul_left_comm _ (w _), ← (h.eigen v hv).eq ϖ hϖ i hi]
    simp only [heckeAt, finsum_mem_eq_finite_toFinset_sum _ (Facts.finite_orbit ..), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj => by simp only [mul_assoc, Facts.comm (mem j hj) (Facts.displacement_single ..)]

theorem isForm_const_mul (h : IsForm N β F) (hF : Bounded F) (c : ℂ) : IsForm N β fun g => c * F g :=
  isForm_combination (T := fun F g => c * F g)
    ⟨Unit, .univ, fun _ => c, fun _ => 1, fun _ _ _ => map_one _, le_rfl, by simp⟩ h hF

theorem oscillation_of_not_hasComplexity (hN : 0 < N) (no : ¬HasComplexity N m β) (l : ℕ) (h : IsForm N β F)
    (osc : HasOscillation N (m + l) M F) : HasOscillation N l (M / N) F := by
  have bound {F M} (h : IsForm N β F) (osc : HasOscillation N m M F) (g) : ‖F g‖ ≤ M / N := by
    rcases ((norm_nonneg _).trans (HasOscillation.norm_le osc g)).eq_or_lt with rfl | pos
    · simpa using HasOscillation.norm_le osc g
    have e : ‖(M : ℂ)⁻¹‖ = M⁻¹ := by simp [pos.le]
    refine not_lt.1 fun lt => no ⟨_, isForm_const_mul h ⟨h.1, _, HasOscillation.norm_le osc⟩ (M : ℂ)⁻¹,
      Facts.oscillation_mono (HasOscillation.const_mul osc _) le_rfl (by rw [e, inv_mul_cancel₀ pos.ne']), g, ?_⟩
    grw [norm_mul, e, ← lt]
    exact le_of_eq (by field_simp)
  induction l generalizing F M with
  | zero => exact bound h osc
  | succ l ih =>
    refine ⟨bound h (Facts.oscillation_mono osc (by omega) le_rfl), fun u hu => ?_⟩
    rw [← mul_div_assoc]
    refine ih ?_ (osc.2 u hu)
    obtain ⟨y, r, rfl, hy, level, fin⟩ := Facts.exists_arch hu.1
    simp only [← mul_assoc, Facts.level_of_oscillation (m := m + l) osc r level fin]
    exact isForm_combination (T := fun F g => F (g * y) - F g) ⟨Fin 2, .univ, ![1, -1], ![y, 1],
      by simpa using hy, le_rfl, by simp [sub_eq_add_neg]⟩ h ⟨h.1, _, osc.1⟩

theorem norm_le_of_not_hasComplexity (hN : 0 < N) (no : ¬HasComplexity N m β) (j : ℕ) (h : IsForm N β F)
    (osc : HasOscillation N (m * j) M F) (g : G K n) : ‖F g‖ ≤ M / N ^ j := by
  induction j generalizing M with
  | zero => simpa using HasOscillation.norm_le osc g
  | succ j ih =>
    rw [pow_succ', ← div_div]
    exact ih (oscillation_of_not_hasComplexity hN no _ h (by rwa [add_comm]))

end FontaineMazurTheory.Automorphy.Spectral
