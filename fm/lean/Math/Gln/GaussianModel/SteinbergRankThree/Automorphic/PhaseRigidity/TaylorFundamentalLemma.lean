import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.ShortPolynomials

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset ComplexConjugate MeasureTheory Filter Topology Classical
open Complex (I)
open scoped Nat

theorem norm_exp_sub_taylor (x : ℝ) (K : ℕ) : ‖(Circle.exp x : ℂ) - ∑ k ∈ range K, (x * I) ^ k / k.factorial‖ ≤ |x| ^ K / K ! := by
  suffices ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s * (x * I)).exp - ∑ k ∈ range K, (s : ℂ) ^ k * ((x * I) ^ k / k !)‖ ≤ s ^ K * (|x| ^ K / K !) by
    simpa using this 1 (by simp)
  induction K with
  | zero => simp [Complex.norm_exp]
  | succ K i =>
  have d (s : ℝ) := (((hasDerivAt_mul_const (x := (s : ℂ)) (x * I)).cexp).fun_sub
    (.fun_sum (u := range (K + 1)) fun k _ => (hasDerivAt_pow k (s : ℂ)).mul_const ((x * I) ^ k / k !))).comp_ofReal
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (by fun_prop) (fun s _ => (d s).hasDerivWithinAt) (by simp [sum_range_succ'])
    (fun s => (hasDerivAt_pow _ s).mul_const _) fun s m => ?_
  convert mul_le_mul_of_nonneg_right (i s (Set.Ico_subset_Icc_self m)) (norm_nonneg (x * I)) using 1
  · rw [← norm_mul, sub_mul, sum_mul, sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
    congr! 3 with k
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  · simp [Nat.factorial_succ, pow_succ]
    field_simp

theorem exp_le_add_exp_sq {x : ℝ} (p : 0 ≤ x) : x.exp ≤ x + (x ^ 2).exp := by
  obtain l | l := le_total x 1
  · linarith [le_of_abs_le (Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg p])), Real.add_one_le_exp (x ^ 2)]
  · linarith [Real.exp_le_exp.2 (le_self_pow₀ l two_ne_zero)]

theorem sum_sub_le_tsum {f : ℕ → ℝ} (s : Summable f) (p : ∀ j, 0 ≤ f j) (n : ℕ) : ∑ i ∈ range n, f (n - i) ≤ ∑' j, f j := by
  rw [← sum_image (g := (n - ·)) fun _ _ _ _ _ => by grind]
  exact s.sum_le_tsum _ fun _ _ => p _

variable {F : Type} [Field F] [NumberField F] {U V : Set (Place F)} {L M N ε δ : ℝ} {f g : Hecke F → ℝ} {μ : Measure (Hecke F)} {𝔪 : Ideal (𝓞 F)}

def Approx (μ : Measure (Hecke F)) (U : Set (Place F)) (L ε : ℝ) (f : Hecke F → ℝ) : Prop := ∃ P ∈ short U L, ∃ R : Hecke F → ℝ,
  (fun ψ => (R ψ : ℂ)) ∈ short U L ∧ (∀ ψ, 1 + ‖Circle.exp (f ψ) - P ψ‖ ≤ R ψ) ∧ ∫ ψ, R ψ ∂μ ≤ ε.exp

theorem Approx.mono (h : Approx μ U L ε f) (s : U ⊆ V) (l : L ≤ M) (e : ε ≤ δ) : Approx μ V M δ f :=
  let ⟨P, p, R, r, a, b⟩ := h
  ⟨P, short_mono p s l, R, short_mono r s l, a, by grw [b, e]⟩

variable [IsProbabilityMeasure μ]

theorem short_integrable_real (h : (fun ψ => (f ψ : ℂ)) ∈ short U L) : Integrable f μ := by simpa using (short_integrable (μ := μ) h).re

namespace Orthogonal

variable (o : Orthogonal 𝔪 μ N)
include o

theorem add (a : Approx μ U L ε f) (b : Approx μ V M δ g) (d : Disjoint U V) (l : L + M ≤ N) : Approx μ (U ∪ V) (L + M) (ε + δ) fun ψ => f ψ + g ψ := by
  obtain ⟨P, p, R, r, a, i⟩ := a
  obtain ⟨Q, q, T, t, b, j⟩ := b
  refine ⟨_, short_mul p q, fun ψ => R ψ * T ψ, by simpa using short_mul r t, fun ψ => ?_, ?_⟩
  · have (x y : ℂ) : x * y - P ψ * Q ψ = (x - P ψ) * y + x * (y - Q ψ) - (x - P ψ) * (y - Q ψ) := by ring
    refine le_trans ?_ (mul_le_mul (a ψ) (b ψ) (by positivity) (le_trans (by positivity) (a ψ)))
    grw [Circle.exp_add, Circle.coe_mul, this, norm_sub_le, norm_add_le]
    simp only [norm_mul, Circle.norm_coe]
    linarith
  · have := o.mul r t d l
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj] at this
    rw [this, Real.exp_add]
    exact mul_le_mul i j (integral_nonneg fun ψ => le_trans (by dsimp; positivity) (b ψ)) (by positivity)

theorem sum {L ε : ℕ → ℝ} {f : ℕ → Hecke F → ℝ} {n : ℕ} (p : ∀ i, 0 ≤ L i) (l : ∑ i ∈ range n, L i ≤ N)
    (h : ∀ i, L i ≤ N → Approx μ {v ∈ U | level v = i} (L i) (ε i) (f i)) :
    Approx μ {v ∈ U | level v < n} (∑ i ∈ range n, L i) (∑ i ∈ range n, ε i) fun ψ => ∑ i ∈ range n, f i ψ := by
  induction n with
  | zero => exact ⟨_, short_const le_rfl 1, fun _ => 1, short_const le_rfl _, by simp, by simp⟩
  | succ n i =>
    simp only [sum_range_succ] at l ⊢
    exact (o.add (i (by linarith [p n])) (h n (by linarith [sum_nonneg (s := range n) fun i _ => p i])) (by grind) l).mono
      (by rintro v (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, by omega⟩) le_rfl le_rfl

variable {s : Finset (Place F)} {X : Place F → Hecke F → ℝ} {b : Place F → ℝ} (p : 0 ≤ L)
  (h : ∀ v ∈ s, (fun ψ => (X v ψ : ℂ)) ∈ short {v} L ∧ ∫ ψ, X v ψ ∂μ = 0 ∧ ∀ ψ, |X v ψ| ≤ b v)
include p h

theorem moment {K : ℕ} (l : K * L ≤ N) : |∫ ψ, (∑ v ∈ s, X v ψ) ^ K ∂μ| ≤ K ! * (∑ v ∈ s, b v ^ 2).exp := by
  induction s using cons_induction generalizing K with
  | empty => cases K <;> simp
  | cons v s n i =>
  obtain ⟨⟨a, z, le⟩, h⟩ := (forall_mem_cons ..).1 h
  have r : (fun ψ => ∑ v ∈ s, (X v ψ : ℂ)) ∈ short s L := short_sum fun w m => short_mono (h w m).1 (by simpa) le_rfl
  have pos : 0 ≤ b v := (abs_nonneg _).trans (le (nonempty_of_isProbabilityMeasure μ).some)
  have one : ∑ k ∈ range (K + 1), |∫ ψ, X v ψ ^ k ∂μ| / k ! ≤ (b v ^ 2).exp := by
    have (k : ℕ) : |∫ ψ, X v ψ ^ k ∂μ| ≤ b v ^ k := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := (X v · ^ k)) (C := b v ^ k) (.of_forall fun ψ => by grw [norm_pow, Real.norm_eq_abs, le])
    have e := (Real.sum_le_exp_of_nonneg pos (K + 2)).trans (exp_le_add_exp_sq pos)
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (K + 1).le_succ) fun _ _ _ => by positivity).trans ?_
    simp only [sum_range_succ', zero_add, pow_one, z, abs_zero] at e ⊢
    grw [this, this]
    simp at e ⊢
    linarith
  simp only [sum_cons, add_pow]
  rw [integral_finsetSum _ fun k _ => .mul_const (short_integrable_real (by push_cast; exact short_mul (short_pow a k) (short_pow r _))) _]
  grw [abs_sum_le_sum_abs, Real.exp_add, ← one, sum_mul, mul_sum]
  refine sum_le_sum fun k m => ?_
  replace m := mem_range_succ_iff.1 m
  have := o.mul (short_pow a k) (short_pow r (K - k)) (by simpa) (by rw [Nat.cast_sub m]; linarith)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_inj] at this
  grw [integral_mul_const, this, abs_mul, abs_mul, i h (by grw [Nat.sub_le, l]), Nat.abs_cast, Nat.cast_choose _ m]
  exact le_of_eq (by field_simp)

theorem block {K : ℕ} (l : (2 * K : ℕ) * L ≤ N) : Approx μ s ((2 * K : ℕ) * L) ((4 * ∑ v ∈ s, b v ^ 2).exp * 4⁻¹ ^ K) fun ψ => ∑ v ∈ s, X v ψ := by
  have r : (fun ψ => ((∑ v ∈ s, X v ψ : ℝ) : ℂ)) ∈ short s L := by push_cast; exact short_sum fun w m => short_mono (h w m).1 (by simpa) le_rfl
  refine ⟨fun ψ => ∑ k ∈ range (2 * K), ((∑ v ∈ s, X v ψ : ℝ) * I) ^ k / k !, short_sum fun k m => short_div _ <|
    short_mono (short_pow (L := L) (by simpa only [mul_comm] using short_const_mul I r) k) le_rfl (by grw [mem_range_le m]),
    fun ψ => 1 + (∑ v ∈ s, X v ψ) ^ (2 * K) / (2 * K)!, ?_, fun ψ => by grw [norm_exp_sub_taylor, (even_two_mul K).pow_abs], ?_⟩
  · simpa using! add_mem (short_const (by positivity) 1) (short_div (2 * K)! (short_pow r (2 * K)))
  have := le_of_abs_le <| o.moment (s := s) (X := (2 * X · ·)) (b := (2 * b ·)) p
    (fun v m => ⟨by simpa using short_const_mul 2 (h v m).1, by simpa [integral_const_mul] using (h v m).2⟩) l
  simp only [← mul_sum, mul_pow, integral_const_mul, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  rw [integral_add (integrable_const _) (.div_const (short_integrable_real (by simpa only [Complex.ofReal_pow] using short_pow r _)) _), integral_div]
  refine le_trans ?_ (Real.add_one_le_exp _)
  grw [(le_div_iff₀' (by positivity)).2 this]
  exact le_of_eq (by simp; field_simp; ring)

omit p h

theorem term {v : Place F} {K : ℕ} (c) (l : K * 2 ^ (level v + 1) ≤ N) : ∫ ψ, term c K (ψ.χ v.asIdeal) ∂μ = 0 := by
  have i (k) (_ : k ∈ Icc 1 K) := (short_integrable (μ := μ) (short_prime v k)).const_mul (c k)
  refine (integral_im (integrable_finsetSum _ i)).trans ?_
  rw [integral_finsetSum _ i, sum_eq_zero, map_zero]
  intro k m
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ?_
  simpa using o.power (v := v) (short_const le_rfl 1) (k := k) (by grind) (by grw [Int.natAbs_natCast, (mem_Icc.1 m).2, l, add_zero]) 0
    (by rw [norm_zero]; exact le_trans (by positivity) l)

end Orthogonal

theorem head_sub (c : Place F → ℕ → ℂ) (n ψ v) : head c n ψ - term (c v) (n - level v) (ψ.χ v.asIdeal) =
    ∑ i ∈ range n, ∑ w ∈ (block F i).erase v, term (c w) (n - i) (ψ.χ w.asIdeal) := by
  have (i) (f : Place F → ℝ) : ∑ w ∈ (block F i).erase v, f w = ∑ w ∈ block F i, f w - if level v = i then f v else 0 := by
    split <;> simp [*]
  simp only [this, sum_sub_distrib, sum_ite_eq, head, sub_right_inj, left_eq_ite_iff, mem_range, not_lt]
  exact fun l => by simp [Nat.sub_eq_zero_of_le l, term]

theorem Small.approx {c : Place F → ℕ → ℂ} (h : Small c) (v : Place F) (m : ℝ) (e : 0 < ε) : ∃ J : ℝ, ∀ (n : ℕ) (μ : Measure (Hecke F)) 𝔪,
    IsProbabilityMeasure μ → Orthogonal 𝔪 μ (J * 2 ^ n) → ∀ d : Place F → ℕ → ℂ, (∀ w k, ‖d w k‖ ≤ ‖c w k‖) →
      Approx μ {v}ᶜ (J * 2 ^ n) ε fun ψ => m * (head d n ψ - term (d v) (n - level v) (ψ.χ v.asIdeal)) := by
  obtain ⟨r, ρ, ⟨p, q⟩, le, t⟩ := h
  obtain ⟨V, hV⟩ := ((t.const_mul ((|m| * ∑' k : ℕ, ρ ^ k) ^ 2)).const_mul 4).rexp.bddAbove_range
  have pos : 0 ≤ V := le_trans (by positivity) (hV ⟨0, rfl⟩)
  have g := summable_geometric_of_lt_one (r := 4⁻¹) (by norm_num) (by norm_num)
  obtain ⟨K, hK, k⟩ := (((g.tendsto_atTop_zero.const_mul (V * ∑' j : ℕ, 4⁻¹ ^ j)).eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 1)).exists
  have s (k) := summable_pow_mul_geometric_of_norm_lt_one k (r := (2 : ℝ)⁻¹) (by norm_num)
  refine ⟨4 * ∑' j : ℕ, ((j : ℝ) ^ 2 * 2⁻¹ ^ j + K * (j ^ 1 * 2⁻¹ ^ j)), fun n μ 𝔪 _ o d hd => ?_⟩
  have l : ∑ i ∈ range n, ((2 * (n - i + K) : ℕ) * ((n - i : ℕ) * 2 ^ (i + 1)) : ℝ) ≤
      (4 * ∑' j : ℕ, ((j : ℝ) ^ 2 * 2⁻¹ ^ j + K * (j ^ 1 * 2⁻¹ ^ j))) * 2 ^ n := by
    grw [← sum_sub_le_tsum ((s 2).add ((s 1).mul_left (K : ℝ))) (fun _ => by positivity) n, mul_sum, sum_mul]
    refine sum_le_sum fun i m => le_of_eq ?_
    obtain ⟨j, rfl⟩ := exists_add_of_le (mem_range_le m)
    simp
    field_simp
    ring
  simp only [head_sub, mul_sum]
  refine (o.sum (U := {v}ᶜ) (ε := fun i => V * 4⁻¹ ^ (n - i + K)) (fun _ => by positivity) l fun i l => ?_).mono (fun _ h => h.1) l ?_
  · refine (o.block (b := fun w => (|m| * ∑' k : ℕ, ρ ^ k) * r w) (by positivity) (fun w u => ?_) l).mono (fun _ => by simp +contextual) le_rfl ?_
    · obtain rfl := mem_block.1 (mem_of_mem_erase u)
      refine ⟨by simpa only [Complex.ofReal_mul] using short_const_mul _ (short_term _ _ _), ?_, fun ψ => ?_⟩
      · rw [integral_const_mul, o.term _ ((le_mul_of_one_le_left (by positivity) (by norm_cast; omega)).trans l), mul_zero]
      have : 0 ≤ r w := by simpa using (norm_nonneg _).trans (le w 0)
      grw [abs_mul, term, Complex.abs_im_le_norm, norm_sum_le, mul_assoc,
        ← (summable_geometric_of_lt_one p.le q).sum_le_tsum (Icc 1 (n - level w)) fun _ _ => by positivity, sum_mul]
      gcongr
      grw [norm_mul, norm_pow, norm_χ_le, hd, le, one_pow, mul_one, mul_comm]
    · gcongr
      refine le_trans ?_ (hV ⟨i, rfl⟩)
      simp only [mul_pow, ← mul_sum]
      gcongr
      exact erase_subset _ _
  · simp only [pow_add, ← mul_assoc, ← sum_mul, ← mul_sum]
    grw [sum_sub_le_tsum g fun _ => by positivity, hK]

end SteinbergRankThree.Analysis.Phase
