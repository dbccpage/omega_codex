import Gln.Reciprocity.FontaineMazur.Heights.DivisorListsDigits
import Gln.Reciprocity.FontaineMazur.Heights.Sizes
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable {C Λ Λ' : ℝ}

theorem excess_le_excess (h : 0 ≤ Λ) (le : Λ ≤ Λ') (a : ι → ℝ → ℕ) (n : ι → ℕ) :
    excess X Λ a n ≤ excess X Λ' a n := sub_le_sub_right (cost_penalisedHeight_mono h le) _

theorem tame_profile_mul {α : DigitProfile} {D : ℕ} {lo : ℝ} (pos : 0 < lo) (h : α.IsSupportedIn D lo C)
    (β : DigitProfile) : Tame fun μ => ∑ j ∈ range D, (α j μ * β j μ : ℝ) := .sum fun j => by
  obtain ⟨s, hs⟩ := exists_le_smul_one ![α, β]
  have le (i μ) : (![α, β] i j μ : ℝ) ≤ s := by simpa using hs i j μ
  refine .of_le (A := s * s / lo) (C := C) (by fun_prop) (fun μ hμ => ?_) fun μ lt => ?_
  · by_cases z : α j μ = 0
    · rw [z, NNReal.coe_zero, zero_mul, abs_zero]; positivity
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ pos]
    gcongr ?_ * ?_ * ?_
    exacts [le 0 μ, le 1 μ, (h z).2.1.le]
  · rw [not_not.1 fun ne : α j μ ≠ 0 => (h ne).2.2.not_gt lt, NNReal.coe_zero, zero_mul]

variable (X) in
theorem dist_boxPoint_sq_le_deg {α β : κ → DigitProfile} {n : κ → ℕ} {D : ℕ} {lo : ℝ} {g : ℝ → ℝ} (pos : 0 < lo)
    (hα : ∀ k, (α k).IsSupportedIn D lo C) (hβ : ∀ k, (β k).IsSupportedIn D lo C)
    (fits : ∀ k (γ : DigitProfile), γ.IsSupportedIn D lo C → Fits (n k) γ) (hg : Tame g)
    (le : ∀ μ, ∑ k, ∑ j ∈ range D, ((α k j μ : ℝ) - β k j μ) ^ 2 ≤ g μ) :
    dist (boxPoint X α n) (boxPoint X β n) ^ 2 ≤ deg g := by
  have full : Full X (α + β) (Box.val (n := n)) := full_box fun k => fits k _ ((hα k).add (hβ k))
  have key {α : κ → DigitProfile} (h : ∀ k, (α k).IsSupportedIn D lo C) (β : κ → DigitProfile) :
      letI f (μ) := ∑ k, ∑ j ∈ range D, (α k j μ * β k j μ : ℝ)
      Tame f ∧ profileInner α β = deg f := by
    have tame (k) := tame_profile_mul pos (h k) (β k)
    exact ⟨.sum tame, (sum_congr rfl fun k _ => logInner_eq_deg pos (h k)).trans (Tame.deg_sum tame).symm⟩
  obtain ⟨t1, e1⟩ := key hα α
  obtain ⟨t2, e2⟩ := key hβ β
  obtain ⟨t3, e3⟩ := key hα β
  rw [boxPoint, boxPoint, full.dist_sq (fun _ _ _ => le_self_add (α := ℝ≥0))
    (fun _ _ _ => le_add_self (α := ℝ≥0)), e1, e2, e3, ← t1.deg_add t2, ← Tame.deg_mul,
    ← (t1.add t2).deg_sub (t3.mul 2)]
  refine ((t1.add t2).sub (t3.mul 2)).deg_mono hg fun μ _ => le_of_eq_of_le ?_ (le μ)
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem sum_sq_le (a b D : ℕ) :
    ∑ j ∈ range D, ((if j < b then 1 else 0 : ℝ) - if j < a then 1 else 0) ^ 2 ≤ |(a : ℝ) - b| := by
  have : ∑ j ∈ range D, ((if j < b then 1 else 0 : ℤ) - if j < a then 1 else 0) ^ 2 =
      |min (a : ℤ) D - min (b : ℤ) D| := by
    induction D with
    | zero => simp
    | succ D ih => rw [sum_range_succ, ih]; grind
  exact_mod_cast this.trans_le (show _ ≤ |(a : ℤ) - b| by grind)

variable (X)

theorem eventually_near (hC : 1 ≤ C) : ∀ᶠ L : ℕ in atTop, ∀ (N : ℕ) (ι : Type) [Fintype ι] (a b : ι → ℝ → ℕ),
    (∀ i, Count C (10 * L) N (a i)) → (∀ i, Count C (10 * L) N (b i)) →
    listExcess X L N b ≤ excess X (2 * Real.exp (L / 2) * N) a (fun _ => L ^ 2 * N) +
      3 * Real.exp (L / 2) * N * ∑ i, apart (a i) (b i) := by
  filter_upwards [eventually_le_cast (22 * C), eventually_mul_pow_le_exp (2 * C * Real.log 2) 2 two_pos,
    eventually_mul_pow_le_exp (2 * C ^ 2) 0 two_pos] with L big h1 h2 N ι _ a b ha hb
  have tame (i) := ((ha i).tame.sub (hb i).tame).abs
  have near := dist_boxPoint_sq_le_deg X (n := fun _ => L ^ 2 * N) (Real.exp_pos _) (fun i => (hb i).isSupportedIn)
    (fun i => (ha i).isSupportedIn) (fun _ => fits_of_large hC big le_rfl) (.sum (s := univ) tame)
    fun μ => sum_le_sum fun i _ => by
      simpa only [digits_apply (ha i).measurable, digits_apply (hb i).measurable, apply_ite NNReal.toReal,
        NNReal.coe_one, NNReal.coe_zero] using sum_sq_le (a i μ) (b i μ) _
  rw [Tame.deg_sum tame] at near
  have c := cost_penalisedHeight_le_of_dist (Λ := Real.exp (L / 2) * N) (by positivity)
    (boxPoint X (fun i => digits (b i)) fun _ => L ^ 2 * N) (boxPoint X (fun i => digits (a i)) fun _ => L ^ 2 * N)
  rw [← mul_assoc] at c
  have main (i) : ((L ^ 2 * N : ℕ) * Real.log 2 - deg (a i ·)) * wt (a i ·) ≤
      ((L ^ 2 * N : ℕ) * Real.log 2 - deg (b i ·)) * wt (b i ·) + Real.exp (L / 2) * N * apart (a i) (b i) := by
    have d := (abs_sub_le_iff.1 ((ha i).tame.deg_sub_le (hb i).tame)).2
    have w := (ha i).tame.wt_sub_le (hb i).tame (C := C) fun μ lt => by
      rw [(ha i).eq_zero_above μ lt, (hb i).eq_zero_above μ lt]
    rw [← apart] at d w
    have := apart_nonneg (a i) (b i)
    have d0 : 0 ≤ deg (a i ·) := Tame.deg_nonneg fun _ => Nat.cast_nonneg _
    have d1 := sub_nonneg.2 ((ha i).deg_le hC big)
    obtain ⟨w0, w1⟩ := (hb i).wt_mem (zero_le_one.trans hC)
    push_cast
    linear_combination (L ^ 2 * N * Real.log 2 - deg (a i ·)) * w + wt (b i ·) * d +
      apart (a i) (b i) * (w1 + C * d0 + (N / 2 : ℝ) * (h1 + h2))
  have s := sum_le_sum (s := univ) fun i _ => main i
  rw [sum_add_distrib, ← mul_sum] at s
  simp only [listExcess, excess, apart] at s ⊢
  linear_combination c + s + 2 * Real.exp (L / 2) * N * near

theorem eventually_lower (C : ℝ) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (κ : Type) [Fintype κ] (a : κ → ℝ → ℕ) (m n : κ → ℕ),
    (∀ k, Count C (10 * L) N (a k) ∧ Fits (m k) (digits (a k)) ∧ m k ≤ n k ∧ n k ≤ (10 * L) ^ 2 * N) →
    excess X (2 * Real.exp (L / 2) * N) a m ≤
      excess X (4 * Real.exp (L / 2) * N) a n + Fintype.card κ * N ^ 2 / L / 10 := by
  filter_upwards [eventually_comp_ten_mul (excess_lower X C (δ := 1 / 20) (by norm_num)),
    eventually_mul_pow_le_exp 2 0 two_pos] with L h big
  filter_upwards [h] with N h κ _ a m n ha
  refine (h (2 * Real.exp (L / 2)) ⟨?_, ?_⟩ κ a m n ha).trans_eq ?_ <;> push_cast
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  · refine (mul_le_mul_of_nonneg_right (by simpa using big) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]; linarith [L.cast_nonneg (α := ℝ)]
  · ring_nf

theorem eventually_excess_le (C : ℝ) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ) (m : ℕ), (∀ i, Count C L N (a i) ∧ Fits m (digits (a i))) →
    m ≤ L ^ 2 * N →
    excess X (Real.exp (L / 3) * N) a (fun _ => m) ≤ listExcess X L N a + Fintype.card ι * N ^ 2 / L := by
  filter_upwards [excess_lower X C (δ := 1 / 3) (by norm_num),
    eventually_mul_pow_le_exp 2 0 (d := 6) (by norm_num)] with L h big
  filter_upwards [h] with N h ι _ a m ha le
  refine (h _ ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith [L.cast_nonneg (α := ℝ)])⟩
    ι a _ _ fun i => ⟨(ha i).1, (ha i).2, le, le_rfl⟩).trans
    (add_le_add (excess_le_excess (by positivity) ?_ _ _) le_rfl)
  rw [show (L / 2 : ℝ) = L / 6 + L / 3 by ring, Real.exp_add]
  gcongr; simpa using big

theorem eventually_compare (hC : 1 ≤ C) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ L' ∈ Set.Icc L (10 * L),
    ∀ t ≥ (L : ℝ), ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ → ℕ), (∀ i, Count C L' N (a i)) → (∀ i, Count C L N (b i)) →
    listExcess X L N b ≤ excess X (Real.exp t * N) a (fun _ => L' ^ 2 * N) + Fintype.card ι * N ^ 2 / L / 10 +
      3 * Real.exp (L / 2) * N * ∑ i, apart (a i) (b i) := by
  filter_upwards [eventually_near X hC, eventually_lower X C, eventually_le_cast (22 * C),
    eventually_mul_pow_le_exp 4 0 two_pos] with L near lower big four
  filter_upwards [lower] with N lower L' ⟨ge, le⟩ t ht ι _ a b ha hb
  have ha' (i) := (ha i).deeper le
  have h1 := near N ι a b ha' fun i => (hb i).deeper (by omega)
  have h2 := lower ι a (fun _ => L ^ 2 * N) (fun _ => L' ^ 2 * N) fun i =>
    ⟨ha' i, fits_of_large hC big le_rfl _ (ha' i).isSupportedIn, by gcongr, by gcongr⟩
  have : 4 * Real.exp (L / 2) ≤ Real.exp t :=
    (mul_le_mul_of_nonneg_right (by simpa using four) (Real.exp_nonneg _)).trans
      (by rwa [← Real.exp_add, Real.exp_le_exp, add_halves])
  linarith [excess_le_excess (X := X) (by positivity) (mul_le_mul_of_nonneg_right this N.cast_nonneg) a
    fun _ => L' ^ 2 * N]

theorem eventually_chain (hC : 1 ≤ C) : ∀ᶠ L : ℕ in atTop, ∀ L' ≥ 2 * L, ∀ᶠ N : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ → ℕ), IsList C L' N a → (∀ i, Count C L N (b i)) →
    listExcess X L N b ≤ listExcess X L' N a + Fintype.card ι * N ^ 2 / L +
      3 * Real.exp (L / 2) * N * ∑ i, apart (a i) (b i) := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 ((eventually_compare X hC).and (eventually_trunc C))
  filter_upwards [eventually_gt_atTop L₀] with L lt L' le
  induction' e : L' - L using Nat.strong_induction_on with d ih generalizing L
  rcases le_total L' (10 * L) with short | long
  · filter_upwards [(h L lt.le).1] with N h ι _ a b ha hb
    have : (0 : ℝ) ≤ Fintype.card ι * N ^ 2 / L := by positivity
    have := h L' ⟨by omega, short⟩ (L' / 2) (by rify at le; linarith) ι a b ha.count hb
    rw [← listExcess] at this
    linarith
  filter_upwards [(h L lt.le).1, ih _ (by omega) (2 * L) (by omega) (by omega) rfl] with N h1 h2 ι _ a b ha hb
  have c := (ha.trunc (2 * L)).count
  replace h1 := h1 (2 * L) ⟨by omega, by omega⟩ ((2 * L : ℕ) / 2) (by simp) ι _ b c hb
  replace h2 := h2 ι a _ ha c
  have h3 := (h (2 * L) (by omega)).2 L' N ι a ha
  have h4 : ∑ i, apart (trunc (2 * L) (a i)) (b i) ≤ ∑ i, apart (a i) (b i) := sum_le_sum fun i _ =>
    ((c i).tame.sub (hb i).tame).abs.deg_mono ((ha.count i).tame.sub (hb i).tame).abs fun μ _ => by
      unfold trunc; split_ifs with lt
      · rfl
      · simp [((hb i).deeper (L' := 2 * L) (by omega)).eq_zero_below μ (not_lt.1 lt)]
  have spare : (0 : ℝ) ≤ Fintype.card ι * N ^ 2 / L := by positivity
  rw [← listExcess] at h1
  push_cast at h2 h3
  linear_combination h1 + h2 + h3 + 3 * Real.exp (L / 2) * N * h4 + 11 / 40 * spare

theorem listExcess_const {L N : ℕ} {a : ℝ → ℕ} (fits : Fits (L ^ 2 * N) (digits a)) :
    listExcess X L N (fun _ : ι => a) = Fintype.card ι * listExcess X L N fun _ : Unit => a := by
  have pos : 0 ≤ Real.exp (L / 2) * N := by positivity
  simp only [listExcess, excess, mul_sub (Fintype.card ι : ℝ)]
  rw [← cost_penalisedHeight_pi_const pos, cost_penalisedHeight_pi_box pos fun _ _ => fits]
  exact congrArg₂ _ (cost_penalisedHeight_box_equiv (X := X) (α := fun _ : ι => digits a) (n := fun _ => L ^ 2 * N) pos
    (Equiv.prodPUnit ι)).symm (by simp)

variable {X} in
theorem excessLE_of_lists {f : ℝ → ℝ} {C' q : ℝ} (hf : IsDivisor C' f)
    (h : ∀ ε > 0, ∃ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ℝ → ℕ),
      IsList C L N a ∧ ∑ i, deg (fun μ => |a i μ - N * f μ|) ≤ Fintype.card ι * N * ε ∧
      listExcess X L N a ≤ Fintype.card ι * ((q + ε) * N ^ 2)) : ExcessLE X f q := by
  obtain ⟨D, ⟨hf, le⟩, hD, CD⟩ := (hf.eventually.and ((eventually_ge_atTop 1).and (eventually_ge_atTop C))).exists
  intro ε pos
  have pos' : 0 < ε / 8 := by positivity
  filter_upwards [eventually_chain X hD, hf.eventually_read pos', eventually_div_le 1 pos',
    eventually_le_cast (22 * D)] with L chain near small big
  obtain ⟨L', deep, h⟩ := frequently_atTop.1 (h (ε / 8 / Real.exp (L / 2)) (by positivity)) (2 * L)
  filter_upwards [chain L' deep, near, h] with N chain near ⟨ι, _, _, a, ha, close, cheap⟩
  have c := hf.count_read le L N
  have h1 := chain ι a _ (ha.weaken CD) fun _ => c
  rw [listExcess_const X (fits_of_large hD big le_rfl _ (c.deeper (by omega)).isSupportedIn)] at h1
  have h2 (i) : apart (a i) (read L N f) ≤
      deg (fun μ => |a i μ - N * f μ|) + deg fun μ => |read L N f μ - N * f μ| := by
    have t1 := ((ha.count i).tame.sub (hf.tame.mul N)).abs
    have t2 := (c.tame.sub (hf.tame.mul N)).abs
    rw [← t1.deg_add t2]
    exact ((ha.count i).tame.sub c.tame).abs.deg_mono (t1.add t2) fun μ _ => dist_triangle_right (α := ℝ) ..
  have h3 := sum_le_sum (s := univ) fun i _ => h2 i
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h3
  have h4 : ε / 8 / Real.exp (L / 2) ≤ ε / 8 := div_le_self pos'.le (Real.one_le_exp (by positivity))
  have h5 := div_mul_cancel₀ (ε / 8) (Real.exp_ne_zero (L / 2))
  rw [← listExcess]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := ι)))
  linear_combination h1 + cheap + 3 * Real.exp (L / 2) * N * (h3 + close) + (3 * Fintype.card ι * N : ℝ) * near +
    (Fintype.card ι * N ^ 2 : ℝ) * (h4 + small + 3 * h5)

end FontaineMazurTheory.Heights
