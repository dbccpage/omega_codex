import Gln.GaussianModel.TensorProducts.Volume.Limit
import Gln.GaussianModel.TensorProducts.Volume.Nonzero

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Real Filter Topology Theory Finset
open Grand.Chain (join)

variable {d M : ℕ} {f : GL (Fin d) 𝔸 → ℂ}

abbrev Shift (d : ℕ) := GL (Fin d) ℝ × GL (Fin d) Zhat

abbrev shifted (f : GL (Fin d) 𝔸 → ℂ) (t : Shift d) (h : GL (Fin d) 𝔸) : ℂ := f (join t.1 t.2 * h)

theorem exists_cover {A} (v : IsVector M A f) : ∃ s : Finset (Shift d × ℝ × ℕ), ∀ g k, IsSmall 2 g → ∃ t ∈ s, 2 < t.2.2 * ‖trunc (shifted f t.1) t.2.1 (join g k)‖ ^ 2 := by
  have box : IsCompact {m : Matrix (Fin d) (Fin d) 𝔸 | ∀ i j, m i j ∈ Set.Icc (-2 : ℝ) 2 ×ˢ (Zhat : Set 𝔸f)} := (isCompact_Icc.prod isCompact_Zhat).matrix
  obtain ⟨s, h⟩ := (Units.isClosedEmbedding_embedProduct.isCompact_preimage (box.prod (box.image MulOpposite.continuous_op))).elim_finite_subcover
    (fun t : Shift d × ℝ × ℕ => {h | 2 < t.2.2 * ‖trunc (shifted f t.1) t.2.1 h‖ ^ 2})
    (fun t => isOpen_lt continuous_const (by
      have := v.continuous
      simp only [trunc, norm_mul, Complex.norm_of_nonneg (cutoff_mem ..).1, cutoff_mul_norm, shifted]; fun_prop)) fun h _ => by
      obtain ⟨x, ne⟩ := Function.ne_iff.1 v.ne_zero
      obtain ⟨a, k, γ, rfl⟩ := Cycle.Tube.exists_join x
      obtain ⟨b, l, δ, rfl⟩ := Cycle.Tube.exists_join h
      have ne : shifted f (a * b⁻¹, k * l⁻¹) (join b l * ratGL δ) ≠ 0 := by simpa [shifted, ← mul_assoc, v.right, Cross.join_mul_join] using ne
      obtain ⟨r, small⟩ := ((((v.translate (a * b⁻¹) (k * l⁻¹)).negligible_floor id).tendsto tendsto_id).eventually_lt_const (norm_pos_iff.2 ne)).exists
      obtain ⟨m, big⟩ := exists_lt_nsmul (pow_pos (norm_pos_iff.2 fun e : trunc (shifted f (a * b⁻¹, k * l⁻¹)) r (join b l * ratGL δ) = 0 =>
        small.not_ge (by simpa [e] using norm_trunc_sub (shifted f (a * b⁻¹, k * l⁻¹)) r (join b l * ratGL δ))) 2) 2
      exact Set.mem_iUnion.2 ⟨(_, r, m), nsmul_eq_mul m (_ : ℝ) ▸ big⟩
  refine ⟨s, fun g k l => ?_⟩
  simpa only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] using
    @h (join g k) ⟨fun i j => ⟨abs_le.1 (l i j).1, (k.1 i j).2⟩, (join g k)⁻¹.1, fun i j => ⟨abs_le.1 (l i j).2, (k⁻¹.1 i j).2⟩, rfl⟩

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [Nonempty I] [Setting I n P] {F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ} {A : ∀ j, GaussianFoundations.Ideles.Place ℚ → Fin (n j) → ℂ}

variable (P) in
theorem exists_cutoff (R : ι → ℝ) {j} (v : IsVector (N j) (A j) (F j)) : ∃ (s : Finset (Shift (n j))) (B C : ℝ) (D : P → ℝ),
    (∀ {X Y}, Times R (fun _ => B) (fun _ => sound N) (fun _ => {p | Reaches B (chain j p) (spot 0 p)}) X Y j →
      Cutoff R (fun _ => sound N) (fun _ => {p | Reaches B (chain j p) (spot 0 p)}) (fun _ => D) X Y B j) ∧
    ∀ p, lasts j p < D p → |spot 0 p| ≤ 7 / 40 ∧ ∃ t ∈ s, 1 ≤ C * ‖valueAt (shifted (F j) t) (chain j p) (spot 0 p)‖ ^ 2 := by
  classical
  have := Factors.neZero P j
  obtain ⟨s, cover⟩ := exists_cover v
  let χ (σ) : ℂ := plateau (-8⁻¹) 8⁻¹ 20⁻¹ σ
  have short {σ} (h : χ σ ≠ 0) : |σ| ≤ 7 / 40 := by
    have := plateau_ne_zero (by norm_num) (by norm_num) (Complex.ofReal_ne_zero.1 h); exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have w (t : Shift (n j) × ℝ × ℕ) := Hodge.weights (χ := χ) (R := fun _ : Unit => t.2.1) (α := fun _ => 0) (S := fun _ => {N j}) (v.translate t.1.1 t.1.2)
    (Complex.ofRealCLM.contDiff.comp contDiff_plateau) (fun σ h => by linarith [short h]) (.const _) fun _ => rfl
  obtain ⟨B, height⟩ : ∃ B, ∀ t ∈ s, HeightLE B (cuspWeight (shifted (F j) t.1) χ t.2.1 0) := Eventually.exists (f := atTop) <| s.eventually_all.2 fun t _ =>
    let ⟨K, _, h⟩ := Hodge.wide_height (w t); (eventually_ge_atTop (K ())).mono fun B l => h _ (.const B) (fun _ => l) ()
  let val (t : Shift (n j) × ℝ × ℕ) (p : P) := χ (spot 0 p) * valueAt (trunc (shifted (F j) t.1) t.2.1) (chain j p) (spot 0 p)
  have some {p} (ne : ∑ t ∈ s, t.2.2 * ‖val t p‖ ^ 2 ≠ 0) : ∃ t ∈ s, val t p ≠ 0 :=
    (exists_ne_zero_of_sum_ne_zero ne).imp fun _ => .imp_right fun h e => by simp [e] at h
  have reaches {p} (m : p ∈ sound N) (ne) : Reaches B (chain j p) (spot 0 p) := let ⟨t, k, ne⟩ := @some p ne
    reaches_of_value (a := fun σ => χ (σ - 0)) m.choose_spec.2.2 (height t k) (by simpa using left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)
  have level := Hodge.mem_levels (𝒯 := whole R fun _ => sound (P := P) N) (fun _ => sound_le j) v.level_ne j
  refine ⟨s.image (·.1), B, ∑ t ∈ s, (t.2.2 : ℝ) + 1, fun p => (∑ t ∈ s, t.2.2 * ‖val t p‖ ^ 2) * lasts j p,
    fun times => ⟨times, ?_, fun _ p m pos => reaches m (left_ne_zero_of_mul pos.ne'), ?_⟩, fun p l => ?_⟩
  · obtain ⟨x, E, e⟩ := exists_whole_ends P N (R := R) (fun _ => 0) j (.const B)
    have label (t) (m : t ∈ s) : (whole R fun _ => sound N).Label E fun _ => val t := by
      obtain ⟨Q, -, k⟩ := (w t).out
      obtain ⟨_, rfl, k⟩ := k ()
      exact (Weighs.label ⟨e, ⟨⟨_, .const (Q ()), fun i => ⟨_, level i, k⟩⟩, (w t).short (i := ())⟩, fun _ => height t m⟩).congr fun _ p m _ =>
        (weight_spot m.choose_spec.2.2 (fun _ h => by linarith [short h]) _).trans (by rw [sub_zero])
    refine (good_mul (w := fun _ p => ∑ t ∈ s, t.2.2 * ‖val t p‖ ^ 2) ((Label.sum e.slim fun t m => (Label.const e.slim (.const (t.2.2 : ℂ))).mul
      ((label t m).mul (label t m).conj)).congr fun _ _ _ _ => by simp [Complex.mul_conj'])).congr fun i p m => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    exact (e.eq i p m _ ((abs_spot_sub ..).le.trans (by norm_num)) (reaches m ne)).2
  · rintro i p m near ⟨g, small, st, e⟩
    have pos : 0 < (chain j p).zp m.choose := by simpa using m.choose_spec.2.2
    obtain ⟨k, h⟩ := exists_at pos st
    obtain ⟨t, mem, big⟩ := cover g k small
    have tr := v.translate t.1.1 t.1.2
    have := h.valueAt_eq (F := trunc (shifted (F j) t.1) t.2.1) pos (fun h γ => by simp only [trunc, cutoff, shifted, tr.right h γ])
      (fun k l h => by simp only [trunc, cutoff, shifted, show F j _ = F j _ from tr.level k l h]) ⟨v.level_ne, (level i).2 p m⟩
    refine mul_le_mul_of_nonneg_right (big.le.trans ((single_le_sum (fun _ _ => by positivity) mem).trans_eq' ?_)) (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..)
    rw [Cross.position_join, ← position_join, e] at this
    simp [val, χ, plateau_eq_one (δ := 20⁻¹) (by simp) (abs_lt.1 near).1.le (abs_lt.1 near).2.le, this]
  have one := lt_of_mul_lt_mul_right ((one_mul _).trans_lt l) (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..)
  refine ⟨short (left_ne_zero_of_mul (some (one_pos.trans one).ne').choose_spec.2), exists_mem_image.2 ?_⟩
  contrapose! one
  refine le_of_mul_le_mul_left (a := ∑ t ∈ s, (t.2.2 : ℝ) + 1) ?_ (by positivity)
  rw [mul_sum, mul_one]
  refine le_add_of_le_of_nonneg (sum_le_sum fun t m => (mul_left_comm ..).trans_le (mul_le_of_le_one_right (by simp) ((one t m).le.trans' ?_))) zero_le_one
  gcongr
  refine (norm_mul_le_of_le ((Complex.norm_of_nonneg (plateau_nonneg (by norm_num) (by simp))).trans_le plateau_le_one) ?_).trans_eq (one_mul _)
  unfold valueAt; split; exacts [norm_trunc_le .., le_rfl]

variable (P) in
theorem exists_translates (vec : ∀ j, IsVector (N j) (A j) (F j)) : ∃ t : ∀ j, Shift (n j), ∃ v > 0, Integrates P N (fun j => shifted (F j) (t j)) v := by
  classical
  have tr (t : ∀ j, Shift (n j)) (j) := (vec j).translate (t j).1 (t j).2
  choose v nonneg int using fun t => exists_integrates P (tr t)
  by_contra none
  have zero (t) : v t = 0 := (nonneg t).eq_of_not_lt' fun l => none ⟨t, _, l, int t⟩
  choose s B₀ C D cutoff big using fun j => exists_cutoff P (Nat.cast : ℕ → ℝ) (vec j)
  have short := profiles_of_short Nat.cast (show profileTentFunction (1 / 5) ∈ shorts (1 / 5) by simpa using profileTentFunction_sub_mem_shorts (t := 0) (h := 1 / 5) (ρ := 1 / 5) (by simp))
  have good (t) := good_weighted P (tr t) { short with short := fun ne => (short.short (i := 0) ne).trans (by norm_num) }
  obtain ⟨B, bB, -, le, height⟩ := Hodge.exists_wide ((eventually_all.2 fun j => wide_ge (.const (B₀ j))).and ((Fintype.piFinset s).eventually_all.2 fun t _ => (good t).2))
  choose x E e using fun j => exists_whole_ends P N (fun _ => 0) j bB
  choose X Y bX bY _ _ eX eY using fun j => exists_actual (e j)
  choose V bV eV using fun t => (good t).1
  have fit (t m) := fit_of_truncated_weights (tr t) short (fun _ _ m => ⟨_, m.choose_spec.2.2⟩) (height t m) (bV t).normed (eV t) bX bY eX eY
  have sub := above_sound (P := P) (ι := ℕ) vec
  have low (j i) : sound N ∩ {p : P | Reaches (B₀ j) (chain j p) (spot 0 p)} ⊆ sound N ∩ {p | Reaches (B i) (chain j p) (spot 0 p)} := fun _ m => ⟨m.1, m.2.mono (le j i)⟩
  have pos (t : ∀ j, Shift (n j)) (p : P) : 0 ≤ weighted (fun j => shifted (F j) (t j)) 0 (profileTentFunction (1 / 5)) p :=
    mul_nonneg (mul_nonneg (profileTentFunction_nonneg _) (by positivity)) (le_ciInf fun _ => FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..)
  refine not_negligible exists_nat_ge (.const _) (fun j => (cutoff j ⟨bX j, bY j, fun _ _ => (·.2), NegligibleOn.mono (eX j) (low j), NegligibleOn.mono (eY j) (low j)⟩).mono sub)
    bB (fun j => Times.mono ⟨bX j, bY j, fun _ _ => (·.2), eX j, eY j⟩ fun i => Set.inter_subset_inter_left _ (sub i))
    (Actual.sum (s := Fintype.piFinset s) fun t _ => bV t).normed (fun j => (Below.sum fun t m => (fit t m).2 j).shrink sub)
    (NegligibleOn.mono (Near.sum fun t m => (fit t m).1.near) sub) (fun _ p _ => sum_nonneg fun t _ => pos t p) (K := |40 * ∏ j, C j|) (fun _ p _ l => ?_) ?_
  · choose near t mem one using fun j => big j p (l j)
    obtain ⟨j, least⟩ := exists_eq_ciInf_of_finite (f := (lasts · p))
    refine ⟨j, le_trans ?_ (mul_le_mul (le_abs_self _) (single_le_sum (fun t _ => pos t p) (Fintype.mem_piFinset.2 mem)) (pos t p) (abs_nonneg _))⟩
    have : 1 ≤ 40 * profileTentFunction (1 / 5) (spot 0 p) := by linarith [near j, show _ ≤ profileTentFunction (1 / 5) (spot 0 p) from le_max_left ..]
    refine (le_mul_of_one_le_left (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..) (one_le_mul_of_one_le_of_one_le this (one_le_prod₀ (s := univ) fun j _ => one j))).trans_eq ?_
    rw [weighted, ← least, prod_mul_distrib]; ring
  refine (Negligible.sum fun t m => (int t short).eq (hasPrime_sound vec _) (fit t m).1).congr fun i => ?_
  simp [zero, cl_sum, sum_mul, mul_sum]

end GaussianTensorProducts.Volume
