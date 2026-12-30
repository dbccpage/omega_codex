import Gln.GaussianModel.Foundations.Motives.Boxes.Basic
import Gln.GaussianModel.Foundations.Motives.Boxes.WideBoxMarking

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Function Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Digit} {M : Lead R} {S : System ℓ r} (B : Box M S) {j n : ℕ} {s ε : ℝ}

theorem add_smul_add_smul (y z : L.SubspaceFlag) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : y + a • z + b • z = y + (a + b) • z := by
  have near (c : ℝ) (h : 0 ≤ c) := d2_add_add_le y y (c • z) (a • z) |>.trans_eq (by rw [d2_self, zero_add, d2_smul_smul _ h p])
  have h1 : d2 y (y + a • z) ≤ a * ‖z‖ := by simpa [abs_of_nonneg p] using near 0 le_rfl
  have h2 : d2 (y + (a + b) • z) (y + a • z) ≤ b * ‖z‖ := by simpa [abs_of_nonneg q] using near (a + b) (by positivity)
  have h3 := neg_le_of_abs_le ((abs_pair_sub_le y (y + a • z) z).trans (mul_le_mul_of_nonneg_right h1 z.norm_nonneg))
  have h4 := le_pair_add_add y ((a + b) • z) z 0
  have := d2_add_sq_le (y + (a + b) • z) (y + a • z) (b • z)
  simp only [pair_zero_right, add_zero, pair_smul_left _ _ (add_nonneg p q), pair_self, pair_smul_right _ _ q, Flag.norm_smul _ q] at h4 this
  replace h2 := pow_le_pow_left₀ (d2_nonneg ..) h2 2
  exact (d2_eq_zero.1 ((sq_nonpos_iff _).1 (by nlinarith))).symm

theorem d2_smul_add_le (y y' z : L.SubspaceFlag) (h : s ∈ Icc 0 1) : d2 (s • y + z) (s • y' + z) ≤ d2 (y + z) (y' + z) := by
  have (y : L.SubspaceFlag) : s • y + z = s • (y + z) + (1 - s) • z := by
    rw [Flag.smul_add _ _ h.1, add_smul_add_smul _ _ h.1 (sub_nonneg.2 h.2)]; simp
  grw [this y, this y', d2_add_add_le, d2_self, add_zero, d2_smul _ _ h.1]
  exact mul_le_of_le_one_left (by simp) h.2

theorem d2_carry {α : Type} {k : _ → α} {c σ δ y} {T : Finset Digit} (h : j ≠ 0) (hs : s ∈ Icc 0 1) (r : Reads k c) (d : DependsOn k T)
    (off : Disjoint (B.digits j : Set Digit) T) (v : VariesOn (control ℓ B.κ).u y)
    (e : ∀ x x', k x = k x' → dist (y x - B.arg j σ δ x) (y x' - B.arg j σ δ x') ≤ ε) :
    d2 (s • M.mark (control ℓ B.κ) y + R.flag k) (s • B.mark j σ δ + R.flag k) ≤ M.C * (ε + (ℓ ^ j : ℝ)⁻¹) ^ (3⁻¹ : ℝ) := by
  choose f near using fun a => Motives.Digit.exists_round (ℓ ^ j) (y (invFun k a) - B.arg j σ δ (invFun k a))
  have o : (coefs S B.N false j).Off k := ⟨T, fun i m n => disjoint_left.1 off (Finset.mem_union_right _ n) m, d⟩
  have w := B.variesOn σ δ h
  have d' := d.mono off.subset_compl_left
  rw [B.mark_eq σ δ h]
  refine (d2_smul_add_le _ _ _ hs).trans ?_
  rw [← M.mark_add_flag w (γ := (coefs S B.N false j).add _ (o.comp fun a => level S B.N j (f a).val)) (fun a => ZMod.toAddCircle (f a)) r
    (B.dependsOn_arg j σ δ) (by simp [Box.digits]) d' (off_control.add _ _) fun x =>
      ⟨o.add .., by rw [B.arg_add, value_level, ZMod.toAddCircle_apply, Int.cast_natCast, Nat.cast_pow]⟩]
  grw [d2_add_add_le, d2_self, add_zero]
  refine M.d2_mark_le v (((w.apart ⟨_, B.dependsOn_u j⟩ (B.dependsOn_u j) (B.dependsOn_arg j σ δ) d').add
    (r.finitary.map fun a => ZMod.toAddCircle (f a)) fun _ _ e => by simp_all).of_factors fun _ _ => congrArg Prod.snd) fun x => ?_
  rw [dist_eq_norm, ← sub_sub, ← dist_eq_norm, ← Nat.cast_pow]
  exact (dist_triangle_right ..).trans (add_le_add (e _ _ (invFun_eq ⟨x, rfl⟩).symm) (near _))

theorem d2_mark_low (h : j ≠ 0) (l : j ≤ n) (hs : s ∈ Icc 0 1) (σ δ) :
    d2 (s • B.mark n σ δ + B.low j n) (s • B.mark j σ δ + B.low j n) ≤ M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  rw [B.mark_eq σ δ (show n ≠ 0 by omega), Box.low, ← R.flag_digits, ← zero_add (ℓ ^ j : ℝ)⁻¹]
  refine d2_carry B h hs (.digits _) (dependsOn_digits _) (B.disjoint_low j n) (B.variesOn σ δ (by omega)) fun x y e => ?_
  have e := eqOn_block.1 (restrict_eq_iff_eqOn.1 e)
  simp only [Box.arg, coefs_read, S.ofDigits_split l, map_add, add_sub_add_right_eq_sub, add_sub_cancel_left, dist_le_zero]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k m => by rw [e a k (Finset.mem_Ico.1 m).1 (Finset.mem_Ico.1 m).2])

theorem off_other (N b) : (coefs S N b n).Off (coefs S N (!b) n).read := ⟨_, fun i => by cases i <;> simp +contextual, Register.dependsOn _⟩

variable (n) in
def mix : Aut L := R.gate ((coefs S B.N false n).add _ (off_other B.N false))⁻¹

abbrev lowWide (R : Readings L ℓ Digit) (S : System ℓ r) (N j n : ℕ) : L.SubspaceFlag := R.q (ones (block (S.rank N) true j n))

theorem disjoint_wide (n) : Disjoint (B.digits n : Set Digit) (block (S.rank B.N) true 0 n) :=
  disjoint_left.2 fun i => by cases i <;> simp +contextual [Box.digits]

theorem low_add_mix : B.low j n + mix B n • R.q (-ones (block (S.rank B.N) true 0 n)) = mix B n • R.q (-ones (block (S.rank B.N) true 0 (min j n))) := by
  let γ := (coefs S B.N false n).add _ (off_other B.N false)
  let η := (coefs S B.N true n).add _ ((off_other B.N true).comp (-·))
  have o b := off_other (S := S) (n := n) B.N b
  have o' := o true; replace o := o false
  simp only [Bool.not_true, Bool.not_false] at o o'
  have fix {k} (l : k ≤ n) : R.gate η⁻¹ • R.q (-ones (block (S.rank B.N) true 0 k)) = R.q (-ones (block (S.rank B.N) true 0 k)) := by
    rw [map_inv, inv_smul_eq_iff, gate_smul_neg_ones fun x y => ?_]
    have out : EqOn (η.1 x) (η.1 y) (↑(block (S.rank B.N) true 0 n))ᶜ ↔ EqOn x y (↑(block (S.rank B.N) true 0 n))ᶜ :=
      forall₂_congr fun i m => by rw [(coefs S B.N true n).add_apply _ _ x m, (coefs S B.N true n).add_apply _ _ y m]
    rw [show (↑(block (S.rank B.N) true 0 k))ᶜ = (↑(block (S.rank B.N) true 0 n))ᶜ ∪ (block (S.rank B.N) true k n : Set Digit) by
      ext i; cases i <;> simp; grind, eqOn_union, eqOn_union, out, ← read_sub_mem, ← read_sub_mem]
    refine and_congr_right fun e => ?_
    simp [η, (coefs S B.N false n).dependsOn fun i m => e (disjoint_left.1 (disjoint_wide B n) (Finset.mem_union_right _ m))]
  have swap : R.gate (η * γ) • B.low j n = lowWide R S B.N j n := R.gate_smul_q_ones fun x y => by
    rw [← read_sub_mem, ← read_sub_mem, sub_mem_comm_iff]; simp [η, γ, o.add, neg_add_eq_sub]
  have split : R.q (-ones (block (S.rank B.N) true 0 (min j n))) = lowWide R S B.N j n + R.q (-ones (block (S.rank B.N) true 0 n)) := by
    rw [← R.q_add]; congr 1; ext i; cases i <;> simp [ones_apply]; grind
  rw [← fix (min_le_right j n), split, aut_add, fix le_rfl, aut_add, ← swap]
  simp [mix, γ, mul_smul]

variable (ℓ) in
def slack (n : ℕ) : ℝ := (2 * (ℓ ^ (n / 4) : ℝ)⁻¹) ^ (3⁻¹ : ℝ)

theorem d2_mix_mark (h : n ≠ 0) (hs : s ∈ Icc 0 1) (σ δ) :
    let y := s • B.mark n σ δ + R.flag (wideRead S B.N n σ); d2 (mix B n • y) y ≤ M.C * slack ℓ n := by
  have o : (coefs S B.N false n).Off (wideRead S B.N n σ) := (off_other B.N false).comp fun v => Motives.Digit.lead _ (value σ v.1)
  have w := B.variesOn σ δ h
  have := M.C_pos
  dsimp only
  rw [aut_add, aut_smul, mix, ← R.flag_comp_eq_gate_inv_smul (reads_wide ..), funext (o.add _ _)]
  nth_rw 1 [B.mark_eq σ δ h]
  rw [← M.mark_comp w (off_control.add _ _)]
  refine (d2_carry B (ε := ((ℓ ^ (n / 4) : ℕ) : ℝ)⁻¹) h hs (reads_wide ..) (dependsOn_wideRead S B.N n σ) (disjoint_wide B n)
    ((w.comp _).of_factors fun _ _ => by simp [off_control.add]) fun x y e => ?_).trans ?_
  · simpa only [Function.comp, B.arg_add, add_sub_cancel_left] using! dist_le_of_lead e
  · rw [slack, two_mul, Nat.cast_pow]; have := hℓ.out.pos; gcongr; exacts [mod_cast this, n.div_le_self 4]

theorem le_lowWide {P : L.SubspaceFlag → ℝ} (l : j ≤ n) (p : 0 ≤ ε)
    (add : ∀ {z z' : L.SubspaceFlag}, z.In (Neutral ·) → z'.In (Neutral ·) → P z + P z' ≤ P (z + z')) (near : ∀ z, |P z - P (mix B n • z)| ≤ ε * ‖z‖)
    (pos : 0 ≤ P (lowWide R S B.N 0 n) + P (R.q (-ones (block (S.rank B.N) true 0 n)))) :
    P (B.low j n) ≤ P (lowWide R S B.N j n) + 2 * ε * √(S.rank B.N * n) := by
  have a := add (B.neutral_low j n) ((in_neutral_aut (mix B n)).2 (R.neutral_q (-ones (block (S.rank B.N) true 0 n))))
  rw [low_add_mix, min_eq_left l] at a
  have b := add (R.neutral_q (ones (block (S.rank B.N) true 0 n))) (R.neutral_q (-ones (block (S.rank B.N) true 0 j)))
  rw [← R.q_add, show _ + -_ = ones (block (S.rank B.N) true j n) by ext i; cases i <;> simp [ones_apply]; grind] at b
  have c {k} (l : k ≤ n) := abs_le.1 <| (near (R.q (-ones (block (S.rank B.N) true 0 k)))).trans (c := ε * √(S.rank B.N * n)) <| by
    rw [norm_opposite (R.q_add_neg _), R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul]; gcongr
  linarith [(c l).1, (c le_rfl).2]

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (ι t ξ ξ' : ℝ) (A A' : Style D) (g g' : GalQ)

omit [Averages L] in
theorem avg_marking (m : Marking L) : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag :=
  avg_windowLoads ((isMarks_act F m).map (·⁻¹ • m.flag)) ..

section
variable (R S) (N n : ℕ)

abbrev wideBox : L.SubspaceFlag := (wide R S N n).act g • (wide R S N n).avg F ι t ξ

omit [Averages L] in
theorem avg_wide : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => R.flag (wideRead S N n (F ω * g⁻¹)) := by
  simpa only [act_act_wide] using (avg_marking F ι t ξ (wide R S N n)).map ((wide R S N n).act g • ·)

theorem wideBox_eq : wideBox R S F ι t ξ g N n = average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => R.flag (wideRead S N n (F ω * g⁻¹)) := by
  simp only [wideBox, Marking.avg, ← average_aut (avg_marking F ι t ξ _), act_act_wide]

theorem mean_wideBox : (wideBox R S F ι t ξ g N n).mean = 0 := by
  rw [wideBox_eq, mean_average (avg_wide ..)]; simp [R.mean_flag (reads_wide ..)]

theorem from_wideBox : R.From (block (S.rank N) true 0 n) (wideBox R S F ι t ξ g N n) := by
  rw [wideBox_eq]; exact R.from_average (avg_wide ..) fun _ => R.from_flag (reads_wide ..) (dependsOn_wideRead _ _ _ _)

theorem norm_wideBox_le : ‖wideBox R S F ι t ξ g N n‖ ≤ √n ∧ (wideBox R S F ι t ξ g N n).height ≤ .ofReal (exp (ξ - t) * √n ^ 2 / 4) := by
  have h := avg_wide R S F ι t ξ g N n
  have := (h.integral_le (f := fun ω => ‖R.flag (wideRead S N n (F ω * g⁻¹))‖) (C := √n) (by simp) (.of_forall fun _ => by
    rw [R.norm_flag (reads_wide ..)]; gcongr; omega)).trans (mul_le_of_le_one_left (sqrt_nonneg _) (degree_windowLoads_le ι ξ))
  rw [wideBox_eq]
  exact ⟨h.norm_le.trans this, h.height_le.trans (by gcongr; exact integral_nonneg (by intro; simp))⟩

variable {n} in
theorem pair_wideBox_low (l : n / 4 ≤ j) : 0 ≤ pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) := by
  rw [wideBox_eq]
  simpa using (avg_wide R S F ι t ξ g N n).le_pair (R.neutral_q _) (.of_forall fun _ => (pair_wide_low R S N _ l).ge)

theorem pair_wideBox_add : 0 ≤ pair (wideBox R S F ι t ξ g N n) (lowWide R S N 0 n) +
    pair (wideBox R S F ι t ξ g N n) (R.q (-ones (block (S.rank N) true 0 n))) := by
  have h (c a e) := (avg_wide R S F ι t ξ g N n).le_pair (R.neutral_q c)
    (.of_forall fun _ => (R.pair_flag_q (c := c) (t := a) (reads_wide ..) (dependsOn_wideRead _ _ _ _) e).ge)
  rw [wideBox_eq]
  linarith [h (ones (block (S.rank N) true 0 n)) 1 (by simp +contextual), h (-ones (block (S.rank N) true 0 n)) (-1) (by simp +contextual)]

end

theorem d2_mix (h : n ≠ 0) : let y := B.gal n g • B.thin F ι t n ξ A + wideBox R S F ι t ξ g B.N n; d2 (mix B n • y) y ≤ M.C * slack ℓ n := by
  have a := B.avg_gal_thin F ι t n ξ A g
  have b := (avg_wide R S F ι t ξ g B.N n).marks
  have c := a.of_marks (a.marks.map₂ b (· + ·))
  dsimp only
  rw [B.gal_thin, wideBox_eq, ← R.average_add (disjoint_wide B n) a b (fun _ => In.smul (B.from_mark n _ _) (R.isLat_isMadeWithAuxDigits _) _)
    fun _ => R.from_flag (reads_wide ..) (dependsOn_wideRead _ _ _ _), ← average_aut c]
  exact ((c.map (mix B n • ·)).d2_le_of_le c.marks (.of_forall fun ω => d2_mix_mark B h (A.strength_mem ω) _ _)).trans
    (mul_le_of_le_one_left (mul_nonneg M.C_pos.le (by unfold slack; positivity)) (degree_windowLoads_le ι ξ))

theorem pair_sum_add : let y := B.gal n g • B.thin F ι t n ξ A + wideBox R S F ι t ξ g B.N n
    0 ≤ pair y (lowWide R S B.N 0 n) + pair y (R.q (-ones (block (S.rank B.N) true 0 n))) := by
  have {z} := (R.factors (disjoint_wide B n).symm).pair_add_left (z := z) (from_wideBox R S F ι t ξ g B.N n) (B.from_gal_thin F ι t n ξ A g)
  dsimp only
  rw [add_comm _ (wideBox ..), this (R.from_ones _), this (R.from_neg_ones _)]
  simpa using pair_wideBox_add R S F ι t ξ g B.N n

omit [Sheaves L] [Places L] [Averages L] in
theorem from_block (s b j n) : R.From (block s b 0 n) (R.q (ones (block s b j n))) := (R.from_ones _).mono fun i => by cases i <;> simp +contextual

variable (M S) in
def mixError (N n : ℕ) : ℝ := 2 * (M.C * slack ℓ n) * √(S.rank N * n)

theorem pair_le_wide (h : n ≠ 0) (l : j ≤ n) :
    pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) ≤ pair (wideBox R S F ι t ξ g B.N n) (lowWide R S B.N j n) + mixError M S B.N n := by
  have f := R.factors (disjoint_wide B n)
  have a := B.from_gal_thin F ι t n ξ A g
  have b := from_wideBox R S F ι t ξ g B.N n
  have d := d2_mix B F ι t ξ A g h
  have := le_lowWide B l ((d2_nonneg ..).trans d) (P := pair _) (fun _ _ => le_pair_add_right ..) (fun z => ?_) (pair_sum_add B F ι t ξ A g)
  · rw [f.pair_add_left a b (z := B.low j n) ((from_block _ _ _ _).mono (by simp [Box.digits])), add_comm _ (wideBox ..), f.symm.pair_add_left b a (from_block _ _ _ _)] at this
    simpa [mixError] using this
  · rw [← pair_aut (mix B n) _ z, ← norm_aut (mix B n) z]; exact (abs_pair_sub_le ..).trans (mul_le_mul_of_nonneg_right d (by simp))

theorem midRampPairing_le_wide (h : n ≠ 0) (l : j ≤ n) (p) : ∀ᵐ v ∂placesOver D p, ∀ a ξ ξ' A A' g g',
    midRampPairing v a (B.gal n g • B.thin F ι t n ξ A) (B.gal n g' • B.thin F ι t n ξ' A') (B.low j n) ≤
      midRampPairing v a (wideBox R S F ι t ξ g B.N n) (wideBox R S F ι t ξ' g' B.N n) (lowWide R S B.N j n) + mixError M S B.N n := by
  filter_upwards [R.midRampPairing_add_left D p] with v apart o ξ ξ' A A' g g'
  have f := disjoint_wide B n
  have a := B.from_gal_thin F ι t n ξ A g
  have a' := B.from_gal_thin F ι t n ξ' A' g'
  have b := from_wideBox R S F ι t ξ g B.N n
  have b' := from_wideBox R S F ι t ξ' g' B.N n
  have c := pair_sum_add B F ι t ξ A g (n := n)
  have c' := pair_sum_add B F ι t ξ' A' g' (n := n)
  have d := d2_mix B F ι t ξ A g h
  have d' := d2_mix B F ι t ξ' A' g' h
  generalize B.gal n g • B.thin F ι t n ξ A = y, B.gal n g' • B.thin F ι t n ξ' A' = y', wideBox R S F ι t ξ g B.N n = w,
    wideBox R S F ι t ξ' g' B.N n = w' at *
  dsimp only at c c' d d'
  have := le_lowWide B l ((d2_nonneg ..).trans d) (le_midRampPairing_add v o (y + w) (y' + w')) (fun z => ?_) ?_
  · rw [apart (z := B.low j n) o f a a' ((from_block _ _ _ _).mono (by simp [Box.digits])) b b', add_comm y, add_comm y',
      apart o f.symm b b' (from_block _ _ _ _) a a'] at this
    simpa [mixError] using this
  · rw [← midRampPairing_aut v o (mix B n) _ _ z, ← norm_aut (mix B n) z]
    refine (abs_midRampPairing_sub_left ..).trans (mul_le_mul_of_nonneg_right ?_ (by simp))
    linarith [(rampDist_le_l2Dist v o ..).trans d, (rampDist_le_l2Dist v o ..).trans d']
  · have k (z) := (add_le_add (pair_le_rampPairing v o (y + w) z) (pair_le_rampPairing v o (y' + w') z)).trans (le_midRampPairing ..)
    linarith [k (lowWide R S B.N 0 n), k (R.q (-ones (block (S.rank B.N) true 0 n)))]

theorem d2_thin_low (h : j ≠ 0) (l : j ≤ n) (e : (windowLoads ι ξ).degree = 1) :
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤
      √(2 * pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n)) + M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  have a := B.avg_gal_thin F ι t n ξ A g
  have b := B.avg_gal_thin F ι t j ξ A g
  have c := a.d2_add_le e (B.neutral_low j n) (.of_forall fun ω => by
    rw [pair_smul_left _ _ (A.strength_mem ω).1]; exact mul_nonneg (A.strength_mem ω).1 (B.pair_mark_low _ _ h l))
  have d := (a.map (· + B.low j n)).d2_le_of_le (b.marks.map (· + B.low j n)) (.of_forall fun ω => d2_mark_low B h l (A.strength_mem ω) _ _)
  rw [R.average_add (B.disjoint_low j n) b (.const _) (fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _) fun _ => B.from_low j n,
    b.const_neutral (B.neutral_low j n), e, Flag.one_smul, one_mul] at d
  rw [B.gal_thin, B.gal_thin]
  exact (d2_triangle ..).trans (add_le_add ((d2_comm ..).trans_le c) d)

end GaussianFoundations.Motives.Boxes
