import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.BlockMatrices
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.TermCount

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

variable (e : r + (m + 1) = n) {h : G k r} {z : Fin r → Adele k} {g : G k (m + 1)}

theorem Sharp.torus_mul_mem_intBox {t} {κ : G k n} (hκ : κ ∈ Kmax k n)
    (ht : ∀ i, IsInt (t i : (Adele k)ˣ).1 ∧ ‖(t i).1.1‖ ∈ Set.Icc 1 2) : torus t * κ ∈ intBox k n := fun i j => by
  rw [torus_mul_apply, Prod.fst_mul, norm_mul]
  exact ⟨(ht i).1.mul (isInt_of_mem_maximalCompact hκ i j), (mul_le_of_le_one_right (norm_nonneg _) (norm_le_of_mem_maximalCompact hκ i j)).trans (ht i).2.2⟩

open Sharp

theorem isFramed_of_sharp_ne_zero (hF : Function.support F ⊆ supp k n y) (ne : sharp e F (frame e h z g) ≠ 0) :
    IsFramed y h z g := by
  obtain ⟨γ, hγ, x, rfl, mem⟩ : ∃ γ ∈ global k r, ∃ x : Matrix _ _ _, x (Fin.last m) = z ∧ block e (γ * h) x g ∈ supp k n y := by
    obtain ⟨c, w, ne⟩ : ∃ (c : Cosets (⊤ : Subgroup (G k r))) (w : _), F (block e c.out.1 0 1 * shear e w * frame e h z g) ≠ 0 := by
      by_contra! H
      simp [sharp, H] at ne
    rw [mul_assoc, shear_mul_frame, block_mul, one_mul] at ne
    exact ⟨_, c.out.2.1, _, funext fun j => by simp, hF ne⟩
  have last := lastRow_of_mem_supp mem (i := split e (.inr (Fin.last m))) (by simp; omega)
  have det := absDet_of_mem_supp mem
  rw [absDet_block, absDet_mul, absDet_of_mem_global hγ, one_mul] at det
  obtain ⟨u, hu, t, κ, hκ, eq, ht, hy⟩ := mem
  rw [mul_assoc, ← inv_mul_eq_iff_eq_mul] at eq
  have le {s} (f : Fin s → Fin n) : ∏ i, ‖(t (f i)).1.2‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => finNorm_nonneg _) fun i _ => (ht _).1.finNorm_le
  refine ⟨by simpa using hy.trans (le id), fun j => by simpa using last (split e (.inl j)),
    fun j => by simpa using last (split e (.inr j)), det.1, det.2.trans_eq (by rw [e]), ?_, ?_⟩
  · obtain ⟨u', hu', eq, -⟩ := lower_blocks e (inv_mem hu) eq
    exact ⟨u', hu', fun i j => eq i j ▸ torus_mul_mem_intBox hκ ht _ _⟩
  · obtain ⟨u', hu', eq⟩ := upper_block e (inv_mem hu) eq
    refine ⟨γ, hγ, (γ * h)⁻¹ * u' * torus fun i => t (split e (.inl i)), fun i j => ?_,
      u', hu', fun i => t (split e (.inl i)), 1, one_mem _, by group, fun i => ht _, hy.trans ?_⟩
    · rw [mul_torus_apply, eq, _root_.mul_inv_rev, ← map_inv, mul_torus_apply, Pi.inv_apply, Units.inv_mul_cancel_right]
      exact ⟨isInt_of_mem_maximalCompact (inv_mem hκ) _ _, (norm_le_of_mem_maximalCompact (inv_mem hκ) _ _).trans one_le_two⟩
    · rw [← (split e).prod_comp, Fintype.prod_sum_type]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => finNorm_nonneg _) (le _)

theorem Sharp.det_box {a : Matrix (Fin n) (Fin n) (Adele k)} (ha : ∀ i j, IsInt (a i j) ∧ ‖(a i j).1‖ ≤ 2) :
    IsInt a.det ∧ ‖a.det.1‖ ≤ n.factorial * 2 ^ n := by
  constructor
  · rw [det_apply']
    exact .sum fun _ _ => (isInt_intCast _).mul (.prod fun _ _ => (ha _ _).1)
  · have := det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (A := (RingHom.fst _ _).mapMatrix a) fun i j => (ha i j).2
    rw [← RingHom.map_det] at this
    simpa using this

theorem det_of_mul_mem_intBox {g : G k n} (hg : ∃ u ∈ Uni k n, u * g ∈ intBox k n) :
    IsInt g.1.det ∧ ‖g.1.det.1‖ ≤ n.factorial * 2 ^ n ∧ absDet g ≤ (n.factorial * 2 ^ n) ^ 2 := by
  obtain ⟨u, hu, hg⟩ := hg
  have := det_box hg
  rw [Units.val_mul, det_mul, det_of_mem_Uni hu, one_mul] at this
  exact ⟨this.1, this.2, (mul_le_of_le_one_right (sq_nonneg _) this.1.finNorm_le).trans (by gcongr; exact this.2)⟩

variable (k n) in
theorem isCompact_heightLE (R : ℝ) : IsCompact (heightLE k n R) := by
  have cpt {M : ℕ} (hM : 0 < M) : IsCompact {x : Adele k | IsInt ((M : Adele k) * x) ∧ ‖x.1‖ ≤ R} := by
    refine ((isCompact_box (k := k) (M * R)).image (continuous_const_mul (principal k (M : k)⁻¹))).of_isClosed_subset
      ((isClopen_isInt.1.preimage (continuous_const_mul _)).inter (isClosed_le continuous_fst.norm continuous_const))
      fun x hx => ⟨(M : Adele k) * x, ⟨hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 M.cast_nonneg⟩, ?_⟩
    beta_reduce
    rw [← mul_assoc, ← map_natCast (principal k), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), map_one, one_mul]
  convert ((Set.finite_Iic ⌊R⌋₊).subset (t := {M : ℕ | 0 < M ∧ M ≤ R}) fun M h => Nat.le_floor h.2).isCompact_biUnion
    fun M hM => isCompact_of_entries (n := n) (cpt hM.1)
  ext g
  simp only [heightLE, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, forall_and]
  exact exists_congr fun M => by tauto

namespace Sharp
variable {a b : G k n} {R R' : ℝ}

theorem height_mono (h : a ∈ heightLE k n R) (le : R ≤ R') : a ∈ heightLE k n R' := by
  obtain ⟨M, h0, h1, h⟩ := h
  exact ⟨M, h0, h1.trans le, fun i j => ⟨(h i j).1, (h i j).2.1, (h i j).2.2.1.trans le, (h i j).2.2.2.trans le⟩⟩

theorem height_inv (h : a ∈ heightLE k n R) : a⁻¹ ∈ heightLE k n R := by
  obtain ⟨M, h0, h1, h⟩ := h
  exact ⟨M, h0, h1, fun i j => ⟨(h i j).2.1, (h i j).1, (h i j).2.2.2, (h i j).2.2.1⟩⟩

theorem height_mul (ha : a ∈ heightLE k n R) (hb : b ∈ heightLE k n R') : a * b ∈ heightLE k n ((n + 1) * (R * R')) := by
  have key {a b : G k n} {M M' : ℕ} {R R' : ℝ} (ha : ∀ i j, IsInt ((M : Adele k) * a i j) ∧ ‖(a i j).1‖ ≤ R)
      (hb : ∀ i j, IsInt ((M' : Adele k) * b i j) ∧ ‖(b i j).1‖ ≤ R') (i j) :
      IsInt (((M * M' : ℕ) : Adele k) * (a * b : G k n) i j) ∧ ‖((a * b : G k n) i j).1‖ ≤ (n + 1) * (R * R') := by
    have h0 := (norm_nonneg _).trans (ha i j).2
    have h1 := (norm_nonneg _).trans (hb i j).2
    rw [Units.val_mul, mul_apply, Finset.mul_sum, Prod.fst_sum]
    refine ⟨.sum fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (ha i l).1.mul (hb l j).1,
      (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (ha i l).2 (hb l j).2).trans ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg h0 h1]
  obtain ⟨M, h0, h1, h⟩ := ha
  obtain ⟨M', h0', h1', h'⟩ := hb
  have := M.cast_nonneg.trans h1
  have := M'.cast_nonneg.trans h1'
  refine ⟨M * M', Nat.mul_pos h0 h0', le_trans (b := R * R') (by push_cast; gcongr)
    (le_mul_of_one_le_left (by positivity) (by simp)), fun i j => ?_⟩
  have p := key (fun i j => ⟨(h i j).1, (h i j).2.2.1⟩) (fun i j => ⟨(h' i j).1, (h' i j).2.2.1⟩) i j
  have q := key (fun i j => ⟨(h' i j).2.1, (h' i j).2.2.2⟩) (fun i j => ⟨(h i j).2.1, (h i j).2.2.2⟩) i j
  rw [mul_comm M', mul_comm R', ← _root_.mul_inv_rev] at q
  exact ⟨p.1, q.1, p.2, q.2⟩

theorem exists_height {C : Set (G k n)} (hC : IsCompact C) : ∃ R, C ⊆ heightLE k n R := by
  obtain ⟨q, R, hq, h⟩ := exists_box_superset
    (isCompact_iUnion fun i => isCompact_iUnion fun j => (hC.union hC.inv).image (continuous_entry i j))
  refine ⟨max q R, fun g hg => ⟨q, Nat.pos_of_ne_zero hq, le_max_left _ _, fun i j => ?_⟩⟩
  have a := h _ (Set.mem_iUnion₂.2 ⟨i, j, g, .inl hg, rfl⟩)
  have b := h _ (Set.mem_iUnion₂.2 ⟨i, j, g⁻¹, .inr (by simpa), rfl⟩)
  exact ⟨a.1, b.1, le_max_of_le_right a.2, le_max_of_le_right b.2⟩

theorem height_of_intBox (ha : a ∈ intBox k n) (le : (absDet a)⁻¹ ≤ R) : a ∈ heightLE k n (2 * (n.factorial * 2 ^ n) ^ 2 * R) := by
  have adj (i j) : IsInt (a.1.adjugate i j) ∧ ‖(a.1.adjugate i j).1‖ ≤ n.factorial * 2 ^ n := by
    rw [adjugate_apply]
    refine det_box fun i' j' => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simp, by simp, ha _ _]
  obtain ⟨int, hB, hB'⟩ := det_of_mul_mem_intBox (g := a) ⟨1, one_mem _, by simpa⟩
  generalize (n.factorial * 2 ^ n : ℝ) = B at *
  have hR : 0 < R := (inv_pos.2 (absDet_pos a)).trans_le le
  rw [inv_le_iff_one_le_mul₀ (absDet_pos a)] at le
  have one : 1 ≤ R * B ^ 2 := le.trans (by gcongr)
  have pos : 0 < ‖a.1.det.2‖ := finNorm_pos (GeneralLinearGroup.det a)
  obtain ⟨M, hM, eM, dvd⟩ := exists_norm (t := GeneralLinearGroup.det a) int
  have inv : ‖(a⁻¹).1.det.1‖ ≤ R * B := by
    have : ‖(a⁻¹).1.det.1‖ * ‖a.1.det.1‖ = 1 := by rw [← norm_mul, ← Prod.fst_mul, det_inv_mul]; simp
    calc _ ≤ ‖(a⁻¹).1.det.1‖ * (R * absDet a) := le_mul_of_one_le_right (norm_nonneg _) le
      _ = R * (‖a.1.det.1‖ * ‖a.1.det.2‖) := by unfold absDet; linear_combination R * ‖a.1.det.1‖ * ‖a.1.det.2‖ * this
      _ ≤ R * B := by gcongr; exact (mul_le_of_le_one_right (norm_nonneg _) int.finNorm_le).trans hB
  refine ⟨M, hM, ?_, fun i j => ⟨(isInt_natCast M).mul (ha i j).1, ?_, by linarith [(ha i j).2], ?_⟩⟩
  · suffices ‖a.1.det.2‖⁻¹ ≤ R * B ^ 2 by rw [eM]; exact this.trans (by linarith)
    rw [inv_le_iff_one_le_mul₀ pos, mul_assoc]
    exact le.trans (by unfold absDet; gcongr)
  · rw [inv_eq_adjugate, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    exact dvd.mul (adj i j).1
  · rw [inv_eq_adjugate]
    exact (norm_mul_le_of_le inv (adj i j).2).trans (by linarith)

theorem mul_exp_le {c : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) : c * Real.exp y ≤ Real.exp (c * (y + 1)) := by
  rw [mul_add_one, Real.exp_add, mul_comm]
  gcongr
  exacts [le_mul_of_one_le_left hy hc, by linarith [Real.add_one_le_exp c]]

end Sharp

theorem compactMod_of_quotSupp (hW : Function.support W ⊆ quotSupp k n y) : CompactMod (Uni k n) W := by
  refine ⟨_, isCompact_heightLE k n (2 * (n.factorial * 2 ^ n) ^ 2 * (Real.exp (-y))⁻¹), fun g hg => ?_⟩
  obtain ⟨⟨u, hu, mem⟩, le⟩ := hW hg
  exact ⟨u, hu, height_of_intBox mem (by rw [absDet_mul, absDet_of_mem_Uni hu, one_mul]; gcongr)⟩

theorem compactMod_reduced (hF : Function.support F ⊆ supp k n y) (z : Fin r → Adele k) (h : G k r) :
    CompactMod (Uni k (m + 1)) (reduced e F z h) := by
  refine compactMod_of_quotSupp (y := y + Real.log (absDet h)) fun g hg => ?_
  have := isFramed_of_sharp_ne_zero e hF (left_ne_zero_of_mul hg)
  refine ⟨this.quotient, ?_⟩
  rw [neg_add', Real.exp_sub, Real.exp_log (absDet_pos h), div_le_iff₀' (absDet_pos h)]
  exact this.le_absDet

variable (k r m) in
theorem exists_mul_mem_heightLE : ∃ C ≥ (0 : ℝ), ∀ (y : ℝ) (h : G k r) (z : Fin r → Adele k) (g : G k (m + 1)), IsFramed y h z g →
    Real.exp (-y) ≤ absDet g → ∃ γ ∈ global k r, γ * h ∈ heightLE k r (Real.exp (C * (y + 1))) := by
  obtain ⟨C, -, hC, cover⟩ := exists_compact_Uni (k := k) (n := r)
  obtain ⟨R, hR⟩ := exists_height hC
  obtain ⟨c, one, hc⟩ := exists_ge_ge (1 : ℝ) ((r + 1) ^ 2 * R * (2 * (r.factorial * 2 ^ r) ^ 2) ^ 2 * 4 ^ (r + (m + 1)))
  refine ⟨3 * c, by positivity, fun y h z g H le => ?_⟩
  obtain ⟨γ, hγ, a, ha, mem⟩ := H.sub
  have det := (absDet_of_mem_supp mem).1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)] at det le
  obtain ⟨u, hu, t, κ, hκ, eq, ht, -⟩ := mem
  obtain ⟨δ, hδ, mem⟩ := cover u hu
  have h1 := height_of_intBox (R := Real.exp y) (torus_mul_mem_intBox hκ ht) (by
    rw [eq, mul_assoc, absDet_mul, absDet_of_mem_Uni hu, one_mul] at det
    rwa [inv_le_iff_one_le_mul₀ (absDet_pos _)])
  have h2 := height_of_intBox (R := Real.exp y ^ 2 * 4 ^ (r + (m + 1))) ha (by
    rw [absDet_mul, absDet_mul, absDet_of_mem_global hγ, one_mul] at det
    have := absDet_pos a
    rw [inv_le_iff_one_le_mul₀ this]
    calc 1 ≤ Real.exp y ^ 2 * (absDet h * absDet g) * absDet a := by linarith [one_le_mul_of_one_le_of_one_le det le]
      _ ≤ _ := by gcongr; exact H.absDet_le)
  refine ⟨δ * γ, mul_mem hδ.1 hγ, ?_⟩
  rw [show δ * γ * h = δ * u * (torus t * κ) * a⁻¹ by rw [mul_assoc δ u, ← mul_assoc u, ← eq]; group]
  refine height_mono (height_mul (height_mul (hR mem) h1) (height_inv h2)) ?_
  calc _ ≤ c * Real.exp y ^ 3 := by linarith [mul_le_mul_of_nonneg_right hc (pow_pos (Real.exp_pos y) 3).le]
    _ ≤ Real.exp (c * (y + y + y + 1)) := by rw [pow_three', ← Real.exp_add, ← Real.exp_add]; exact mul_exp_le one (by linarith [H.nonneg])
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem Sharp.torus_mem_quotSupp {x : Fin n → ℝ} {d : Fin n → {d : ℚ // 0 < d}} {X : ℝ} (hX : 4 * 4 ^ n * Real.exp y = X)
    (h : (torus fun i => realUnit k (x i) (d i)) ∈ quotSupp k n y) (i) :
    Real.exp (x i) ≤ 2 ∧ ∃ a : ℕ, (d i).1 = a ∧ 1 ≤ a ∧ 2 * a ≤ X * Real.exp (x i) := by
  obtain ⟨⟨u, hu, mem⟩, le⟩ := h
  have key (i) : Real.exp (x i) ≤ 2 ∧ ∃ a : ℕ, (d i).1 = a ∧ 1 ≤ a := by
    have := mem i i
    rw [mul_torus_apply, (mem_Uni.1 hu).2, one_mul] at this
    obtain ⟨b, hb⟩ := (isInt_ratCast_iff (k := k) (a := (d i).1)).1 this.1
    have pos : 0 < b := by exact_mod_cast hb ▸ (d i).2
    lift b to ℕ using pos.le
    refine ⟨?_, b, by simp [← hb], by omega⟩
    rw [← Real.abs_exp, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact this.2
  choose two a ha one using key
  refine ⟨two i, a i, ha i, one i, ?_⟩
  have one' (i) : (1 : ℝ) ≤ a i := by exact_mod_cast one i
  have le2 (i) : Real.exp (x i) / a i ≤ 2 := (div_le_self (Real.exp_pos _).le (one' i)).trans (two i)
  simp only [absDet_realUnit, ha, Rat.cast_natCast] at le
  have : Real.exp (-y) ≤ Real.exp (x i) / a i * 2 * 4 ^ n := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), sq] at le
    refine le.trans (mul_le_mul (by gcongr; exact le2 i) ?_ (by positivity) (by positivity))
    calc _ ≤ ∏ _ ∈ Finset.univ.erase i, (2 : ℝ) ^ 2 := by gcongr with j; exact le2 j
      _ ≤ _ := by norm_num; exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at this
  rw [← le_div_iff₀ (one_pos.trans_le (one' i)), mul_div_assoc, ← hX]
  linarith

variable (k n) in
theorem norm_flickerIntegral₂_le_of_quotSupp : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∀ (W : G k n → ℂ) (A : ℝ), Function.support W ⊆ quotSupp k n y →
    (∀ g, ‖W g‖ ≤ A) → ‖flickerIntegral₂ W‖ ≤ A * Real.exp (C * (y + 1)) := by
  refine ⟨((n + 3) * n : ℕ) * (4 * 4 ^ n), by positivity, fun y hy W A sub le => ?_⟩
  have hA := (norm_nonneg _).trans (le 1)
  have pow : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨X, hX⟩ : ∃ X, 4 * 4 ^ n * Real.exp y = X := ⟨_, rfl⟩
  have four : 4 ≤ X := by nlinarith [Real.one_le_exp hy]
  have pos : 0 < X := by linarith
  let s : Finset {d : ℚ // 0 < d} := ((Finset.Icc 1 ⌊X⌋₊).image Nat.cast).subtype _
  have card : s.card ≤ X := by
    refine le_trans (Nat.cast_le.2 ?_) (Nat.floor_le pos.le)
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have each (d : Fin n → {d : ℚ // 0 < d}) : ‖∫ x : Fin n → ℝ, W (torus fun i => realUnit k (x i) (d i)) *
      (∏ i, (Real.exp (x i) / (d i).1) ^ (2 * i.1 + 1 - n : ℤ) : ℝ)‖ ≤ A * (X ^ n) ^ n * (2 * X) ^ n := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall 0 X)]
    · refine (norm_setIntegral_le_of_norm_le_const (C := A * (X ^ n) ^ n) measure_closedBall_lt_top fun x _ => ?_).trans ?_
      · by_cases ne : W (torus fun i => realUnit k (x i) (d i)) = 0
        · rw [ne, zero_mul, norm_zero]; positivity
        refine norm_mul_le_of_le (le _) ?_
        rw [Complex.norm_real, norm_prod, ← Fin.prod_const n (X ^ n)]
        gcongr with i
        obtain ⟨two, a, ha, one, le⟩ := torus_mem_quotSupp hX (sub ne) i
        replace one : (1 : ℝ) ≤ a := by exact_mod_cast one
        rw [ha, Rat.cast_natCast, Real.norm_of_nonneg (by positivity)]
        refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (show (2 * i.1 + 1 - n : ℤ).natAbs ≤ n by omega))
        generalize (2 * i.1 + 1 - n : ℤ) = l
        obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
        · rw [zpow_natCast, Int.natAbs_natCast]
          gcongr
          linarith [div_le_self (Real.exp_pos (x i)).le one]
        · rw [_root_.zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, inv_div]
          gcongr
          rw [div_le_iff₀ (Real.exp_pos _)]
          linarith
      · rw [measureReal_def, Real.volume_pi_closedBall _ pos.le, ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
    · refine fun x hx => mul_eq_zero_of_left (not_not.1 fun ne => hx ?_) _
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg pos.le).2 fun i => ?_)
      obtain ⟨two, a, ha, one, le⟩ := torus_mem_quotSupp hX (sub ne) i
      replace one : (1 : ℝ) ≤ a := by exact_mod_cast one
      have : Real.exp (-x i) ≤ X := by rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
      exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (-x i)], by linarith [Real.add_one_le_exp (x i)]⟩
  rw [flickerIntegral₂, tsum_eq_sum (s := Fintype.piFinset fun _ => s)]
  · refine (norm_sum_le_of_le _ fun d _ => each d).trans ?_
    rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pow]
    calc _ ≤ X ^ n * (A * (X ^ n) ^ n * (X * X) ^ n) := by gcongr; linarith
      _ = A * X ^ ((n + 3) * n) := by ring
      _ ≤ _ := by
        rw [mul_assoc, Real.exp_nat_mul]
        gcongr
        exact hX ▸ mul_exp_le (by linarith) hy
  · refine fun d hd => integral_eq_zero_of_ae (.of_forall fun x => mul_eq_zero_of_left (not_not.1 fun ne => hd ?_) _)
    refine Fintype.mem_piFinset.2 fun i => ?_
    obtain ⟨two, a, ha, one, le⟩ := torus_mem_quotSupp hX (sub ne) i
    exact Finset.mem_subtype.2 (Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨one, Nat.le_floor (by nlinarith)⟩, ha.symm⟩)

end AutomorphicGLn.Family
