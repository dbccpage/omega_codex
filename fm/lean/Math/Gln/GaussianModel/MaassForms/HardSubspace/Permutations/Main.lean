import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Completion
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.WidthRetention
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.PackedSubspace
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.PermutationCode

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois Finset Equiv Filter Topology
open scoped BigOperators
variable {K : Lin} [Tensor K] {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I] {h : ℕ} [NeZero h]

theorem expect_card_selected : 𝔼 ω : I → Fin h, (#(selected ω) : ℝ) ≤ Fintype.card I / h := by
  simpa [expect_neg_distrib, neg_div] using expect_selected (I := I) (h := h) (φ := fun _ _ => -1) (d := 0) (by simp) (by simp)

theorem exists_lists (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (h) [NeZero h] {g : ℕ} (g0 : 0 < g) :
    ∃ σ : (I → Fin h) → Fin (Fintype.card I / g) → I, ∀ (Q : Partition K α) (π : α → I → I) (X) (B : _ → K.Sub Unit),
      (∀ ω t, SplitsBy Q (π · (σ ω t)) (B ω)) → ∃ B' : (I → Fin h) → K.Sub Unit,
        (∀ ω, ∀ i ∈ selected ω, SplitsBy Q (π · i) (B' ω)) ∧ 𝔼 ω, dist X (B' ω) ≤ 𝔼 ω, dist X (B ω) + g / h := by
  have (S : Finset I) : ∃ σ : Fin (Fintype.card I / g) → I, #S ≤ Fintype.card I / g → ∀ i ∈ S, ∃ t, σ t = i :=
    ⟨fun t => S.toList.getD t (Classical.arbitrary I), fun l i m =>
      let ⟨t, k, e⟩ := List.getElem_of_mem (mem_toList.2 m); ⟨⟨t, k.trans_le (by simpa)⟩, (List.getD_eq_getElem _ _ k).trans e⟩⟩
  choose σ e using this
  refine ⟨fun ω => σ (selected ω), fun Q π X B s => ⟨fun ω => if #(selected ω) ≤ Fintype.card I / g then B ω else ⊤, fun ω i m => ?_, ?_⟩⟩
  · beta_reduce; split_ifs with l
    · obtain ⟨t, rfl⟩ := e _ l i m; exact s ω t
    · exact fun _ _ _ => trivial
  calc _ ≤ 𝔼 ω, (dist X (B ω) + g * #(selected ω) / Fintype.card I) := expect_le_expect fun ω _ => by
        beta_reduce; split_ifs with l
        · exact le_add_of_nonneg_right (by positivity)
        rw [not_le, Nat.div_lt_iff_lt_mul g0, mul_comm] at l
        exact le_add_of_nonneg_of_le dist_nonneg (le_trans (by simp [dist_of_le le_top]) ((one_le_div (by positivity)).2 (mod_cast l.le)))
    _ ≤ 𝔼 ω, dist X (B ω) + g * (Fintype.card I / h) / Fintype.card I := by
      rw [expect_add_distrib, ← expect_div, ← mul_expect]; gcongr; exact expect_card_selected
    _ = _ := by congr 1; field_simp

theorem exists_steps {γ r b R L : ℝ} (γ0 : 0 < γ) (r0 : 0 < r) (b0 : 0 < b) (e : r ^ 2 = R * b ^ 2) (l : 8 * b ^ 2 ≤ γ * r)
    (hL : 32 / γ ^ 2 ≤ L) (hR : L ≤ R) : ∃ T : ℕ, 0 < T ∧ 4 * b ^ 2 * T ≤ γ * r ∧ 2 / T / L ≤ γ * r / (R + R) ∧
      (4 * √(2 * (R + R) * (1 / L)) + 2) / T ≤ 80 * b / (γ * √L) := by
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain rfl : R = (r / b) ^ 2 := by field_simp; linarith
  have x : 1 ≤ γ * r / (4 * b ^ 2) := (one_le_div (by positivity)).2 (by nlinarith)
  have t := (Nat.div_two_lt_floor x).le
  refine ⟨_, Nat.floor_pos.2 x, (le_div_iff₀' (by positivity)).1 (Nat.floor_le (by positivity)), ?_, ?_⟩
  · calc _ ≤ 2 / (γ * r / (4 * b ^ 2) / 2) / (32 / γ ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num
  have : 1 ≤ r / b / √L := (one_le_div (by positivity)).2 (Real.sqrt_le_iff.2 ⟨by positivity, hR⟩)
  rw [show 2 * ((r / b) ^ 2 + (r / b) ^ 2) * (1 / L) = (2 * (r / b / √L)) ^ 2 by rw [mul_pow, div_pow (r / b), Real.sq_sqrt L0.le]; ring,
    Real.sqrt_sq (by positivity)]
  calc _ ≤ 10 * (r / b / √L) / (γ * r / (4 * b ^ 2) / 2) := by gcongr; linarith
    _ = _ := by field_simp; norm_num

theorem exists_constants {c d : ℝ} (c0 : 0 < c) (d0 : 0 < d) : ∃ g a : ℕ, 0 < g ∧ 8 / c * (10 / g : ℝ) ^ c + g / 2 ^ a ≤ d := by
  have t := ((tendsto_const_div_atTop_nhds_zero_nat (10 : ℝ)).rpow_const_nhds_zero c0).const_mul (8 / c)
  obtain ⟨g, p, l⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const (u := d / 2) (by simpa))).exists
  obtain ⟨a, k⟩ := pow_unbounded_of_one_lt (g / (d / 2)) one_lt_two
  exact ⟨g, a, p, by linarith [(div_lt_comm₀ (by positivity) (by positivity)).1 k]⟩

variable [Complete K] (sep : Separating (⊤ : Class K)) (two : Halves K) (packs : (⊤ : SubField K).HasPackings)
include sep two packs

theorem exists_hard : ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ A L e : ℕ, b ≤ L → b ≤ e → L ^ (A * b) ≤ 2 ^ e →
    A * Real.log L * (2 * (2 * (8 / c * (25 * e / b ^ 2) ^ c) / γ) + 80 * b / (γ * √L)) ≤ γ ^ 2 → Nonempty (HardSubspace K A) := by
  obtain ⟨c, c0, tests⟩ := exists_wide_near sep two packs
  have := meanPos_pos
  obtain ⟨g, a, g0, small⟩ := exists_constants c0 (d := (c / 4 * meanPos / 19) ^ 2 / 32) (by positivity)
  obtain ⟨γ, hγ, γ0⟩ : ∃ γ, γ = c / 4 * meanPos / 19 / (12 * (2 ^ a : ℕ)) ∧ 0 < γ := ⟨_, rfl, by positivity⟩
  refine ⟨c, c0, γ, γ0, ?_⟩
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (a * g), tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 / γ ^ 2)]
    with b b8 ba bγ A L e bL be hm still
  obtain ⟨N, tests, N₁, N₂, N₃⟩ := ((tests (min ((10 / g) ^ c) ((25 * e / b ^ 2) ^ c)) (by have : 0 < e := (by omega); positivity)).and_eventually <|
    (eventually_ge_atTop (2 ^ b ^ 2 * b ^ 2)).and <| (eventually_ge_atTop (L * b ^ 2)).and <|
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((8 * b ^ 2 / γ) ^ 2)).exists
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) N₁
  obtain ⟨r, lo, hi⟩ : ∃ r, 4 * N ≤ (r + 1) * 2 ^ b ^ 2 * b ^ 2 ∧ (r + 1) * 2 ^ b ^ 2 * b ^ 2 ≤ 5 * N :=
    ⟨4 * N / (2 ^ b ^ 2 * b ^ 2), by linarith [Nat.lt_div_mul_add (a := 4 * N) (b := 2 ^ b ^ 2 * b ^ 2) (by positivity)],
      by linarith [Nat.div_mul_le_self (4 * N) (2 ^ b ^ 2 * b ^ 2)]⟩
  let I := Fin (r + 1) × (Fin b × Fin b → Bool)
  have cκ : Fintype.card (Fin b × Fin b) = b ^ 2 := by simp [sq]
  have cI : Fintype.card I = (r + 1) * 2 ^ b ^ 2 := by simp [I, sq]
  generalize (r + 1) * 2 ^ b ^ 2 = R at lo hi cI
  have cM : Fintype.card (I × Fin b × Fin b) = R * b ^ 2 := by rw [Fintype.card_prod, cI, cκ]
  have R0 : 0 < R := cI ▸ Fintype.card_pos
  obtain ⟨π, block, code⟩ := exists_code (α := Fin N → Bool) (N := N) (cκ ▸ by nlinarith) (by simp) (lo.trans cM.ge)
  obtain ⟨σ, lists⟩ := exists_lists (K := K) (α := Fin N → Bool) I (2 ^ a) g0
  have j : I ⊕ I ≃ Fin (R + R) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, cI])
  let π' (ω : I → Fin (2 ^ a)) x := j.permCongr (completed (selected ω) (π x))
  obtain ⟨Q, X, u, wide, ⟨B, sB, dB⟩, C, sC, dC⟩ := tests (fun ω x t => (π x (σ ω t)).2)
    fun (k : _ × (Fin (R + R) → Fin (2 ^ e))) x => k.2 ∘ (π' k.1 x).symm
  have bound {ε M d} (s : Small c ε N M d) {t : ℝ} (k : ℕ) (l : ε ≤ t ^ c) (m : M ≤ 2 ^ k) (n : k / N ≤ t) : d ≤ 8 / c * t ^ c := by
    rw [div_mul_eq_mul_div, le_div_iff₀' c0]; linarith only [s k m, l, Real.rpow_le_rpow (by positivity) n c0.le]
  replace dB := bound dB (a * R + b ^ 2 * (R / g)) (min_le_left ..)
    (by simp only [Fintype.card_fun, cI, cκ, Fintype.card_fin, Fintype.card_bool, pow_add, pow_mul, le_rfl]) (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast
      linarith only [hi, Nat.mul_le_mul_left R (ba.trans (Nat.le_self_pow two_ne_zero b)), Nat.mul_le_mul_left (b ^ 2) (Nat.div_mul_le_self R g)])
  replace dC := bound dC (a * R + e * (R + R) + e * (R + R)) (min_le_right ..)
    (by rw [Fintype.card_prod]; simp only [Fintype.card_fun, cI, Fintype.card_fin, pow_add, pow_mul, le_rfl]) (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast
      linarith only [Nat.mul_le_mul_left e hi, Nat.mul_le_mul_left (R * b ^ 2) ((Nat.le_mul_of_pos_right a g0).trans (ba.trans be))])
  obtain ⟨B', sB', dB'⟩ := lists Q (π ·) X B fun ω t => (sB ω).coarse fun x y e => Prod.ext (by rw [block, block]) (congrFun e t)
  have : NeZero b := ⟨by omega⟩
  obtain ⟨T, T0, T₁, T₂, T₃⟩ := exists_steps (r := √(R * b ^ 2)) (b := b) (R := R) (L := L) γ0 (by positivity) (by positivity)
    (Real.sq_sqrt (by positivity)) ((div_le_iff₀' γ0).1 (Real.le_sqrt_of_sq_le (N₃.trans (by norm_cast; omega)))) (bγ.trans (mod_cast bL))
    (Nat.cast_le.2 (Nat.le_of_mul_le_mul_right (c := b ^ 2) (by omega) (by positivity)))
  obtain ⟨ω, s, C', low, near, keep, w⟩ := exists_retained two packs (π := (π ·)) (y := Prod.snd) (u := u) (r := √(R * b ^ 2)) code (by positivity)
    (by have : 0 < e := (by omega); positivity) T0 (by gcongr) hγ (by rw [cM]; norm_cast) (by rwa [cκ, Nat.cast_pow]) sB'
    (by push_cast at dB'; linarith only [dB, dB', small]) dC
  refine s.hard (η := γ ^ 2) (π' ω) (fun i => (j.symm i).elim (·.2) (·.2)) C' (by omega) bL hm (by omega) T0 (by positivity) (fun i k => ?_)
    (fun k A => keep k _ (sC (ω, k) A)) (fun φ Z l => T₂.trans ?_) (le_trans (by push_cast; gcongr _ * (2 * ?_ + ?_)) still)
  · simpa only [π', permCongr_apply, ← j.eq_symm_apply] using s.lowers_completed low (j.symm i) (j.symm k)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_add]; gcongr
  refine (w φ Z l).trans (sum_le_sum_of_injOn (fun i => j (.inl i)) (j.injective.comp Sum.inl_injective).injOn (subset_univ _) (fun i m => ?_)
    fun _ _ _ => sum_nonneg fun _ _ => width_nonneg ..)
  simp only [π', permCongr_apply, symm_apply_apply, completed_inl, m, ite_true, Sum.elim_inr, le_rfl]

theorem nonempty_hard (A : ℕ) : Nonempty (HardSubspace K A) := by
  obtain ⟨c, c0, γ, γ0, h⟩ := exists_hard sep two packs
  have t (s : ℝ) : Tendsto (fun j : ℕ => (j : ℝ) ^ s / 2 ^ j) atTop (𝓝 0) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (Real.log_pos one_lt_two)).comp tendsto_natCast_atTop_atTop).congr fun j => by
      simp [Real.exp_neg, Real.exp_mul, Real.exp_log, div_eq_mul_inv]
  have t := (((((t (c⁻¹ + 1)).const_mul (100 * (A + 1) : ℝ)).rpow_const (.inr c0.le)).const_mul (32 / c / γ)).add
    ((t 1).const_mul (80 / γ))).const_mul (A * 4 * Real.log 2)
  obtain ⟨j, h, j0, l⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h).and <| (eventually_gt_atTop 0).and <|
    t.eventually_le_const (u := γ ^ 2) (by simp [c0.ne', γ0])).exists
  refine h A ((2 ^ j) ^ 4) (j * 4 * (A + 1) * 2 ^ j) (Nat.le_self_pow four_ne_zero _) (Nat.le_mul_of_pos_left _ (by positivity))
    (by rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc]; gcongr <;> simp) (le_of_eq_of_le ?_ l)
  have : (100 * (A + 1) * (j ^ (c⁻¹ + 1) / 2 ^ j) : ℝ) = j ^ c⁻¹ * (25 * (j * 4 * (A + 1) * 2 ^ j) / (2 ^ j) ^ 2) := by
    rw [Real.rpow_add_one (by positivity)]; field_simp; norm_num
  push_cast
  rw [this, Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow j.cast_nonneg c0.ne', Real.log_pow, Real.log_pow,
    pow_mul ((2 : ℝ) ^ j) 2 2, Real.sqrt_sq (by positivity), Real.rpow_one]
  generalize (25 * (j * 4 * (A + 1) * 2 ^ j) / (2 ^ j) ^ 2 : ℝ) ^ c = x
  field_simp; ring

end Permutations

open GaussianFoundations GaussianFoundations.Galois in
theorem Separating.hardSubspaces {K : Lin} [Tensor K] [Complete K] {k : SubField K} (sep : Separating k.toClass) (packs : k.HasPackings)
    (two : ∀ v : K.M, v + v = 0 → v = 0) : HardSubspaces k := by
  refine Permutations.nonempty_hard ?_ two (.of_image k.incl (packs.mono k.range_incl.ge))
  obtain ⟨c, c0, h⟩ := sep
  refine ⟨c, c0, fun J ε p => (h J ε p).mono fun n h j g => ?_⟩
  obtain ⟨X, m, h⟩ := h j g
  obtain ⟨X, rfl⟩ := k.exists_incl m
  exact ⟨X, trivial, by simpa only [moved, ← Lax.map_right, ← Hom.map_map, Emb.excess_hom_eq] using h⟩

end Maass.HardSubspace₂
