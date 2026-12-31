import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.HardSubspace₂

namespace Numbers
open Maass.HardSubspace₂.Permutations GaussianFoundations.Laurent Finset Equiv Filter Topology
open scoped BigOperators
variable {K : Lin} [Tensor K] [Complete K]

theorem stack_hard {α : Type*} [Fintype α] {Q : Partition K α} {T : ℕ} (s : Stack Q T) {A b L e R : ℕ} {η : ℝ} (π : α → Perm (Fin R)) (y : Fin R → Fin b × Fin b → Bool)
    (B : (Fin R → Fin (2 ^ e)) → K.Sub Unit) (hb : 2 ≤ b) (hL : b ≤ L) (hm : L ^ (A * b) ≤ 2 ^ e) (R0 : 0 < R) (T0 : 0 < T) (η0 : 0 < η)
    (low : ∀ i j, s.Lowers {a | π a i = j}) (splits : ∀ k, SplitsBy Q (fun a => k ∘ (π a).symm) (B k))
    (wide : ∀ {Ω : Lin} [Tensor Ω] (e : Emb K Ω) Z, dist Z (e s.U) ≤ η → 2 / T / L ≤ 𝔼 i, ∑ p, width ((Q.image e).map fun a => y (π a i) p) Z)
    (still : A * Real.log L * (2 * 𝔼 k, dist s.U (B k) + (4 * √(2 * R * (1 / L)) + 2) / T) ≤ η) : ∃ 𝓗 : HardSubspace K A, 𝓗.b = b ∧ 𝓗.L = L := by
  obtain ⟨S, c, ⟨q, p⟩, f, o⟩ := Site.exists_large <|
    ((Filter.eventually_all.2 fun a => eventually_on (Q a)).and (Filter.eventually_all.2 fun t => eventually_on (s.P t))).and <|
      (eventually_countable_forall.2 fun t => eventually_on (s.F t)).and (Filter.eventually_all.2 fun k => eventually_on (B k))
  have u : On S s.U := Partition.In.mix p (f ·)
  refine ⟨⟨b, L, _, R, η, 2 / T, hb, hL, hm, ⟨e, rfl⟩, R0, η0, by positivity, y, Q.map π, s.U, S, c, Partition.In.map q π, u, fun i => ?_,
    fun φ Z l => ?_, fun φ μ _ t Ψ card h => le_trans ?_ still⟩, rfl, rfl⟩
  · simpa only [map_eq_span, span_map] using! s.spread (f := (π · i)) (low i) q u
  · simpa only [width, map_eq_span, span_image, span_map] using! wide φ.toEmb Z l
  let j := Fintype.equivFinOfCardEq card
  gcongr
  have := (s.image φ).dist_table_le (π := π) (B := fun k => φ (B (j ∘ k))) (Ψ := Ψ) t (Partition.In.emb q φ) (Partition.In.emb p φ)
    (fun t => φ.on (f t)) (fun _ => φ.on (o _))
    (fun k => SplitsBy.coarse (fun A => proj_into_image Q φ.toEmb (splits (j ∘ k) A)) fun _ _ e => j.injective.comp_left e)
    (fun i j t => proj_into_image Q φ.toEmb (low i j t))
    fun a x m => h (π a) x (φ.mono ((le_span Q (by simp)).trans (map_eq_span Q π (π a)).ge) m)
  simp only [s.image_U, Emb.dist_eq] at this
  rwa [← Fintype.expect_bijective (j ∘ ·) j.bijective.comp_left _ (fun k => dist s.U (B k)) fun _ => rfl]

variable (sep : Separating (⊤ : Class K)) (two : Halves K) (packs : (⊤ : SubField K).HasPackings)
include sep two packs

theorem exists_numbers : ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ A L e : ℕ, b ≤ L → b ≤ e → L ^ (A * b) ≤ 2 ^ e →
    A * Real.log L * (2 * (2 * (8 / c * (25 * e / b ^ 2) ^ c) / γ) + 80 * b / (γ * √L)) ≤ γ ^ 2 → ∃ 𝓗 : HardSubspace K A, 𝓗.b = b ∧ 𝓗.L = L := by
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
  refine stack_hard s (η := γ ^ 2) (π' ω) (fun i => (j.symm i).elim (·.2) (·.2)) C' (by omega) bL hm (by omega) T0 (by positivity) (fun i k => ?_)
    (fun k A => keep k _ (sC (ω, k) A)) (fun φ Z l => T₂.trans ?_) (le_trans (by push_cast; gcongr _ * (2 * ?_ + ?_)) still)
  · simpa only [π', permCongr_apply, ← j.eq_symm_apply] using s.lowers_completed low (j.symm i) (j.symm k)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_add]; gcongr
  refine (w φ Z l).trans (sum_le_sum_of_injOn (fun i => j (.inl i)) (j.injective.comp Sum.inl_injective).injOn (subset_univ _) (fun i m => ?_)
    fun _ _ _ => sum_nonneg fun _ _ => width_nonneg ..)
  simp only [π', permCongr_apply, symm_apply_apply, completed_inl, m, ite_true, Sum.elim_inr, le_rfl]

theorem exists_large (A n : ℕ) : ∃ 𝓗 : HardSubspace K A, n ≤ 𝓗.b ∧ 𝓗.L ≤ 𝓗.b ^ 4 := by
  obtain ⟨c, c0, γ, γ0, h⟩ := exists_numbers sep two packs
  have t (s : ℝ) : Tendsto (fun j : ℕ => (j : ℝ) ^ s / 2 ^ j) atTop (𝓝 0) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (Real.log_pos one_lt_two)).comp tendsto_natCast_atTop_atTop).congr fun j => by
      simp [Real.exp_neg, Real.exp_mul, Real.exp_log, div_eq_mul_inv]
  have t := (((((t (c⁻¹ + 1)).const_mul (100 * (A + 1) : ℝ)).rpow_const (.inr c0.le)).const_mul (32 / c / γ)).add
    ((t 1).const_mul (80 / γ))).const_mul (A * 4 * Real.log 2)
  obtain ⟨j, h, jn, l⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h).and <| (eventually_gt_atTop n).and <|
    t.eventually_le_const (u := γ ^ 2) (by simp [c0.ne', γ0])).exists
  have j0 : 0 < j := by omega
  suffices ∃ 𝓗 : HardSubspace K A, 𝓗.b = 2 ^ j ∧ 𝓗.L = (2 ^ j) ^ 4 from this.imp fun _ ⟨a, b⟩ => by simp [a, b, (jn.trans j.lt_two_pow_self).le]
  refine h A ((2 ^ j) ^ 4) (j * 4 * (A + 1) * 2 ^ j) (Nat.le_self_pow four_ne_zero _) (Nat.le_mul_of_pos_left _ (by positivity))
    (by rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc]; gcongr <;> simp) (le_of_eq_of_le ?_ l)
  have : (100 * (A + 1) * (j ^ (c⁻¹ + 1) / 2 ^ j) : ℝ) = j ^ c⁻¹ * (25 * (j * 4 * (A + 1) * 2 ^ j) / (2 ^ j) ^ 2) := by
    rw [Real.rpow_add_one (by positivity)]; field_simp; norm_num
  push_cast
  rw [this, Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow j.cast_nonneg c0.ne', Real.log_pow, Real.log_pow,
    pow_mul ((2 : ℝ) ^ j) 2 2, Real.sqrt_sq (by positivity), Real.rpow_one]
  generalize (25 * (j * 4 * (A + 1) * 2 ^ j) / (2 ^ j) ^ 2 : ℝ) ^ c = x
  field_simp; ring

end Numbers

theorem strong_of_separating {K : Lin} [Tensor K] [Complete K] {k : SubField K} (sep : Separating k.toClass) (packs : k.HasPackings)
    (two : ∀ v : K.M, v + v = 0 → v = 0) : Strong k.lin := by
  refine Numbers.exists_large (K := k.lin) ?_ two (.of_image k.incl (packs.mono k.range_incl.ge)) 2
  obtain ⟨c, c0, h⟩ := sep
  refine ⟨c, c0, fun J ε p => (h J ε p).mono fun n h j g => ?_⟩
  obtain ⟨X, m, h⟩ := h j g
  obtain ⟨X, rfl⟩ := k.exists_incl m
  exact ⟨X, trivial, by simpa only [moved, ← Lax.map_right, ← Hom.map_map, Emb.excess_hom_eq] using h⟩

theorem Strong.map {K F : Lin} [Tensor K] [Tensor F] (h : Strong K) (e : SitedFieldEmbedding K F) : Strong F := fun n => have ⟨𝓗, h⟩ := h n; ⟨𝓗.map e, h⟩

end RankTwoForms.Hybrid
