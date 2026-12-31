import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.FiniteSystem

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)
open Rate.Seed (dim dim_mono dim_nonneg dim_map_le dim_eq_zero dim_le_add)
open Rate.Match (Sections Wild Action)

variable {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [Serves k F] {S : Sections k F} {j : k →ₒ K} {α : Wild F K} {ρ : ℕ} {M : Family F K}
  {z : (Fin ρ → ℕ) → F} {δ top τ : Idx} {μ n R J ℓ I C L t : ℕ} {B₀ : Set Site} {N : Set F} {ε η θ m ω : ℝ}

namespace Box
variable (B : Box M top μ n)

theorem le_dim_push {E : Fin μ × Iic τ → Fin μ × Iic τ → K} (mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (o)
    (off : ∀ a, Lies (M.T ∪ .range even)ᶜ (E a o)) (rank : ∀ a, ‖E a o‖ = (Fintype.card (Fin μ × Iic τ) : ℝ)⁻¹) (le : τ + δ ≤ top) {x : ℝ}
    (h : ∀ b ≤ τ, x ≤ Mx.rk (M.act (b + δ) (τ + δ) 1)) : x ≤ dim (⨆ l, (B.push τ (E · o) δ l).range) ⊥ := by
  refine le_trans ?_ (sum_dim_le (X := fun b : Fin μ × Iic τ => Mx.img (E b o • M.act (b.2 + δ) (τ + δ) 1)) univ (fun b => left _ (E b b)) ?_ ?_ ?_)
  · have : Nonempty (Fin μ × Iic τ) := ⟨o⟩
    refine le_trans (b := ∑ _ : Fin μ × Iic τ, (Fintype.card (Fin μ × Iic τ) : ℝ)⁻¹ * x) ?_ (sum_le_sum fun b _ => ?_)
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
    rw [dim_img, Mx.rk_smul (Apart.symm (pi_apart.2 fun i => pi_apart.2 fun j => ((isMap_push b.2 δ).lies i j).apart (off b) disjoint_compl_right)), rkOf_field, rank]
    grw [h _ (mem_Iic.1 b.2.2)]
  · rintro b - _ ⟨v, rfl⟩; exact Eq.subst (motive := (· ∈ _)) (smul_mulVec ..).symm (B.mem_push (E := (E · o)) le b v)
  · rintro b - _ ⟨v, rfl⟩; simp [smul_mulVec, smul_smul, mul]
  · rintro b - c - n _ ⟨v, rfl⟩; simp [smul_mulVec, smul_smul, mul, n.symm]

theorem sum_len_mul_norm_pr_le (h : M.Fits S j z) {i : ℕ} (l : i ≤ top.1) {x : ℝ} (le : ∀ b ≤ top.2, M.len (i, b) ≤ x) : (∑ q ≤ top, M.len q) * ‖(B.graded h).pr i‖ ≤ #(Iic top.2) * x := by
  have e : (B.graded h).pr i = ∑ b ≤ top.2, B.pr (i, b) := by
    change ∑ r ≤ top, B.pr r * ((Pi.single i 1 : ℕ → ℤ) r.1) = _
    rw [Iic_prod_def, sum_product_right]; simp [Pi.single_apply, l]
  grw [e, norm_sum_le, mul_sum, ← nsmul_eq_mul]
  · exact sum_le_card_nsmul _ _ _ fun b m => (B.norm_of (q := (i, b)) ⟨l, mem_Iic.1 m⟩ ⟨l, mem_Iic.1 m⟩ (M.isMap (add_zero _) (M.one_mem 0))).trans_le (le b (mem_Iic.1 m))
  exact sum_nonneg fun _ _ => Mx.rk_nonneg _

end Box

variable [Algebra ℚ K] (h : M.Fits S j z) (big : ¬B₀.Countable) (free : B₀ ⊆ .range odd \ M.T) (four : Matches S j α R J ℓ N ε η) (sub : N ⊆ S.sec 1) (two : 2 ≤ R)
  (thin : M.IsThin α (4 * I, C + 4, L + J) J m (θ * m)) (m0 : 0 < m) (θ0 : 0 ≤ θ) (pos : 0 < η) (small : η ≤ 1 / 4) (εη : 2 * ε ≤ η) (θε : 2 * θ ≤ ε * η)
  (wide : ((C + 5) * (L + J + 1) : ℝ) ≤ (1 + θ) * ((C + 1) * (L + 1))) (lt : 4 * I < 2 ^ t) (many : (((ρ + 1) * t + 1) ^ 2 : ℝ) ≤ η ^ 3 * ℓ)
include h big free four sub two thin m0 θ0 pos small εη θε wide lt many

set_option maxHeartbeats 2000000 in
theorem exists_level : ∃ i ≤ I, ∃ i' ∈ Icc (3 * I) (4 * I), Nonempty (M.Level S.ξ z B₀ N R J ((0, C, L) + (i, 0, 0)) ((0, C, L) + (i', 1, J)) (340 * η * m)) := by
  have θη : θ ≤ η := by nlinarith
  have ε0 : 0 ≤ ε := by nlinarith
  have θm : θ * m ≤ η * m := by gcongr
  have ηm := mul_pos pos m0
  obtain ⟨b, b1, eb⟩ : ∃ b : ℝ, 1 ≤ b ∧ (C + 1) * (L + 1) = b := ⟨_, by norm_cast; nlinarith [Nat.zero_le (C * L)], rfl⟩
  have card (i : ℕ) : (#(Iic (i, C, L)) : ℝ) = (i + 1) * b := by simp [card_Iic_prod, eb]
  replace wide : (#(Iic (C + 4, L + J)) : ℝ) ≤ (1 + θ) * b := le_trans (le_of_eq (by simp [card_Iic_prod]; left; ring)) (eb ▸ wide)
  have card' : (#(Iic (4 * I, C + 4, L + J)) : ℝ) ≤ (4 * I + 1) * ((1 + θ) * b) := by rw [card_Iic_prod, Nat.card_Iic]; push_cast; gcongr
  obtain low | high := le_or_gt (∑ q ≤ (4 * I, C + 4, L + J), M.len q) (η * ((4 * I + 1) * b * m))
  · obtain ⟨q, k, le⟩ := exists_typical (w := Iic (I, C, L)) (Iic_subset_Iic.2 (by simp; omega)) nonempty_Iic (fun _ => Mx.rk_nonneg _) low
    rw [mem_Iic] at k; rw [card] at le
    have a : M.len q ≤ 4 * η * m := le_of_mul_le_mul_left (le.trans (by nlinarith)) (by positivity)
    have := (abs_le.1 (thin.abs_le (q := q) (r := (0, C, L) + (q.1, 0, 0)) ⟨by simp, k.2⟩ (by have := k.1; simp at this ⊢; omega) (by simp))).1
    refine ⟨q.1, k.1, 3 * I, by simp; omega, ⟨(cond · 1 2), (cond · {1} {2}), by simp, by simp; omega, by simp [map_ofNat]⟩,
      Bool.rec (ofNat_mem (lying K _) 2) (lying K _).one_mem, ⊥, ⊥, fun _ => by grw [← dim_nonneg]; linarith,
      (dim_eq_zero inf_le_left).trans_le (by positivity), by simp [← Pi.zero_def]⟩
  have size : ∑ q ≤ (4 * I, C + 4, L + J), M.len q + η * m ≤ 9 * ((I + 1) * b * m) := by
    grw [sum_le_card_nsmul _ _ _ fun q k => thin.size q (mem_Iic.1 k), nsmul_eq_mul, card', θη, small]
    nlinarith [mul_nonneg I.cast_nonneg (mul_nonneg (zero_le_one.trans b1) m0.le), mul_le_mul_of_nonneg_right b1 m0.le]
  have s0 := lt_trans (by positivity) high (a := 0)
  obtain ⟨μ, μ0, μs, μη⟩ : ∃ μ : ℕ, 0 < μ ∧ 1 ≤ μ * ∑ q ≤ (4 * I, C + 4, L + J), M.len q ∧ 1 ≤ μ * (η * m) := ((Filter.eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const s0).eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.atTop_mul_const ηm).eventually_ge_atTop 1))).exists
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, μ * ∑ q ≤ (4 * I, C + 4, L + J), M.len q ≤ n ∧ n ≤ μ * (∑ q ≤ (4 * I, C + 4, L + J), M.len q + η * m) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  obtain ⟨U, UB, cU, ⟨A⟩⟩ := exists_rescalingMatrices (p := fun q => M.act q q 1) (fun q => (M.isMap (add_zero q) (M.one_mem 0)).left) M.lies_one big
    (Set.disjoint_right.2 fun _ m => (free m).2) μs lo
  obtain ⟨B, rfl⟩ : ∃ B : Box M (4 * I, C + 4, L + J) μ n, B.U = U := ⟨⟨U, UB.trans free, A⟩, rfl⟩
  have free' : B₀ \ B.U ⊆ .range odd \ (M.T ∪ B.U) := by rw [← Set.sdiff_sdiff]; gcongr
  have o : Fin μ × Iic (0, C, L) := (⟨0, μ0⟩, ⟨_, mem_Iic.2 le_rfl⟩)
  have : Nonempty _ := ⟨o⟩
  obtain ⟨Λ, E, oΛ, oE, mul, i, mi, i', mi', Z, A, kZ, kA, first, last, full, mem⟩ := B.exists_grown h (fun c => big (c.of_sdiff cU)) free' (Fin μ × Iic (0, C, L)) four sub
    (B.steady (τ := (4 * I, C, L)) h _ _ thin (by simp) s0 (by
      grw [card, card', ← high]; push_cast; nlinarith [mul_le_mul_of_nonneg_right θε (show 0 ≤ (4 * I + 1) * b * m by positivity)]))
    pos small εη lt many (w₁ := Iic I) (w₂ := Icc (3 * I) (4 * I)) (by intro; simp; omega) (by intro; simp) nonempty_Iic (by simp; omega)
  rw [Nat.card_Iic, Nat.cast_succ] at first
  rw [show #(Icc (3 * I) (4 * I)) = I + 1 by simp; omega, Nat.cast_succ] at last full
  have le : (0, C, L) + (i, 0, 0) ≤ (4 * I, C + 4, L + J) := by simp at mi ⊢; omega
  have le' : (0, C, L) + (i', 1, J) ≤ (4 * I, C + 4, L + J) := by simp at mi' ⊢; omega
  have old {c : K} (l : Lies (B₀ \ B.U) c) : Lies (M.T ∪ B.U)ᶜ c := l.mono fun _ m => (free' m).2
  have off a : Lies (M.T ∪ .range even)ᶜ (E a o) := (oE a o).1.mono fun _ m => not_or.2 ⟨(free m.1).2, Set.disjoint_right.1 disjoint_halves (free m.1).1⟩
  have fix δ l x : B.push _ (E · o) δ l (E o o • x) = B.push _ (E · o) δ l x := (B.push_left (old (oE o o).1) ..).trans (by simp only [mul, ite_true])
  have scale {x y : ℝ} (p : 0 ≤ y) (l : Fintype.card (Fin μ × Iic (0, C, L)) * x ≤ Fintype.card (Fin n) * y) : b * x ≤ (∑ q ≤ (4 * I, C + 4, L + J), M.len q + η * m) * y := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, card, Nat.cast_zero] at l
    grw [hi] at l; exact le_of_mul_le_mul_left (a := (μ : ℝ)) (by linarith) (by positivity)
  have error {y : ℝ} (l : (I + 1) * y ≤ 18 * η) : (∑ q ≤ (4 * I, C + 4, L + J), M.len q + η * m) * y ≤ b * (162 * (η * m)) := by
    grw [(le_div_iff₀' (by positivity)).2 l, size]; exact le_of_eq (by field_simp; ring)
  have lower {δ} (le : (0, C, L) + δ ≤ (4 * I, C + 4, L + J)) {Z : Submodule Kᵐᵒᵖ (Bool → K)} (kZ : ∀ a b, ∀ v ∈ Z, E a b • v ∈ Z) {c}
      (first : (I + 1) * dim (left K ((B.graded h).pr δ.1)).range (Z.map (.proj c)) ≤ 18 * η) :
      M.len ((0, C, L) + δ) ≤ dim (⨆ l, (Z.map (.proj c)).map (B.push _ (E · o) δ l)) ⊥ + 163 * (η * m) := by
    have one := B.le_dim_push mul o off (oE · o |>.2.1) le (x := M.len ((0, C, L) + δ) - θ * m) fun q k =>
      sub_le_iff_le_add.2 (thin.near (add_le_add k le_rfl) le (by simpa using k.1)).2
    have two := le_of_mul_le_mul_left ((scale (dim_nonneg ..) (dim_push_le mul o (B.push _ (E · o) δ) (fix _) (W := (left K ((B.graded h).pr δ.1)).range) (W' := Z.map (.proj c))
      (by rintro a b _ ⟨x, rfl⟩; exact ⟨E a b * x, ((B.lies_fn _).apart (old (oE a b).1) disjoint_compl_right).commute.left_comm x⟩)
      (by rintro a b _ ⟨x, m, rfl⟩; exact ⟨_, kZ a b x m, rfl⟩))).trans (error first)) (by positivity)
    have three := one.trans ((dim_mono (X' := ⨆ l, (left K ((B.graded h).pr δ.1)).range.map (B.push _ (E · o) δ l)) (iSup_mono fun l => by
      rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, B.push_fn le (fun q k => by simp [show q.1 = 0 by simpa using k.1]) l⟩) le_rfl).trans
        (dim_le_add _ (⨆ l, (Z.map (.proj c)).map (B.push _ (E · o) δ l)) _))
    rw [sup_bot_eq] at three; linarith
  refine ⟨i, mem_Iic.1 mi, i', mi', Λ, fun b => (oΛ b).mono Set.sdiff_subset, ⨆ l, Z.map ((B.push _ (E · o) _ l).compLeft Bool), ⨆ l, A.map ((B.push _ (E · o) _ l).compLeft Bool),
    fun c => ?_, ?_, fun s ms l lJ a e c v k => ?_⟩
  · rw [Submodule.map_iSup]
    refine (lower le kZ (first c)).trans (add_le_add (dim_mono (iSup_mono fun l => ?_) le_rfl) (by linarith))
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, m, rfl⟩, (B.push_op off (M.one_mem 0) (add_zero _) le l).symm.trans (by rw [B.op_one, one_mul]; rfl)⟩
  · suffices dim (⨆ l, A.map ((B.push _ (E · o) (i', 1, J) l).compLeft Bool)) ⊥ ≤ M.len ((0, C, L) + (i', 1, J)) + 170 * (η * m) by
      have e l : (A.map ((B.push _ (E · o) (i', 1, J) l).compLeft Bool)).map (.proj true) = (A.map (.proj true)).map (B.push _ (E · o) (i', 1, J) l) := by
        simp only [← Submodule.map_comp]; rfl
      simp only [defect_eq, Submodule.map_iSup, e]; linarith [lower le' kA full]
    have one := scale (dim_nonneg ..) (dim_push_le mul o (fun l => (B.push _ (E · o) (i', 1, J) l).compLeft Bool) (fun l v => funext fun c => fix _ l (v c)) (W' := ⊥) kA (by simp))
    simp only [Submodule.map_bot, iSup_bot] at one
    have two := B.sum_len_mul_norm_pr_le h (mem_Icc.1 mi').2 (x := M.len ((0, C, L) + (i', 1, J)) + 2 * (θ * m)) fun q k => by
      have p : (i', C + 4, L + J) ≤ (4 * I, C + 4, L + J) := ⟨(mem_Icc.1 mi').2, le_rfl⟩
      linarith [(abs_le.1 (thin.abs_le (q := (i', q)) (r := (i', C + 4, L + J)) ⟨le_rfl, k⟩ p rfl)).2, (abs_le.1 (thin.abs_le (q := (0, C, L) + (i', 1, J)) (by simp) p (by simp))).1]
    have top := thin.size _ le'
    have zero : 0 ≤ M.len ((0, C, L) + (i', 1, J)) := Mx.rk_nonneg _
    generalize M.len ((0, C, L) + (i', 1, J)) = x at two top zero ⊢
    have three : (1 + θ) * (x + 2 * (θ * m)) ≤ x + 5 * (η * m) := by nlinarith [mul_nonneg θ0 m0.le]
    have four : η * m * ‖(B.graded h).pr i'‖ ≤ η * m * b := by gcongr; exact le_trans (by simpa using rank_mul_le_left (1 : K) _) b1
    grw [wide] at two
    exact le_of_mul_le_mul_left (a := b) (by linarith [error last, mul_le_mul_of_nonneg_left three (zero_le_one.trans b1), mul_nonneg ηm.le (zero_le_one.trans b1)]) (by positivity)
  induction k using Submodule.iSup_induction' with
  | zero => simp [← Pi.zero_def]
  | add _ _ _ _ p q => simp only [Pi.add_apply, smul_add, mulVec_add]; exact add_mem p q
  | mem u _ k =>
    obtain ⟨x, k, rfl⟩ := k
    replace e : i + ∑ v, a v = i' := by simpa using e
    refine Submodule.mem_iSup_of_mem u ⟨_, mem s ms l lJ a e c x k, funext fun d => ?_⟩
    change B.push _ _ _ u (_ * _) = _
    rw [B.push_comm (old ((lying K _).pow_mem (oΛ d) l)) fun _ => ((oE ..).2.2 d).pow_right l,
      B.push_op (δ := (i, 0, 0)) off (by simpa using M.mul_mem (h.mem_z a) (B.word h (sub ms) lJ).1) (by simp [e]) le',
      B.push_comm ((lies_ev c).mono (disjoint_halves.mono_right (Set.union_subset M.subset (B.free.trans Set.sdiff_subset))).subset_compl_right)
        fun a => (((lies_ev c).mono Set.subset_union_right).apart (off a) disjoint_compl_right).commute.symm]
    rfl

end FormsAsCovers.Summit.Transport.Seeds
