import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Real Matrix Length
open Fintype (card)

variable [Datum] {σ : Scale} {α : Type} [Finite α] {ι ι' κ κ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {M C p ε r : ℝ}

variable (Y : α → K.Sub Unit) {b : Tests α κ ι}

theorem length_nonneg : 0 ≤ length Y M b := by rw [length]; exact mul_nonneg log_ell_pos.le (cost_markedLength_nonneg Y)

theorem length_le_passing (h : Over 𝕜 b) (l : AtMost b C) (n : 0 ≤ M + C) : length Y M b ≤ (1 - passing 𝕜 Y b) * (M + C) := by
  obtain ⟨c, r, e, k⟩ := exists_operators Y h
  have pos := log_ell_pos
  have := ball_le_passes Y c fun a => (k C l a).trans (ell_rpow C).ge
  grw [e, r, len_le_mul_excess (t := (M + C) / log ℓ) (by positivity) (by rw [twist_ball]; convert this using 2; ring)
    (inf_le_of_right_le (sub_core_le (passes Y c))) (ball_within_ball ..)]
  exact le_of_eq (by simp [excess_eq_rank_sub_rank_inf₂]; field_simp)

theorem tendsto_length (h : Over 𝕜 b) : Tendsto (fun M => length Y M b / M) atTop (𝓝 (1 - passing 𝕜 Y b)) := by
  obtain ⟨c, r, e, -⟩ := exists_operators Y h
  exact r ▸ ((tendsto_passes Y c).comp (tendsto_id.atTop_div_const log_ell_pos)).congr fun M => by simp [e, div_div_eq_mul_div, mul_comm]

theorem length_copies {S : σ → Type} [∀ i, Fintype (S i)] (s : σ.Poly fun i => card (S i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (S i)) (h : Over 𝕜 b) :
    length Y M (copies S b) = length Y M b := by
  classical
  obtain ⟨c, o, same⟩ := exists_square h
  have k (a) := (o a).ordinary
  have e {κ} (b : Tests α κ ι) (a i x u r) : (copies S b a i *ᵥ x) (u, r) = (b a i *ᵥ fun v => x (u, v)) r := by
    simp [copies, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  rw [cost_length_eq_log_mul_colength Y (c := copies S c) (.prod ⟨s, n⟩ (isSpace h)) (fun a => Ordinary.one.kronecker (k a))
    (same.mono fun i h a x t => by simp only [Prod.forall, e, h]), cost_length_eq_log_mul_colength Y (isSpace h) k same,
    ← cost_colength_one_kronecker Y (isSpace h) ⟨s, n⟩ fun a => (k a).smul (.ellPow _)]
  simp only [copies, kronecker_smul]

theorem sum_length_le {β γ : Type} [Fintype β] [Fintype γ] {A : β → Tests α κ ι} {B : γ → Tests α κ' ι'} (order : β → ℕ)
    (hA : ∀ j, Over 𝕜 (A j)) (hB : ∀ k, Over 𝕜 (B k)) (t : Tendsto (fun i => (card (ι i) / card (ι' i) : ℝ)) σ.𝒰 (𝓝 p)) (c : 0 ≤ C)
    (h : ∀ᶠ i in σ.𝒰, ∃ Θ : Matrix (γ × ι' i) (β × ι i) Cl, (∀ u v, Θ u v ∈ 𝕜 ∧ ‖Θ u v‖ ≤ exp (C * σ.N i)) ∧
      ∀ a j x, (∀ u, x u ∈ 𝕜 ∧ ‖x u‖ ≤ 1) → (∀ u, order u.1 < order j → x u = 0) →
        (∀ k r, ‖(B k a i *ᵥ fun u => (Θ *ᵥ x) (k, u)) r‖ ≤ exp (-(M + C) * σ.N i)) → ∀ r, ‖(A j a i *ᵥ fun u => x (j, u)) r‖ ≤ exp (-M * σ.N i)) :
    p * ∑ j, length Y M (A j) ≤ ∑ k, (length Y M (B k) + 2 * C) := by
  obtain _ | ne := isEmpty_or_nonempty β
  · rw [Fintype.sum_empty, mul_zero]; exact Finset.sum_nonneg fun _ _ => add_nonneg (length_nonneg Y) (by positivity)
  obtain ⟨Θ, h⟩ := Filter.skolem.1 h
  have s := isSpace (hA ne.some)
  have n (k) : ∀ᶠ i in σ.𝒰, ∀ u v, (Θ i).submatrix (k, ·) id u v ∈ 𝕜 ∧ ‖(Θ i).submatrix (k, ·) id u v‖ ≤ exp (C * σ.N i) :=
    h.mono fun _ h _ _ => h.1 ..
  have f (k a) := isFull_comap (isFull_lattice (hB k) (M + C) a) ⟨⟨C, (n k).mono fun _ h u v => (h u v).2⟩, (n k).mono fun _ h u v => (h u v).1⟩
  have x := sum_colength_le Y s order (fun j => isFull_lattice (hA j) M) (fun a => isFull_inf .univ (f · a)) (h.mono fun i h a j x m z l =>
    h.2 a j x (by simpa only [Coef.mem_cube, norm_one] using m) z fun k => Submodule.mem_finsetInf.1 l k (Finset.mem_univ _))
  have y (k) := colength_le_length Y (s.blocks β) (hB k) (p := card β * p) (by simpa [mul_div_assoc] using t.const_mul _) c (n k) (f k)
    (.of_forall fun _ _ _ _ => id)
  have : 0 ≤ p := ge_of_tendsto' t fun _ => by positivity
  have := log_ell_pos
  simp only [length_eq Y (hA _), ← Finset.mul_sum]
  grw [x, colength_inf_le Y (s.blocks β) _ f]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => le_of_eq_of_le (by ring) (y k)

theorem length_le {b' : Tests α κ' ι'} (hb : Over 𝕜 b) (hb' : Over 𝕜 b') (t : Tendsto (fun i => (card (ι i) / card (ι' i) : ℝ)) σ.𝒰 (𝓝 p)) (c : 0 ≤ C)
    (h : ∀ᶠ i in σ.𝒰, ∃ Θ : Matrix (ι' i) (ι i) Cl, (∀ u v, Θ u v ∈ 𝕜 ∧ ‖Θ u v‖ ≤ exp (C * σ.N i)) ∧ ∀ a x, (∀ u, x u ∈ 𝕜 ∧ ‖x u‖ ≤ 1) →
      (∀ r, ‖(b' a i *ᵥ Θ *ᵥ x) r‖ ≤ exp (-(M + C) * σ.N i)) → ∀ r, ‖(b a i *ᵥ x) r‖ ≤ exp (-M * σ.N i)) :
    p * length Y M b ≤ length Y M b' + 2 * C := by
  obtain ⟨Θ, h⟩ := Filter.skolem.1 h
  rw [length_eq Y hb]
  exact colength_le_length Y (isSpace hb) hb' t c (h.mono fun _ h => h.1) (isFull_lattice hb M)
    (h.mono fun i h a x m => h.2 a x (by simpa only [Coef.mem_cube, norm_one] using m))

theorem length_le_add {b' : Tests α κ' ι} (hb : Over 𝕜 b) (hb' : Over 𝕜 b') (l : AtMost b C) (n : 0 ≤ M + C)
    (h : ∀ᶠ i in σ.𝒰, ∃ s : Finset (ι i → Cl), s.card ≤ ε * card (ι i) ∧ (∀ v ∈ s, ∀ u, v u ∈ 𝕜) ∧ ∀ a x, (∀ u, x u ∈ 𝕜 ∧ ‖x u‖ ≤ 1) →
      (∀ v ∈ s, v ⬝ᵥ x = 0) → (∀ r, ‖(b' a i *ᵥ x) r‖ ≤ exp (-M * σ.N i)) → ∀ r, ‖(b a i *ᵥ x) r‖ ≤ exp (-M * σ.N i)) :
    length Y M b ≤ length Y M b' + ε * (M + C) := by
  classical
  obtain ⟨q, k⟩ : ∃ q : ∀ i, Matrix (ι i) (ι i) Cl, ∀ᶠ i in σ.𝒰, Entries 𝕜.int (q i) ∧ (q i).rank ≤ ε * card (ι i) ∧
      ∀ a, ∀ x ∈ 𝕜.cube _ 1, (1 - q i) *ᵥ x ∈ lattice 𝕜 M b' a i → (1 - q i) *ᵥ x ∈ lattice 𝕜 M b a i := by
    obtain ⟨s, h⟩ := Filter.skolem.1 h
    choose! q int r e using fun i => exists_fix (𝕜 := 𝕜) (s i)
    exact ⟨q, h.mono fun i ⟨c, m, h⟩ => ⟨int i m, le_trans (mod_cast r i m) c, fun a x n => h a _
      (by simpa only [Coef.mem_cube, norm_one] using mulVec_mem (Entries.one.sub (int i m)) n)
      fun v k => by simp [dotProduct_mulVec, vecMul_sub, e i m v k]⟩⟩
  have s := isSpace hb
  have f := isFull_lattice hb M
  have pos := log_ell_pos
  have int := k.mono fun _ h => h.1
  have int' := int.mono fun _ => Entries.one.sub
  have x := colength_le_add Y s f (fun a => isFull_comap (f a) (.of_int int')) (fun a => isFull_comap (f a) (.of_int int))
    fun a => .of_forall fun i x _ u v => by simpa [sub_mulVec] using add_mem (Submodule.mem_comap.1 u) (Submodule.mem_comap.1 v)
  have y := colength_le Y s s (HasSize.self hb.poly hb.nonempty).tendsto int' (fun a => isFull_comap (f a) (.of_int int')) (isFull_lattice hb' M)
    fun a => k.mono fun _ h => h.2.2 a
  have z := colength_le_rank Y s (small_mem n) (norm_scalarOp_small _) (by positivity) int f fun a => l.mono fun i l x m r => by
    rw [mulVec_smul]
    exact norm_small_mul ((Adic.norm_dotProduct_le (by positivity) (by positivity) (l a r) fun u => (m u).2).trans_eq (by simp))
  have w : ordRank q ≤ ε := ordRank_le_of_rank hb.nonempty fun _ l => k.mono fun _ h => by grw [h.2.1, l]
  rw [one_mul] at y
  grw [length_eq Y hb, length_eq Y hb', x, y, z, w]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Coordinates.Many
