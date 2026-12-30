import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Cosets

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.𝔸 Grand.Limit Finset Matrix
open Chain (join)

variable {n N : ℕ} {S : Set ℕ} {H : ℝ} {a : Fin n → ℚˣ} {g : GL (Fin n) ℝ} {k : GL (Fin n) Zhat}

structure Allowed (N : ℕ) (S : Set ℕ) (H : ℝ) (a : Fin n → ℚˣ) : Prop where
  pos : Pos a
  int (j : Fin n) : ∃ m : ℤ, m = ratio a j * N
  den : ∃ d ∈ S, d ≤ H ∧ ∀ i, (∃ x : ℤ, x = d * (a i).1) ∧ (∃ x : ℤ, x = d * (a i).1⁻¹) ∧ |((a i).1 : ℝ)| ≤ H ∧ |((a i).1 : ℝ)⁻¹| ≤ H

variable (n N H) in
theorem exists_allowed (z : 0 ∉ S) : ∃ D : Finset (Fin n → ℚˣ), #D ≤ (⌈H⌉₊ + 1) * #(cube n (H * H)) ∧ ∀ a, a ∈ D ↔ Allowed N S H a := by
  classical
  refine ⟨{a ∈ (range (⌈H⌉₊ + 1) ×ˢ cube n (H * H)).image fun x i => Function.invFun Units.val (x.2 i i / x.1 : ℚ) | Allowed N S H a},
    (card_filter_le ..).trans (card_image_le.trans (by simp)), fun a => mem_filter.trans (and_iff_right_of_imp fun h => ?_)⟩
  obtain ⟨d, m, l, h⟩ := h.den
  choose x e using fun i => (h i).1
  refine mem_image.2 ⟨(d, fun i _ => x i), mk_mem_product (mem_range_succ_iff.2 (mod_cast l.trans (Nat.le_ceil H))) (mem_cube fun i _ => ?_), funext fun i => ?_⟩
  · rw [show (x i : ℝ) = d * (a i).1 from mod_cast e i]; exact norm_mul_le_of_le (α := ℝ) (by simpa) (h i).2.2.1
  simp [e, ne_of_mem_of_not_mem m z, Function.leftInverse_invFun Units.val_injective _]

def frequency (N : ℕ) (a : Fin n → ℚˣ) (j : Fin n) : ℕ := ⌊ratio a j * N⌋₊

theorem Allowed.cast_eq (h : Allowed N S H a) (j) : (frequency N a j : ℝ) = ratio a j * N := by
  obtain ⟨m, e⟩ := h.int j
  lift m to ℕ using Int.cast_nonneg_iff.1 (e ▸ mul_nonneg (mul_pos (inv_pos.2 (h.pos _)) (h.pos _)).le N.cast_nonneg)
  rw [frequency, ← e, Int.cast_natCast, Nat.floor_natCast]; exact mod_cast e

theorem Allowed.le (h : Allowed N S H a) (j) : frequency N a j ≤ big H ^ 2 * N := by
  obtain ⟨d, -, -, l⟩ := h.den
  rw [h.cast_eq, ratio, sq]; push_cast; gcongr ?_ * _
  exact le_of_abs_le (norm_mul_le_of_le (α := ℝ) ((l _).2.2.2.trans (le_big H)) ((l _).2.2.1.trans (le_big H)))

theorem Allowed.dvd (h : Allowed N S H a) (j) : ∃ d ∈ S, ∃ e, frequency N a j ∣ (N * d) ^ e := by
  obtain ⟨d, m, -, l⟩ := h.den
  obtain ⟨x, p⟩ := (l (pred j)).1
  obtain ⟨y, q⟩ := (l j).2.1
  refine ⟨d, m, 2, Int.natCast_dvd_natCast.1 ⟨x * y * N, Int.cast_injective (α := ℚ) ?_⟩⟩
  push_cast; rw [p, q, show (frequency N a j : ℚ) = ratio a j * N from mod_cast h.cast_eq j, ratio]
  have := (a j).ne_zero; have := (a (pred j)).ne_zero
  field_simp

theorem position_join : position (join g k) = -Real.log g.1.det := by rw [position, join, absDet_joinGL _ ⟨k, rfl⟩, Real.log_abs]

theorem position_mul (h : GL (Fin n) 𝔸) (γ) : position (h * ratGL γ) = position h := by simp [position]

theorem Allowed.last (h : Allowed N S H a) {j} (int : finite ((join g k * ratGL (diagonalUnits₃ a))⁻¹.1 j) ∈ lattice (Fin n) 1) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ H ∧ ∀ l, ((real ((join g k * ratGL (diagonalUnits₃ a))⁻¹.1 j)).ofLp ᵥ* g.1) l = if l = j then (m : ℝ) else 0 := by
  have e (l) : (join g k * ratGL (diagonalUnits₃ a))⁻¹.1 j l = (((a j).1⁻¹ : ℚ) * g⁻¹.1 j l, algebraMap ℚ 𝔸f (a j).1⁻¹ * k⁻¹.1 j l) := by
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, ratGL, map_diagonalUnits₃, Units.val_mul, val_diagonalUnits, diagonal_mul, ← Units.val_inv_eq_inv_val]; rfl
  obtain ⟨m, x⟩ : ∃ m : ℤ, m = (a j).1⁻¹ := algebraMap_mem_Zhat.1 <| by
    have := sum_mem (t := univ) fun l _ => mul_mem (mem_lattice_one.1 int l) (k.1 l j).2
    have o : ∑ l, (k⁻¹.1 j l).1 * k.1 l j = 1 := mod_cast (congrFun₂ k.inv_mul j j).trans (one_apply_eq j)
    simpa only [finite_apply, e, mul_assoc, ← Finset.mul_sum, o, mul_one] using this
  obtain ⟨d, -, -, l⟩ := h.den
  refine ⟨m, by rintro rfl; simp [eq_comm] at x, by simpa [← Rat.cast_inv, ← x] using (l j).2.2.2, fun l => ?_⟩
  simp only [vecMul, dotProduct, real_apply, e, mul_assoc, ← Finset.mul_sum, ← mul_apply, g.inv_mul, ← x]
  simp [one_apply, eq_comm]

theorem slice_germ {W} (X : Arr n) : germ W (join g k * ratGL (diagonalUnits₃ a)) X = slice W a k ((1 + .of X) * g.1) := by
  unfold germ; split_ifs with z; · simp [slice, z]
  rw [← mul_assoc, join_mul, one_mul, ← slice_val (W := W)]; rfl

theorem isUnit_of_log {A : Matrix (Fin n) (Fin n) ℤ} (r : Reduced H (g.1 * A.map Int.cast)) (l : Real.log (g.1 * A.map Int.cast).det ≤ Real.log g.1.det + 2 / 3) :
    IsUnit A := by
  obtain ⟨t, u, -, un, e⟩ := r
  have z : (g.1 * A.map Int.cast).det ≠ 0 := by simpa [← e, det_unipotent un] using t.det_ne_zero
  rw [det_mul, ← Int.cast_det] at z l
  replace z := right_ne_zero_of_mul z
  rw [Real.log_mul g.det_ne_zero z] at l
  have : |(A.det : ℝ)| < 2 := (Real.log_lt_log_iff (abs_pos.2 z) two_pos).1 (by rw [Real.log_abs]; linarith [Real.log_two_gt_d9])
  rw [isUnit_iff_isUnit_det, Int.isUnit_iff]
  generalize A.det = m at *
  norm_cast at this z; grind

variable {ι : Type} {R H α η : ι → ℝ} {N : ι → ℕ} {S : ι → Set ℕ} {W : ι → GL (Fin n) 𝔸 → ℂ}

theorem exists_terms {B : ι → ℝ} (w : Series R N S H α W) (high : Bounded R H) (low : Bounded R fun i => (N i : ℝ)) (fine : Bounded R fun i => (η i)⁻¹)
    (ok : ∀ i, N i ≠ 0 ∧ 0 ∉ S i ∧ 0 < η i) (large : ∀ i, 2 * (n + 1) ^ 2 * (big (H i) ^ 2 * N i) ≤ B i) :
    ∃ (ρ : _) (ε : _) (J : ι → Type) (_ : ∀ i, Fintype (J i)) (a : ∀ i, J i → FramedWhittakerWeight n), Nested n R η ρ ε ∧ (Bounded R fun i => (Fintype.card (J i) : ℝ)) ∧
      (∀ i b, (a i b).From (N i) (S i) (B i) (η i) (W i)) ∧ (Bounded (fun x : Σ i, J i => R x.1) fun x => (a x.1 x.2).coeff) ∧
      Waves (fun x : Σ i, J i => R x.1) (fun x => 2 * N x.1) (fun x => ρ x.1) (fun j x => ε j x.1) (fun j x => (a x.1 x.2).m j) (fun j x => (a x.1 x.2).φ j) ∧
      ∀ B, Bounded R B → ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i g k, IsSmall (B i) g → |position (join g k) - α i| ≤ 1 / 3 →
        ‖poincare (W i) (join g k) - ∑ b, (a i b).eval (join g k)‖ ≤ δ i := by
  classical
  have ne (i) : 2 * N i ≠ 0 := by simp [ok i]
  have level (i) : HasLevel (2 * N i) (W i) := fun k h => w.level i k fun _ _ => (Nat.cast_dvd_cast (dvd_mul_left ..)).trans (h ..)
  have twist (i) : Twists (W i) := w.twist i
  have one (i) : 1 ≤ big (H i) ^ 2 := one_le_pow₀ (one_le_big _)
  choose D card mem using fun i => exists_allowed n (2 * N i) (H i) (ok i).2.1
  choose L res using fun i => exists_residues n (ne i)
  have fewD : Bounded R fun i => (#(D i) : ℝ) := .of_nonneg (by have := bounded_cube (n := n) (high.mul high); push_cast; bounded)
    (fun _ => Nat.cast_nonneg _) fun i => Nat.cast_le.2 (card i)
  have few : Bounded R fun i => (Fintype.card (D i ×ˢ L i) : ℝ) := by
    simp only [Fintype.card_coe, card_product, Nat.cast_mul]
    exact fewD.mul (.of_nonneg (by push_cast; bounded) (fun _ => Nat.cast_nonneg _) fun i => Nat.cast_le.2 (res i).card)
  let κ := Σ i, D i ×ˢ L i
  have good (x : κ) := (mem _ _).1 (mem_product.1 x.2.2).1
  obtain ⟨C, real⟩ := exists_real (R := fun x : κ => R x.1) (H := fun x => (n + 1) * big (H x.1) ^ 2) (f := fun x => slice (W x.1) x.2.1.1 x.2.1.2)
    (((Bounded.const _).mul (high.big.pow 2)).comp _) (fun _ => one_le_mul_of_one_le_of_one_le (by simp) (one _)) <| by
    obtain ⟨Q, b, h⟩ := w.smooth.bound
    refine .congr (f := fun x : κ × GL (Fin n) ℝ => germ (W x.1.1) (join x.2 x.1.2.1.2 * ratGL (diagonalUnits₃ x.1.2.1.1)))
      ⟨fun _ => w.smooth.contDiff _ _, b.exists_big_le.imp fun C l k => (h k).imp' abs fun A h x => (h ..).trans ?_⟩ fun _ => slice_germ
    have := big_pos (Q x.1.1)
    gcongr; exacts [le_abs_self A, l _]
  obtain ⟨y, inv, tiny, power, slow, narrow⟩ : ∃ y : ι → ℝ, (Bounded R fun i => (y i)⁻¹) ∧ (∀ i, Tiny n (y i)) ∧ (∀ i, big (R i) ^ (C + 1) ≤ (y i)⁻¹) ∧
      (∀ i, big (H i) ^ 2 * (2 * N i : ℕ) * y i ≤ 1) ∧ ∀ i, y i ≤ η i :=
    ⟨fun i => (max (max (100 * (n + 1)) (big (R i) ^ (C + 1))) (max (big (H i) ^ 2 * (2 * N i)) (η i)⁻¹))⁻¹, by simp only [inv_inv]; bounded,
      fun i => ⟨by positivity, mul_inv_le_one_of_le₀ (by simp) (by positivity)⟩, by simp, fun i => mul_inv_le_one_of_le₀ (by simp) (by positivity),
      fun i => inv_le_of_inv_le₀ (ok i).2.2 (by simp)⟩
  have yp (i) := (tiny i).pos
  have scale : Bounded (fun i => (y i)⁻¹) R := Bounded.self.of_abs_le fun i => (abs_le_big _).trans ((le_self_pow₀ (one_le_big _) C.succ_ne_zero).trans (power i))
  have level' (i) : (2 * N i : ℕ) * y i ≤ 1 := le_trans (by have := yp i; grw [← one, one_mul]) (slow i)
  have freq (x : κ) (j) : frequency (2 * N x.1) x.2.1.1 j * y x.1 ≤ 1 := (mul_le_mul_of_nonneg_right ((good x).le j) (yp _).le).trans (slow _)
  let μ (x : κ) j : ℝ := frequency (2 * N x.1) x.2.1.1 j / (2 * N x.1 : ℕ)
  obtain ⟨G, fr, z, Z, δ, count, size, neg, term, avg⟩ := real (y := (y ·.1)) (M := (2 * N ·.1)) (μ := μ) (tiny ·.1) (inv.comp _) (power ·.1)
    (fun _ => ⟨(ne _).bot_lt, level' _⟩) (fun x j => ⟨frequency (2 * N x.1) x.2.1.1 j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (ne _))⟩)
    (fun x j => (mul_le_mul_of_nonneg_right ((abs_of_nonneg (by positivity)).trans_le (div_le_self (by simp) (Nat.one_le_cast_iff_ne_zero.2 (ne _)))) (yp _).le).trans (freq x j))
    fun x t u un => by simp only [(twist _).slice_mul t un, μ, (good x).cast_eq, mul_div_cancel_right₀ _ (Nat.cast_ne_zero (R := ℝ) |>.2 (ne x.1))]
  clear real
  have point (x b) (m : b ∈ G x) := slice_val ▸ (term x b m).2.2.1
  refine ⟨fun i => (y i)⁻¹ ^ 6, fun j i => eps n (y i) j, fun i => Σ x : D i ×ˢ L i, G ⟨i, x⟩ × (Fin n → Bool), inferInstance,
    fun i b => ⟨z ⟨i, b.1⟩ b.2.1 * ∏ j, if b.2.2 j then 1 else .I, fr ⟨i, b.1⟩ b.2.1, b.1.1.2, frequency (2 * N i) b.1.1.1,
      fun j => part (y i) (.of b.2.1.1.2) (μ ⟨i, b.1⟩ j) (2 * N i) j (if b.2.2 j then 1 else -.I)⟩, ?_, ?_, ?_,
    (size.comp fun x : Σ i, Σ x : D i ×ˢ L i, G ⟨i, x⟩ × (Fin n → Bool) => ⟨x.1, x.2.1⟩).of_le fun x => by simpa [apply_ite norm] using (term _ _ x.2.2.1.2).2.2.2,
    waves_part (fun x => (term _ _ x.2.2.1.2).1) (tiny ·.1) (inv.comp _) (scale.comp _) (ne ·.1) (level' ·.1) (fun j x => freq ⟨x.1, x.2.1⟩ j) (by simp [apply_ite norm]), ?_⟩
  · have key (i) : (y i)⁻¹ ^ 6 * y i ^ 10 ≤ η i := le_trans (by have := yp i; field_simp; exact (tiny i).pow_le (a := 0)) (narrow i)
    refine ⟨inv.pow 6, fun i => one_le_pow₀ ((one_le_pow₀ (one_le_big _)).trans (power i)), fun j i => (tiny i).eps_pos j,
      fun j => by simp only [eps, mul_inv, ← inv_pow]; bounded, fun j i l => ?_, fun i => by grw [(tiny i).eps_le, key]⟩
    have := (tiny i).eps_pos (j + 1)
    grw [(tiny i).eps_lt j.lt_add_one l, ← mul_assoc, key]
  · simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, Nat.cast_sum, Nat.cast_mul]
    exact few.sum_many (count.mul (.const _))
  · rintro i ⟨x, b, s⟩
    have l := Nat.one_le_cast_iff_ne_zero (α := ℝ) |>.2 (ok i).1
    have two : big (H i) ^ 2 * (2 * N i : ℕ) ≤ B i := by grw [← large, ← n.cast_nonneg (α := ℝ)]; push_cast; linarith
    refine ⟨small_mono (term _ _ b.2).2.1 (by grw [← large, ← l]; nlinarith [one i, n.cast_nonneg (α := ℝ)]),
      fun j => ⟨((good ⟨i, x⟩).le j).trans two, (good ⟨i, x⟩).dvd j⟩, _, point _ _ b.2, by simpa [position_mul] using (ok i).2.2.le, fun j _ int => ?_⟩
    obtain ⟨m, a, c, e⟩ := (good ⟨i, x⟩).last int
    exact ⟨m, a, c.trans (le_trans (by push_cast; nlinarith [le_big (H i), one_le_big (H i)]) two), fun l => by simpa only [e, sub_self, abs_zero] using (ok i).2.2.le⟩
  intro Q q
  obtain ⟨δ', neg', tail⟩ := w.tail
  obtain ⟨δ₁, neg₁, pos₁, le₁⟩ := Negligible.exists_uniform (R := R) (fun x : κ => x.1) neg
  let X := {x : ι × GL (Fin n) ℝ × GL (Fin n) Zhat // IsSmall (Q x.1) x.2.1}
  let sum (Φ : ℝ → Mat n → (Fin n → ℝ) → Mat n → ℂ) (x : κ) b g k :=
    ∑' A, if Congr (2 * N x.1) (x.2.1.2⁻¹ * k) A then Φ (y x.1) (.of (Prod.snd b)) (μ x) (((fr x b)⁻¹ * g).1 * A.map Int.cast) else 0
  obtain ⟨δ₂, neg₂, -, le₂⟩ := Negligible.exists_uniform (R := R) (fun x : X => x.1.1)
      (f := fun p => ∑ x : D p.1.1 ×ˢ L p.1.1, ∑ b ∈ G ⟨_, x⟩, z ⟨_, x⟩ b * sum (waves - truncatedWaveAverage) ⟨_, x⟩ b p.1.2.1 p.1.2.2) <| by
    let e (x : Σ p : X, D p.1.1 ×ˢ L p.1.1) : κ := ⟨_, x.2⟩
    have : Bounded R fun i => n * (n * ((n + 1) * big (H i) ^ 2 * 2) * Q i) := by bounded
    refine .sum_many (few.comp _) (.sum_finset (count.comp e) (((size.comp fun x : Σ x, G (e x) => e x.1).of_le fun x => (term _ _ x.2.2).2.2.2).mul_negligible ?_))
    exact negligible_rest (ι := Σ x, G (e x)) (fun x => (term _ _ x.2.2).1) (fun x => tiny (e x.1).1) (scale.comp _) (this.comp _)
      (fun x => small_mul (g := (fr (e x.1) x.2)⁻¹) (fun k j => ((term _ _ x.2.2).2.1 k j).symm) x.1.1.2) _ _
  refine ⟨fun i => #(D i) * #(cube n (n * (Q i * (n * (max ((n + 1) * big (H i) ^ 2) (n * (n * ((n + 1) * big (H i) ^ 2 * 2) * 2)) * 1))))) * δ₁ i + δ' i + δ₂ i,
    (((fewD.mul (bounded_cube (by bounded))).mul_negligible neg₁).add neg').add neg₂, fun i g k small near => ?_⟩
  have all (x : κ) {b} (m : b ∈ G x) := hasSum_matrices (term x b m).1 (tiny x.1) (ne x.1) (μ x) ((fr x b)⁻¹ * g) (x.2.1.2⁻¹ * k)
  have cut (x : κ) {b} (m : b ∈ G x) : HasSum _ (sum truncatedWaveAverage x b g k) := ((all x m).summable.norm.of_norm_bounded fun A => by unfold truncatedWaveAverage; split_ifs <;> simp).hasSum
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (sum_cosets (twist i) (level i) (ne i) (res i) (fun a m => ((mem i a).1 m).pos) small
    (Ψ := fun x t => if m : x ∈ D i ×ˢ L i then ∑ b ∈ G ⟨i, x, m⟩, z ⟨i, x, m⟩ b * truncatedWaveAverage (y i) (.of b.2) (μ ⟨i, x, m⟩) ((fr ⟨i, x, m⟩ b)⁻¹.1 * t) else 0)
    (T := fun x => if m : x ∈ D i ×ˢ L i then ∑ b ∈ G ⟨i, x, m⟩, z ⟨i, x, m⟩ b * sum truncatedWaveAverage ⟨i, x, m⟩ b g k else 0)
    (le_max_left ..) (pos₁ i).le (fun x m => ?_) (fun x m A h => ?_) (fun x m t => ?_) (fun g k a p h u m f => ?_) (tail i _))
    (le_trans (le_of_eq (congrArg _ ?_)) (le₂ ⟨(i, g, k), small⟩) |> (norm_sub_rev ..).trans_le))
  · simp only [m, ↓reduceDIte]
    refine (hasSum_sum fun b h => (cut ⟨i, x, m⟩ h).mul_left _).congr_fun fun A => ?_
    simp only [Units.val_mul, mul_assoc]; split_ifs <;> simp
  · simp only [m, ↓reduceDIte] at h
    obtain ⟨b, mb, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨r, l⟩ := of_truncatedWaveAverage (tiny i) (term _ _ mb).2.1 (right_ne_zero_of_mul h)
    have := w.short (point _ _ mb)
    simp only [position_mul, position_join] at this near
    exact ⟨isUnit_of_log r (by linarith [abs_le.1 this, abs_le.1 near]), r.imp fun _ => .imp fun _ => .imp_left (small_mono · (le_max_right ..))⟩
  · simp only [m, ↓reduceDIte]
    obtain ⟨p, a, b, v, c, d⟩ := avg ⟨i, x, m⟩ t
    exact ⟨p, a, b, v, c, d.trans (le_of_abs_le (le₁ _))⟩
  · obtain ⟨d, r⟩ := of_framed m f (ok i).2.1
    exact ⟨(mem i a).2 ⟨p, (twist i).exists_int (level i) h, d⟩, r.imp fun _ => .imp fun _ => .imp_left
      (small_mono · (by rw [← sq, ← sq_abs]; gcongr; exacts [by simp, abs_le_big _]))⟩
  rw [sum_dite_of_true fun _ => id, Fintype.sum_sigma, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, ← sum_coe_sort (G _), ← sum_coe_sort (G _), ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [show sum (waves - truncatedWaveAverage) ⟨i, x⟩ b g k = _ from (((all _ b.2).sub (cut _ b.2)).congr_fun fun A => by split_ifs; exacts [rfl, by simp]).tsum_eq, mul_sub, Finset.mul_sum]
  simp only [FramedWhittakerWeight.eval, mul_assoc, ← join_mul]; rfl

end GaussianTensorProducts.Cycle.Sample
