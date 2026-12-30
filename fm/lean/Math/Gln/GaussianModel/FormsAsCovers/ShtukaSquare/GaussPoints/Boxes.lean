import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.DirectionGrid

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Finset Function Matrix NumberField Filter Topology FormsAsCovers.Blur.Zero
open scoped nonZeroDivisors

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem exists_pole {p : ℕ} [Fact p.Prime] (ρ : 𝓞 F →+* ZMod p) : ∃ u ∈ (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F)⁻¹, (∃ a b : 𝓞 F, ρ a = 0 ∧ ρ b ≠ 0 ∧ u * a = b) ∧
    ∀ x ∈ (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F)⁻¹, ∃ (k : ZMod p) (o : 𝓞 F), x = k.val * u + o := by
  have ne : (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 ((Submodule.ne_bot_iff _).2 ⟨p, by simp, by simp [NeZero.ne p]⟩)
  have int {x} (h : x ∈ (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) {a} (k : ρ a = 0) : ∃ o : 𝓞 F, o = x * a :=
    (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff ne).1 h _ (FractionalIdeal.mem_coeIdeal_of_mem _ k))
  obtain ⟨u, m, a, b, z, n, e⟩ : ∃ u ∈ (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F)⁻¹, ∃ a b : 𝓞 F, ρ a = 0 ∧ ρ b ≠ 0 ∧ u * a = b := by
    by_contra! no
    have : (RingHom.ker ρ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * RingHom.ker ρ ≤ RingHom.ker ρ := FractionalIdeal.mul_le.2 fun u m a k => by
      obtain ⟨a, z, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 k
      obtain ⟨b, e⟩ := int m z
      exact e ▸ FractionalIdeal.mem_coeIdeal_of_mem _ (by_contra fun n => no u m a b z n e.symm)
    rw [inv_mul_cancel₀ ne, ← FractionalIdeal.coeIdeal_top, FractionalIdeal.coeIdeal_le_coeIdeal] at this
    exact RingHom.ker_ne_top ρ (top_unique this)
  refine ⟨u, m, ⟨a, b, z, n, e⟩, fun x h => ?_⟩
  obtain ⟨c, hc⟩ := int h z
  obtain ⟨v, hv⟩ := int h (a := 1 - (ρ b)⁻¹.val * b) (by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val, n])
  obtain ⟨w, hw⟩ := int m (a := (ρ b)⁻¹.val * c - ((ρ b)⁻¹ * ρ c).val) (by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val])
  exact ⟨(ρ b)⁻¹ * ρ c, v + w, by push_cast at hv hw ⊢; linear_combination -hv - hw - (ρ b)⁻¹.val * (u * hc + x * e)⟩

local notation "m" => Fintype.card ι
local notation "e" => Module.finrank ℚ F

variable (F) in
theorem exists_box_mul (N0 : 0 < N) : ∃ C > (0 : ℝ), ∀ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {U : ℕ} {X : ℝ}, 0 < U → 0 < X → C * FractionalIdeal.absNorm I.1 * U ^ e ≤ X ^ e →
    ∀ x : F, ∃ π : (Digit F → Fin U) → F, Injective π ∧ ∀ u, π u / N ∈ I.1 ∧ ∀ σ : F →+* ℂ, ‖σ (π u - x)‖ ≤ X := by
  obtain ⟨C, C0, h⟩ := exists_box F
  refine ⟨N ^ e * C, by positivity, fun I U X U0 X0 l x => ?_⟩
  obtain ⟨π, inj, h⟩ := h I (X := X / N) U0 (by positivity) (by rw [div_pow, le_div_iff₀ (by positivity)]; linarith) (x / N)
  have z : (N : F) ≠ 0 := mod_cast N0.ne'
  refine ⟨(N * π ·), (mul_right_injective₀ z).comp inj, fun u => ⟨by simpa [z] using (h u).1, fun σ => ?_⟩⟩
  rw [show N * π u - x = N * (π u - x / N) by field_simp, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  exact (le_div_iff₀' (by positivity)).1 ((h u).2 σ)

variable (F) in
theorem exists_boxes {β : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)} (cell : β ∈ 𝓝 1) (N0 : 0 < N) : ∀ᶠ C : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
    ∃ (P : Type) (_ : Fintype P) (t : P → ι → ι ⊕ Unit → 𝓞 F) (w : P → ι ⊕ Unit → 𝓞 F), (T ^ ((m + 1) * e)) ^ m ≤ C * Fintype.card P ∧
      (∀ p, (rows (t p) (w p)).det = 1 ∧ ∀ a b, (N : 𝓞 F) ∣ rows (t p) (w p) a b - rows base (Pi.single (.inr ()) 1) a b) ∧
      ∀ (𝔩 : Ideal (𝓞 F)) {U : ℕ}, 0 < U → C * U ^ e * T ^ ((m + 1) * e) ≤ Ideal.absNorm 𝔩 →
        (∀ {K : Type} [Field K] {ψ : 𝓞 F →+* K}, RingHom.ker ψ ≤ 𝔩 → IsSimple ⌊T ^ ((m + 1) * e)⌋₊ (dir ψ <| t ·) ∧
        ∀ p, ψ (wedge (t p) (Pi.single (.inr ()) 1)) ≠ 0) ∧
        ∃ π : P → ι → (Digit F → Fin U) → F,
          (∀ p j u, π p j u / N ∈ (𝔩 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ∧ (∀ p (c : ι → _) σ, label T (t p) (w p) (fun j => π p j (c j)) σ ∈ β) ∧
          ∀ p q (c d : ι → _), (∀ j, ∃ o : 𝓞 F, π q j (d j) = π p j (c j) + o) → p = q ∧ c = d := by
  have small (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ ρ in 𝓝[>] 0, a * ρ < b := nhdsWithin_le_nhds ((tendsto_id.const_mul a).eventually_lt_const (by simpa))
  obtain ⟨δ, δ0, δm, δ4⟩ := (eventually_mem_nhdsWithin.and ((small (Fintype.card (ι ⊕ Unit)) one_half_pos).and (small 4 one_pos))).exists
  have ball : ∀ᶠ A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ in 𝓝 1, ∀ a b, ‖A a b - if a = b then 1 else 0‖ ≤ δ := eventually_all.2 fun a => eventually_all.2 fun b =>
    (((continuous_id.matrix_elem a b).sub continuous_const).norm.tendsto 1).eventually_le_const (by simpa [one_apply] using δ0)
  obtain ⟨ρ, ρ0 : 0 < ρ, ρm, ρ4, centre⟩ := (eventually_mem_nhdsWithin.and ((small m one_half_pos).and ((small 4 one_pos).and
    (exists_centre (F := F) (inter_mem cell ball))))).exists
  obtain ⟨C₁, bases⟩ := exists_bases F ι N0 ρ0
  obtain ⟨C₂, C0, box⟩ := exists_box_mul F N0
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop (C₂ / ρ ^ e), eventually_gt_atTop (((m + 1).factorial * (ρ + 1) ^ (m + 1)) ^ e)] with C l₁ l₂ l₃
  filter_upwards [bases, eventually_ge_atTop 1] with T ⟨P, _, t, inj, many, few, h⟩ T1
  have T0 : 0 < T := by positivity
  choose w one cong using fun p => exists_last (h p).1.choose_spec (h p).2.1
  choose chart x hx using fun p => centre T0 (h p).2.2 (one p)
  refine ⟨P, ‹_›, t, w, many.trans (by gcongr), fun p => ⟨wedge_apply (t p) _ ▸ one p, cong p⟩, fun 𝔩 U U0 big => ⟨fun {K _ ψ} ker => ?_, ?_⟩⟩
  · have zero (p) {y : _ → 𝓞 F} (l : ∀ (σ : F →+* ℂ) a, ‖σ (y a)‖ ≤ (ρ + 1) * T) (z : ψ (wedge (t p) y) = 0) : wedge (t p) y = 0 := by
      have lt : ((Algebra.norm ℤ (wedge (t p) y)).natAbs : ℝ) < Ideal.absNorm 𝔩 := (norm_wedge_le ((h p).2.2.norm_le T0) l).trans_lt <| lt_of_lt_of_le (by
        rw [mul_pow (ρ + 1), ← mul_assoc, mul_pow, ← pow_mul]
        exact mul_lt_mul_of_pos_right (l₃.trans_le (le_mul_of_one_le_right (le_trans (by positivity) l₂) (one_le_pow₀ (mod_cast U0)))) (by positivity)) big
      simpa using Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 (Ideal.absNorm_dvd_norm_of_mem (ker z))) (Nat.cast_lt.1 lt)
    have unit p := mt (zero p fun σ a => le_trans (b := 1) (by rw [Pi.single_apply]; split_ifs <;> simp) (by nlinarith)) (chart p)
    exact And.intro (right := unit) <| isSimple_dir inj (fun j => Nat.le_floor (few j)) unit
      fun p q j z => (h p).2.2.eq_of_wedge (h q).2.2 (one p) ρm.le ρ4 (zero p ((h q).2.2.norm_le T0 · j) z)
  have ℓ0 : (0 : ℝ) < Ideal.absNorm 𝔩 := lt_of_lt_of_le (by have : 0 < C := lt_of_lt_of_le (by positivity) l₂; positivity) big
  choose π πinj mem close using fun p j => box (.mk0 (𝔩 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ (by simp; rintro rfl; simp at ℓ0)) (X := ρ / T ^ (m + 1)) U0 (by positivity) (by
    rw [Units.val_mk0, map_inv₀, FractionalIdeal.coeIdeal_absNorm, div_pow, ← pow_mul]
    have : C₂ / ρ ^ e * U ^ e * T ^ ((m + 1) * e) ≤ Ideal.absNorm 𝔩 := le_trans (by gcongr) big
    push_cast
    field_simp at this ⊢
    linarith) (x p j)
  have lab (p) (c : ι → _) (σ) := hx p (fun j => π p j (c j)) σ fun j => close ..
  refine ⟨π, mem, fun p c σ => (lab p c σ).1, fun p q c d int => ?_⟩
  choose o ho using int
  obtain rfl : p = q := by
    let γ := rows (t q) (w q + ∑ j, o j • t q j)
    obtain ⟨k, hk⟩ : ∃ k, rows (t p) (w p) * k = γ - rows (t p) (w p) := ⟨_, mul_nonsing_inv_cancel_left _ _ (by simp [← wedge_apply, one])⟩
    have z (a b) : k a b = 0 := eq_zero_of_near (c := (k · b)) (fun σ => (lab p c σ).2) δm.le δ4 (fun σ a => by
      refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le_of_le ((lab q d σ).2 a b) ((lab p c σ).2 a b)).trans_eq (two_mul _).symm)
      have r (a) : ∑ i, σ (rows (t p) (w p) a i : 𝓞 F) * σ (k i b) = σ (γ a b) - σ (rows (t p) (w p) a b : 𝓞 F) := by
        simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using congrArg (fun A : Matrix _ _ (𝓞 F) => σ (A a b)) hk
      have r₁ (j) : ∑ i, σ (t p j i) * σ (k i b) = σ (t q j b) - σ (t p j b) := r (.inl j)
      have r₂ : ∑ i, σ (w p i) * σ (k i b) = σ ((w q + ∑ j, o j • t q j) b) - σ (w p b) := r (.inr ())
      rw [sub_sub_sub_cancel_right]
      cases a <;> simp only [label, rows, of_apply, Sum.elim_inl, Sum.elim_inr]
      · simp only [div_mul_eq_mul_div, ← sum_div, r₁, sub_div]
      · simp only [mul_assoc, ← mul_sum, map_add, map_sum, map_mul, add_mul, sum_add_distrib, sum_mul, r₂, ho]
        rw [sum_comm]
        simp only [← mul_sum, r₁]
        simp [mul_sub]; ring) a
    exact inj (funext₂ fun j a => (sub_eq_zero.1 ((congrFun₂ hk (.inl j) a).symm.trans (by simp [Matrix.mul_apply, z]))).symm)
  refine ⟨rfl, funext fun j => πinj p j ?_⟩
  have le := div_le_self ρ0.le (one_le_pow₀ (n := m + 1) T1)
  have : o j = 0 := eq_zero_of_norm_lt (ρ := ρ + ρ) (fun σ => by
    simpa [ho] using norm_sub_le_of_le ((close p j (d j) σ).trans le) ((close p j (c j) σ).trans le)) (by linarith)
  simp [ho, this]

end FormsAsCovers.Blur.Gauss
