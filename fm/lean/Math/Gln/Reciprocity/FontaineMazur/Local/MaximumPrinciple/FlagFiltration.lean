import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.FiltrationLattice
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.SeveralVariables

noncomputable section

open MetricLattice RealFiltration Finset

namespace FontaineMazurTheory.Local.Principle

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {δ δ' : Λ} {R ω e : ℝ}

def flagMean {α : Type} (X : ℕ → G.Sub) (x : ℕ → α) (n : ℕ) (f : α → ℝ) : ℝ :=
  (∑ j ∈ range n, (val (X j) - val (X (j + 1))) * f (x j)) / (1 - val (X n))

theorem sum_flag {X : ℕ → G.Sub} (first : X 0 = ⊤) (n : ℕ) :
    ∑ j ∈ range n, (val (X j) - val (X (j + 1))) = 1 - val (X n) := by
  rw [sum_range_sub' fun j => val (X j), first, val_top_eq_one]

theorem isMean_flagMean {α : Type} {s : Set α} {X : ℕ → G.Sub} {x : ℕ → α} {n : ℕ} (first : X 0 = ⊤)
    (le : ∀ j < n, X (j + 1) ≤ X j) (lt : val (X n) < 1) (mem : ∀ j < n, x j ∈ s) : IsMean s (flagMean X x n) :=
  isMean_div (sub_pos.2 lt) (fun j hj => ⟨sub_nonneg.2 (val_mono (le j (mem_range.1 hj))), mem j (mem_range.1 hj)⟩)
    (sum_flag first n)

theorem sum_eq_flagMean {α : Type} {X : ℕ → G.Sub} {x : ℕ → α} {n : ℕ} (lt : val (X n) < 1) (f : α → ℝ) {F : ℕ → ℝ}
    (eq : ∀ j < n, F j = f (x j)) :
    ∑ j ∈ range n, (val (X j) - val (X (j + 1))) * F j = (1 - val (X n)) * flagMean X x n f := by
  rw [flagMean, mul_div_cancel₀ _ (sub_pos.2 lt).ne']
  exact sum_congr rfl fun j hj => by rw [eq j (mem_range.1 hj)]

theorem isBounded_translate {y : RealFiltration G.Sub} (h : y.IsBounded R) (c : ℝ) : (y.translate c).IsBounded (R + |c|) :=
  ⟨const_le_iff.2 fun a ha => h.top _ (by linarith [neg_abs_le c]),
    le_const_iff.2 fun a ha => h.bot _ (by linarith [le_abs_self c])⟩

theorem exists_length {W T T' Z : G.Sub} (le : G.tensor.right W ≤ T)
    (eq : (assoc G).sub T' = G.tensor.left Z ⊔ G.tensor.right T) {w Θ : RealFiltration G.Sub} {ρ : ℝ} (hw : w.IsBounded ρ)
    (hΘ : IsLow (2 * R) Θ) (hδ : 0 < δ) : ∃ φ c, IsLength G (1 - val W) φ ∧
      (∀ y : RealFiltration G.Sub, y.IsBounded R →
        φ (G.tensor.lat G.o (filtLat δ (y.translate (-R)))) = size δ * coweight δ T (G.tensor.sum y w) - c) ∧
      φ (filtLat δ Θ ⊔ (G.tensor.left Z).red ((2 * R) • δ)) =
        size δ * coweight δ T' (G.tensor.sum (Θ.translate R) w) - (1 - val Z) * c := by
  refine ⟨_, covol (G.tensor.lat G.o (R • δ +ᵥ filtLat δ w)) T, isLength_length le (R • δ +ᵥ filtLat δ w), fun y hy => ?_, ?_⟩
  · rw [length_lat, ← covol_filtLat hδ (G.tensor.isBounded_sum hy hw), G.tensor.filtLat_sum hδ.le hy hw,
      filtLat_translate hδ.le hy]
    simp
  · have b := isBounded_translate hΘ.isBounded R
    rw [length_sup_red eq _ (hΘ.filtLat_mem hδ.le), ← covol_filtLat hδ (G.tensor.isBounded_sum b hw),
      G.tensor.filtLat_sum hδ.le b hw, filtLat_translate hδ.le hΘ.isBounded]
    simp

theorem val_le_of_red_le (hδ : 0 < δ) {X Y : G.Sub} (le : X.red δ ≤ Y.red δ) : val X ≤ val Y := by
  have := val_mono le
  rw [Sub.val_red hδ.le, Sub.val_red hδ.le] at this
  linarith [le_of_mul_le_mul_left this (size_pos hδ)]

theorem exists_isBridge (hδ : 0 < δ) (hδ' : 0 < δ') (hω : 0 < ω) (hR : ω ≤ R) {n N : ℕ} {E Z X : ℕ → G.Sub}
    {z x : ℕ → RealFiltration G.Sub} (E0 : E 0 = ⊤) (next : ∀ l < n, E (l + 1) = E l ⊓ Z l) (X0 : X 0 = ⊤)
    (anti : ∀ j < N, X (j + 1) ≤ X j) (bz : ∀ l < n, (z l).IsBounded R) (bx : ∀ j < N, (x j).IsBounded R)
    (sections : ∀ c, ∃ V, (∀ l < n, V ≤ G.tensor.left (Z l) ⊔ G.tensor.right ((z l).step (c - ω))) ∧
      ∑ j ∈ range N, shortfall G ((2 * R) • δ) (X j) (X (j + 1)) ((x j).step (c + ω)) V ≤ e)
    (schwarz : (X N).red ((2 * R) • δ) ≤ (E n).red ((2 * R) • δ)) (lt : val (E n) < 1)
    (degrees : R * (val (E n) - val (X N)) ≤ ω * (1 - val (E n)))
    (contacts : ∑ l ∈ range n, contact ((2 * R) • δ') (E l) (Z l) ≤ ω * (1 - val (E n)) * size δ')
    (error : (⌊2 * R / ω⌋₊ + 1) * e ≤ ω * (1 - val (E n)) * size δ) :
    ∃ Θ ρ, Θ.IsBounded ρ ∧ IsBridge δ' δ (9 * ω) (flagMean E z n) (flagMean X x N) Θ (G.tensor.left (E n)) := by
  have R0 := hω.trans_le hR
  have hΔ : 0 < (2 * R) • δ := smul_depth_pos (by positivity) hδ
  have lz l hl := isLow_translate R0.le (bz l hl)
  have lx j hj := isLow_translate R0.le (bx j hj)
  have below := val_le_of_red_le hΔ schwarz
  have hm := isMean_flagMean (s := {y : RealFiltration G.Sub | y.IsBounded R}) E0
    (fun l hl => (next l hl).trans_le inf_le_left) lt bz
  have hn := isMean_flagMean (s := {y : RealFiltration G.Sub | y.IsBounded R}) X0 anti (below.trans_lt lt) bx
  obtain ⟨Θ, low, largest⟩ := exists_largest (by positivity) Z lz
  refine ⟨_, _, isBounded_translate low.isBounded R, fun W T le => ?_⟩
  obtain ⟨T', eq⟩ := assoc_surjective (G.tensor.left (E n) ⊔ G.tensor.right T)
  have κ0 := sub_nonneg.2 (val_le_one W)
  have k0 := sub_pos.2 lt
  refine ⟨T', ?_, fun w ρ hw => ?_⟩
  · rw [← relVal_eq_zero_iff, ← (assoc G).relVal_sub, relVal_eq_zero_iff, eq, map_sup, assoc_left_left, assoc_right]
    exact sup_le_sup_left (OrderHomClass.mono _ le) _
  simp only [Tensor.val_left, G.dim_eq, mul_one]
  constructor
  · obtain ⟨φ, c, h, pieces, whole⟩ := exists_length le eq hw low hδ'
    have := h.source (smul_nonneg low.nonneg hδ'.le) (low.filtLat_mem hδ'.le).2 next
      (fun l hl => (lz l hl).filtLat_mem hδ'.le)
      fun l hl => filtLat_le_red_sup hδ'.le low (lz l hl) fun c hc => (largest c hc _).1 le_rfl l hl
    rw [sum_sub_distrib, ← mul_sum, whole, sum_eq_flagMean (x := z) lt
      (fun y => size δ' * coweight δ' T (G.tensor.sum y w) - c) fun l hl => pieces _ (bz l hl), hm.sub, hm.const_mul,
      hm.const] at this
    have pos := size_pos hδ'
    have : 0 ≤ (1 - val W) * (ω * (1 - val (E n)) * size δ') := by positivity
    refine le_of_mul_le_mul_left ?_ pos
    linarith [mul_le_mul_of_nonneg_left contacts κ0]
  obtain ⟨φ, c, h, pieces, whole⟩ := exists_length le eq hw low hδ
  have pos := size_pos hδ
  have count := (h.anti (sup_le_sup_left (G.tensor.red_left_le schwarz) _)).trans
    (h.target hΔ.le X0 anti (fun j hj => (lx j hj).filtLat_mem hδ.le) (filtLat δ Θ))
  rw [sum_add_distrib, ← mul_sum, whole, sum_eq_flagMean (x := x) (below.trans_lt lt)
    (fun y => size δ * coweight δ T (G.tensor.sum y w) - c) fun j hj => pieces _ (bx j hj)] at count
  have range' := hn.le_const fun y hy => (pieces y hy).ge.trans
    (h.le_size hΔ.le (G.tensor.o_lat_mem ((isLow_translate R0.le hy).filtLat_mem hδ.le)).1)
  have errors := sum_le_sum (s := range N) fun j hj =>
    relVal_le_shortfall hδ.le low (lx j (mem_range.1 hj)) hω (anti j (mem_range.1 hj))
  have level (i : ℕ) : ∑ j ∈ range N, shortfall G ((2 * R) • δ) (X j) (X (j + 1))
      (((x j).translate (-R)).step (-(i * ω) + 2 * ω)) (Θ.step (-(i * ω))) ≤ e := by
    obtain ⟨V, source, target⟩ := sections (-(i * ω) + ω + R)
    refine le_trans (sum_le_sum fun j _ => ?_) target
    rw [step_translate, show -(i * ω) + 2 * ω - -R = -(i * ω) + ω + R + ω by ring]
    refine shortfall_anti _ _ _ _ ((largest _ (neg_nonpos.2 (by positivity)) V).2 fun l hl => ?_)
    rw [step_translate, show -(i * ω) - -R = -(i * ω) + ω + R - ω by ring]
    exact source l hl
  rw [sum_add_distrib, ← sum_mul, sum_flag X0, sum_comm] at errors
  have twice : 1 - val (X N) ≤ 2 * (1 - val (E n)) := by nlinarith
  replace errors := errors.trans (add_le_add (mul_le_mul_of_nonneg_right twice (by positivity))
    ((sum_le_sum fun i _ => level i).trans (le_trans (by simp) error)))
  rw [hn.sub, hn.const_mul, hn.const] at count range'
  rw [size_smul] at range'
  refine le_of_mul_le_mul_left ?_ pos
  linarith [mul_le_mul_of_nonneg_left errors κ0, mul_le_mul_of_nonneg_left range' (sub_nonneg.2 below),
    mul_le_mul_of_nonneg_left degrees (mul_nonneg κ0 pos.le)]

end FontaineMazurTheory.Local.Principle
