import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Grid
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.MeanPairing
import Gln.Reciprocity.FontaineMazur.Fibres.GridApproximation
import Gln.Reciprocity.FontaineMazur.Fibres.BarycentreNorm

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

variable {θ ε : ℝ} {I : Finset ℕ} {n : ℕ}

theorem onGrid_congr {α : Type*} [Zero α] {m m' : ℕ → α} (h : ∀ i ∈ I, m i = m' i) :
    onGrid θ I m = onGrid θ I m' := funext fun _ => ite_congr rfl (fun mem => h _ mem.2) fun _ => rfl

theorem mem_cells_iff (pos : 0 < θ) (i k : ℕ) (u : ℝ) :
    u ∈ Set.Ioc (-(i * θ) - k * θ) (-(i * θ)) ↔ u ≤ 0 ∧ ⌊-u / θ⌋₊ ∈ Ico i (i + k) := by
  by_cases hu : u ≤ 0
  · have := div_nonneg (neg_nonneg.2 hu) pos.le
    rw [mem_Ico, Nat.le_floor_iff this, Nat.floor_lt this, le_div_iff₀ pos, div_lt_iff₀ pos, Nat.cast_add]
    exact ⟨fun ⟨_, _⟩ => ⟨hu, by linarith, by linarith⟩, fun ⟨_, _, _⟩ => ⟨by linarith, by linarith⟩⟩
  · exact iff_of_false (fun h => hu (h.2.trans (neg_nonpos.2 (by positivity)))) fun h => hu h.1

variable {Λ : DepthSpace} {K : Type} {S W : Bundle Λ} [W.IsNeutral] {b M γ Γ : ℝ} {z : Marking K W}
  {m : ℕ → K → RealFiltration W.Sub} {w : K → RealFiltration W.Sub} {C C₁ : ℕ}

theorem hasSize_onGrid (hb : 0 ≤ b) (pos : 0 < θ) (sub : I ⊆ range n) (card : n + 1 ≤ M) (length : n * θ ≤ log M)
    (bounded : ∀ i κ, (m i κ).IsBounded M) (ht : ∀ i κ, HtLE (m i κ) (b * M)) : HasSize b M (onGrid θ I m) := by
  have M0 : 0 ≤ M := le_trans (by positivity) card
  refine ⟨fun u hu => onGrid_eq_zero pos sub m u fun h => hu ⟨by linarith [h.1], h.2⟩,
    forall_onGrid (IsBounded · M) (isInterleaved_self 0 M0) bounded,
    forall_onGrid (HtLE · (b * M)) (htLE_zero.mono (by positivity)) ht,
    (range (n + 1)).image fun i : ℕ => -(i * θ), le_trans (mod_cast card_image_le.trans (card_range _).le) card,
    fun u v le out => ?_⟩
  have same (i : ℕ) (hi : i ≤ n) : i * θ ≤ -u ↔ i * θ ≤ -v :=
    ⟨fun h => le_of_not_ge fun h' => out _ (mem_image_of_mem _ (mem_range_succ_iff.2 hi)) ⟨by linarith, by linarith⟩,
      fun h => by linarith⟩
  have key {u v : ℝ} (same : ∀ i ≤ n, i * θ ≤ -u ↔ i * θ ≤ -v) (h : u ≤ 0 ∧ ⌊-u / θ⌋₊ ∈ I) :
      onGrid θ I m u = onGrid θ I m v := by
    have hv : v ≤ 0 := by simpa [h.1] using same 0 n.zero_le
    have lt := mem_range.1 (sub h.2)
    have cell := (floor_eq_iff_mem_cell pos h.1).1 rfl
    have next := same (_ + 1) lt
    push_cast at next
    rw [same _ lt.le, ← not_le, next, not_le, ← floor_eq_iff_mem_cell pos hv] at cell
    simp only [onGrid, cell, hv, h.1]
  by_cases hu : u ≤ 0 ∧ ⌊-u / θ⌋₊ ∈ I
  · exact key same hu
  by_cases hv : v ≤ 0 ∧ ⌊-v / θ⌋₊ ∈ I
  · exact (key (fun i hi => (same i hi).symm) hv).symm
  · exact (if_neg hu).trans (if_neg hv).symm

variable [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}

theorem HasFibres.exists_energy (fib : HasFibres V W C₁ γ) (dim : W.dim = 1) (hγ : 1 ≤ γ) (hb : 0 < b) {q : ℝ}
    (hq : 5 ≤ q) (le : γ ≤ q) (h : HasSize b (q ^ 6) z) :
    ∃ v, ∀ x, q ^ (32 * C₁) ≤ exp x → |𝔼 κ, energy (eta V b z x κ) - v| ≤ q⁻¹ ^ 3 := by
  have q1 : 1 ≤ q := by linarith
  obtain ⟨v, hv⟩ := fib.exists_norm_translate_sq dim hγ hb (le.trans (le_self_pow₀ q1 (by norm_num))) h 1
  refine ⟨v / 2, fun x hx => ?_⟩
  simp only [energy, ← expect_div]
  rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (hv (q ^ 16) (pow_le_pow_right₀ q1 (by norm_num)) x (le_of_eq_of_le (by ring) hx)).trans ?_
  calc _ ≤ 2 * (q * q ^ 12) / q ^ 16 := by
        gcongr 2 * ?_ / _; rw [abs_one]; nlinarith [one_le_pow₀ (n := 12) q1]
    _ = _ := by field_simp

theorem HasSize.abs_meanPairing_sub_gain_le (h : HasSize b M z) (dim : W.dim = 1) (hb : 0 < b) (hM : 1 ≤ M)
    (bounded : ∀ κ, (w κ).IsBounded M) {p : ℕ} (hp : p.Prime) (good : p ∉ bad) {u y r : ℝ} (near : |u - y| ≤ r)
    (hr : r ≤ 1) {η : K → RealFiltration W.Sub} (close : ∀ κ, dist (eta V b z (y + log p) κ) (η κ) ≤ 60 * M ^ 2 * r) :
    |meanPairing V p (b * exp u) η w - gain V b z w y p| ≤ 76 * M ^ 3 * r := by
  have hw (κ) := norm_le_of_isBounded dim (bounded κ) h.nonneg
  have hη := h.norm_eta_le V dim hb hM (y + log p)
  have h₁ := abs_meanPairing_sub_le V hp good (mul_pos hb (exp_pos u)) hw hη
    (fun κ => (dist_comm _ _).trans_le (close κ)) fun _ => (dist_self _).le
  have h₂ := abs_meanPairing_depth_sub_le V hp good (mul_pos hb (exp_pos y)) hw hη (exp_pos (u - y))
  rw [mul_left_comm, ← exp_add, sub_add_cancel] at h₂
  have h₃ : |exp (u - y) - 1| * M ^ 3 ≤ 2 * r * M ^ 3 := by
    gcongr ?_ * _; linarith [abs_exp_sub_one_le (near.trans hr)]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

structure BlockParameters (C₁ C : ℕ) (M γ : ℝ) (q : ℕ) (Γ x₁ : ℝ) : Prop where
  size_le : 10 * M ≤ q
  small : C * (q : ℝ)⁻¹ ≤ 1 / 100
  le_conductor : C * (γ - log ((q : ℝ)⁻¹ ^ 5)) ≤ Γ
  log_le : log M + 3 ≤ Γ
  conductor_le : Γ ≤ q
  spread : Spread (((q : ℝ)⁻¹ ^ 5) ^ 2) x₁
  far : (q : ℝ) ^ (32 * C₁ + 46) ≤ exp x₁

theorem BlockParameters.exists_block {q : ℕ} {x₁ y : ℝ} (par : BlockParameters C₁ C M γ q Γ x₁) (hC : 1 ≤ C)
    (fib : HasFibres V W C₁ γ) (win : HasWindows V S C γ) (dimS : S.dim = 1) (dim : W.dim = 1) (hγ : 1 ≤ γ)
    (γM : γ ≤ M) (good : ∀ p ∈ bad, log p < x₁) (hb : 0 < b) (h : HasSize b M z) (bounded : ∀ κ, (w κ).IsBounded M)
    (ht : ∀ κ, HtLE (w κ) (b * M)) (hy : y ∈ Set.Icc (-log M) 0) :
    ∃ (b' y' v v' c : ℝ) (z₁ z₂ : Marking K W) (w' : K → RealFiltration W.Sub), y ≤ y' ∧
      Block V S C γ b' (q : ℝ)⁻¹ Γ (x₁ + 1) y' v v' z₁ z₂ w' fun p => (gain V b z w y p + c) / (2 * M * Γ) ^ 2 := by
  obtain ⟨Mq, small, cond, log_le, Γq, spread, far⟩ := par
  have hM := hγ.trans γM
  have l := log_nonneg hM
  have hΓ : 3 ≤ Γ := by linarith
  have q1 : (1 : ℝ) ≤ q := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, (q : ℝ)⁻¹ = ε := ⟨_, rfl⟩
  rw [hε] at small cond spread ⊢
  have ε0 : 0 < ε := by rw [← hε]; positivity
  have qε : q * ε = 1 := by rw [← hε]; field_simp
  have ε100 : ε ≤ 1 / 100 := (le_mul_of_one_le_left ε0.le (mod_cast hC)).trans small
  have εpow {i j : ℕ} (le : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one ε0.le (by linarith) le
  have ε2 : ε ^ 2 ≤ ε := by simpa using εpow one_le_two
  have ε5 : ε ^ 5 ≤ ε ^ 2 := εpow (by norm_num)
  have θ0 : 0 < ε ^ 5 := by positivity
  have Γε : Γ * ε ≤ 1 := by rw [← qε]; gcongr
  have far' {k : ℕ} (hk : k ≤ 32 * C₁ + 46) {x : ℝ} (hx : x₁ + 1 ≤ x) : (q : ℝ) ^ k ≤ exp x :=
    (pow_le_pow_right₀ q1 hk).trans (far.trans (exp_le_exp.2 (by linarith)))
  have x₁0 : 0 ≤ x₁ := one_le_exp_iff.1 ((one_le_pow₀ q1).trans far)
  have good' (p) (hp : p ∈ bad) : log p < x₁ + 1 := (good p hp).trans (lt_add_one _)
  have spread' := spread.mono le_rfl (lt_add_one x₁).le
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = 2 * M * Γ := ⟨⟨_, by positivity⟩, rfl⟩
  have d0 : (0 : ℝ) < d := by rw [hd]; positivity
  have bd := mul_pos hb d0
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, log M + 1 < n * ε ^ 5 ∧ n * ε ^ 5 ≤ log M + 2 := by
    have := (floor_eq_iff_mem_cell (u := -(log M + 1)) θ0 (by linarith)).1 rfl
    exact ⟨⌊- -(log M + 1) / ε ^ 5⌋₊ + 1, by push_cast; constructor <;> linarith⟩
  obtain ⟨i₀, hi, hi'⟩ : ∃ i : ℕ, i * ε ^ 5 ≤ -y ∧ -y < (i + 1) * ε ^ 5 := ⟨_, (floor_eq_iff_mem_cell θ0 hy.2).1 rfl⟩
  have i0 : 0 ≤ i₀ * ε ^ 5 := by positivity
  have length : (q ^ 3 : ℕ) * ε ^ 5 = ε ^ 2 := by rw [← hε]; push_cast; field_simp
  have block := mem_cells_iff θ0 i₀ (q ^ 3)
  rw [length] at block
  have subB : Ico i₀ (i₀ + q ^ 3) ⊆ range n := fun i mem => mem_range.2 <| (mem_Ico.1 mem).2.trans_le <|
    Nat.cast_le.1 (le_of_mul_le_mul_right (by rw [Nat.cast_add]; linarith [hy.1]) θ0)
  have cardB : #(Ico i₀ (i₀ + q ^ 3)) = q ^ 3 := by simp
  generalize Ico i₀ (i₀ + q ^ 3) = B at block subB cardB
  have centre (i : ℕ) := block (cellCentre (ε ^ 5) i)
  simp only [cellCentre_nonpos θ0, floor_cellCentre θ0, true_and] at centre
  have sub : range n \ B ⊆ range n := sdiff_subset
  have sub' := union_subset sub subB
  obtain ⟨m, hm⟩ : ∃ m : ℕ → K → RealFiltration W.Sub,
    ∀ i, m i = fun κ => d⁻¹ • (if i ∈ B then w κ else z (cellCentre (ε ^ 5) i) κ).translate (-M) := ⟨_, fun _ => rfl⟩
  have marks (i κ) : m i κ ≤ const 0 ∧ const (-Γ⁻¹) ≤ m i κ ∧ HtLE (m i κ) (b * d) := by
    rw [hm]
    refine normalised_small hb hM (by linarith) hd ?_ ?_ <;> split_ifs
    exacts [bounded κ, h.isBounded _ κ, ht κ, h.htLE _ κ]
  have one (i κ) : (m i κ).IsBounded 1 := IsInterleaved.mono
    ⟨(marks i κ).2.1, (marks i κ).1.trans (translate_le_translate le_rfl (by positivity))⟩
    (inv_le_one_of_one_le₀ (by linarith))
  have size {I} (sub : I ⊆ range n) : HasSize (b * d) ((q : ℝ) ^ 6) (onGrid (ε ^ 5) I m) := by
    refine hasSize_onGrid bd.le θ0 sub (le_of_mul_le_mul_right ?_ θ0) ?_ (fun i κ => (one i κ).mono (one_le_pow₀ q1))
      fun i κ => (marks i κ).2.2.mono (le_mul_of_one_le_right bd.le (one_le_pow₀ q1))
    · have : (q : ℝ) ^ 6 * ε ^ 5 = q := by rw [← hε]; field_simp
      linarith
    · have h₁ : log M ≤ log q := log_le_log (by linarith) (by linarith)
      have h₂ : 1 ≤ log q := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_d9])
      rw [log_pow]; push_cast; linarith
  have setup {I} (sub : I ⊆ range n) (J : Jets V S (b * d) (ε ^ 5) Γ 1) (cells : ∀ u ∈ J.cells, x₁ + 1 ≤ u) :
      Setup J (onGrid (ε ^ 5) I m) (I.image (cellCentre (ε ^ 5))) (x₁ + 1) := by
    refine setup_onGrid V J dimS dim bd θ0 (by linarith) ?_ zero_le_one spread' good'
      (le_trans ?_ (far' (k := 46) (by omega) le_rfl)) sub (by linarith) (fun i κ => (marks i κ).1)
      (fun i κ => (marks i κ).2.1) (fun i κ => (marks i κ).2.2) fun i _ v hv => ?_
    · nlinarith only [Γε, ε5, ε100, ε0, hΓ]
    · calc _ ≤ q / (ε ^ 5) ^ 9 := by gcongr; linarith
        _ = _ := by rw [← hε]; field_simp
    · linarith [le_abs_self (v - cellCentre (ε ^ 5) i), cellCentre_nonpos θ0 i, cells v hv]
  obtain ⟨v, hv⟩ := fib.exists_energy dim hγ bd (by linarith) (by linarith) (size sub)
  obtain ⟨v', hv'⟩ := fib.exists_energy dim hγ bd (by linarith) (by linarith) (size sub')
  rw [hε] at hv hv'
  refine ⟨b * d, -(i₀ * ε ^ 5), v, v', (d - ε ^ 5 * (#(range n \ B) * M)) * (𝔼 κ, (w κ).mean) -
      M * d * (gridMean (ε ^ 5) ((range n \ B).image (cellCentre (ε ^ 5))) (onGrid (ε ^ 5) (range n \ B) m) + 1),
    onGrid (ε ^ 5) (range n \ B) m, onGrid (ε ^ 5) (range n \ B ∪ B) m, fun κ => d⁻¹ • (w κ).translate (-M),
    by linarith, ?_⟩
  refine {
    windows := win, one_le := hC, scale_pos := bd, pos := ε0, exists_nat := ⟨q, qε⟩, small, le_conductor := cond
    conductor_le := Γε, nonpos := neg_nonpos.2 i0, good := good'
    eq_zero := fun u hu => by simp [onGrid, (block u).1 hu]
    eq_mark := fun u hu => by simp [onGrid, (block u).1 hu, hm]
    eq_original := fun u hu => by simp only [onGrid, mem_union, and_or_left, ← block, hu, or_false]
    setup := ⟨_, _, forall_mem_image.2 fun i mem => mt (centre i).1 (mem_sdiff.1 mem).2,
      forall_mem_image.2 fun i => (centre i).2,
      by rw [card_image_of_injective _ (cellCentre_injective θ0), cardB, mul_comm, length],
      fun J cells => ⟨setup sub J cells, by rw [← image_union]; exact setup sub' J cells⟩⟩
    abs_mean_energy_sub_le := fun x hx => hv x (far' (by omega) hx)
    energy_new := fun x hx => hv' x (far' (by omega) hx)
    primes := fun a ha c hc => ?_
    gain := fun x hx p hp ⟨lo, up⟩ => ?_ }
  · have h₁ := spread'.sum_le (s := primesIn a c) ha hc fun p hp => (mem_primesIn.1 hp).imp_right (.imp_right le_of_lt)
    have h₂ := spread'.le_sum (s := primesIn a c) ha hc fun p hp lo up => mem_primesIn.2 ⟨hp, lo.le, up⟩
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, εpow (i := 3) (j := 10) (by norm_num)]
  have hgood : p ∉ bad := fun mem => by linarith only [good p mem, hx, up, i0]
  have near : |x - log p - y| ≤ ε ^ 2 := abs_le.2 ⟨by linarith only [lo, hi], by linarith only [up, hi', ε5]⟩
  have r1 : ε ^ 2 ≤ 1 := by linarith only [ε2, ε100]
  have hx' : x₁ ≤ x := by linarith only [hx]
  have close := h.dist_eta_affine_le V dim hb hM (d := d) d0 spread good θ0 ε5 r1 sub (by linarith only [hn]) hn'
    (y := -(i₀ * ε ^ 5)) (fun i lt apart => mem_sdiff.2 ⟨mem_range.2 lt, fun mem => by
      obtain ⟨h₁, h₂⟩ := (centre i).2 mem
      rw [abs_of_nonpos (sub_nonpos.2 h₂)] at apart
      linarith only [h₁, h₂, apart]⟩)
    (x := y + log p) (by linarith only [le_of_abs_le near, hx, r1]) hx' (by rwa [sub_add_eq_sub_sub_swap])
  rw [onGrid_congr (m' := m) fun i mem => by simp only [hm, (mem_sdiff.1 mem).2, if_false]] at close
  have h₁ := abs_le.1 (h.abs_meanPairing_sub_gain_le dim hb hM bounded hp hgood near r1 close)
  have h₂ := abs_le.1 (abs_mean_eta_onGrid_sub_le V dim bd spread good θ0 sub hx' one)
  have h₃ := sq_mul_meanPairing_normalised V hp hgood (mul_pos hb (exp_pos (x - log p))) dim (d := d) d0
    (ε ^ 5 * (#(range n \ B) * M)) M (eta V (b * d) (onGrid (ε ^ 5) (range n \ B) m) x) w
  have depth : b * d * exp x / p = d * (b * exp (x - log p)) := by rw [exp_sub, exp_log (mod_cast hp.pos)]; ring
  have e₁ : 76 * M ^ 3 * ε ^ 2 ≤ d ^ 2 * ε / 2 :=
    calc _ = 19 / 90 * (2 * M * 3) ^ 2 * ε * (10 * M * ε) := by ring
      _ ≤ 1 / 2 * (2 * M * Γ) ^ 2 * ε * (q * ε) := by gcongr ?_ * (2 * M * ?_) ^ 2 * ε * (?_ * ε); norm_num
      _ = _ := by rw [hd, qε]; ring
  have e₂ : M * d * (n * ε ^ 5 * ε ^ 5) ≤ d ^ 2 * ε / 2 :=
    calc _ ≤ M * d * (Γ * ε) := by gcongr _ * (?_ * ?_) <;> linarith only [hn', log_le, ε5, ε2]
      _ = _ := by rw [hd]; ring
  have Md : 0 ≤ M * d := by positivity
  rw [← hd, depth, sub_div' (by positivity), abs_div, abs_sq, div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith only [h₁, h₃, e₁, e₂, mul_le_mul_of_nonneg_left h₂.1 Md, mul_le_mul_of_nonneg_left h₂.2 Md]

end FontaineMazurTheory.Fibres
