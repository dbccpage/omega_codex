import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.LiouvilleAlongFlag
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.LocalContact
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Height

open Real Set MetricLattice RealFiltration FontaineMazurTheory.Traces
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Bezout

open Bundle Cover Generation

variable {Λ : DepthSpace} {E W B : Bundle Λ} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {t : Tensor E W B} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub}
  {y y' : Gal(F/ℚ) → RealFiltration W.Sub} {C a c d r s u u₀ v : ℝ} {p N : ℕ}

theorem isDivisor_block (ha : 0 ≤ a) (u v : ℝ) : IsDivisor (base (K := Gal(F/ℚ)) (a • Weil.block u v)) :=
  (isDivisor_smul_block ha u v).base

theorem admissible_block (ha : 0 ≤ a) (le : u ≤ v) (room : a * (v - u) < d) :
    Admissible d (base (K := Gal(F/ℚ)) (a • Weil.block u v)) :=
  ⟨_, (isDivisor_smul_block ha u v).integrable, le_rfl, by rwa [Weil.deg_smul, Weil.deg_block le]⟩

theorem deg_low_block (u c : ℝ) : Weil.deg (c • Weil.block (u - 2) (u - 1)) = c := by
  rw [Weil.deg_smul, Weil.deg_block (by linarith)]; ring

theorem deg_low (u c : ℝ) : Cover.deg (low (F := F) u c) = c := by rw [low, deg_base, deg_low_block]

theorem log_mem_of_mem_window {w x : ℝ} (h : p ∈ window w (exp x)) : p.Prime ∧ x ≤ log p ∧ log p < w + x := by
  obtain ⟨prime, ge, lt⟩ := mem_window.1 h
  have pos : (0 : ℝ) < p := mod_cast prime.pos
  exact ⟨prime, (le_log_iff_exp_le pos).2 ge, (log_lt_iff_lt_exp pos).2 (by rwa [exp_add])⟩

theorem apart_places (V : PlaceDepths P (Primes.ramified F) (Primes.law F)) (p : ℕ) : Depth.Apart Finset.univ (V p) :=
  ⟨fun g _ => V.nonneg p g, fun _ _ _ _ => V.disjoint p⟩

theorem IsSmall.room (small : IsSmall r a C N) (u : ℝ) : a * (u + r - u) < 1 / 2 := by
  nlinarith [small.pos, small.le, small.order_le]

namespace IsSetting

variable (h : IsSetting V t S C)
include h

theorem good (large : C < p) : p ∉ Primes.ramified F := fun mem => (h.ramified_le p mem).not_gt large

theorem red_le (hp : p.Prime) (large : C < p) (g : Gal(F/ℚ)) {D D' : Pt Gal(F/ℚ) → ℝ} (hD : IsDivisor D)
    (hD' : IsDivisor D') (adm : Admissible 1 D') (hs : 0 ≤ s)
    (le : ∀ x, 0 < D' x → u ≤ x.u ∧ D' x + s ≤ D ⟨x.u - log p, g⁻¹ * x.sheet⟩) :
    (S D).red (s • (exp u / p) • V p g) ≤ (S D').red (s • (exp u / p) • V p g) := by
  rcases hs.eq_or_lt with rfl | pos
  · simp
  have p₀ : (0 : ℝ) < p := mod_cast hp.pos
  have := h.curve.fermat (p := p) (j := -1) (δ := s * (exp u / p)) (A := {g}) (L := 0) ⟨hp, h.good large⟩ (by simp)
    (by positivity) (measurableSet_singleton g) .zero hD hD' (by rwa [zero_add]) ?_
  · simpa only [zero_add, V.toPlaces_above_singleton, mul_smul] using this
  rintro g rfl x hx
  obtain ⟨ge, le⟩ := le x hx
  have : Pt.frob p g ^ (-1 : ℤ) * x = ⟨x.u - log p, g⁻¹ * x.sheet⟩ := by ext1 <;> simp [neg_add_eq_sub]
  rw [this]
  refine le_trans (add_le_add le_rfl (div_le_of_le_mul₀ (by positivity) hs (mul_le_mul_of_nonneg_left ?_ hs))) le
  rw [show exp u / p = exp (u - log p) by rw [exp_sub, exp_log p₀]]
  exact le_min (exp_le_exp.2 (by linarith [log_natCast_nonneg p])) (exp_le_exp.2 (by linarith))

theorem degGE_low (hc : 0 ≤ c) (le : c ≤ 1) :
    (S (low u c)).DegGE (-(exp u * (1 + Weil.Q (Weil.block (-2) (-1))))) := by
  obtain ⟨fin, ge⟩ := h.curve.degGE_base (D := c • Weil.block (u - 2) (u - 1)) ((Weil.Regular.block ..).smul c)
    (isDivisor_smul_block hc _ _).nonneg (by rwa [deg_low_block])
  refine ⟨fin, le_trans (neg_le_neg ?_) ge⟩
  have shift : Weil.block (u - 2) (u - 1) = _root_.translate u (Weil.block (-2) (-1)) := by
    rw [Weil.translate_block]; ring_nf
  rw [div_one, BaseCurve.exactHeight, deg_low_block, Weil.wt_smul, Weil.wt_block (by linarith), Weil.Q_smul, shift,
    Weil.Q_translate, mul_add]
  have := Weil.Q_nonneg (Weil.block (-2) (-1))
  refine add_le_add ?_ (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc le))
  grw [show exp (u - 1) - exp (u - 2) ≤ exp u by linarith [exp_pos (u - 2), exp_le_exp.2 (show u - 1 ≤ u by linarith)]]
  · nlinarith [mul_nonneg (exp_pos u).le (sq_nonneg (c - 1 / 2)), exp_pos u]
  all_goals linarith

variable [IsSpace W] (small : IsSmall r a C N) (hy' : ∀ κ, y' κ ∈ Icc (const (-a)) (const 0))
include small hy'

theorem red_low_le (hp : p.Prime) (large : C < p) (hs : 0 ≤ s) (gt : u₀ - 2 ≤ u - log p) (le : u + r - log p ≤ u₀ - 1) :
    (t.left (S (low u₀ (s + a)))).red (s • (exp u / p) • P p) ≤
      (sections t S (Ico u (u + r)) y').red (s • (exp u / p) • P p) := by
  have ha := small.order_pos.le
  refine le_trans ?_ (Sub.red_mono (left_le_sections t h.curve.toIsPrecurve ha fun κ => (hy' κ).1) _)
  rw [t.red_left, t.red_left]
  refine t.lat_mono ?_ le_rfl
  rw [← V.sum_eq (h.good large), Finset.smul_sum, Finset.smul_sum]
  refine Sub.red_le_depth_sum (((apart_places V p).smul fun _ _ => by positivity).smul fun _ _ => hs) fun g _ =>
    h.red_le hp large g (isDivisor_block (by positivity) ..) (isDivisor_block ha ..)
      (admissible_block ha (by linarith [small.pos]) (by linarith [small.room u])) hs fun x => ?_
  simp only [low, base, Pi.smul_apply, Weil.block_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  grind

variable (hy : ∀ κ, y κ ∈ Icc (const (-1)) (const 0))
include hy

theorem le_contact (hp : p.Prime) (large : C < p) (above : u₀ + 1 ≤ u) (ge : u₀ ≤ u - log p)
    (le : u + r - log p ≤ u₀ + 1 / 4) (inner : ∀ g, 0 < Primes.law F p g → ∀ κ, a * c ≤ ⟪y (g⁻¹ * κ), y' κ⟫) :
    log p / p * (exp u * (r * a * (c - a))) ≤
      contact ((exp u / p) • P p) (sections t S (Ico u₀ (u₀ + 1 / 4)) y) (sections t S (Ico u (u + r)) y') := by
  have curve := h.curve.toIsPrecurve
  have := curve.isSpace
  have room := small.room u
  obtain ⟨pos, short, ha, -⟩ := small
  have p₀ : (0 : ℝ) < p := mod_cast hp.pos
  have ur : u ≤ u + r := by linarith
  have hδ : 0 ≤ (exp u / p) • P p := smul_nonneg (by positivity) (P.nonneg p)
  set U := sections t S (Ico u₀ (u₀ + 1 / 4)) y
  have span : r * -𝔼 κ, (y' κ).mean ≤ relVal U (sections t S (Ico u (u + r)) y') := by
    refine le_trans ?_ (relVal_mono (left_le_sections t curve zero_le_one fun κ => (hy κ).1) le_rfl)
    have div := isDivisor_block (F := F) zero_le_one u₀ (u₀ + 1 / 4)
    have := val_left_inf_sections t curve ha.le ur hy' div (admissible_block zero_le_one (by linarith) (by linarith))
      fun x hx => by simp only [base, Pi.smul_apply, Weil.block_apply, smul_eq_mul]; grind
    rw [relVal, t.val_left, IsSpace.dim_eq]
    linarith [curve.le_val div]
  have sheet (κ) : lengthMod ((exp u / p) • P p) U (condition t S (cell (Ico u (u + r)) κ) (y' κ)) ≤
      size ((exp u / p) • P p) * (r / Fintype.card Gal(F/ℚ) * (-(y' κ).mean - a * (c - a))) := by
    have apart := (apart_places V p).smul (f := fun _ => exp u / p) fun _ _ => by positivity
    rw [← V.sum_eq (h.good large), Finset.smul_sum, lengthMod_sum apart, size_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun g hg => ?_
    have adm : Admissible 1 (a • cell (Ico u (u + r)) κ) := admissible_cell ha.le ur (by linarith) κ
    refine (lengthMod_obeying_le_inner t (isRuler_orders curve (cell_isDivisor ..) ha.le adm)
      (by simp [curve.map_zero]) ha (hy' κ) (D := fun s => S (s • cell (Ico u₀ (u₀ + 1 / 4)) (g⁻¹ * κ)))
      (apart.1 g hg) (hy (g⁻¹ * κ)) (fun s hs => (sections_le t _).trans (condition_le t curve (cell_isDivisor ..) hs))
      fun s hs => h.red_le hp large g ((cell_isDivisor ..).smul (by positivity)) ((cell_isDivisor ..).smul ha.le) adm hs
        fun x hx => ?_).trans ?_
    · have mem : x.u ∈ Ico u (u + r) := by by_contra out; simp [cell_of_notMem out] at hx
      have eq : x.sheet = κ := by by_contra out; simp [cell_of_ne out] at hx
      rw [Pi.smul_apply, Pi.smul_apply, cell_of_mem mem eq, cell_of_mem (by grind) (by rw [eq])]
      exact ⟨mem.1, by simp⟩
    rcases (Primes.law_nonneg F p g).eq_or_lt with zero | positive
    · simp [V.size_eq hp (h.good large), ← zero]
    rw [cell_deg ur, div_one, add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (size_nonneg (apart.1 g hg))
    nlinarith [inner g positive κ, (mean_mem_of_mem (hy' κ)).1]
  have total := lengthMod_sections_le t (S := S) (δ := (exp u / p) • P p) (I := Ico u (u + r)) (y := y') U
  rw [(h.apart p hp large).sheetContact_eq_zero ha.le hy' pos (by linarith) (by linarith) (by positivity) hδ le_rfl]
    at total
  grw [Finset.sum_le_sum fun κ _ => sheet κ] at total
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Fintype.card_mul_expect, Finset.expect_sub_distrib, Fintype.expect_const,
    Finset.expect_neg_distrib, ← mul_assoc (r / _), div_mul_cancel₀ _ (by positivity)] at total
  have := mul_le_mul_of_nonneg_left span (size_nonneg hδ)
  rw [contact]
  rw [size_smul, P.size_eq hp] at this total ⊢
  linear_combination this + total

theorem sum_relVal_le (far : IsLargeFrequencyRatio r a C N (u - u₀)) (hc : c ≤ 1)
    (heightU : (sections t S (Ico u₀ (u₀ + 1 / 4)) y).DegGE (-(exp u₀ * (exp (1 / 4) * (1 + C)))))
    (heightV : (sections t S (Ico u (u + r)) y').DegGE (-(exp u * (r * a * (1 / 2 + 4 * r)))))
    (inner : ∀ p : ℕ, p.Prime → C < p → log p ∈ Icc (u - u₀ - 1 / 4) (u - u₀) → ∀ g, 0 < Primes.law F p g →
      ∀ κ, a * c ≤ ⟪y (g⁻¹ * κ), y' κ⟫) :
    a * ∑ k ∈ Finset.range N, relVal (t.left (S (low u₀ (k * a))) ⊓ sections t S (Ico u₀ (u₀ + 1 / 4)) y)
      (sections t S (Ico u (u + r)) y') ≤ r * a * (1 / 2 - c / 4 + 12 * r) := by
  have curve := h.curve.toIsPrecurve
  have := curve.isNeutral
  have : B.IsNeutral := t.isNeutral
  have ⟨pos, short, ha, ar, hN, _, _⟩ := small
  obtain ⟨above, lt, marks, levels, height⟩ := far
  set s₀ := window (1 / 4 - r) (exp (u - u₀ + (r - 1 / 4)))
  set s₁ := window (1 - r) (exp (u - u₀ + (r + 1)))
  have large {p : ℕ} (hp : p.Prime) (ge : u - u₀ - 1 / 4 ≤ log p) : C < p :=
    lt.trans_le ((le_log_iff_exp_le (mod_cast hp.pos)).1 ge)
  have apart (s : Finset ℕ) := (P.apart s).smul (f := fun p : ℕ => exp u / p) fun _ _ => by positivity
  have disjoint : Disjoint s₀ s₁ := Finset.disjoint_left.2 fun p h₀ h₁ => by
    linarith [(log_mem_of_mem_window h₀).2.2, (log_mem_of_mem_window h₁).2.1]
  have chain := contact_add_sum_le (V := sections t S (Ico u (u + r)) y') (N := N)
    (U := fun k => t.left (S (low u₀ (k * a))) ⊓ sections t S (Ico u₀ (u₀ + 1 / 4)) y)
    (H := exp u₀ * (exp (1 / 4) * (1 + C) + (1 + Weil.Q (Weil.block (-2) (-1))))) ?anti ?last ?height heightV.1
    (apart s₀).sum_nonneg (smul_nonneg ha.le (apart s₁).sum_nonneg) ?apart ?red
  case anti =>
    refine fun i j le => inf_le_inf_right _ (OrderHomClass.mono t.left (curve.anti (isDivisor_block (by positivity) ..)
      (isDivisor_block (by positivity) ..) fun x => ?_))
    exact mul_le_mul_of_nonneg_right (by gcongr) (Weil.block_nonneg _ _ _)
  case last =>
    have div := isDivisor_smul_block zero_le_one (u₀ - 2) (u₀ - 1)
    simp only [hN, low, curve.base_eq_bot div.integrable div.nonneg (deg_low_block ..).ge, map_bot, bot_inf_eq, bot_le]
  case height =>
    intro k hk
    obtain ⟨fin, ge⟩ := h.degGE_low (u := u₀) (c := k * a) (by positivity) (by rw [← hN]; gcongr)
    have left := t.finDeg_left fin
    have := liouville left heightU.1 le_rfl
    rw [contact_zero, t.deg_left fin, IsSpace.dim_eq] at this
    exact ⟨left.inf heightU.1, by linarith [heightU.2, IsNeutral.deg_nonpos (left.sup heightU.1)]⟩
  case apart =>
    intro k
    simpa only [one_smul, mul_smul] using Depth.smul_inf_smul_eq_zero (b := k * a)
      ((apart (s₀ ∪ s₁)).sum_inf_sum_eq_zero Finset.subset_union_left Finset.subset_union_right disjoint) zero_le_one
      (by positivity)
  case red =>
    intro k
    rw [← mul_smul, Finset.smul_sum]
    refine Sub.red_le_depth_sum ((apart s₁).smul fun _ _ => by positivity) fun p hp => (Sub.red_mono inf_le_left _).trans ?_
    obtain ⟨prime, ge, lt⟩ := log_mem_of_mem_window hp
    rw [Nat.cast_succ, add_one_mul]
    exact h.red_low_le small hy' prime (large prime (by linarith)) (by positivity) (by linarith) (by linarith)
  have first : t.left (S (low u₀ ((0 : ℕ) * a))) = ⊤ := by simp [low, curve.map_zero]
  have contacts : weight s₀ * (exp u * (r * a * (c - a))) ≤ contact (∑ p ∈ s₀, (exp u / p) • P p)
      (sections t S (Ico u₀ (u₀ + 1 / 4)) y) (sections t S (Ico u (u + r)) y') := by
    rw [contact_sum (apart s₀), weight, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨prime, ge, lt⟩ := log_mem_of_mem_window hp
    have := large prime (by linarith)
    exact h.le_contact small hy' hy prime this (by linarith) (by linarith) (by linarith)
      (inner p prime this ⟨by linarith, by linarith⟩)
  have rank (X : B.Sub) : relVal X (sections t S (Ico u (u + r)) y') ≤ r * a := by
    have := val_sections t curve ha.le (show u ≤ u + r by linarith) hy' (by linarith [small.room u])
    have top : val (⊤ : B.Sub) = 1 := t.dim_eq.trans (by rw [curve.dim_eq, IsSpace.dim_eq, one_mul])
    grw [relVal_mono (le_top : X ≤ ⊤) le_rfl, relVal_of_ge le_top]
    linear_combination top - this + r * (expect_mean_mem hy').1
  have depth : size (∑ p ∈ s₁, (exp u / p) • P p) = exp u * weight s₁ := by
    rw [P.size_sum_smul fun p hp => (mem_window.1 hp).1, weight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [first, top_inf_eq, size_smul, depth] at chain
  have total := Finset.sum_le_card_nsmul (Finset.range N) _ _ fun (k : ℕ) _ =>
    rank (t.left (S (low u₀ (k * a))) ⊓ sections t S (Ico u₀ (u₀ + 1 / 4)) y)
  rw [Finset.card_range, nsmul_eq_mul, mul_left_comm, hN] at total
  have w₁ : 0 ≤ weight s₁ := by linarith [levels.1]
  have w₁' : 0 ≤ 1 - weight s₁ := by linarith [levels.2]
  have w₀ : c / 4 - 3 * r ≤ weight s₀ * (c - a) := by
    linarith [mul_nonneg (sub_nonneg.2 marks.2) (sub_nonneg.2 hc), mul_le_mul_of_nonneg_left marks.2 ha.le, marks.1]
  rw [exp_sub, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at height
  refine le_of_mul_le_mul_left ?_ (exp_pos u)
  linear_combination chain + contacts + heightV.2 + height + exp u * (r * a) * w₀ +
    2 * a * exp u * weight s₁ * rank (sections t S (Ico u₀ (u₀ + 1 / 4)) y) + exp u * a * (1 - weight s₁) * total +
    exp u * a * r * levels.1 + 2 * exp u * r * a ^ 2 * levels.2 + 2 * exp u * r * a * ar

end IsSetting

end FontaineMazurTheory.DeRham.Bezout
