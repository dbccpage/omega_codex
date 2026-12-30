import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.ClosurePieces
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Span

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Sample

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {A T' β T : ℝ → G.Sub} {t σ r η ε : ℝ} {m : ℕ}

variable (G) in
structure Lines (m : ℕ) where
  line : ℕ → G.Sub
  pos : 0 < m
  degGE : ∀ j, (line j).DegGE 0
  generic : ∀ s : Finset ℕ, val (s.sup line) = min 1 ((m : ℝ)⁻¹ * s.card)

variable (G) in
theorem exists_lines (hε : 0 < ε) : ∃ m : ℕ, (m : ℝ)⁻¹ ≤ ε ∧ Nonempty (Lines G m) := by
  obtain ⟨m, pos, le⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε)).exists
  obtain ⟨C, deg, generic⟩ := G.exists_lines pos
  exact ⟨m, le, ⟨C, pos, deg, generic⟩⟩

namespace Lines

variable (C : Lines G m)

include C in
theorem inv_mul_self : (m : ℝ)⁻¹ * m = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.2 C.pos.ne')

include C in
theorem exists_count {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ (m : ℝ)⁻¹ * k ∧ (m : ℝ)⁻¹ * k ≤ a + (m : ℝ)⁻¹ := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 C.pos
  refine ⟨⌈m * a⌉₊, (le_inv_mul_iff₀ pos).2 (Nat.le_ceil _), (inv_mul_le_iff₀ pos).2 ?_⟩
  linarith [Nat.ceil_lt_add_one (mul_nonneg pos.le ha), C.inv_mul_self]

theorem val_line (j : ℕ) : val (C.line j) = (m : ℝ)⁻¹ := by simpa [Nat.cast_inv_le_one] using C.generic {j}

theorem exists_isCompl (j : ℕ) : ∃ v, IsCompl (C.line j) v := by
  have card : ((Finset.Ioo j (j + m)).card : ℝ) = m - 1 := by simp [Nat.cast_pred C.pos]
  have rest := (C.generic (Finset.Ioo j (j + m))).trans_le (min_le_right ..)
  have all := C.generic (insert j (Finset.Ioo j (j + m)))
  rw [Finset.sup_insert, Finset.card_insert_of_notMem (by simp), Nat.cast_succ, card, sub_add_cancel, C.inv_mul_self,
    min_self] at all
  rw [card] at rest
  refine ⟨_, .of_eq (CompleteMetricLattice.eq_bot_of_val_nonpos ?_) (eq_of_le_of_val_le le_top ((val_le_one _).trans all.ge))⟩
  linarith [val_sup_add_val_inf (C.line j) ((Finset.Ioo j (j + m)).sup C.line), C.val_line j, C.inv_mul_self]

def term (S : G.Sub) (j : ℕ) : G.Sub := (G.copy (some j)).sub S ⊓ (G.copy (none : Option ℕ)).sub (C.line j)

def spread (s : Finset ℕ) (S : G.Sub) : G.Sub := s.sup (C.term S)

theorem term_eq (S : G.Sub) (j : ℕ) :
    C.term S j = (G.copy₂ (Option.some_ne_none j)).sub (G.tensor.left S ⊓ G.tensor.right (C.line j)) := by
  rw [InfHomClass.map_inf, G.copy₂_left, G.copy₂_right, term]

theorem spread_bot (s : Finset ℕ) : C.spread s ⊥ = ⊥ := by simp [spread, term]

theorem val_spread_le (s : Finset ℕ) (S : G.Sub) : val (C.spread s S) ≤ (m : ℝ)⁻¹ * s.card * val S := by
  refine (Overlap.val_le ..).trans (le_of_eq ?_)
  simp only [term_eq, Embedding.val_sub, Tensor.val_inf, val_line, Finset.sum_const, nsmul_eq_mul]
  ring

theorem le_val_sup (S : ℕ → G.Sub) {s : Finset ℕ} (hε : 0 < ε) (small : (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * s.card) ≤ ε ^ 2) :
    min 1 ((m : ℝ)⁻¹ * ∑ j ∈ s, val (S j)) - ε ≤ val (s.sup fun j => C.term (S j) j) := by
  refine Overlap.le_val_of_spanMod fun δ hδ => ?_
  have := G.le_spanMod (fun j : ℕ => {some j}) (R := fun j => (G.copy (some j)).sub (S j))
    (C := (G.copy (none : Option ℕ)).sub ∘ C.line) (w := (m : ℝ)⁻¹) (fun j => G.on_copy_self _)
    (fun i j h => G.on_copy (by simpa) _) (fun i j => G.on_copy (by simp) _) (fun i => Embedding.degGE_sub _ (C.degGE i))
    (fun u => by rw [← map_finset_sup, Embedding.val_sub, C.generic]) s hδ hε (le_trans (by
      rw [sq, mul_assoc]
      gcongr
      simpa using Finset.sum_le_sum (s := s) fun j _ => val_le_one (S j)) small)
  simpa only [Embedding.val_sub, term, Function.comp_apply] using this

theorem le_val_spread (S : G.Sub) {s : Finset ℕ} (hε : 0 < ε) (small : (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * s.card) ≤ ε ^ 2) :
    min 1 ((m : ℝ)⁻¹ * s.card * val S) - ε ≤ val (C.spread s S) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc, spread] using C.le_val_sup (fun _ => S) hε small

theorem exists_compl {a : ℝ} (ha : a ∈ Icc 0 1) (hε : 0 < ε) (small : 3 * (m : ℝ)⁻¹ ≤ ε ^ 2) :
    ∃ Z : G.Sub, val Z ≤ 1 - a + (m : ℝ)⁻¹ ∧ ∀ S, a - ε ≤ val S → 1 - 2 * ε ≤ val (C.spread (.range m) S ⊔ Z) := by
  obtain ⟨k, ge, le⟩ := C.exists_count (sub_nonneg.2 ha.2)
  have top : val (⊤ : G.Sub) = 1 := G.dim_eq
  refine ⟨C.spread (.Ico m (m + k)) ⊤, (C.val_spread_le ..).trans (by rwa [top, mul_one, Nat.card_Ico, Nat.add_sub_cancel_left]),
    fun S hS => ?_⟩
  have span := C.le_val_sup (fun j => if j < m then S else ⊤) (s := .range (m + k)) hε (by
    rw [Finset.card_range, Nat.cast_add, mul_add, C.inv_mul_self, mul_comm]
    exact le_trans (by gcongr; linarith [ha.1, Nat.cast_inv_le_one (α := ℝ) m]) small)
  have sum : ∑ j ∈ .range (m + k), val (if j < m then S else ⊤) = m * val S + k := by
    rw [Finset.sum_range_add, Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]]
    simp [top]
  rw [sum, mul_add, ← mul_assoc, C.inv_mul_self, one_mul] at span
  refine le_trans ?_ (span.trans (val_mono (Finset.sup_le fun j hj => ?_)))
  · exact le_sub_iff_add_le.2 (le_min (by linarith) (by linarith))
  · split_ifs with lt
    · exact le_sup_of_le_left (Finset.le_sup (Finset.mem_range.2 lt))
    · exact le_sup_of_le_right (Finset.le_sup (Finset.mem_Ico.2 ⟨not_lt.1 lt, Finset.mem_range.1 hj⟩))

end Lines

theorem IsPiece.spread (h : IsPiece P A t σ r η T' β T) (ht : 0 ≤ t) (hη : 0 ≤ η) (C : Lines G m) (k : ℕ) :
    IsPiece P A t σ ((m : ℝ)⁻¹ * k * r) (k * η) (fun u => C.spread (.range k) (T' u)) (fun u => C.spread (.range k) (β u))
      fun u => C.spread (.range k) (T u) := by
  induction k with
  | zero => simpa [Lines.spread] using IsPiece.bot
  | succ k ih =>
    obtain ⟨v, compl⟩ := C.exists_isCompl k
    have one : IsPiece P A t σ (r * val (C.line k)) η (fun u => C.term (T' u) k) (fun u => C.term (β u) k)
        fun u => C.term (T u) k := by
      simp only [Lines.term_eq]
      exact (h.times ht hη compl).rename _
    rw [show (m : ℝ)⁻¹ * (k + 1 : ℕ) * r = r * val (C.line k) + (m : ℝ)⁻¹ * k * r by rw [C.val_line]; push_cast; ring,
      show (k + 1 : ℕ) * η = η + k * η by push_cast; ring]
    simpa only [Lines.spread, Finset.range_add_one, Finset.sup_insert] using one.sup ih

theorem exists_subspace_piece (ht : 0 < t)
    (h : ∀ η > (0 : ℝ), ∃ T' β T, IsPiece P A t σ r η T' β T ∧ ∀ᶠ u in atTop, r - η ≤ val (T u) - val (T' u)) (hη : 0 < η) :
    ∃ β T, IsPiece P A t σ r η (fun _ => ⊥) β T ∧ ∀ᶠ u in atTop, r - η ≤ val (T u) := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, η = ε + (1 + t) * (4 * ε) := ⟨η / (5 + 4 * t), by positivity, by field_simp; ring⟩
  obtain ⟨m, small, ⟨C⟩⟩ := exists_lines G (ε := min ε (ε ^ 2 / 3)) (by positivity)
  obtain ⟨small, smaller⟩ := le_min_iff.1 small
  have pos : 0 < (m : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 C.pos)
  obtain ⟨T', β, T, piece, rank⟩ := h ((m : ℝ)⁻¹ * ε) (mul_pos pos hε)
  obtain ⟨a, lim⟩ := piece.lower.exists_tendsto_val
  obtain ⟨Z, hZ, span⟩ := C.exists_compl (isClosed_Icc.mem_of_tendsto lim
    (.of_forall fun u => ⟨CompleteMetricLattice.val_nonneg _, val_le_one _⟩)) hε (by linarith)
  have sum := piece.spread ht.le (mul_pos pos hε).le C m
  rw [← mul_assoc, mul_comm (m : ℝ), C.inv_mul_self, one_mul, one_mul] at sum
  have le (S) := C.val_spread_le (.range m) S
  have ge (S) := C.le_val_spread S (s := .range m) hε
  simp only [Finset.card_range, C.inv_mul_self, one_mul, min_eq_right (val_le_one _)] at le ge
  have near := (lim.eventually_const_le (sub_lt_self a hε)).and (lim.eventually_le_const (lt_add_of_pos_right a hε))
  refine ⟨_, _, sum.inf (Z := Z) ht.le (by positivity) (near.mono fun u k => ?_), ?_⟩
  · constructor <;> linarith [span _ k.1, k.2, le (T' u), val_sup_add_val_inf (C.spread (.range m) (T' u)) Z]
  · filter_upwards [near, rank] with u k rank
    linarith [span _ k.1, le (T' u), ge (T u) (by linarith), CompleteMetricLattice.val_sup_le (C.spread (.range m) (T' u)) Z,
      val_sup_add_val_inf (C.spread (.range m) (T u)) Z, val_le_one (C.spread (.range m) (T u) ⊔ Z), mul_pos ht hε,
      mul_le_mul_of_nonneg_right (Nat.cast_inv_le_one (α := ℝ) m) hε.le]

theorem exists_whole_piece (ht : 0 < t) (hr : 0 < r)
    (h : ∀ η > (0 : ℝ), ∃ β T, IsPiece P A t σ r η (fun _ => ⊥) β T ∧ ∀ᶠ u in atTop, r - η ≤ val (T u)) (hε : 0 < ε) :
    ∃ s ≤ 1 + ε, ∃ β T, IsPiece P A t σ s ε (fun _ => ⊥) β T ∧ ∀ᶠ u in atTop, 1 - 2 * ε ≤ val (T u) := by
  obtain ⟨m, small, ⟨C⟩⟩ := exists_lines G (ε := min (ε / r) (ε ^ 2 / (r⁻¹ + 1))) (by positivity)
  rw [le_min_iff, le_div_iff₀ hr, le_div_iff₀ (by positivity)] at small
  obtain ⟨k, ge, le⟩ := C.exists_count (inv_pos.2 hr).le
  obtain ⟨η, hη, kη⟩ := exists_pos_mul_lt hε (k : ℝ)
  obtain ⟨β, T, piece, rank⟩ := h η hη
  have sum := (piece.spread ht.le hη.le C k).mono kη.le
  rw [C.spread_bot] at sum
  have one := inv_mul_cancel₀ hr.ne'
  have unit := Nat.cast_inv_le_one (α := ℝ) m
  refine ⟨_, by linarith [mul_le_mul_of_nonneg_right le hr.le, small.1], _, _, sum, rank.mono fun u rank => ?_⟩
  refine le_trans ?_ (C.le_val_spread _ hε ?_) <;> rw [Finset.card_range]
  · refine le_sub_iff_add_le.2 (le_min (by linarith) ?_)
    linarith [mul_le_mul_of_nonneg_left rank (by positivity : 0 ≤ (m : ℝ)⁻¹ * k), mul_le_mul_of_nonneg_right ge hr.le,
      mul_le_mul_of_nonneg_right unit (by positivity : 0 ≤ k * η)]
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans small.2

theorem IsPiece.exists_sample (h : IsPiece P A t σ r η (fun _ => ⊥) β T) (ht : 0 < t) (hσ : σ ∈ Ioc 0 1) (hr : r ≤ 1 + σ)
    (hη : η ≤ σ) (hηt : η ≤ σ * t) (whole : ∀ᶠ u in atTop, 1 - 2 * σ ≤ val (T u)) :
    ∃ y c R, IsSample P (7 * σ) t y ∧ Closes P (7 * σ) t y (fun u => A (u + c)) R := by
  obtain ⟨hσ, one⟩ := hσ
  have pos := mul_pos hσ ht
  have square := mul_le_mul_of_nonneg_left one pos.le
  obtain ⟨θ, hθ, height⟩ := tame_iff.1 h.tame (7 * σ * t) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, exp c = 7 * σ * t * θ := ⟨_, exp_log (by positivity)⟩
  obtain ⟨R, hR, closure⟩ := h.closure
  have shift := IsRange.tendsto_add atTop c
  have fills (S) (hS : Rational P atTop S) :
      ∀ᶠ u in atTop, val (G.tensor.left (β u) ⊓ S u) + t * (1 - 3 * σ - val (S u)) ≤ val (β u) := by
    filter_upwards [h.fills S hS, whole] with u k whole
    simp only [relVal, val_left] at k
    linarith [mul_le_mul_of_nonneg_left whole ht.le,
      mul_le_mul_of_nonneg_left (val_mono (inf_le_right (a := G.tensor.left (T u)) (b := S u))) ht.le]
  refine ⟨_, c, _, ⟨ht, h.tame.shift c, ?_, ?_, fun S hS => ?_⟩, Closes.shift ⟨hR, ?_, ?_⟩ c⟩
  · filter_upwards [shift.eventually height] with u k
    exact k.height.mono le_rfl (le_of_eq (by rw [exp_add, hc]; field_simp))
  · filter_upwards [shift.eventually (fills _ .bot)] with u k
    rw [inf_bot_eq, CompleteMetricLattice.val_bot] at k
    linarith
  · filter_upwards [shift.eventually (fills _ (hS.shift (-c))), shift.eventually h.small] with u k small
    rw [add_neg_cancel_right] at k
    linarith [relVal_bot (β (u + c)), mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (1 + σ) * t)]
  · exact closure.mono fun u k => by linarith [k.1, mul_le_mul_of_nonneg_left hr pos.le]
  · filter_upwards [closure] with u k
    rw [BotHomClass.map_bot, relVal_bot] at k
    linarith [k.2, mul_le_mul_of_nonneg_left hr (add_nonneg (CompleteMetricLattice.val_nonneg (A u)) hσ.le),
      mul_le_mul_of_nonneg_left (val_le_one (A u)) hσ.le, mul_le_mul_of_nonneg_left one hσ.le]

end Sample

end FontaineMazurTheory.Monodromy
