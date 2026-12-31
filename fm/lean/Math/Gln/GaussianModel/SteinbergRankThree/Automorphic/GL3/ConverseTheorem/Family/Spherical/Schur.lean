import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical.HorizontalStrips

noncomputable section
namespace AutomorphicGLn.Family.Spherical
open Finset Classical PowerSeries

variable {N : ℕ} {α : Multiset ℂ} {w w' : (ℕ → ℕ) → ℂ} {l : ℕ → ℕ}

def geo (α : Multiset ℂ) : ℂ⟦X⟧ := (α.map fun a => mk (a ^ ·)).prod

theorem geo_cons (a : ℂ) (α : Multiset ℂ) : geo (a ::ₘ α) = mk (a ^ ·) * geo α := by simp [geo]

theorem geo_add (α β : Multiset ℂ) : geo (α + β) = geo α * geo β := by simp [geo]

theorem geo_map_mul (a : ℂ) (α : Multiset ℂ) : geo (α.map (a * ·)) = rescale a (geo α) := by
  simp [geo, map_multiset_prod, rescale_mk, mul_pow]

theorem coeff_mul_range (f g : ℂ⟦X⟧) (j : ℕ) : (f * g).coeff j = ∑ t ∈ range (j + 1), f.coeff t * g.coeff (j - t) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

variable (N) in
def IsPieri (α : Multiset ℂ) (w : (ℕ → ℕ) → ℂ) : Prop := ∀ l, Short N l → ∀ j, up N j w l = (geo α).coeff j * w l

theorem IsPieri.eq_zero (h : IsPieri N α w) (h0 : w 0 = 0) (hl : Short N l) : w l = 0 := by
  suffices ∀ r ≤ N + 1, ∀ l : ℕ → ℕ, (∀ i, r ≤ i → l i = 0) → w l = 0 from this _ le_rfl l hl
  intro r
  induction r with
  | zero => intro _ l hl; rwa [show l = 0 from funext fun i => hl i i.zero_le]
  | succ r ih =>
    intro hr l hl
    induction hj : l r using Nat.strong_induction_on generalizing l with | _ j ihj =>
    have sh : Short N l := fun i hi => hl i (by omega)
    by_contra ne
    have anti (i) : l (i + 1) ≤ l i := by
      have : up N 0 w l ≠ 0 := by simpa [h l sh, geo, map_multiset_prod] using ne
      obtain ⟨μ, hμ, -⟩ := exists_ne_zero_of_sum_ne_zero this
      have s := (mem_larger.1 hμ).2.2
      exact (s _).1.trans (s i).2
    set κ := fun i => if i = r then 0 else l i with hκ
    have hκ0 (i) (hi : r ≤ i) : κ i = 0 := by have := hl i; simp only [hκ]; split_ifs <;> omega
    have size : wt N l = wt N κ + j := by
      have : l = fun i => κ i + if i = r then j else 0 := funext fun i => by simp only [hκ]; split_ifs with e <;> simp [e, hj]
      conv_lhs => rw [this, wt_add]
      simp [wt]; omega
    have e := h κ (fun i hi => hκ0 i (by omega)) j
    rw [ih (by omega) κ hκ0, mul_zero, up, sum_eq_single_of_mem l] at e
    · exact ne e
    · refine mem_larger.2 ⟨sh, size, fun i => ?_⟩
      have := anti i; have := hl (i + 1); simp only [hκ]; split_ifs <;> omega
    · intro μ hμ hne
      obtain ⟨shμ, e, s⟩ := mem_larger.1 hμ
      refine ihj (μ r) (lt_of_not_ge fun le => hne ?_) μ ?_ rfl
      · have le' (i) : l i ≤ μ i := by have := (s i).1; simp only [hκ] at this; split_ifs at this with e <;> [rwa [e, hj]; exact this]
        funext i
        by_cases hi : N < i
        · rw [sh i hi, shμ i hi]
        · exact ((sum_eq_sum_iff_of_le fun i _ => le' i).1 (size.trans e.symm) i (mem_range.2 (by omega))).symm
      · rintro (_ | i) hi
        · omega
        · have := (s i).2; have := hκ0 i; omega

variable (N) in
def schur : List ℂ → (ℕ → ℕ) → ℂ
  | [] => fun l => if l = 0 then 1 else 0
  | a :: L => down N a (schur L)

theorem schur_rows {L : List ℂ} (h : schur N L l ≠ 0) {i : ℕ} (hi : L.length ≤ i) : l i = 0 := by
  induction L generalizing l i with
  | nil => simp only [schur, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h; simp [h]
  | cons a L ih =>
    obtain ⟨κ, hκ, ne⟩ := exists_ne_zero_of_sum_ne_zero h
    rcases i with _ | i
    · simp at hi
    · have := ih (right_ne_zero_of_mul ne) (i := i) (by simpa using hi)
      have := (mem_smaller.1 hκ).2 i
      omega

theorem isPieri_schur (L : List ℂ) (hL : L.length ≤ N + 1) : IsPieri N L (schur N L) := by
  induction L with
  | nil =>
    intro l hl j
    have : 0 ∈ larger N j l ↔ l = 0 ∧ j = 0 := by
      rw [mem_larger]
      refine ⟨fun h => ⟨funext fun i => Nat.le_zero.1 (h.2.2 i).1, ?_⟩, ?_⟩
      · have : wt N 0 = 0 := by simp [wt]
        omega
      · rintro ⟨rfl, rfl⟩; simp [Short, Strip]
    simp [up, schur, this, geo, coeff_one, ite_and]
  | cons a L ih =>
    intro l hl j
    have hL : L.length ≤ N := by simpa using hL
    rw [schur, up_down hl fun ν h => schur_rows h hL, ← Multiset.cons_coe, geo_cons, coeff_mul_range, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [down, mul_sum, coeff_mk]
    exact sum_congr rfl fun κ hκ => by rw [ih (by omega) κ (mem_smaller.1 hκ).1]; ring

theorem IsPieri.eq_schur {L : List ℂ} (h : IsPieri N L w) (hL : L.length ≤ N + 1) (hl : Short N l) : w l = w 0 * schur N L l := by
  have one (L : List ℂ) : schur N L 0 = 1 := by
    induction L with
    | nil => simp [schur]
    | cons a L ih =>
      rw [schur, down, sum_eq_single_of_mem 0 (by simp [mem_smaller, Short, Strip]), ih]
      · simp
      · exact fun κ hκ ne => (ne (funext fun i => Nat.le_zero.1 ((mem_smaller.1 hκ).2 i).1)).elim
  refine sub_eq_zero.1 (IsPieri.eq_zero (α := L) (w := fun l => w l - w 0 * schur N L l) (fun l hl j => ?_) (by simp [one]) hl)
  have h1 := h l hl j
  have h2 := isPieri_schur L hL l hl j
  simp only [up, sum_sub_distrib, ← mul_sum] at h1 h2 ⊢
  rw [h1, h2]; ring

def column (r i : ℕ) : ℕ := if i < r then 1 else 0

theorem schur_column (L : List ℂ) (hL : L.length ≤ N + 1) : schur N L (column L.length) = L.prod := by
  have size (r) (hr : r ≤ N + 1) : wt N (column r) = r := by
    have : {i ∈ range (N + 1) | i < r} = range r := by ext; simp; omega
    simp [wt, column, this]
  induction L with
  | nil => exact ite_eq_left rfl
  | cons a L ih =>
    rw [List.length_cons] at hL ⊢
    rw [schur, down, sum_eq_single_of_mem (column L.length), ih (by omega), size _ hL, size _ (by omega)]
    · simp
    · exact mem_smaller.2 ⟨fun i hi => ite_eq_right (by omega), fun i => by unfold column; split_ifs <;> omega⟩
    · intro κ hκ ne
      refine mul_eq_zero_of_right _ (not_not.1 fun h => ne (funext fun i => ?_))
      have h1 := schur_rows h (i := i)
      have h2 := (mem_smaller.1 hκ).2 i
      unfold column at h2 ⊢
      split_ifs at h2 ⊢ <;> omega

def symSq (α : Multiset ℂ) : Multiset ℂ := α.map (· ^ 2) + (α.powersetCard 2).map Multiset.prod

theorem symSq_cons (a : ℂ) (α : Multiset ℂ) : symSq (a ::ₘ α) = a ^ 2 ::ₘ (α.map (a * ·) + symSq α) := by
  simp only [symSq, Multiset.map_cons, Multiset.powersetCard_cons 1, Multiset.powersetCard_one, Multiset.map_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.prod_singleton, Multiset.cons_add]
  congr 1
  ac_rfl

theorem evenSum_schur (L : List ℂ) (hL : L.length ≤ N + 1) (m : ℕ) : evenSum N (schur N L) m = (geo (symSq L)).coeff m := by
  induction L generalizing m with
  | nil =>
    have (l : ℕ → ℕ) : (fun i => 2 * l i) = 0 ↔ l = 0 := by simp [funext_iff]
    simp [evenSum, schur, this, mem_parts, Short, wt, geo, symSq, coeff_one, eq_comm (b := m), Multiset.powersetCard_zero_right 1]
  | cons a L ih =>
    have hL : L.length ≤ N := by simpa using hL
    rw [schur, evenSum_down fun ν h => schur_rows h hL, ← Multiset.cons_coe, symSq_cons, geo_cons, geo_add, geo_map_mul]
    simp only [coeff_mul_range, coeff_mk, coeff_rescale, ← ih (by omega), evenSum, mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    rw [isPieri_schur L (by omega) _ fun i hi => by simp [(mem_parts.1 hl).1 i hi]]; ring

theorem IsPieri.littlewood_identity_last_row_empty (h : IsPieri N α w) (card : α.card = N + 1)
    (central : ∀ l, Short N l → w (fun i => l i + column (N + 1) i) = α.prod * w l) :
    (mk fun m => ∑ l ∈ parts N m with l N = 0, w fun i => 2 * l i) =
      (1 - C (α.prod ^ 2) * X ^ (N + 1)) * (C (w 0) * geo (symSq α)) := by
  have dbl {l} (hl : Short N l) : Short N fun i => 2 * l i := fun i hi => by simp [hl i hi]
  have col {l} (hl : Short N l) : Short N fun i => l i + column (N + 1) i := fun i hi => by simp [hl i hi, column, hi]
  have size (l : ℕ → ℕ) : wt N (fun i => l i + column (N + 1) i) = wt N l + (N + 1) := by
    rw [wt_add, wt.eq_1 N (column _), sum_congr rfl fun i hi => show column (N + 1) i = 1 from ite_eq_left (mem_range.1 hi)]; simp
  have : C (w 0) * geo (symSq α) = mk (evenSum N w) := by
    induction α using Quotient.inductionOn with | _ L =>
    ext m
    rw [coeff_C_mul, coeff_mk, Multiset.quot_mk_to_coe, ← evenSum_schur L card.le, evenSum, mul_sum]
    exact sum_congr rfl fun l hl => (h.eq_schur card.le (dbl (mem_parts.1 hl).1)).symm
  have val {l} (hl : Short N l) : w (fun i => 2 * (l i + column (N + 1) i)) = α.prod ^ 2 * w fun i => 2 * l i := by
    rw [sq, mul_assoc, ← central _ (dbl hl), ← central _ (col (dbl hl))]
    congr 1; funext i; ring
  have drop {l} (hl : Short N l) (h0 : l N ≠ 0) (ne : w (fun i => 2 * l i) ≠ 0) :
      ∃ κ, Short N κ ∧ l = fun i => κ i + column (N + 1) i := by
    have anti : Antitone l := antitone_nat_of_succ_le fun i => by
      have : up N 0 w (fun i => 2 * l i) ≠ 0 := by simpa [h _ (dbl hl), geo, map_multiset_prod] using ne
      obtain ⟨μ, hμ, -⟩ := exists_ne_zero_of_sum_ne_zero this
      have s := (mem_larger.1 hμ).2.2
      simpa using (s _).1.trans (s i).2
    refine ⟨fun i => l i - 1, fun i hi => by simp [hl i hi], funext fun i => ?_⟩
    have := hl i; have := @anti i N; simp only [column]; split_ifs <;> omega
  ext m
  rw [this, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_mk, coeff_mk, eq_sub_iff_add_eq,
    evenSum.eq_1 N w m, ← sum_filter_add_sum_filter_not (parts N m) (· N = 0), add_right_inj]
  split_ifs with le
  · rw [evenSum, mul_sum]
    refine sum_of_injOn (fun l i => l i + column (N + 1) i) (fun a _ b _ e => funext fun i => by simpa using congrFun e i)
      (fun l hl => ?_) (fun l hl no => not_not.1 fun ne => no ?_) fun l hl => (val (mem_parts.1 hl).1).symm
    · obtain ⟨sh, e⟩ := mem_parts.1 hl
      exact mem_filter.2 ⟨mem_parts.2 ⟨col sh, by rw [size]; omega⟩, by simp [column]⟩
    · rw [mem_filter, mem_parts] at hl
      obtain ⟨κ, sh, rfl⟩ := drop hl.1.1 hl.2 ne
      exact ⟨κ, mem_parts.2 ⟨sh, by have := size κ; omega⟩, rfl⟩
  · rw [mul_zero]
    refine (sum_eq_zero fun l hl => not_not.1 fun ne => le ?_).symm
    rw [mem_filter, mem_parts] at hl
    obtain ⟨κ, sh, rfl⟩ := drop hl.1.1 hl.2 ne
    have := size κ; omega

theorem hasSum_one_sub_mul {f : ℂ⟦X⟧} {x z : ℂ} (h : HasSum (fun m => f.coeff m * x ^ m) z) (a : ℂ) (r : ℕ) :
    HasSum (fun m => ((1 - C a * X ^ r) * f).coeff m * x ^ m) ((1 - a * x ^ r) * z) := by
  have : HasSum (fun m => (X ^ r * f).coeff m * x ^ m) (x ^ r * z) := by
    rw [← hasSum_nat_add_iff' r, sum_eq_zero fun i hi => by simp [coeff_X_pow_mul', mem_range.1 hi], sub_zero]
    simpa only [coeff_X_pow_mul, pow_add, mul_comm (x ^ r), mul_assoc] using h.mul_left (x ^ r)
  simpa only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul] using h.sub (this.mul_left a)

theorem hasSum_of_geo_mul {f : ℂ⟦X⟧} {x z : ℂ} (h : HasSum (fun m => (geo α * f).coeff m * x ^ m) z) :
    HasSum (fun m => f.coeff m * x ^ m) ((α.map (1 - · * x)).prod * z) := by
  induction α using Multiset.induction_on generalizing z with
  | empty => simpa [geo] using h
  | cons a α ih =>
    have e : (1 - C a * X ^ 1) * PowerSeries.mk (a ^ ·) = 1 := by
      ext (_ | m) <;> simp [sub_mul, mul_assoc, coeff_one, pow_succ']
    have := hasSum_one_sub_mul h a 1
    rw [geo_cons, ← mul_assoc, ← mul_assoc, e, one_mul, pow_one] at this
    simpa only [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_left_comm] using ih this

end AutomorphicGLn.Family.Spherical
