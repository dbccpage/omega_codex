import Gln.GaussianModel.TensorProducts.Base.BandValues

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Finset

variable {I P A : Type} {n : I → ℕ} [Factors I n P] {ρ L Q ω σ : ℝ} {q : ℕ} {p : P}

structure OnGraph (ρ α : ℝ) (p : P) (σ : ℝ) : Prop where
  le : |σ - α| ≤ 2 * ρ
  ne : tau p σ ≠ 0

variable (P) in
structure Stumps (ρ : ℝ) (α : A → ℝ) (L : ℝ) (S : Finset ℕ) (Q ω : ℝ) where
  total : P → ℝ
  (own rest : A → P → ℝ)
  shift : A → ℕ → ℝ
  convex : IsConvex fun p => Q * (z p + z' p + ω * zs S p) - total p
  dominates_localWeight (a) : Dominates (fun p => 2 * Q * (z p + z' p + ω * zs S p) - total p) (own a)
  rest_dom (a) : Dominates (fun p => 2 / ω * (2 * Q * (z p + z' p + ω * zs S p) - total p)) (rest a)
  total_nonneg (p : P) : 0 ≤ total p
  total_le (p : P) : total p ≤ Q * (ω * zs S p)
  localWeight_nonneg (a) (p : P) : 0 ≤ own a p
  auxiliary_le (a) (p : P) : own a p ≤ ω * zs S p
  rest_le (a) (p : P) : |rest a p| ≤ Q * zs S p
  rest_size (a) : SizeLE (rest a) (Q / ω)
  shift_le (a) (q : ℕ) : |shift a q| ≤ Q / ω
  associatedObject_eq : ∀ {a p σ}, OnGraph ρ (α a) p σ → own a p = min (tau p σ) (ω * zs S p)
  rest_le_tau : ∀ {a b p σ}, OnGraph ρ (α b) p σ → |rest a p| ≤ Q * tau p σ
  total_le_tau : ∀ {b p σ}, OnGraph ρ (α b) p σ → total p ≤ Q * ω * tau p σ
  localWeight_le_tau : ∀ {a b p σ}, OnGraph ρ (α b) p σ → own a p ≤ Q * ω * tau p σ
  ceiling_le : ∀ {a p σ}, OnGraph ρ (α a) p σ → own a p + rest a p ≠ 0 → ceiling L p ≤ Q * ω * tau p σ
  deep (a) : ∀ q ∈ S, ∃ x y, |x| ≤ Q * ω ∧ |y| ≤ Q ∧ ∀ {p σ}, OnGraph ρ (α a) p σ → 0 < zp q p → ω * zp q p < tau p σ →
    total p = x * zp q p ∧ rest a p = y * zp q p
  trunk : ∀ {a p σ q}, OnGraph ρ (α a) p σ → q ∈ S → Q * zp q p < zp' q p → rest a p = shift a q * zp q p
  flat : ∀ q ∈ S, ∃ H K, IsConvex H ∧ IsConvex K ∧ SizeLE H Q ∧ SizeLE K Q ∧ ∀ {a p σ}, OnGraph ρ (α a) p σ → 0 < zp q p →
    own a p + rest a p ≠ 0 ∨ Q * zp q p < zp' q p → total p + max (tau p σ - ω * zp q p) 0 = H p ∧ H p + K p = 0

theorem tau_of_trunk (pr : q.Prime) (h : tau p σ ≠ 0) (l : exp σ * zp q p < zp' q p) : tau p σ = zp q p := by
  have o := (zp'_pos_iff pr h).1 ((mul_nonneg (exp_nonneg _) (fibreWeight_nonneg q p)).trans_lt l)
  rw [tau_eq_min pr o h (not_lt.1 fun k => l.ne' (zp'_of_branch pr o k)), min_eq_left]
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]; exact l.le

theorem min_tau_le {s} (pr : q.Prime) (o : 0 < zp q p) (h : tau p σ ≠ 0) (w : 1 ≤ ω) (one : 1 ≤ Q) (l : exp (σ - s) ≤ Q) :
    min (tau p s) (ω * zp q p) ≤ ω * (Q * tau p σ) := by
  have z := zp'_nonneg q p
  trans ω * min (zp q p) (exp (-s) * zp' q p)
  · obtain e | k := eq_or_ne (tau p s) 0
    · exact (min_le_left ..).trans (e.trans_le (by positivity))
    obtain u | u := le_or_gt (tau p s) (zp q p)
    · exact (min_le_left ..).trans (tau_eq_min pr o k u ▸ le_mul_of_one_le_left (tau_nonneg ..) w)
    · simp [zp'_of_branch pr o u, exp_neg]
  grw [← (progression pr o h).le h, mul_min_of_nonneg _ _ (zero_le_one.trans one)]
  gcongr ω * min ?_ ?_
  · exact le_mul_of_one_le_left o.le one
  · grw [← l, ← mul_assoc, ← exp_add]; gcongr; linarith

namespace Base

theorem exists_gap [Fintype A] (α : A → ℝ) {ℓ : ℝ} (r : 0 < ρ) (small : 6 * ρ * (Fintype.card A + 1) ≤ ℓ) :
    ∃ s ∈ Set.Icc 0 ℓ, ∀ a (k : ℤ), 3 * ρ ≤ |α a - (s + k * ℓ)| := by
  by_contra! h
  have le (j : Fin (Fintype.card A + 1)) : 0 ≤ 6 * ρ * j ∧ 6 * ρ * j + 6 * ρ ≤ ℓ :=
    ⟨by positivity, by grw [← small, j.is_le, mul_add_one]⟩
  choose a k e using fun j : Fin (Fintype.card A + 1) => h (6 * ρ * j) ⟨(le j).1, by linarith [le j]⟩
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have x := abs_lt.1 (same ▸ e i); have y := abs_lt.1 (e j)
  have z : 0 ≤ ℓ := by linarith [le i]
  have int {u v : ℤ} (l : u < v) : u * ℓ + ℓ ≤ v * ℓ := by rw [← add_one_mul]; gcongr; exact_mod_cast l
  have nat {u v : ℕ} (l : u < v) : 6 * ρ * u + 6 * ρ ≤ 6 * ρ * v := by rw [← mul_add_one]; gcongr; exact_mod_cast l
  obtain l | l | l := lt_trichotomy (k i) (k j)
  · linarith [int l, le i, le j]
  · rw [l] at x
    obtain l | l := ne.lt_or_gt <;> linarith [nat l]
  · linarith [int l, le i, le j]

theorem exists_coeff (K : Finset ℤ) {m : ℤ → ℤ → ℝ} {b : ℤ → ℝ} (hm : ∀ l k, |m l k| ≤ 1) (hb : ∀ l, |b l| ≤ 1) (big : 2 * #K ≤ ω) (pos : 0 < ω) :
    ∃ c : ℤ → ℝ, (∀ k, |c k| ≤ 2 / ω) ∧ ∀ l ∈ K, ω * c l + ∑ k ∈ K, m l k * c k = b l := by
  let T : (K → ℝ) →ₗ[ℝ] K → ℝ := ω • .id + Matrix.mulVecLin (.of fun l k : K => m l k)
  have ap (x l) : T x l = ω * x l + ∑ k : K, m l k * x k := rfl
  have low (x) : ‖x‖ ≤ 2 / ω * ‖T x‖ := by
    have : ‖x‖ ≤ (‖T x‖ + #K * ‖x‖) / ω := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      have s : |∑ k : K, m l k * x k| ≤ #K * ‖x‖ := (abs_sum_le_sum_abs ..).trans <|
        (sum_le_card_nsmul _ _ ‖x‖ fun k _ => by grw [abs_mul, hm, one_mul]; exact norm_le_pi_norm x k).trans (by simp)
      have t := norm_le_pi_norm (T x) l
      rw [le_div_iff₀' pos, ← abs_of_pos pos, norm_eq_abs, ← abs_mul, eq_sub_of_add_eq (ap x l).symm]
      exact (abs_sub ..).trans (add_le_add t s)
    rw [le_div_iff₀ pos] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]; nlinarith [norm_nonneg x]
  obtain ⟨x, e⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero T).2 fun x h => by simpa [h] using low x) (b ·)
  refine ⟨fun k => if h : k ∈ K then x ⟨k, h⟩ else 0, fun k => ?_, fun l h => ?_⟩
  · dsimp only; split_ifs with h
    · exact (norm_le_pi_norm x _).trans ((low x).trans (mul_le_of_le_one_right (by positivity) (e ▸ (pi_norm_le_iff_of_nonneg zero_le_one).2 (hb ·))))
    · rw [abs_zero]; positivity
  · rw [← sum_coe_sort]; simpa [h, ap] using congrFun e ⟨l, h⟩

theorem exists_piece {α : A → ℝ} {K : Finset ℤ} {t H H' : ℤ → P → ℝ} {o : A → ℤ} (pr : q.Prime) (l0 : 0 ≤ L) (range : 4 * L + 5 ≤ Q) (card : #K ≤ Q)
    (big : Q ^ 3 ≤ ω) (mem : ∀ a, o a ∈ K) (nonneg : ∀ k ∈ K, ∀ p, 0 ≤ t k p) (size : ∀ k ∈ K, SizeLE (t k) Q ∧ SizeLE (H k) Q ∧ SizeLE (H' k) Q)
    (convex : ∀ k ∈ K, IsConvex (fun p => Q * (z p + z' p) - t k p) ∧ IsConvex (H k) ∧ IsConvex (H' k))
    (value : ∀ {a p σ}, OnGraph ρ (α a) p σ → 0 < zp q p → ∀ k ∈ K, t k p = tau p (σ + (k - o a) * log q) ∧ H k p = t k p ∧ H' k p = -t k p)
    (covers : ∀ {a σ} {k : ℤ}, |σ - α a| ≤ 2 * ρ → |σ + (k - o a) * log q| < L + 1 → k ∈ K)
    (short : ∀ {a σ}, |σ - α a| ≤ 2 * ρ → ∀ k ∈ K, exp (σ + (k - o a) * log q) ≤ Q ∧ exp (σ - (σ + (k - o a) * log q)) ≤ Q) :
    Nonempty (Stumps P ρ α L {q} (Q ^ 3) ω) := by
  have two : 2 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  have cube : 2 * Q * Q ≤ Q ^ 3 := by grw [two]; linarith
  have sq : Q * Q ≤ Q ^ 3 := by nlinarith
  have lin : 2 * Q ≤ Q ^ 3 := by nlinarith
  have w1 : 1 ≤ ω := by linarith
  have w0 : 0 < ω := by linarith
  have card' (a) : #(K.erase (o a)) ≤ Q := le_trans (mod_cast card_erase_le) card
  have zs1 (p : P) : zs {q} p = zp q p := sum_singleton ..
  let m (l k : ℤ) : ℝ := if k = l then 0 else min 1 (exp ((l - k) * log q))
  have m1 (l k) : |m l k| ≤ 1 := by
    simp only [m]; split_ifs; exacts [by simp, (abs_of_nonneg (by positivity)).trans_le (min_le_left ..)]
  choose c small solves using fun a => exists_coeff (K.erase (o a)) m1 (b := fun l => -m l (o a)) (by simp [m1]) (by linarith [card' a]) w0
  let g (k p) := min (t k p) (ω * zp q p)
  have g0 {k} (h : k ∈ K) (p) : 0 ≤ g k p := le_min (nonneg k h p) (mul_nonneg w0.le (fibreWeight_nonneg q p))
  have g1 (k p) : g k p ≤ ω * zp q p := min_le_right ..
  have off {p : P} (h : ¬0 < zp q p) : zp q p = 0 ∧ ∀ k ∈ K, g k p = 0 :=
    have := (fibreWeight_nonneg q p).eq_of_not_lt' h; ⟨this, fun k h => (g0 h p).antisymm' (by simpa [this] using g1 k p)⟩
  have comb (a) {x : ℤ → ℝ} {y} (z : 0 ≤ y) (h : ∀ k ∈ K, |x k| ≤ ω * y) : |∑ k ∈ K.erase (o a), c a k * x k| ≤ 2 * Q * y := by
    grw [abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (2 * y), nsmul_eq_mul, card' a]
    · linarith
    intro k l; grw [abs_mul, small, h k (mem_of_mem_erase l)]; field_simp; rfl
  have on {a} {p : P} {σ} (h : OnGraph ρ (α a) p σ) (z : 0 < zp q p) (k : ℤ) : tau p (σ + (k - o a) * log q) ≠ 0 :=
    (tau_ne_zero_iff pr z h.ne).2 ⟨k - o a, by simp⟩
  have branch {a p σ} (h : OnGraph ρ (α a) p σ) (z : 0 < zp q p) {l} (ml : l ∈ K) (far : ω * zp q p < t l p) (k) (mk : k ∈ K) :
      g k p = ((if k = l then ω else 0) + m l k) * zp q p := by
    have w := le_mul_of_one_le_left z.le w1
    obtain rfl | ne := eq_or_ne k l
    · simp [g, m, far.le]
    have e := tau_of_branch pr z ((w.trans_lt far).trans_eq (value h z l ml).1) (on h z k) (by simpa [(log_pos (Nat.one_lt_cast.2 pr.one_lt)).ne', -log_eq_zero])
    rw [← (value h z k mk).1, show σ + (l - o a) * log q - (σ + (k - o a) * log q) = (l - k) * log q by ring] at e
    simp only [g, m, ite_eq_right ne, zero_add, e]
    exact min_eq_left (by gcongr; exact (min_le_left ..).trans w1)
  have trunk {a p σ} (h : OnGraph ρ (α a) p σ) (far : Q ^ 3 * zp q p < zp' q p) (z : 0 < zp q p) (k) (mk : k ∈ K) : t k p = zp q p :=
    (value h z k mk).1.trans (tau_of_trunk pr (on h z k) (far.trans_le' (by gcongr; linarith [(short h.le k mk).1])))
  have corner {a p σ} (h : OnGraph ρ (α a) p σ) (z : 0 < zp q p) (ne : g (o a) p + ∑ k ∈ K.erase (o a), c a k * g k p ≠ 0) (l) (ml : l ∈ K.erase (o a)) :
      t l p ≤ ω * zp q p := by
    contrapose! ne
    have e := branch h z (mem_of_mem_erase ml) ne
    rw [e _ (mem a), sum_congr rfl fun k mk => by rw [e k (mem_of_mem_erase mk), ← mul_assoc, mul_comm (c a k), add_mul], ← sum_mul, sum_add_distrib]
    simp only [ite_mul, zero_mul, sum_ite_eq', ite_eq_left ml, solves a l ml, ite_eq_right (ne_of_mem_erase ml).symm]; ring
  have upright {a} {p : P} {σ k} (h : OnGraph ρ (α a) p σ) (mk : k ∈ K) : g k p ≤ ω * (Q * tau p σ) := by
    by_cases z : 0 < zp q p
    · simpa only [g, (value h z k mk).1] using min_tau_le pr z h.ne w1 (by linarith) (short h.le k mk).2
    · have := tau_nonneg p σ; rw [(off z).2 k mk]; positivity
  let F (p : P) := Q * (z p + z' p + ω * zp q p)
  have cF : IsConvex F := .const_mul ((convex_z.add convex_z').add ((isConvex_zp₃ q).const_mul w0.le)) q0.le
  have cg {k} (h : k ∈ K) : IsConvex fun p => F p - g k p :=
    ((((convex k h).1.add ((isConvex_zp₃ q).const_mul w0.le)).max ((convex_z.add convex_z').const_mul q0.le)).add
      ((isConvex_zp₃ q).const_mul (c := (Q - 1) * ω) (by nlinarith))).congr fun p => by simp only [F, g]; grind
  have dom {k} (h : k ∈ K) : Dominates (fun p => 2 * F p - g k p) (g k) := (cF.dominates.sub (cg h).dominates).congr (fun _ => by ring) (by simp)
  have spare : IsConvex fun p => (Q * Q - #K) * F p := cF.const_mul (by nlinarith)
  have more {T} (h : T ⊆ K) : IsConvex fun p => 2 * Q ^ 3 * (z p + z' p + ω * zs {q} p) - ∑ k ∈ K, g k p - ∑ k ∈ T, (2 * F p - g k p) :=
    ((IsConvex.sum (s := K \ T) fun k m => (dom (mem_sdiff.1 m).1).convex).add (spare.add spare)).congr fun p => by
      rw [sum_sdiff_eq_sub h, sum_sub_distrib]; simp only [zs1, F, sum_const, nsmul_eq_mul]; ring
  refine ⟨{
    total p := ∑ k ∈ K, g k p, own a := g (o a), rest a p := ∑ k ∈ K.erase (o a), c a k * g k p, shift a _ := ∑ k ∈ K.erase (o a), c a k * 1
    convex := ((IsConvex.sum fun k => cg).add spare).congr fun p => by simp only [sum_sub_distrib, zs1, F, sum_const, nsmul_eq_mul]; ring
    dominates_localWeight a := (dom (mem a)).mono (by simpa only [sum_singleton] using more (singleton_subset_iff.2 (mem a)))
    rest_dom a := (Dominates.sum fun k m => (dom (mem_of_mem_erase m)).mul (small a k)).mono <|
      ((more (erase_subset (o a) K)).const_mul (c := 2 / ω) (by positivity)).congr fun p => by rw [← mul_sum, ← mul_sub]
    total_nonneg p := sum_nonneg fun k h => g0 h p
    total_le p := by have := fibreWeight_nonneg q p; grw [g1, sum_const, nsmul_eq_mul, zs1]; gcongr; linarith
    total_le_tau {b p σ} h := by
      have := tau_nonneg p σ
      grw [sum_le_card_nsmul _ _ _ fun k => upright h, nsmul_eq_mul, card, ← sq]; linarith
    localWeight_nonneg a := g0 (mem a)
    auxiliary_le a p := zs1 p ▸ g1 _ p
    rest_le a p := by have := fibreWeight_nonneg q p; grw [comb a this fun k h => (abs_of_nonneg (g0 h p)).trans_le (g1 k p), zs1, lin]
    rest_size a p := ?_
    shift_le a _ := by grw [comb a (inv_nonneg.2 w0.le) (by simp [w0.ne']), lin]; rfl
    associatedObject_eq {a p σ} h := ?_, rest_le_tau {a b p σ} h := ?_, localWeight_le_tau {a b p σ} h := ?_, ceiling_le {a p σ} h ne := ?_, deep a := ?_, trunk := ?_, flat := ?_ }⟩
  · have := majorant_pos p
    grw [norm_eq_abs, comb a (y := Q * majorant p / ω) (by positivity) fun k h => ?_, ← cube]
    · exact le_of_eq (by ring)
    rw [abs_of_nonneg (g0 h p), mul_div_cancel₀ _ w0.ne']; exact (min_le_left ..).trans ((size k h).1.le p)
  · by_cases z : 0 < zp q p
    · simp [g, (value h z _ (mem a)).1, zs1]
    · simp [zs1, (off z).1, (off z).2 _ (mem a), tau_nonneg]
  · have := tau_nonneg p σ
    grw [comb a (y := Q * tau p σ) (by positivity) fun k mk => (abs_of_nonneg (g0 mk p)).trans_le (upright h mk), ← mul_assoc, cube]
  · have := tau_nonneg p σ
    grw [upright h (mem a), mul_left_comm, ← mul_assoc]; gcongr; linarith
  · have := tau_nonneg p σ
    have z : 0 < zp q p := by_contra fun z => ne (by rw [(off z).2 _ (mem a), sum_eq_zero fun k m => by simp [(off z).2 k (mem_of_mem_erase m)], add_zero])
    grw [GaussianTensorProducts.ceiling_le l0 (M := ω * (Q * tau p σ)) (by positivity) fun s l nz => ?_, range, ← sq]
    · linarith
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = σ + (k - o a) * log q := let ⟨k, e⟩ := (tau_ne_zero_iff pr z h.ne).1 nz; ⟨k + o a, by simpa⟩
    obtain rfl | other := eq_or_ne k (o a)
    · grw [← w1, ← two]; simp; linarith
    have mk := covers h.le l
    exact (le_min le_rfl ((value h z k mk).1 ▸ corner h z ne k (mem_erase.2 ⟨other, mk⟩))).trans (min_tau_le pr z h.ne w1 (by linarith) (short h.le k mk).2)
  · have le (k) : |(if k = o a then ω else 0) + m (o a) k| ≤ ω := by
      split_ifs with e; exacts [by simp [m, e, abs_of_pos w0], by simpa using (m1 _ _).trans w1]
    simp only [mem_singleton, forall_eq]
    refine ⟨∑ k ∈ K, ((if k = o a then ω else 0) + m (o a) k), ∑ k ∈ K.erase (o a), c a k * ((if k = o a then ω else 0) + m (o a) k), ?_, ?_, fun h z far => ?_⟩
    · grw [abs_sum_le_sum_abs, le, sum_const, nsmul_eq_mul]; gcongr; linarith
    · grw [comb a zero_le_one (by simpa using fun k _ => le k), mul_one, lin]
    have e := branch h z (mem a) (by simpa [(value h z _ (mem a)).1])
    simp only [sum_mul, mul_assoc]
    exact ⟨sum_congr rfl e, sum_congr rfl fun k m => by rw [e k (mem_of_mem_erase m)]⟩
  · intro a p σ r h e far
    obtain rfl := mem_singleton.1 e
    have z := (zp'_pos_iff pr h.ne).1 (far.trans_le' (mul_nonneg (by positivity) (fibreWeight_nonneg r p)))
    rw [sum_mul]
    exact sum_congr rfl fun k m => by simp [g, trunk h far z k (mem_of_mem_erase m), le_mul_of_one_le_left z.le w1]
  · simp only [mem_singleton, forall_eq]
    have le : ∑ _ ∈ K, Q ≤ Q ^ 3 := by grw [sum_const, nsmul_eq_mul, card, sq]
    refine ⟨_, _, .sum fun k m => (convex k m).2.1, .sum fun k m => (convex k m).2.2, (SizeLE.sum fun k m => (size k m).2.1).mono le,
      (SizeLE.sum fun k m => (size k m).2.2).mono le, fun {a p σ} h z e => ⟨?_, ?_⟩⟩
    · have low (k) (m : k ∈ K.erase (o a)) : g k p = t k p := min_eq_left <|
        e.elim (corner h z · k m) fun far => (trunk h far z k (mem_of_mem_erase m)).trans_le (le_mul_of_one_le_left z.le w1)
      rw [sum_congr rfl fun k m => (value h z k m).2.1, ← add_sum_erase _ _ (mem a), ← add_sum_erase _ _ (mem a), sum_congr rfl low]
      simp only [g, (value h z _ (mem a)).1, sub_self, zero_mul, add_zero]; grind
    · rw [← sum_add_distrib]; exact sum_eq_zero fun k m => by simp [(value h z k m).2]

end Base
end GaussianTensorProducts
