import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Degree
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.LawOfLargeNumbers

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K M : ℕ → Sys Ω} {σ : ℝ}

variable (𝓕) in
def Dominates (X Y : ℕ → Sys Ω) : Prop := ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, Sys.Covers V.const ε (X n ^ j) (Y n ^ j)

theorem Covers.dominates (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Dominates X Y := fun ε e => .of_forall fun j => h.pow x y j ε e

theorem Dominates.mul_left (h : 𝓕.Dominates X Y) (m : 𝓕.Over M) : 𝓕.Dominates (M * X) (M * Y) := fun ε e => (h ε e).mono fun j h => by
  filter_upwards [h, m] with n h m
  simpa only [Pi.mul_apply, mul_pow] using h.mul_left (m.pow j)

theorem Dominates.rational (h : 𝓕.Dominates X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.Rational Y := by
  refine ⟨y, fun ε e => (x.narrow _ (half_pos e)).imp fun C c => ?_⟩
  filter_upwards [c, h _ (half_pos e)] with j c h
  filter_upwards [c, h, y] with n c h y using (c.covers h (y.pow j)).mono le_rfl (by simp)

variable [Complete Ω]

theorem PositivePartCovers.dominates {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (o : ∀ a ∈ s, 𝓕.Over (X a))
    {e e' : α → ℕ} {t : ℝ} (t0 : 0 ≤ t) (l : ∀ a ∈ s, c a ≤ 0 ∧ e' a ≤ e a ∨ e' a + t * c a < e a) :
    𝓕.Dominates (∏ a ∈ s, X a ^ e a) (∏ a ∈ s, X a ^ e' a) := fun ε e0 => by
  classical
  filter_upwards [Power.walk (α := s) (c := (c ·)) (e := (e ·)) (e' := (e' ·)) ((s.sum_coe_sort c).trans h.1) t0 (fun a => l a a.2) e0] with j ⟨η, p, w⟩
  filter_upwards [h.2 η p, (eventually_all_finset s).2 o] with n h x M m Λ l
  have ov (v : s → ℕ) : (∏ a : s, X a n ^ v a).Over V.const ⊤ := .prod fun a _ => (x a a.2).top.pow _
  have add (v w : s → ℕ) : (∏ a : s, X a n ^ (v + w) a) * M = (∏ a : s, X a n ^ w a) * ((∏ a : s, X a n ^ v a) * M) := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ac_rfl
  have one (b : s) : ∏ a : s, X a n ^ (Pi.single b 1 : s → ℕ) a = X b n := by simp [Pi.single_apply]
  simp only [Pi.pow_apply, Finset.prod_apply, ← Finset.prod_pow, ← pow_mul, ← s.prod_coe_sort]
  refine w Λ (fun v => ((∏ a : s, X a n ^ v a) * M).hull V.const Λ) (fun v w le => ?_) (fun v => ⟨Sys.hull_nonneg l, ((ov v).mul m).hull_le l⟩) fun v => ?_
  · obtain ⟨w, rfl⟩ := exists_add_of_le le
    simp only [add, mul_comm (∏ a : s, X a n ^ w a)]
    exact Sys.hull_le_mul V.polarised_const_rich ((ov v).mul m).source (ov w) l
  · simpa only [add, one, ← s.sum_coe_sort] using h _ ((ov v).mul m) Λ l

theorem PositivePartCovers.filter {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) : 𝓕.PositivePartCovers {a ∈ s | c a ≠ 0} c X :=
  ⟨by rw [Finset.sum_filter_ne_zero, h.1], fun ε e => (h.2 ε e).mono fun n h M m Λ l => by
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]; exact h M m Λ l⟩

theorem PositivePartCovers.rational {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (o : ∀ a ∈ s, 𝓕.Over (X a))
    (r : ∀ a ∈ s, 0 < c a → 𝓕.Rational (X a)) : ∀ a ∈ s, c a < 0 → 𝓕.Rational (X a) := fun b m neg => by
  classical
  have := h.dominates o (e := fun a => if c a ≤ 0 then 0 else ⌊2 / -c b * c a⌋₊ + 1) (e' := Pi.single b 1) (t := 2 / -c b)
    (div_nonneg zero_le_two (by linarith)) fun a _ => by
    obtain rfl | ne := eq_or_ne a b
    · simp [neg.le, div_neg, neg.ne]
    by_cases h : c a ≤ 0 <;> simp [h, ne, Nat.lt_floor_add_one]
  rw [show ∏ a ∈ s, X a ^ (Pi.single b 1 : α → ℕ) a = X b by simp [Pi.single_apply, m]] at this
  refine this.rational (.prod fun a i => ?_) (o b m)
  split_ifs with h
  exacts [by simpa using .one, (r a i (not_le.1 h)).pow _]

variable {N A C : ℕ → Ω.Sub Unit}

theorem over_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (a) (z : ![1, -σ, σ - 1] a ≠ 0) :
    𝓕.Over (![fun n => sys (N n) (A n), fun n => sys (C n) (A n), fun n => sys (N n) (A n ⊔ C n)] a) := by
  have h := hasShare_sys c share
  fin_cases a
  · exact x
  · exact h.over x (h.nonneg.lt_of_ne' (by simpa using z))
  filter_upwards [x, c, share.eventually_lt_const (h.le_one.lt_of_ne (by simpa [sub_eq_zero] using z))] with n x c l
  have ⟨k, f, p⟩ := Sys.over_sys.1 x
  exact Sys.over_sys.2 ⟨k, Class.sup _ f (V.le c.1), by rw [Hulls.exc_sup_eq_sub_of_le c.2, sub_pos]; exact (div_lt_one p).1 l⟩

theorem Rational.pieces (x : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    (0 < σ → 𝓕.Rational fun n => sys (C n) (A n)) ∧ (σ < 1 → 𝓕.Rational fun n => sys (N n) (A n ⊔ C n)) := by
  have h := hasShare_sys c share
  have := (positivePartCovers_pieces x.over c share).filter.rational (fun a m => over_pieces x.over c share a (Finset.mem_filter.1 m).2) fun a _ p => by
    fin_cases a
    exacts [x, (h.nonneg.not_gt (by simpa using p)).elim, (h.le_one.not_gt (by simpa using p)).elim]
  exact ⟨fun p => this 1 (by simp [p.ne']) (by simpa), fun p => this 2 (by simp [sub_eq_zero, p.ne]) (by simpa)⟩

theorem HasShare.exists_source (h : 𝓕.HasShare K X σ) : ∃ C : ℕ → Ω.Sub Unit, (∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ (X n).source) ∧
    (∀ᶠ n in 𝓕.𝒰, sys (C n) (X n).kernel = K n) ∧ Tendsto (fun n => exc (C n) (X n).kernel / exc (X n).source (X n).kernel) 𝓕.𝒰 (𝓝 σ) := by
  obtain ⟨C, c⟩ := Filter.skolem.1 (h.sub.mono fun n h => Sys.isSub_sys_iff.1 ((X n).sys_source.symm ▸ h))
  exact ⟨C, c.mono fun _ c => ⟨c.1, c.2.1⟩, c.mono fun _ c => c.2.2, h.share.congr' (c.mono fun n c => by simp only [← c.2.2, Sys.rank_sys]; rfl)⟩

theorem HasShare.rational (h : 𝓕.HasShare K X σ) (x : 𝓕.Rational X) (p : 0 < σ) : 𝓕.Rational K :=
  let ⟨_, c, e, t⟩ := h.exists_source; ((Rational.pieces (by simpa) c t).1 p).congr e

end SteinbergRankThree.Hodge.Family
