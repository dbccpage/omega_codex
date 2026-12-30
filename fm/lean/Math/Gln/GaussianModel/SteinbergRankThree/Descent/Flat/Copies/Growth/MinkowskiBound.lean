import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Petridis
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {B N : ℕ → Sys Ω} {X : Sys Ω} {a η ρ σ Λ : ℝ}

variable (𝓕) in
def AddsRadii : Prop := ∀ ⦃X Y⦄ ⦃a b : ℝ⦄, 𝓕.Over X → 𝓕.Over Y → 0 ≤ a → 0 ≤ b → a ^ 2 ≤ 𝓕.hull X (a ^ 2) → b ^ 2 ≤ 𝓕.hull Y (b ^ 2) →
  (a + b) ^ 2 ≤ 𝓕.hull (X * Y) ((a + b) ^ 2)

variable [Complete Ω]

variable (𝓕) in
theorem eventually_hull_pads (add : V.IsAdditive) (w : 0 < η) (l : 0 < Λ) :
    ∀ᶠ T in 𝓕.pads (η * 𝓕.unit ·), 𝓕.hull (fun n => (T n).1) Λ = min (η ^ 2) Λ := by
  have key {θ} (p : 0 < θ) (n) : ∀ᶠ T in V.pads (η * 𝓕.unit n), ∀ᶠ p in V.pads (θ * 𝓕.unit n),
      |𝓕.term (fun _ => T.1) Λ (n, p) - min ((θ + η) ^ 2) Λ| ≤ θ := by
    have u := 𝓕.unit_pos n
    have := V.pads_neBot one_pos
    obtain ⟨_, h⟩ := (add _ (mul_pos p u) _ (mul_pos w u) 1 one_pos 1 0 (𝓕.unit n ^ 2 * Λ) (by positivity) (𝓕.unit n ^ 2 * θ) (by positivity)).exists
    refine h.mono fun T h => h.mono fun p h => le_of_mul_le_mul_left (h.trans_eq' ?_) (𝓕.sq_unit_pos n)
    simp only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, add_zero, one_mul, ← add_mul, mul_pow, term, mul_assoc]
    rw [mul_comm (_ ^ 2) (_ ^ 2), ← mul_min_of_nonneg _ _ (sq_nonneg _)]
    conv_rhs => arg 1; rw [← abs_sq]
    rw [← abs_mul]; congr 1; field_simp
  filter_upwards [𝓕.pads_over fun n => mul_pos w (𝓕.unit_pos n), eventually_countable_forall.2 fun j : ℕ =>
    eventually_imp_distrib_left.2 fun p : 0 < (j : ℝ)⁻¹ => pads_of_eventually (𝓕 := 𝓕) (.of_forall (key p))] with T ⟨o, _⟩ h
  have t := (tendsto_hullAt o.sourced l.le).comp tendsto_inv_nat
  have t' (c : ℝ) := (Continuous.tendsto' (f := fun θ => min ((θ + η) ^ 2) Λ + c * θ) (by fun_prop) 0 (min (η ^ 2) Λ) (by simp)).comp
    (tendsto_inv_nat.mono_right nhdsWithin_le_nhds)
  have pos := tendsto_inv_nat.eventually self_mem_nhdsWithin
  refine le_antisymm (le_of_tendsto_of_tendsto t (t' 1) (pos.mono fun j p => hullAt_le_of_eventually o.sourced p l.le ?_))
    (le_of_tendsto_of_tendsto (t' (-1)) t (pos.mono fun j p => le_hullAt_of_eventually o.sourced p l.le ?_)) <;>
  exact (h j p).mono fun n h => h.mono fun p h => by simp only [term, abs_le, Function.comp_apply] at h ⊢; linarith

theorem hull_mul_le_of_grows (b : 𝓕.Over B) (x : 𝓕.Over N) (p : 0 < ρ) (g : ∀ ζ > 0, ∀ᶠ n in 𝓕.𝒰, Grows V.const ρ ζ (N n) (B n)) (l : 0 ≤ Λ) :
    𝓕.hull (B * N) (ρ * Λ) ≤ ρ * 𝓕.hull B Λ := by
  refine ge_of_tendsto (f := fun ζ => ρ * (𝓕.hull B Λ + ζ * Λ)) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ζ z => ?_)
  refine le_of_tendsto_of_tendsto (tendsto_term (b.mul x).sourced (mul_nonneg p.le l)) (((tendsto_term b.sourced l).add_const _).const_mul _) ?_
  filter_upwards [𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually (g ζ z)] with i ⟨o, k⟩ g
  have := 𝓕.unit_pos i.1
  grw [term, term, mul_left_comm _ ρ, Pi.mul_apply, g _ (o.mono le_rfl le_top) _ (by positivity)]
  apply le_of_eq; field

theorem AddsRadii.le_hull (h : AddsRadii 𝓕) (b : 𝓕.Over B) (x : 𝓕.Over N) (p : 1 < ρ) (a0 : 0 ≤ a)
    (full : ((ρ - 1) * a) ^ 2 ≤ 𝓕.hull N (((ρ - 1) * a) ^ 2)) (g : ∀ ζ > 0, ∀ᶠ n in 𝓕.𝒰, Grows V.const (ρ ^ 2) ζ (N n) (B n)) :
      a ^ 2 ≤ 𝓕.hull B (a ^ 2) := by
  have r := one_pos.trans p
  have i := inv_lt_one_of_one_lt₀ p
  have pos (j : ℕ) : 0 ≤ (1 - ρ⁻¹ ^ j) * a := mul_nonneg (sub_nonneg.2 (pow_le_one₀ (by positivity) i.le)) a0
  have (j : ℕ) : ((1 - ρ⁻¹ ^ j) * a) ^ 2 ≤ 𝓕.hull B (((1 - ρ⁻¹ ^ j) * a) ^ 2) := by
    induction j with
    | zero => simp [b.isHull.zero]
    | succ j ih =>
      have := h b x (pos j) (mul_nonneg (sub_pos.2 p).le a0) ih full
      rw [show (1 - ρ⁻¹ ^ j) * a + (ρ - 1) * a = ρ * ((1 - ρ⁻¹ ^ (j + 1)) * a) by rw [pow_succ]; field, mul_pow] at this
      exact le_of_mul_le_mul_left (this.trans (hull_mul_le_of_grows b x (by positivity) g (sq_nonneg _))) (by positivity)
  refine le_of_tendsto' (x := atTop) (by simpa only [sub_zero, one_mul] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) i).const_sub 1).mul_const a).pow 2) fun j => (this j).trans ?_
  exact hull_mono b (sq_nonneg _) (pow_le_pow_left₀ (pos j) (mul_le_of_le_one_left a0 (sub_le_self _ (by positivity))) 2)

variable (V) in
def Slow (X : Sys Ω) (η σ ρ : ℝ) : Prop := ∀ ζ > 0, ∃ᶠ m : ℕ in atTop, ∃ᶠ p in V.pads (η * m),
  ∃ B : Sys Ω, B.IsSub V.const p.1 ∧ σ * p.1.rank ≤ B.rank ∧ Grows V.const (ρ ^ 2) ζ (X ^ m) B

theorem Slow.sq_le (h : Slow V X η σ ρ) (bm : ∀ 𝓕 : Family V, AddsRadii 𝓕) (add : V.IsAdditive) (x : V.Finite X) (w : 0 < η) (s : 0 < σ)
    (p : 1 < ρ) : V.cls X ⬝ V.cls X ≤ ((ρ - 1) * η) ^ 2 := by
  have r := sub_pos.2 p
  obtain ⟨a, a0, e⟩ : ∃ a ≥ 0, ((ρ - 1) * a) ^ 2 = V.cls X ⬝ V.cls X :=
    ⟨√(V.cls X ⬝ V.cls X) / (ρ - 1), by positivity, by rw [mul_div_cancel₀ _ r.ne', Real.sq_sqrt (Variety.cls_dot_nonneg ..)]⟩
  rw [← e]; gcongr
  by_contra! lt
  choose m h big using fun n : ℕ => ((h (1 / (n + 1)) (by positivity)).and_eventually (eventually_gt_atTop n)).exists
  have m0 (n) : (0 : ℝ) < m n := Nat.cast_pos.2 (Nat.zero_lt_of_lt (big n))
  obtain ⟨𝓕, unit⟩ : ∃ 𝓕 : Family V, ∀ n, m n = 𝓕.unit n :=
    ⟨ofUnit V _ m0 (tendsto_natCast_atTop_iff.2 (tendsto_atTop_mono (fun n => (big n).le) tendsto_id)), fun _ => rfl⟩
  simp only [unit] at h
  obtain ⟨T, h, ⟨o, -⟩, lo, hi⟩ := ((pads_of_frequently (.of_forall h)).and_eventually ((𝓕.pads_over fun n => mul_pos w (𝓕.unit_pos n)).and
    ((eventually_hull_pads 𝓕 add w (pow_pos w 2)).and (eventually_hull_pads 𝓕 add w (pow_pos (w.trans lt) 2))))).exists
  obtain ⟨B, h⟩ := h.choice
  obtain ⟨τ, sub⟩ := exists_hasShare (h.mono fun _ h => h.1)
  have t : 0 < τ := s.trans_le (ge_of_tendsto sub.share (by filter_upwards [h, o] with n h o using (le_div_iff₀ o.pos).2 h.2.1))
  have b := sub.over o t
  obtain ⟨pure, vol⟩ := pure_pow (𝓕 := 𝓕) (m := m) (t := 1) x (Variety.hasVolume x) (by simp [unit, (𝓕.unit_pos _).ne'])
  have full := (bm 𝓕).le_hull b pure.rational.over p a0 (by rw [pure.hull_eq (sq_nonneg _)]; simp [vol, e]) fun ζ z => by
    filter_upwards [h, 𝓕.le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)] with n h le M m Λ l
    exact (h.2.2 M m Λ l).trans (by gcongr)
  have lt := pow_lt_pow_left₀ lt w.le two_ne_zero
  have := sub.hull_sub_le o (sq_nonneg η) lt.le
  grw [← full, b.isHull.of_le full (sq_nonneg η) lt.le, lo, hi, min_self, min_le_left] at this
  linarith [mul_pos t (sub_pos.2 lt)]

end SteinbergRankThree.Hodge.Growth
