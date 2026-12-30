import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals

noncomputable section
namespace RankTwoForms.Integers.Dense
open Lattices Filter Topology MeasureTheory Finset
open Congruence.Rows (marked pointMass integrable_marked integral_le_of_lines mem_line)

variable {δ δ' c R : ℝ} {e e' f : G → ℝ}

namespace Small

theorem integrable (s : Small δ e) (R) : Integrable e (marked R) := integrable_marked R e s.measurable s.bdd

theorem eventually (s : Small δ e) : ∀ᶠ R in atTop, Congruence.Rows.Small R δ e := s.le.mono fun _ h => ⟨s.1, s.2, s.3, h⟩

theorem of_eventually (h : ∀ᶠ R in atTop, Congruence.Rows.Small R δ e) : Small δ e := let ⟨_, s⟩ := h.exists; ⟨s.1, s.2, s.3, h.mono fun _ s => s.4⟩

theorem mono (s : Small δ e) (l : δ ≤ δ') : Small δ' e := .of_eventually (s.eventually.mono fun _ s => s.mono l)

theorem const (l : 0 ≤ δ) : Small δ fun _ => δ := .of_eventually (.of_forall fun R => .const R l)

theorem add (s : Small δ e) (s' : Small δ' e') : Small (δ + δ') fun g => e g + e' g :=
  .of_eventually ((s.eventually.and s'.eventually).mono fun _ s => s.1.add s.2)

theorem const_mul (s : Small δ e) (l : 0 ≤ c) : Small (c * δ) fun g => c * e g := .of_eventually (s.eventually.mono fun _ s => s.const_mul l)

theorem sum {α : Type*} (T : Finset α) {δ : α → ℝ} {e : α → G → ℝ} (s : ∀ a ∈ T, Small (δ a) (e a)) : Small (∑ a ∈ T, δ a) fun g => ∑ a ∈ T, e a g :=
  .of_eventually (((eventually_all_finset T).2 fun a m => (s a m).eventually).mono fun _ => .sum T)

theorem of_le (s : Small δ e) (n : ∀ g, 0 ≤ f g) (l : ∀ g, f g ≤ e g) (m : Measurable f := by fun_prop) : Small δ f :=
  .of_eventually (s.eventually.mono fun _ s => s.of_le n l m)

end Small

theorem eventually_rare (c : ℝ) (d : 0 < δ) : ∀ᶠ R in atTop, ∀ (B : G → Prop) [DecidablePred B], MeasurableSet {g | B g} →
    (∀ l, #{g ∈ Congruence.Rows.line R l | B g} ≤ c * R ^ (2 * fldDeg) / R) → Congruence.Rows.Small R δ fun g => if B g then 1 else 0 := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_div_atTop ((covol Γ).toReal * c / ballVol)).eventually_le_const d] with R r l B _ m h
  have a : Measurable fun g => if B g then (1 : ℝ) else 0 := .ite m measurable_const measurable_const
  have b : Bdd fun g => if B g then (1 : ℝ) else 0 := ⟨1, fun g => by dsimp; split_ifs <;> simp⟩
  obtain ⟨i, k⟩ := Congruence.Rows.integral_marked r (integrable_marked R _ a b)
  refine ⟨a, b, fun _ => by positivity, ?_⟩
  have := Congruence.Rows.pointMass_nonneg R
  grw [k, integral_mono i (integrable_const (c * R ^ (2 * fldDeg) / R)) fun l => by simpa using h l, ← l]
  have := ballVol_pos
  simp [pointMass]; field_simp; rfl

theorem coord_injOn (R l) : Set.InjOn (fun g => (coord g 0 1, coord g 1 1)) (Congruence.Rows.line R l) := fun g a h b e => by
  refine (Congruence.Rows.bijOn_mark R l).injOn (mem_line.1 a) (mem_line.1 b) (funext fun i => ?_)
  rw [← basis_mul_coord g, ← basis_mul_coord h]
  obtain ⟨u, -, k, m⟩ := IntMat.exists_unit_mul (γ := coord g) (δ := coord h) (by simp only [Prod.mk.inj e])
  obtain rfl : u = 1 := mul_left_cancel₀ (coord g).det_ne_zero (by rw [← IntMat.det_eq]; grind [k 0, k 1])
  simp only [mark, m, map_one, one_mul, (mem_line.1 a).2, (mem_line.1 b).2]

def Usual (g : G) : Prop := intNorm auxMu < intNorm (coord g 1 1)

instance : DecidablePred Usual := fun _ => inferInstanceAs (Decidable (_ < _))

theorem Usual.row {g} (h : Usual g) : coord g 1 1 ≠ 0 := fun e => by simp [Usual, e] at h

theorem Usual.column {g} (h : Usual g) (k : FldInt) : coord g 1 0 + auxMu * k * coord g 1 1 ≠ 0 := fun e =>
  h.not_ge (Nat.le_of_dvd (by simp [Nat.pos_iff_ne_zero]) (map_dvd intNorm (.trans
    ⟨coord g 0 0 + auxMu * k * coord g 0 1, by linear_combination -(coord g).det_eq - coord g 0 1 * e⟩ (coord g).det_dvd)))

theorem norm_le_of_line {g l} (r : 1 ≤ R) (h : g ∈ Congruence.Rows.line R l) (i) : ‖g i 1‖ ≤ R :=
  (norm_le_pi_norm (mark g) i).trans (by simpa using ((mem_markBall r).1 (mem_line.1 h).1.1).2)

theorem small_at_place (v) (c : ℕ) (s : ℝ) (d : 0 < δ) : Small δ fun g => if ‖(coord g 1 1 : Adele).1 v‖ ≤ c ∧ altitude g ≤ s then 1 else 0 := by
  obtain ⟨C, -, count⟩ := Adele.card_ball_le
  obtain ⟨K, one, root⟩ : ∃ K ≥ 1, ∀ γ : IntMat, ‖γ.leg.root‖ ≤ K := ⟨max 1 ‖Leg.mu.root‖, by simp, fun γ => by unfold IntMat.leg; split <;> simp⟩
  have pos : 0 ≤ K * |s| := by positivity
  refine .of_eventually ?_
  filter_upwards [eventually_ge_atTop 1, eventually_rare ((C * (K * |s| + (2 * c + 1)) ^ fldDeg) ^ 2) d] with R r k
  refine k _ ((measurable_coord fun γ => ‖(γ 1 1 : Adele).1 v‖ ≤ c).setOf.inter (measurableSet_le (f := fun g : G => altitude g) (by fun_prop) measurable_const)) fun l => ?_
  have f := Adele.finite_ball 0 ((K * |s| + (2 * c + 1)) * R)
  have := card_le_card_of_injOn (s := {g ∈ Congruence.Rows.line R l | ‖(coord g 1 1 : Adele).1 v‖ ≤ c ∧ altitude g ≤ s} ×ˢ range ⌈R⌉₊) (t := f.toFinset ×ˢ f.toFinset)
    (fun z => (coord z.1 0 1, coord z.1 1 1 + ((2 * c + 1) * z.2 : ℕ))) (fun ⟨g, j⟩ h => ?_) fun ⟨g, j⟩ a ⟨g', j'⟩ b e => ?_
  · rw [card_product, card_product, card_range, ← Set.ncard_eq_toFinset_card _ f, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul] at this
    grw [← Nat.le_ceil R, ← sq, count _ _ (by nlinarith [c.cast_nonneg (α := ℝ)])] at this
    exact (le_div_iff₀ (by positivity)).2 (this.trans_eq (by rw [mul_pow _ R]; ring))
  · simp only [mem_coe, mem_product, mem_filter, mem_range, Nat.lt_ceil] at h
    have b (i) : ‖(coord g i 1 : Adele)‖ ≤ K * (|s| * R) := by
      grw [IntMat.coe_apply, norm_mul_le, root]
      gcongr K * ?_
      rw [eq_inv_mul_of_mul_eq (basis_mul_coord g), mul_entry]
      grw [norm_add_le, norm_mul_le, norm_mul_le, norm_le_of_line r h.1.1, norm_le_of_line r h.1.1, ← add_mul, ← le_abs_self s, ← h.1.2.2, altitude, ← size_inv, size_eq]
      gcongr ?_ * _; fin_cases i
      exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]
    simp only [mem_coe, mem_product, Set.Finite.mem_toFinset, Set.mem_preimage, mem_closedBall_zero_iff, map_add, map_natCast]
    grw [norm_add_le, b, b, Adele.norm_natCast]; push_cast; constructor <;> nlinarith [h.2, c.cast_nonneg (α := ℝ)]
  simp only [mem_coe, mem_product, mem_filter, Prod.mk.injEq] at a b e ⊢
  obtain rfl : j = j' := by
    have := (norm_sub_le ..).trans (add_le_add a.1.2.1 b.1.2.1)
    rw [← ArchOf.sub_apply, ← Prod.fst_sub, ← map_sub, show coord g 1 1 - coord g' 1 1 = ((2 * c + 1) * (j' - j) : ℤ) by push_cast at e ⊢; linear_combination e.2, map_intCast,
      Prod.fst_intCast, ArchOf.intCast_apply, Complex.norm_intCast] at this
    have := abs_le.1 (show |((2 * c + 1) * (j' - j) : ℤ)| ≤ c + c from mod_cast this)
    apply le_antisymm <;> by_contra! <;> nlinarith
  exact ⟨coord_injOn R l a.1.1 b.1.1 (by simpa using e), rfl⟩

theorem small_special (d : 0 < δ) : Small δ fun g => if ¬Usual g then 1 else 0 := by
  obtain ⟨s, a⟩ := Congruence.Rows.exists_altitude (half_pos d)
  obtain ⟨η, o, l⟩ := exists_pos_mul_lt (half_pos d) (Fintype.card (NumberField.InfinitePlace Fld))
  have b := Small.sum univ fun v _ => small_at_place v ⌈‖toAdele auxMu‖⌉₊ s o
  refine (((Small.of_eventually ((eventually_ge_atTop 1).mono a)).add b).mono (by simp; linarith)).of_le (fun _ => by positivity) (fun g => ?_)
    (measurable_coord fun γ => if ¬intNorm auxMu < intNorm (γ 1 1) then (1 : ℝ) else 0)
  by_cases u : Usual g
  · rw [ite_eq_right (not_not.2 u)]; positivity
  by_cases t : altitude g ≤ s
  swap; · simp [u, t]
  obtain ⟨v, h⟩ : ∃ v, ‖(coord g 1 1 : Adele).1 v‖ ≤ ⌈‖toAdele auxMu‖⌉₊ := by
    contrapose! u
    rw [Usual, ← Nat.cast_lt (α := ℝ), ← archNorm_int, ← archNorm_int, archNorm_apply, archNorm_apply]
    exact prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos (by simp [toArch_apply]) _) (fun v _ =>
      pow_lt_pow_left₀ (((Adele.norm_apply_le auxMu v).trans (Nat.le_ceil _)).trans_lt (u v)) (norm_nonneg _) v.mult_ne_zero) univ_nonempty
  exact le_add_of_nonneg_of_le (by positivity) (le_trans (by rw [ite_eq_left u, ite_eq_left ⟨h, t⟩]) (single_le_sum (fun _ _ => by positivity) (mem_univ v)))

def Balanced (r : ℝ) (g : G) : Prop := ∀ i v, r < ‖(g i 1).1 v‖

theorem measurableSet_balanced (r) : MeasurableSet {g | Balanced r g} := by unfold Balanced; measurability

open Classical in
theorem small_balanced (r : 0 < R) {ε : ℝ} (o : 0 < ε) : Congruence.Rows.Small R (axesConst * ε) fun g => if ¬Balanced (ε * R) g then 1 else 0 :=
  have m := (measurableSet_balanced (ε * R)).compl
  ⟨.ite m measurable_const measurable_const, ⟨1, fun g => by dsimp; split_ifs <;> simp⟩, fun _ => by positivity, by
    refine le_trans (le_of_eq ?_) (boxLaw_axes (c := 0) (W := 1) r o)
    convert integral_indicator_one (μ := marked R) m using 2
    · ext g; simp [Set.indicator]
    · ext; simp only [Balanced, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt]⟩

open Classical in
theorem card_balanced {ε : ℝ} (o : 0 < ε) : ∃ N, ∀ R ≥ 1, ∀ l, ∀ T ⊆ Congruence.Rows.line R l, (∀ g ∈ T, Usual g ∧ Balanced (ε * R) g) → #T ≤ N * #(T.image rowOf) := by
  have f := Adele.finite_ball 0 (max 1 ε⁻¹)
  refine ⟨#f.toFinset, fun R r l T s h => card_le_mul_card_image _ _ (forall_mem_image.2 fun g m => ?_)⟩
  refine (card_le_card_of_injOn (t := f.toFinset.image fun u => (u * coord g 0 1, u * coord g 1 1)) _ (fun g' k => ?_)
    ((coord_injOn R l).mono ((filter_subset ..).trans s))).trans card_image_le
  obtain ⟨k, e⟩ := mem_filter.1 k
  rw [rowOf, rowOf, div_eq_div_iff (by simpa using (h _ k).1.row) (by simpa using (h _ m).1.row), ← map_mul, ← map_mul] at e
  replace e := NumberField.RingOfIntegers.coe_injective e
  obtain ⟨u, -, a, b⟩ := IntMat.exists_unit_mul e.symm
  have : g' 0 1 = u * g 0 1 := by rw [← basis_mul_coord g, ← basis_mul_coord g', b, (mem_line.1 (s m)).2, (mem_line.1 (s k)).2]
  refine mem_image.2 ⟨u, f.mem_toFinset.2 (mem_closedBall_zero_iff.2 ((Adele.norm_le_iff le_sup_left).2 fun v => le_sup_of_le_right ?_)), by rw [a, a]⟩
  have le := (Adele.norm_apply_le _ v).trans (norm_le_of_line r (s k) 0)
  grw [this, Prod.fst_mul, ArchOf.mul_apply, norm_mul, ← ((h g m).2 0 v).le] at le
  field_simp at le ⊢; exact le

theorem Small.small_of_sum_le (s : Small δ e) (n : ℕ) (C : ℝ) (d : δ < δ') : ∀ᶠ R in atTop, ∀ f : G → ℝ, Measurable f → (∀ g, f g ≤ C) →
    (∀ (l : Lattices.Lat) (T : Finset G), (∀ g ∈ T, ↑g = l ∧ Usual g) → #T = n → Set.InjOn rowOf T → ∑ g ∈ T, f g ≤ ∑ g ∈ T, e g) → 0 < n →
      Congruence.Rows.Small R δ' fun g => (f g)⁺ := by
  classical
  obtain ⟨η, o, l⟩ := exists_pos_mul_lt (sub_pos.2 d) (3 * |C|)
  have := one_le_axesConst; have deg := fldDeg_pos
  obtain ⟨ε, z, rfl⟩ : ∃ ε > 0, axesConst * ε = η := ⟨η / axesConst, by positivity, by field_simp⟩
  obtain ⟨N, count⟩ := card_balanced z
  filter_upwards [s.eventually, (small_special o).eventually, eventually_rare (N * n) o, eventually_ge_atTop 1] with R a b k r f m u h p
  have := k (fun g => (Usual g ∧ Balanced (ε * R) g) ∧ e g < f g)
    (((measurable_coord fun γ => intNorm auxMu < intNorm (γ 1 1)).setOf.inter (measurableSet_balanced _)).inter (measurableSet_lt s.1 m)) fun l => ?_
  · refine ((a.add (((b.add (small_balanced (by positivity) z)).add this).const_mul (abs_nonneg C))).mono (by linarith)).of_le (fun _ => posPart_nonneg _) (fun g => ?_) (by fun_prop)
    have := u g; have := s.nonneg g; have := le_abs_self C; have := abs_nonneg C
    rw [posPart_def]; split_ifs <;> grind only [max_def]
  generalize hS : {g ∈ Congruence.Rows.line R l | (Usual g ∧ Balanced (ε * R) g) ∧ e g < f g} = S
  have i {g} (m : g ∈ S) := mem_filter.1 (hS ▸ m)
  have : #(S.image rowOf) ≤ n := by
    by_contra! c
    obtain ⟨U, t', c⟩ := exists_subset_card_eq c.le
    obtain ⟨T, t, inj, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (f := rowOf) S U (by simpa [Set.SurjOn] using coe_subset.2 t')
    rw [card_image_of_injOn inj] at c
    exact (h l T (fun g m => ⟨(mem_line.1 (i (t m)).1).2, (i (t m)).2.1.1⟩) c inj).not_gt (sum_lt_sum_of_nonempty (card_pos.1 (c ▸ p)) fun g m => (i (t m)).2.2)
  grw [count R r l S (fun _ m => (i m).1) fun _ m => (i m).2.1, this, ← le_self_pow₀ r (by omega)]
  push_cast; field_simp; rfl

end RankTwoForms.Integers.Dense
