import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GridBarrier
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Approximation

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Finset Filter Topology
open Potential (lg log_negPower powNeg_neg_log log_le_log₂ log_div₂)
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open Filling (Divisor)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {c : Rim} {z : Pt (m + 1)} {A : Annulus} {μ : ℝ} {U Y Y' : Set (Pt (m + 1))}
  {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)} {β : Rim →₀ ℝ}

theorem set_subset (p : 0 ≤ μ) : A.set μ ⊆ A.set 0 := fun _ h => ⟨h.1.trans (by simpa), fun x i => le_trans (by simpa) (h.2 x i)⟩

theorem zone_steady (A : Annulus) (W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))) (r) : Steady (A.zone 0 W r) := by
  obtain ⟨c, p, h⟩ := A.off
  replace h {z} (i : z ∈ A.zone 0 W r) := h z.base (by simpa using i.1.1) (by simpa using i.1.2)
  exact ⟨⟨(max (pw A.depth) ‖A.centre‖₊ : ℝ≥0), max_lt (powNeg_lt_one_iff.2 (Rat.cast_pos.2 A.pos)) A.centre.norm_lt_one, c, p, fun z i =>
    ⟨NNReal.coe_le_coe.2 ((nn_le_iff (le_sup_of_le_left (by simpa using i.1.1))).2 le_sup_right), h i⟩⟩,
    fun γ z i => by simpa [Annulus.zone, Shtuka.wall_sl_smul (norm_pos_iff.1 (p.trans_le (h i)))] using i⟩

theorem inner_subset (h : A.Inner μ W Y) (l : Y' ⊆ Y) : A.Inner μ W Y' := ⟨h.1.subset l, h.2.imp fun _ => .imp_right l.trans⟩

theorem inner_union : A.Inner μ W Y → A.Inner μ W Y' → A.Inner μ W (Y ∪ Y')
  | ⟨a, _, p, h⟩, ⟨b, _, q, k⟩ => ⟨a.union b, _, lt_min p q,
    Set.union_subset (fun _ i => ⟨(h i).1, fun l j => inf_le_of_left_le ((h i).2 l j)⟩) fun _ i => ⟨(k i).1, fun l j => inf_le_of_right_le ((k i).2 l j)⟩⟩

theorem inner_empty : A.Inner μ W ∅ := ⟨⟨0, one_pos, 1, by simp⟩, 1, by simp⟩

theorem inner_iUnion {ι : Type} [Fintype ι] {Y : ι → _} (h : ∀ i, A.Inner μ W (Y i)) : A.Inner μ W (⋃ i, Y i) := by
  simpa using univ.sup_induction (p := A.Inner μ W) (f := Y) inner_empty (fun _ a _ => inner_union a) fun i _ => h i

theorem sum_deg (f : Fin 2 → ℝ) : ∑ l ∈ D.support, D l * f l.side = ∑ k, Divisor.deg D k * f k := by
  simp only [Divisor.deg, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, sum_mul]; rw [sum_comm]; simp [Pi.single_apply]

theorem bound_smul (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : v.bound D β (γ • z) = v.bound D β z := by simp [Vertex.bound, metric_smul v o, Shtuka.wall_sl_smul o]

theorem negPower_neg_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) : pw (-∑ i ∈ s, f i) = ∏ i ∈ s, pw (-f i) := by
  induction s using Finset.cons_induction <;> simp only [sum_empty, prod_empty, neg_zero, negPower_zero, sum_cons, prod_cons, neg_add, pw_add, *]

theorem powNeg_neg_mul_log {a : ℝ≥0} (p : 0 < a) (e : ℝ) : pw (-(e * lg a)) = a ^ e := by rw [mul_comm, ← neg_mul, ← negPower_rpow, powNeg_neg_log p.ne']

variable (D β) in
def level : Pt (m + 1) → ℝ := ∑ l ∈ D.support, D l • v.green (l.side, l.form) + ∑ c ∈ β.support, β c • fun z => lg (c.size z.base)

theorem bound_eq (o : log z.base ≠ 0) (p : ∀ l ∈ D.support, 0 < z.wall l.side l.form) : v.bound D β z = pw (-level v D β z) := by
  simp only [level, Pi.add_apply, Finset.sum_apply, neg_add, pw_add, negPower_neg_sum]
  exact congrArg₂ _ (prod_congr rfl fun l i => (powNeg_neg_mul_log (div_pos (metric_pos v o _) (p l i)) _).symm) (prod_congr rfl fun c _ => (powNeg_neg_mul_log (c.size_pos _) _).symm)

theorem form_le (s : Steady U) (k a) : ∃ C > 0, ∀ z ∈ U, ‖z.form k a‖₊ ≤ C * v.metric k z := by
  obtain ⟨c, e⟩ := exists_rows v k a
  obtain ⟨C, h⟩ := s.leg_le k c
  refine ⟨C + 1, by positivity, fun z i => ?_⟩
  rw [nnnorm_form, e]; exact Valuation.map_sum_le _ fun j _ => by grw [map_mul, h z i, row_le v (s.log_ne i), ← le_self_add]

theorem above_metric (s : Steady U) (k) : Above U (v.metric k) := by
  choose C p h using fun j => form_le v s k (Pi.single j 1)
  obtain ⟨j, l⟩ := Finite.exists_max C
  refine ⟨_, inv_pos.2 (p j), fun z i => ?_⟩
  obtain ⟨a, e, -⟩ := Shtuka.cross (s.log_ne i) k
  grw [inv_le_iff_one_le_mul₀' (p j), ← l a, ← h a z i]; simp [nnnorm_form, e]

theorem above_bound (h : HasPoles W D) {r} (p : 0 < r) : Above (A.zone 0 W r) (v.bound D β) := by
  have s := zone_steady A W r
  have P {ι : Type} {t : Finset ι} {f : ι → _} (e : ι → ℝ) (k : ∀ i ∈ t, Above (A.zone 0 W r) (f i) ∧ ∃ C, ∀ z ∈ A.zone 0 W r, f i z ≤ C) :
      Above (A.zone 0 W r) fun z => ∏ i ∈ t, f i z ^ e i := by
    rw [← prod_fn]; refine prod_induction _ (Above _) (fun _ _ => .mul) (.const one_pos) fun i j => ?_
    obtain ⟨⟨a, p, l⟩, C, u⟩ := k i j
    obtain n | n := le_total 0 (e i); · exact ⟨_, NNReal.rpow_pos p, fun z j => NNReal.rpow_le_rpow (l z j) n⟩
    exact ⟨(C + 1) ^ e i, by positivity, fun z j => NNReal.rpow_le_rpow_of_nonpos (p.trans_le (l z j)) (le_add_right (u z j)) n⟩
  refine .mul (P _ fun l i => ⟨?_, ?_⟩) (P _ fun c _ => ⟨⟨_, negPower_pos _, fun _ _ => le_sup_right⟩, 1 ⊔ _, fun _ _ => sup_le_sup_right (Roots.norm_lt_one _).le _⟩)
  · obtain ⟨C, q, k⟩ := form_le v s l.side (algebraMap ℚ_[ℓ] _ ∘ l.form)
    exact ⟨_, inv_pos.2 q, fun z j => by rw [le_div_iff₀ (p.trans_le (j.2 _ (h.mem l i))), inv_mul_le_iff₀ q, Shtuka.wall_eq (s.log_ne j)]; exact k z j⟩
  · choose C k using fun j => s.ratio_le (k := l.side) ⟨r, p, fun z j => (j.2 _ (h.mem l i)).trans_eq (Shtuka.wall_eq (s.log_ne j) ..)⟩ (v.row l.side j)
    exact ⟨univ.sup C, fun z j => by
      rw [metric_eq v (s.log_ne j), Shtuka.wall_eq (s.log_ne j), NNReal.finset_sup_div]; exact sup_mono_fun fun a _ => by simpa using k a z j⟩

theorem generic_dist (c y) : ∀ᶠ z in (v.over c).generic, ‖z.base - y‖₊ = c.size y := (same_base (v.over c) y).2.2

theorem tendsto_dist (c y) : Tendsto (‖·.base - y‖₊) (margin (v.over c)) (𝓝 (c.size y)) := (same_base (v.over c) y).2.1

theorem generic_set (h : A.Holds μ c) : ∀ᶠ z in (v.over c).generic, z.base ∈ A.set μ :=
  mem_of_superset ((generic_dist v c A.centre).and (A.holes.eventually_all.2 fun x _ => generic_dist v c x.1)) fun _ e =>
    ⟨e.1.trans_le h.1, fun x i => (h.2 x i).trans (e.2 x i).ge⟩

theorem margin_set (h : A.Holds μ c) (p : 0 < μ) : ∀ᶠ z in margin (v.over c), z.base ∈ A.set 0 := by
  filter_upwards [(tendsto_dist v c _).eventually_le_const (u := pw (A.depth + 0)) (h.1.trans_lt (by simpa)),
    A.holes.eventually_all.2 fun x i => (tendsto_dist v c _).eventually_const_le (u := pw (x.2 - 0)) ((h.2 x i).trans_lt' (by simpa))] with _ a b using ⟨a, b⟩

theorem hasPositiveGenericLimit_green (k) {l} (n : l ≠ 0) : HasPositiveGenericLimit v fun z => z.wall k l / v.metric k z :=
  ((hasPositiveGenericLimit_wall v k n).div (hasPositiveGenericLimit_metric v k)).congr <| (margin_form v k).mono fun _ n => div_div_div_cancel_right₀ (by simpa) ..

theorem margin_zone (h : A.Holds μ c) (p : 0 < μ) (n : ∀ l ∈ W, l.2 ≠ 0) : ∀ᶠ r in 𝓝 0, A.zone 0 W r ∈ margin (v.over c) := by
  suffices ∀ l ∈ W, ∀ᶠ r in 𝓝 0, ∀ᶠ z in margin (v.over c), r ≤ z.wall l.1 l.2 from
    ((eventually_all_finset _).2 this).mono fun _ k => (margin_set v h p).and ((eventually_all_finset _).2 k)
  intro l i
  obtain ⟨⟨M, o, t, -⟩, a, q, k⟩ := And.intro (hasPositiveGenericLimit_green (v.over c) l.1 (n l i)) (above_metric (v.over c) (zone_steady A ∅ 0) l.1)
  filter_upwards [eventually_le_nhds (mul_pos (half_pos o) q)] with r le
  filter_upwards [t.eventually_const_le (half_lt_self o), margin_set v h p] with z x y
  grw [le, k z ⟨y, by simp⟩]; exact mul_le_of_le_div₀ zero_le zero_le x

def flats : Submodule ℝ (Pt (m + 1) → ℝ) where
  carrier := {Φ | ∀ᶠ U in (margin v).smallSets, ∀ F, Φ ∈ flat v F U}
  zero_mem' := by simp
  add_mem' a b := (a.and b).mono fun _ h F => add_mem (h.1 F) (h.2 F)
  smul_mem' r _ a := a.mono fun _ h F => Submodule.smul_mem _ r (h F)

variable {v} in
theorem flats_congr {Φ Ψ} (h : Φ ∈ flats v) (e : ∀ᶠ z in margin v, Ψ z = Φ z) : Ψ ∈ flats v := (h.and e.smallSets).mono fun _ k F => flat_congr (k.1 F) .rfl k.2

theorem const_mem_flat (r : ℝ) (F U) : (fun _ => r) ∈ flat v F U :=
  flat_congr (Submodule.smul_mem _ r (log_monomial_mem_flat (Submonoid.subset_closure (.inl ⟨-1, rfl⟩)) (.const (negPower_pos _)))) .rfl (by simp)

theorem const_mem_flats (r : ℝ) : (fun _ => r) ∈ flats v := Eventually.of_forall fun _ _ => const_mem_flat ..

theorem size_mem_flats (h : (∀ᶠ z in margin v, pw c.depth ≤ ‖z.base - c.centre‖₊) ∨ ∀ᶠ z in margin v, ‖z.base - c.centre‖₊ ≤ pw c.depth) :
    (fun z => lg (c.size z.base)) ∈ flats v := h.elim
  (fun h => flats_congr ((hasPositiveGenericLimit_dist v _).above.mono fun _ a _ => log_monomial_mem_flat (Submonoid.subset_closure (.inr (.inr (.inl ⟨c.centre, rfl⟩)))) a)
    (h.mono fun _ l => congrArg _ (max_eq_left l)))
  fun h => flats_congr (const_mem_flats v _) (h.mono fun _ l => congrArg _ (max_eq_right l))

theorem apart_mem_flats {c'} (h : c.Apart c') : (fun z => lg (c'.size z.base)) ∈ flats (v.over c) := size_mem_flats _ <|
  (lt_or_ge _ (c.size c'.centre)).imp (tendsto_dist v c _).eventually_const_le fun l => by
    obtain ⟨a, b⟩ := max_le_iff.1 l
    refine ((tendsto_centre (v.over c)).eventually_le_const (b.lt_of_ne fun e => (h (mod_cast pw_strictAnti.injective e)).not_ge ?_)).mono fun z k => ?_
    exacts [by rwa [e, ← nnnorm_neg, neg_sub], by simpa using nn_sub_le k a]

theorem exists_flat (h : ∀ c' ∈ β.support, c' ≠ c → (fun z => lg (c'.size z.base)) ∈ flats (v.over c)) : ∃ Ψ ∈ flats (v.over c),
    ∀ᶠ z in margin (v.over c), v.bound D β z = pw (-(Ψ z + ∑ k, Sum.elim (Divisor.deg D) β (c.side k) * lg (growth v (c.side k) z))) := by
  classical
  refine ⟨_, add_mem (sub_mem (sum_mem (t := β.support.erase c) fun c' i => Submodule.smul_mem _ (β c') (h c' (mem_of_mem_erase i) (ne_of_mem_erase i)))
    (sum_mem (t := D.support) fun l _ => Submodule.smul_mem _ (D l) (x := fun z => lg (z.wall l.side l.form / ‖v.form l.side 0 z‖₊)) ?_))
    (const_mem_flats _ (β c * lg (pw c.depth))), ?_⟩
  · have e : ∀ᶠ z in margin (v.over c), z.wall l.side l.form / ‖v.form l.side 0 z‖₊ = ‖z.form l.side (algebraMap ℚ_[ℓ] _ ∘ l.form) / v.form l.side 0 z‖₊ :=
      (margin_log _).mono fun _ o => by rw [Shtuka.wall_eq o, nnnorm_div]
    exact flats_congr (((hasPositiveGenericLimit_wall _ _ l.ne_zero).congr e).above.mono fun _ a _ => log_monomial_mem_flat (Submonoid.subset_closure (.inr (.inl ⟨_, _, rfl⟩))) a) (e.mono fun _ => congrArg _)
  filter_upwards [margin_log _, eventually_all.2 (margin_form (v.over c)), D.support.eventually_all.2 fun l _ =>
    show ∀ᶠ z in margin (v.over c), 0 < z.wall l.side l.form from
      let ⟨_, p, t, _⟩ := hasPositiveGenericLimit_wall (v.over c) l.side l.ne_zero; (t.eventually_ne p.ne').mono fun _ n => pos_iff_ne_zero.2 (div_ne_zero_iff.1 n).1] with z o n p
  replace n (k) : ‖v.form k 0 z‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (n k)
  have : ∑ c' ∈ β.support, β c' * lg (c'.size z.base) = ∑ c' ∈ β.support.erase c, β c' * lg (c'.size z.base) + β c * lg (c.size z.base) := by
    by_cases e : β c = 0 <;> simp [e]
  rw [bound_eq v o p, Fintype.sum_option]; congr 2
  simp +contextual only [level, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Rim.side, Option.elim, Sum.elim_inl, Sum.elim_inr, ← sum_deg,
    Vertex.green, growth, log_div₂ (metric_pos v o _).ne' (n _), fun l i => log_div₂ (p l i).ne' (n l.side), fun l i => log_div₂ (metric_pos v o l.side).ne' (p l i).ne',
    log_div₂ (c.size_pos _).ne' (pw_ne_zero _), mul_sub, sum_sub_distrib]
  ring

theorem piece_dvd {F G : MvPolynomial (Colour m) ℤ} : F ∣ G → v.piece G 0 ⊆ v.piece F 0
  | ⟨H, e⟩, z, h => ⟨h.1, h.2.1, by
    grw [h.2.2, e, map_mul, nnnorm_mul, (aeval_near (t := (v.coord · z)) (g := (v.coord · z)) (fun j => by simpa using (h.2.1 j).2) (by simp) H).1, mul_one]⟩

theorem wall_zero (k) : z.wall k 0 = 0 := by simp [Shtuka.wall, Shtuka.first, Shtuka.second]

end SteinbergForms.Leaf.Grids
