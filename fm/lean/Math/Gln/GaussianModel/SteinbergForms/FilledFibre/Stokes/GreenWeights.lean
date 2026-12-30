import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.JoiningAffinoidNetwork
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.DivisorWeights

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Filter Topology Set SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Potential (lg)
open scoped NNReal
variable [SteinbergRankThree.Datum] {A : Leaf.Annulus} {c : Fin 2 → Rim} {x y : Roots ℂ_[ℓ]}

def level (y : Roots ℂ_[ℓ]) : (Rim →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun c => -lg (c.size y)

@[simp] theorem level_single (c e) : level y (.single c e) = e * -lg (c.size y) := by simp [level]

theorem prod_size (β : Rim →₀ ℝ) : (β.prod fun c e => c.size y ^ e) = pw (level y β) :=
  (Finset.prod_congr rfl fun c _ => show c.size y ^ β c = pw (β c * -lg (c.size y)) by
    rw [mul_comm, ← negPower_rpow, Potential.powNeg_neg_log (by simp [Rim.size])]).trans (power_sum₂ ..).symm

theorem continuous_pw : Continuous pw := continuous_induced_rng.2 (show Continuous fun t => (pw t : ℝ) by
  simpa [Function.comp_def, Potential.coe_power₂] using (Real.continuous_const_rpow (a := ℓ) (by simp)).comp continuous_neg)

@[simp] theorem log_power (t) : lg (pw t) = -t := le_antisymm ((Potential.log_le_iff_le_powNeg (by simp)).2 (by simp)) (Potential.neg_le_log₂ le_rfl)

theorem abs_log_sub_le₂ {a : ℝ≥0} {t μ : ℝ} (x : pw (t + |μ|) ≤ a) (y : a ≤ pw (t - |μ|)) : |lg a - lg (pw t)| ≤ |μ| := by
  have := Potential.neg_le_log₂ x; have := Potential.log_le_log₂ ((negPower_pos _).trans_le x) y
  simp only [log_power] at *; rw [abs_le]; constructor <;> linarith

theorem norm_far {z} (h : ‖y - x‖₊ < ‖x - z‖₊) : ‖y - z‖₊ = ‖x - z‖₊ := by
  simpa [max_eq_right h.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne

theorem max_near {z r} (h : ‖y - x‖₊ ≤ r) : max ‖y - z‖₊ r = max ‖x - z‖₊ r := eq_of_forall_ge_iff fun _ => by
  simp only [max_le_iff]; exact and_congr_left fun l => nn_le_iff (by simpa using h.trans l)

theorem max_far {z r} (h : ‖y - x‖₊ < max ‖x - z‖₊ r) : max ‖y - z‖₊ r = max ‖x - z‖₊ r := (lt_max_iff.1 h).elim (by rw [norm_far ·]) (max_near ·.le)

theorem nnnorm_swap (x y : Roots ℂ_[ℓ]) : ‖x - y‖₊ = ‖y - x‖₊ := NNReal.eq (norm_sub_rev ..)

variable (A c) in
structure Geometry where
  charge : Fin 2 → Rim →₀ ℝ
  const : Fin 2 → ℝ
  misses (i) : charge i ∈ Finsupp.supported ℝ ℝ {r | A.Misses r}
  collar (i) {η : ℝ} : 0 < η → ∀ᶠ μ in 𝓝 0, ∀ y ∈ A.set 0 \ A.set μ, |const i + level y (.single (c i) 1 + charge i)| ≤ η
  special : Finset (Roots ℂ_[ℓ])
  mem (i) : (c i).centre ∈ special
  value : Matrix (Fin 2) (Fin 2) ℝ
  symm : value 1 0 = value 0 1
  ne : value 0 1 ≠ 0
  margin : ℝ
  pos : 0 < margin
  general {i y} : (∀ x ∈ special, ‖y - x‖₊ = (c i).size x) → y ∈ A.set margin ∧ ∀ j, const j + level y (.single (c j) 1 + charge j) = value i j

theorem spread_point (d : Disc) (y) : spread d.real (y, 0) = max ‖y - d.1‖₊ (pw d.2) := by simp [spread, norm_sub_rev]
theorem spread_disc (d e : Disc) : spread d.real e.real = max (max ‖e.1 - d.1‖₊ (pw d.2)) (pw e.2) := by simp [spread, norm_sub_rev, max_assoc]

variable (h : Network A fun i => ((c i).centre, (c i).depth))
include h

theorem Network.eventually_edge (i) : ∀ᶠ μ in 𝓝 0, ∀ y ∈ A.set 0 \ A.set μ, ∃ e ∈ insert (A.centre, A.depth) (A.holes : Set Disc),
    ∀ d ∈ insert ((c i).centre, (c i).depth) (A.holes : Set Disc), |Real.logb ℓ (spread (Disc.real d) (y, 0)) - Real.logb ℓ (spread (Disc.real d) (Disc.real e))| ≤ |μ| := by
  have fin := A.holes.finite_toSet.insert ((c i).centre, (c i).depth)
  filter_upwards [fin.eventually_all.2 fun d k => ((continuous_pw.comp (continuous_const_add (A.depth : ℝ))).tendsto 0).eventually_const_lt (u := max ‖d.1 - A.centre‖₊ (pw d.2))
      (by obtain rfl | k := k; exacts [by simpa using ⟨(h.inside i).2, (h.inside i).1⟩, by simpa using (h.holes d k).symm]),
    A.holes.eventually_all.2 fun e m => fin.eventually_all.2 fun d k => eventually_imp_distrib_left.2 fun n : d ≠ e =>
      ((continuous_pw.comp (continuous_sub_left (e.2 : ℝ))).tendsto 0).eventually_lt_const (u := max ‖e.1 - d.1‖₊ (pw d.2))
      (by obtain rfl | k := k; exacts [by simpa [nnnorm_swap] using ((h.inside i).3 e m).symm, by simp [h.apart m k n.symm]])] with μ out inn y ⟨a, b⟩
  obtain l | l := not_and_or.1 b
  · rw [not_le] at l
    have top : ‖y - A.centre‖₊ ≤ pw A.depth := by simpa using a.1
    refine ⟨_, .inl rfl, fun d k => ?_⟩
    obtain ⟨u, v⟩ := max_lt_iff.1 ((out d k).trans l)
    rw [spread_point, spread_disc, nnnorm_swap y, norm_far (u.trans_eq (nnnorm_swap y A.centre)), nnnorm_swap A.centre y, max_eq_left v.le, nnnorm_swap A.centre,
      max_eq_right ((max_le u.le v.le).trans top)]
    exact abs_log_sub_le₂ ((negPower_anti (by simp [le_abs_self])).trans l.le) (top.trans (by simp))
  push Not at l
  obtain ⟨e, m, l⟩ := l
  have low : pw e.2 ≤ ‖y - e.1‖₊ := by simpa using a.2 e m
  refine ⟨e, .inr m, fun d k => ?_⟩
  rw [spread_point, spread_disc]
  obtain rfl | n := eq_or_ne d e
  · simp only [max_eq_left low, sub_self, nnnorm_zero, zero_le, max_eq_right, max_self]
    exact abs_log_sub_le₂ (low.trans' (by simp)) (l.le.trans (negPower_anti (sub_le_sub_left (le_abs_self μ) _)))
  · rw [max_far (l.trans (inn e m d k n)), max_eq_left (low.trans (l.trans (inn e m d k n)).le)]; simp

theorem Network.geometry : Nonempty (Geometry A c) := by
  classical
  obtain ⟨μ, sweeps, ne⟩ := h.linked
  let d (i) : Disc := ((c i).centre, (c i).depth)
  have lp : 0 < Real.log ℓ := Real.log_pos SteinbergRankThree.Bop.one_lt
  choose q eq using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ (v := fun e : A.holes => Finsupp.single (Disc.real e) (1 : ℝ))).1
    (show μ (d i).real ∈ _ by convert (sweeps _).mem; rw [Finsupp.supported_eq_span_single, image_image, image_eq_range]; rfl)
  let β (i) : Rim →₀ ℝ := -∑ e : A.holes, .single ⟨e.1.1, e.1.2, A.pos.trans (h.holes _ e.2).1⟩ (q i e)
  let b (i) := (1 - ∑ e, q i e) * lg (pw A.depth)
  let g (i x) := potential (pw A.depth) x (Finsupp.single (d i).real (1 : ℝ) - μ (d i).real) / Real.log ℓ
  have form (i x) : g i x = b i - Real.logb ℓ (spread (d i).real x) + ∑ e, q i e * Real.logb ℓ (spread (Disc.real e) x) := by
    simp [-Finset.univ_eq_attach, g, b, ← eq, lg, Real.logb, mul_sub, ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div]; ring
  have point (i y) : b i + level y (.single (c i) 1 + β i) = g i (y, 0) := by simp [form, β, spread_point, Rim.size, d, lg]; ring
  obtain ⟨ν, pos, inside⟩ := (eventually_all.2 fun i => show ∀ᶠ ν in 𝓝 0, A.Holds ν (c i) from by
    exact (((continuous_pw.comp (continuous_const_add _)).tendsto 0).eventually_const_le (by simpa [Rim.size, nnnorm_swap A.centre] using ⟨(h.inside i).2, (h.inside i).1⟩)).and
      (A.holes.eventually_all.2 fun e m => ((continuous_pw.comp (continuous_sub_left _)).tendsto 0).eventually_le_const
        (by simpa [Rim.size, nnnorm_swap] using ((h.inside i).3 e m).symm))).exists_gt
  have mem (e) (m : e ∈ A.holes) : e.1 ∈ insert A.centre (A.holes.image (·.1) ∪ Finset.univ.image (c · |>.centre)) :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))
  refine ⟨β, b, fun i => neg_mem (sum_mem fun e _ => Finsupp.single_mem_supported _ _ fun y k => by simpa using k.2 _ e.2), fun i η p => ?_,
    insert A.centre (A.holes.image (·.1) ∪ Finset.univ.image (c · |>.centre)), by simp, .of fun i j => g j (d i).real,
    congrArg (· / Real.log ℓ) ((sweeps (d 0).real).symm (sweeps (d 1).real)), div_ne_zero (((sweeps (d 1).real).symm (sweeps (d 0).real)).trans_ne ne) lp.ne', ν, pos, fun {i y} k =>
    ⟨⟨(k _ (by simp)).trans_le (inside i).1, fun e m => ((inside i).2 e m).trans (k _ (mem e m)).ge⟩, fun j => ?_⟩⟩
  · filter_upwards [h.eventually_edge i, ((continuous_abs.const_mul (1 + ∑ e, |q i e| : ℝ)).tendsto (0 : ℝ)).eventually_le_const (u := η) (by simpa)] with ν edge small y m
    obtain ⟨e, mem, near⟩ := edge y m
    have zero : g i (Disc.real e) = 0 := by
      obtain rfl | m := mem
      · have this (x : Disc) (k : A.depth < x.2 ∧ ‖x.1 - A.centre‖₊ < pw A.depth) : spread x.real (Disc.real (A.centre, A.depth)) = pw A.depth := by
          rw [spread_disc, nnnorm_swap, max_eq_right (max_le k.2.le (by simp [k.1.le]))]
        simp [form, this _ ⟨(h.inside i).1, (h.inside i).2⟩, this _ (h.holes _ (Subtype.prop _)), d, b, lg, ← Finset.sum_mul]; ring
      · exact div_eq_zero_iff.2 (.inl ((sweeps _).eq _ ⟨e, m, rfl⟩))
    rw [point, ← sub_eq_self (a := g i (y, 0)) |>.2 zero, form, form, add_sub_add_comm, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    grw [abs_add_le, abs_sub_comm, near _ (.inl rfl), Finset.abs_sum_le_sum_abs, ← small, one_add_mul, Finset.sum_mul]
    gcongr with e; grw [← mul_sub, abs_mul, near _ (.inr e.2)]
  have this (x : Disc) (e : ‖y - x.1‖₊ = (c i).size x.1) : spread x.real (y, 0) = spread x.real (d i).real := by
    rw [spread_point, spread_disc, e, Rim.size, max_right_comm, nnnorm_swap]
  rw [point, Matrix.of_apply, form, form, this _ (k _ (by simp [d]))]; exact congrArg _ (Finset.sum_congr rfl fun e _ => by rw [this _ (k _ (mem _ e.2))])

omit h in
theorem exists_geometry {lo hi : ℝ≥0} (h : ∀ i, (c i).size 0 ∈ Ioo lo hi) {Z : Set (Roots ℂ_[ℓ])} (fin : Z.Finite) :
    ∃ A, Nonempty (Geometry A c) ∧ ∀ y ∈ A.set 0, y ∉ Z ∧ ‖y‖₊ ∈ Ioo lo hi := by
  have clear {u v : ℝ≥0} (l : u < v) (one : v ≤ 1) : ∃ a b : ℚ, a < b ∧ u < pw b ∧ pw a < v ∧ ∀ y, Roots.log y = 0 ∨ y ∈ Z → ‖y‖₊ ∉ Icc (pw b) (pw a) := by
    obtain ⟨w, uw, wv⟩ := exists_between l
    obtain ⟨C, k, graphs⟩ := exists_compact_graphs (r := w) (wv.trans_le one)
    replace k := k.union fin.isCompact
    obtain ⟨x, ux, xw⟩ := exists_between uw
    obtain ⟨N, -, f, cover⟩ := k.finite_cover_balls (e := x) (NNReal.coe_pos.2 (zero_le.trans_lt ux))
    obtain ⟨r, i, n⟩ := (Ioo_infinite xw).exists_notMem_finite (f.image (‖·‖₊))
    obtain ⟨t, lt, free⟩ := exists_Ico_subset_of_mem_nhds (inter_mem (Iio_mem_nhds i.2) ((k.image continuous_nnnorm).isClosed.compl_mem_nhds (by
      rintro ⟨y, m, rfl⟩
      obtain ⟨z, j, near⟩ := mem_iUnion₂.1 (cover m)
      exact n ⟨z, j, by simpa using norm_far (z := 0) (x := y) (y := z) (by rw [sub_zero]; exact lt_trans (mem_ball_iff_norm'.1 near) i.1)⟩))) ⟨w, i.2⟩
    obtain ⟨a, ra, at'⟩ := exists_negPower_between lt
    obtain ⟨b, rb, ba⟩ := exists_negPower_between ra
    exact ⟨a, b, by simpa using ba, (ux.trans i.1).trans rb, lt_trans (free ⟨ra.le, at'⟩).1 wv, fun y o m =>
      have := free ⟨rb.le.trans m.1, m.2.trans_lt at'⟩; this.2 ⟨y, o.imp_left (graphs y · (le_of_lt this.1)), rfl⟩⟩
  simp only [Rim.size, zero_sub, nnnorm_neg] at h
  obtain ⟨a, a', aa, x, y, top⟩ := clear (u := Finset.univ.sup' Finset.univ_nonempty fun i => max ‖(c i).centre‖₊ (pw (c i).depth))
    ((Finset.sup'_lt_iff _).2 fun i _ => lt_min (h i).2 (max_lt (Roots.norm_lt_one _) (by simp [(c i).pos]))) (min_le_right hi 1)
  obtain ⟨b, b', bb, u, v, bot⟩ := clear (lt_min (h 0).1 (h 1).1) (inf_le_left.trans (max_le (Roots.norm_lt_one _).le (by simp [(c 0).pos.le])))
  obtain ⟨A, n, k⟩ := exists_network (c := fun i => ((c i).centre, (c i).depth)) (a := a) (by simpa using y.trans_le inf_le_right)
    (fun i => by simpa [and_comm] using ((Finset.sup'_lt_iff _).1 x i (by simp)).trans (powNeg_lt_powNeg_iff.2 (Rat.cast_lt.2 aa)))
    (Fin.forall_fin_two.2 (by simpa [or_comm] using v.le)) bb fin fun y o => ⟨fun e => top y o (by simp [e, aa.le]), bot y o⟩
  exact ⟨A, n.geometry, fun z i => (k z i).imp_right fun k => ⟨u.trans_le k.1, k.2.trans_lt (y.trans_le inf_le_left)⟩⟩

end SteinbergForms.Filling.Stokes
