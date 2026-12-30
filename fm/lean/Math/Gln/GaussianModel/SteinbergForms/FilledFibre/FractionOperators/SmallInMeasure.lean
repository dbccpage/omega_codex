import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c e : Bop K} {θ ε δ s t : ℝ} {S : Set Site} {α : Type*}

def Deep (t : ℝ) (a : Bop K) : Prop := ‖a‖ ≤ (ℓ : ℝ) ^ (-t)

theorem deep_iff : Deep t a ↔ a.lattice ≤ ball t := norm_le_iff
@[simp] theorem deep_zero_iff : Deep 0 a ↔ ‖a‖ ≤ 1 := by simp [Deep]
theorem exists_deep (a : Bop K) : ∃ t, Deep t a := a.exists_divisible.imp fun _ => norm_le_iff.2

namespace Deep

protected theorem zero : Deep t (0 : Bop K) := norm_le_iff.2 .zero
protected theorem one : Deep 0 (1 : Bop K) := by simp
protected theorem power (t : ℝ) : Deep t (power K t).1 := (norm_power t).le

theorem power_inv (t : ℝ) : Deep (-t) (power K t)⁻¹.1 := deep_iff.2 <| by
  have := lattice_mul (power K t).1 (power K t)⁻¹.1
  simp only [Units.mul_inv, lattice_one, val_power, act_scalarMap] at this
  simpa using congr(twist (-t) $this).ge

theorem mono (h : Deep t a) (l : s ≤ t := by linarith) : Deep s a := norm_le_iff.2 ((norm_le_iff.1 h).mono l)
protected theorem add (h : Deep t a) (k : Deep t b) : Deep t (a + b) := norm_le_iff.2 ((norm_le_iff.1 h).add (norm_le_iff.1 k))
protected theorem neg (h : Deep t a) : Deep t (-a) := by rwa [Deep, norm_neg]
protected theorem sub (h : Deep t a) (k : Deep t b) : Deep t (a - b) := sub_eq_add_neg a b ▸ h.add k.neg
protected theorem perm (h : Deep t a) (g : Equiv.Perm Site) : Deep t (g • a) := by rwa [Deep, norm_perm]

protected theorem mul (h : Deep s a) (k : Deep t b) (l : θ ≤ s + t := by linarith) : Deep θ (a * b) :=
  norm_le_iff.2 (((norm_le_iff.1 h).mul (norm_le_iff.1 k)).mono l)

protected theorem sum {F : Finset α} {a : α → Bop K} (h : ∀ j ∈ F, Deep t (a j)) : Deep t (∑ j ∈ F, a j) :=
  Finset.sum_induction _ (Deep t) (fun _ _ => .add) .zero h

theorem of_eq (h : Deep t a) (e : a = b) : Deep t b := e ▸ h

end Deep

structure IsProj (e : Bop K) : Prop where
  deep : Deep 0 e
  idem : e * e = e

theorem IsProj.compl (h : IsProj e) : IsProj (1 - e) := ⟨Deep.one.sub h.deep, by simp [mul_sub, sub_mul, h.idem]⟩
theorem IsProj.one : IsProj (1 : Bop K) := ⟨.one, mul_one _⟩
theorem IsProj.perm (h : IsProj e) (g : Equiv.Perm Site) : IsProj (g • e) := ⟨h.deep.perm g, by rw [← smul_mul', h.idem]⟩

theorem IsProj.mul (h : IsProj e) (k : IsProj a) (c : Commute e a) : IsProj (e * a) :=
  ⟨h.deep.mul k.deep, by rw [c.symm.mul_mul_mul_comm, h.idem, k.idem]⟩

theorem mul_eq_of_range_le (i : e * e = e) (l : (val a).range ≤ (val e).range) : e * a = a := ext <| Lin.Map.ext fun x => by
  obtain ⟨y, h⟩ : ∃ y, val e y = val a x := by simpa using l (x := val a x) (by simp)
  change val e (val a x) = _
  rw [← h]; exact congr(val $i y)

theorem exists_left_proj (a : Bop K) : ∃ e, IsProj e ∧ e.rank = a.rank ∧ e * a = a :=
  let ⟨e, n, i, r⟩ := exists_proj (val a).range; ⟨e, ⟨by simpa, i⟩, congrArg rk r, mul_eq_of_range_le i r.ge⟩

theorem exists_right_proj (a : Bop K) : ∃ e, IsProj e ∧ e.rank = a.rank ∧ a * e = a := by
  obtain ⟨e, n, i, r⟩ := exists_proj (val a).ker
  have z : a * e = 0 := ext <| Lin.Map.ext fun x => by simpa using r.le (x := val e x) (by simp)
  refine ⟨1 - e, .compl ⟨by simpa, i⟩, ?_, by simp [mul_sub, z]⟩
  have := (val a).rk_ker_add_range
  rw [rank_one_sub i, rank, rank, r]; simp only [Nat.card_unique, Nat.cast_one] at this; linarith

theorem IsProj.lattice (h : IsProj e) : e.lattice = lat (val e).range := by
  refine le_antisymm (le_inf (by simpa using le_sub_span e.lattice) (deep_iff.1 h.deep)) ?_
  obtain ⟨a, l⟩ := exists_lattice (lat (val e).range)
  rw [← l, ← mul_eq_of_range_le (a := a) h.idem (by rw [← span_lattice, l]; simp)]
  exact lattice_mul_le _ (norm_le_one_iff.2 (l ▸ inf_le_right))

def count (t : ℝ) (a : Bop K) : ℝ := rk (lead t a.lattice)

theorem lattice_within_ball (a : Bop K) (t : ℝ) : a.lattice ≲ ball t := by have := a.lattice_within; within

theorem count_nonneg (t) (a : Bop K) : 0 ≤ a.count t := rk_nonneg _
theorem count_mono (a : Bop K) (l : s ≤ t) : a.count s ≤ a.count t := monotone_rk_lead _ l
theorem count_le_rank (t) (a : Bop K) : a.count t ≤ a.rank := by simpa [count, rank] using rk_lead_le t a.lattice
theorem count_le_of_lattice (l : a.lattice ≤ b.lattice) (t) : a.count t ≤ b.count t := rk_mono (lead_mono le_rfl l)
theorem len_le_of_lattice (l : a.lattice ≤ b.lattice) (t) : a.len t ≤ b.len t := len_mono_left l _ (b.lattice_within_ball t)
@[simp] theorem count_perm (g : Equiv.Perm Site) (t) (a : Bop K) : (g • a).count t = a.count t := by simp [count]
@[simp] theorem count_neg (t) (a : Bop K) : (-a).count t = a.count t := by simp [count]
@[simp] theorem len_neg (t) (a : Bop K) : (-a).len t = a.len t := by simp [Bop.len]
@[simp] theorem len_perm (g : Equiv.Perm Site) (t) (a : Bop K) : (g • a).len t = a.len t := by simpa [Bop.len] using len_move g a.lattice (ball t)
theorem len_eq_zero_iff : a.len t = 0 ↔ Deep t a := (len_eq_zero (a.lattice_within_ball t)).trans deep_iff.symm
theorem Deep.len (h : Deep t a) : a.len t = 0 := len_eq_zero_iff.2 h

theorem len_sub_len_mem (a : Bop K) (l : s ≤ t) : a.len t - a.len s ∈ Set.Icc ((t - s) * a.count s) ((t - s) * a.count t) := by
  obtain rfl | l := l.eq_or_lt; · simp
  obtain ⟨x, y⟩ := slope_len_ball a.lattice l a.lattice_within
  exact ⟨(le_div_iff₀' (sub_pos.2 l)).1 x, (div_le_iff₀' (sub_pos.2 l)).1 y⟩

theorem mul_count_le (a : Bop K) (l : s ≤ t) : (t - s) * a.count s ≤ a.len t := by linarith [(a.len_sub_len_mem l).1, a.len_nonneg s]
theorem Deep.len_le (h : Deep s a) (l : s ≤ t) : a.len t ≤ (t - s) * a.count t := by simpa [h.len] using (a.len_sub_len_mem l).2

theorem len_depth_mono (a : Bop K) (l : s ≤ t) : a.len s ≤ a.len t := by
  linarith [(a.len_sub_len_mem l).1, mul_nonneg (sub_nonneg.2 l) (a.count_nonneg s)]

theorem IsProj.count (h : IsProj e) (l : 0 ≤ t) : e.count t = e.rank := by rw [Bop.count, h.lattice, lead_lat _ l]; exact red.rk_eq _
theorem IsProj.len (h : IsProj e) (l : 0 ≤ t) : e.len t = t * e.rank := by rw [Bop.len, h.lattice, len_lat_ball _ l]; rfl

theorem Deep.lattice_mul_le (h : Deep s b) (a : Bop K) : (a * b).lattice ≤ twist s a.lattice := by
  rw [lattice_mul, Bop.lattice.eq_1 a, ← act_ball]; exact act_mono _ (deep_iff.1 h)

theorem Deep.len_mul_right (h : Deep s b) (a : Bop K) (l : θ ≤ t + s := by linarith) : (a * b).len θ ≤ a.len t := by
  have := a.lattice_within
  refine ((a * b).len_depth_mono l).trans ((len_mono_left (h.lattice_mul_le a) _).trans ?_)
  rw [len_twist_left s a.lattice (ball _)]; simp [Bop.len]

theorem Deep.len_mul_left (h : Deep s b) (a : Bop K) (l : θ ≤ t + s := by linarith) : (b * a).len θ ≤ a.len t := by
  have w := a.lattice_within_ball t
  rw [Bop.len, lattice_mul]
  exact (len_mono_right _ (((norm_le_iff.1 h).act_le t).trans (by gcongr)) (w.act _)).trans (len_act_le _ _ _ w)

theorem len_sub_le (θ) (a b : Bop K) : (a - b).len θ ≤ a.len θ + b.len θ := by simpa [sub_eq_add_neg] using len_add_le (θ := θ) a (-b)
theorem len_le_add (θ) (a b : Bop K) : a.len θ ≤ b.len θ + (a - b).len θ := by simpa using len_add_le (θ := θ) b (a - b)

theorem exists_right_inverse (a : Bop K) (t : ℝ) : ∃ b, Deep (-t) b ∧ IsProj (a * b) ∧ b * (a * b) = b ∧ (a * b).rank = a.count t ∧
    Deep t (a - a * b * a) := by
  obtain ⟨X, h⟩ := exists_isStage t a.lattice
  obtain ⟨e, n, i, rfl⟩ := exists_proj X
  have p : IsProj e := ⟨by simpa, i⟩
  obtain ⟨c, m, k⟩ := (lattice_le_iff (a := (power K t).1 * e) (b := a)).1 (by simpa [lattice_mul, p.lattice] using h.low)
  have q : a * (c * (power K t)⁻¹.1 * e) = e := by
    rw [← mul_assoc, ← mul_assoc, ← k, ((on_power ∅ t).central e).eq, Units.mul_inv_cancel_right, i]
  refine ⟨_, ((deep_zero_iff.2 m).mul (θ := -t) (.power_inv t)).mul p.deep, q.symm ▸ p, by rw [q, mul_assoc, i], ?_, deep_iff.2 ?_⟩
  · rw [q, count, ← h.red_eq]; exact (red.rk_eq _).symm
  rw [q, ← one_sub_mul, lattice_mul]
  refine (act_mono _ (h.high.trans (sup_le_sup_right inf_le_right _))).trans ?_
  rw [act_sup, act_sub, ← range_mul, one_sub_mul, i]
  simpa using (norm_le_iff.1 p.compl.deep).act_le t

def Small (θ ε : ℝ) (a : Bop K) : Prop := ∃ b : Bop K, Deep θ (a - b) ∧ b.rank ≤ ε

theorem Deep.small (h : Deep θ a) (l : 0 ≤ ε := by positivity) : Small θ ε a := ⟨0, by simpa, by simpa⟩
theorem small_of_rank (l : a.rank ≤ ε) : Small θ ε a := ⟨a, by simpa using .zero, l⟩

theorem small_count (t) (a : Bop K) : Small t (a.count t) a :=
  let ⟨_, _, _, _, r, d⟩ := a.exists_right_inverse t; ⟨_, d, r ▸ rank_mul_le_left ..⟩

namespace Small

theorem nonneg (h : Small θ ε a) : 0 ≤ ε := let ⟨b, _, r⟩ := h; b.rank_nonneg.trans r
theorem mono (h : Small t δ a) (l : θ ≤ t := by linarith) (k : δ ≤ ε := by linarith) : Small θ ε a := h.imp fun _ h => ⟨h.1.mono l, h.2.trans k⟩
theorem of_eq (h : Small θ ε a) (e : a = b) : Small θ ε b := e ▸ h
protected theorem neg (h : Small θ ε a) : Small θ ε (-a) := let ⟨b, d, r⟩ := h; ⟨-b, d.neg.of_eq (by abel), by simpa⟩
protected theorem symm (h : Small θ ε (a - b)) : Small θ ε (b - a) := h.neg.of_eq (neg_sub ..)

protected theorem perm (h : Small θ ε a) (g : Equiv.Perm Site) : Small θ ε (g • a) :=
  let ⟨b, d, r⟩ := h; ⟨g • b, (d.perm g).of_eq (smul_sub ..), by simpa⟩

protected theorem add (h : Small θ ε a) (k : Small θ δ b) : Small θ (ε + δ) (a + b) :=
  let ⟨x, d, r⟩ := h; let ⟨y, e, s⟩ := k; ⟨x + y, (d.add e).of_eq (by abel), (rank_add_le ..).trans (add_le_add r s)⟩

protected theorem sub (h : Small θ ε a) (k : Small θ δ b) : Small θ (ε + δ) (a - b) := sub_eq_add_neg a b ▸ h.add k.neg
protected theorem trans (h : Small θ ε (a - b)) (k : Small θ δ (b - c)) : Small θ (ε + δ) (a - c) := (h.add k).of_eq (by abel)

protected theorem sum {F : Finset α} {a : α → Bop K} {ε : α → ℝ} (h : ∀ j ∈ F, Small θ (ε j) (a j)) : Small θ (∑ j ∈ F, ε j) (∑ j ∈ F, a j) := by
  induction F using Finset.cons_induction with
  | empty => simpa using Deep.zero.small le_rfl
  | cons j F _ k => simp only [Finset.sum_cons, Finset.forall_mem_cons] at h ⊢; exact h.1.add (k h.2)

theorem mul_left (h : Small t ε a) (k : Deep s c) (l : θ ≤ s + t := by linarith) : Small θ ε (c * a) :=
  let ⟨b, d, r⟩ := h; ⟨c * b, (k.mul d l).of_eq (mul_sub ..), (rank_mul_le_right ..).trans r⟩

theorem mul_right (h : Small t ε a) (k : Deep s c) (l : θ ≤ t + s := by linarith) : Small θ ε (a * c) :=
  let ⟨b, d, r⟩ := h; ⟨b * c, (d.mul k l).of_eq (sub_mul ..), (rank_mul_le_left ..).trans r⟩

theorem exists_off (h : Small θ ε a) (c : S.Countable) (o : a.On Sᶜ) : ∃ b : Bop K, b.On Sᶜ ∧ Deep θ (a - b) ∧ b.rank ≤ ε := by
  obtain ⟨b, d, r⟩ := h
  obtain ⟨g, f, k⟩ := exists_perm_off c (fun _ : Unit => a) (fun _ => o) fun _ : Unit => b
  exact ⟨_, k (), (d.perm g).of_eq (by rw [smul_sub, f ()]), by simpa⟩

theorem exists_left (h : Small θ ε a) : ∃ e, IsProj e ∧ e.rank ≤ ε ∧ Deep θ ((1 - e) * a) := by
  obtain ⟨b, d, r⟩ := h
  obtain ⟨e, p, s, k⟩ := b.exists_left_proj
  exact ⟨e, p, s ▸ r, (p.compl.deep.mul (θ := θ) d).of_eq (by simp [mul_sub, sub_mul, k])⟩

theorem exists_right (h : Small θ ε a) : ∃ e, IsProj e ∧ e.rank ≤ ε ∧ Deep θ (a * (1 - e)) := by
  obtain ⟨b, d, r⟩ := h
  obtain ⟨e, p, s, k⟩ := b.exists_right_proj
  exact ⟨e, p, s ▸ r, (d.mul (θ := θ) p.compl.deep).of_eq (by rw [sub_mul, mul_one_sub b, k]; simp)⟩

theorem exists_left_off (h : Small θ ε a) (c : S.Countable) (o : a.On Sᶜ) : ∃ e, e.On Sᶜ ∧ IsProj e ∧ e.rank ≤ ε ∧ Deep θ ((1 - e) * a) := by
  obtain ⟨e, p, r, d⟩ := h.exists_left
  obtain ⟨g, f, k⟩ := exists_perm_off c (fun _ : Unit => a) (fun _ => o) fun _ : Unit => e
  exact ⟨_, k (), p.perm g, by simpa, (d.perm g).of_eq (by rw [smul_mul', smul_sub, smul_one, f ()])⟩

theorem count_le (h : Small θ ε a) (l : t < θ := by linarith) : a.count t ≤ ε := by
  obtain ⟨b, d, r⟩ := h
  have := (lattice_add_le b (a - b)).trans (sup_le_sup_left (deep_iff.1 d) _)
  rw [add_sub_cancel] at this
  exact (rk_mono (lead_le_of_le_sup_ball this l)).trans ((b.count_le_rank t).trans r)

theorem len_le (h : Small θ ε a) (d : Deep s a) (l : s ≤ θ := by linarith) : a.len θ ≤ (θ - s) * ε := by
  obtain ⟨e, p, r, k⟩ := h.exists_left
  have := len_add_le (θ := θ) (e * a) ((1 - e) * a)
  rw [← add_mul, add_sub_cancel, one_mul, k.len, add_zero] at this
  exact this.trans (((p.deep.mul (θ := s) d).len_le l).trans (mul_le_mul_of_nonneg_left ((count_le_rank ..).trans ((rank_mul_le_left ..).trans r)) (by linarith)))

theorem tensor (h : Small t ε a) (k : Deep s c) (n : S.Countable) (o : a.On Sᶜ) (p : c.On S) (l : θ ≤ t + s := by linarith) :
    Small θ (ε * c.rank) (a * c) :=
  let ⟨b, q, d, r⟩ := h.exists_off n o
  ⟨b * c, (d.mul k l).of_eq (sub_mul ..), q.rank_mul p disjoint_compl_left ▸ mul_le_mul_of_nonneg_right r c.rank_nonneg⟩

end Small

theorem small_of_len (l : a.len t ≤ (t - θ) * ε) (p : θ < t := by linarith) : Small θ ε a :=
  (small_count θ a).mono le_rfl (le_of_mul_le_mul_left ((a.mul_count_le p.le).trans l) (sub_pos.2 p))

theorem exists_small_of_count (l : a.count t < ε) : ∃ θ > t, Small θ ε a :=
  let ⟨θ, c, p⟩ := (((tendsto_rk_lead a.lattice t).eventually_lt_const l).and self_mem_nhdsWithin).exists; ⟨θ, p, (small_count θ a).mono le_rfl c.le⟩

theorem count_add_le (t) (a b : Bop K) : (a + b).count t ≤ a.count t + b.count t := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨x, l, h⟩ := exists_small_of_count (lt_add_of_pos_right (a.count t) (half_pos p))
  obtain ⟨y, m, k⟩ := exists_small_of_count (lt_add_of_pos_right (b.count t) (half_pos p))
  linarith [((h.mono inf_le_left le_rfl).add (k.mono inf_le_right le_rfl)).count_le (lt_min l m)]

theorem count_le_add (t) (a b : Bop K) : a.count t ≤ b.count t + (a - b).count t := by simpa using count_add_le t b (a - b)

theorem Deep.count_mul_left (h : Deep s b) (a : Bop K) (l : θ ≤ t + s := by linarith) : (b * a).count θ ≤ a.count t :=
  le_of_forall_gt_imp_ge_of_dense fun _ p => let ⟨x, _, k⟩ := exists_small_of_count p; (k.mul_left (θ := s + x) h).count_le

theorem Deep.count_mul_right (h : Deep s b) (a : Bop K) (l : θ ≤ t + s := by linarith) : (a * b).count θ ≤ a.count t :=
  le_of_forall_gt_imp_ge_of_dense fun _ p => let ⟨x, _, k⟩ := exists_small_of_count p; (k.mul_right (θ := s + x) h).count_le

end SteinbergRankThree.Bop
