import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestSumOfCopies

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory Filter Topology

section
variable {β γ : Type} [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [BoundedOrder γ] [RankLattice γ]

theorem integrates_sq (y : GaussianFoundations.Flag β) : Integrates (fun t => t * (rk (y t) - if t ≤ 0 then rk (⊤ : β) else 0)) (‖y‖ ^ 2 / 2) := by
  have e {a b : ℝ} (l : a ≤ b) : Integrates ((Set.Ioc a b).indicator fun t => t) ((b ^ 2 - a ^ 2) / 2) :=
    ⟨continuous_id.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, by
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le l, integral_id]⟩
  refine (integrates_swap (P := y.law) (f := fun _ => 1) (X := (· ^ 2 / 2)) (k := fun x t => t * ((if t ≤ x then 1 else 0) - if t ≤ 0 then 1 else 0))
    (measurable_snd.mul (.sub (.ite (by measurability) (by fun_prop) (by fun_prop)) (.ite (by measurability) (by fun_prop) (by fun_prop))))
    (by fun_prop) (by grind) (fun x => ?_) (by fun_prop)).congr (fun t => ?_) (by simp [norm_sq, integral_div])
  · obtain l | l := le_total 0 x
    exacts [(e l).congr (by grind [Set.indicator]) (by simp), ((e l).mul (-1)).congr (by grind [Set.indicator]) (by ring)]
  · simp only [one_mul, show ∀ x, (if t ≤ x then (1 : ℝ) else 0) = (Set.Ici t).indicator (fun _ => 1) x by simp [Set.indicator]]
    rw [integral_const_mul, integral_sub ((integrable_const _).indicator measurableSet_Ici) (by fun_prop), integral_indicator measurableSet_Ici]
    simp [Set.indicator]

theorem integrates_d2 (a y z : GaussianFoundations.Flag β) : Integrates (fun t => gain a t (y t) - gain a t (z t)) ((d2 a z ^ 2 - d2 a y ^ 2) / 2) :=
  (((integrates_pair a y).sub (integrates_sq y)).sub ((integrates_pair a z).sub (integrates_sq z))).congr
    (fun _ => by unfold gain; ring) (by simp only [d2_sq]; ring)

theorem Mesh.exists_raise (m : Mesh β) (ρ : Map β γ) (a : GaussianFoundations.Flag γ) {Y : m.F → β} (h : ∀ c : m.F, m.M (c + m.η) ≤ Y c ∧ Y c ≤ m.M c) :
    ∃ G : GaussianFoundations.Flag β, ∑ c : m.F, m.η * (gain a (c + m.η) (ρ (Y c)) - gain a (c + m.η) (ρ (m.M (c + m.η)))) ≤
      (d2 a (m.M.map ρ) ^ 2 - d2 a (G.map ρ) ^ 2) / 2 := by
  have pos := m.pos
  have gap (c d : m.F) := m.gap c c.2 d d.2
  obtain ⟨u, lu⟩ := m.F.bddBelow
  have (s : Finset m.F) : ∃ G : GaussianFoundations.Flag β, ∀ t, G t = m.M t ⊔ s.sup fun c => if t ≤ c + m.η then Y c else ⊥ := by
    induction s using Finset.induction with
    | empty => exact ⟨m.M, by simp⟩
    | insert c s _ ih =>
      obtain ⟨G, e⟩ := ih
      have p : 0 < c + m.η - u := by linarith [lu c.2]
      refine ⟨((c + m.η - u) • ind (Y c)).shift u ⊔ G, fun t => ?_⟩
      by_cases l : t ≤ u
      · simp [e, lawSupportedIn_Ici_iff.1 (m.scores.mono fun _ k => l.trans (lu k))]
      · simp [e, GaussianFoundations.Flag.smul_apply _ p, ind_apply, div_le_iff₀ p, l, sup_left_comm]
  obtain ⟨G, e⟩ := this .univ
  refine ⟨G, (Integrates.sum _ fun c : m.F => (⟨(continuous_const (y := gain a (c + m.η) (ρ (Y c)) - gain a (c + m.η) (ρ (m.M (c + m.η))))
    |>.integrableOn_Ioc (a := c.1) (b := c + m.η)).integrable_indicator measurableSet_Ioc, by simp [pos.le]⟩ : Integrates _ _)).le (integrates_d2 ..) fun t => ?_⟩
  simp only [GaussianFoundations.Flag.map_apply]
  by_cases! k : ∃ c : m.F, t ∈ Set.Ioc c.1 (c + m.η)
  · obtain ⟨c, k⟩ := k
    have eM : m.M t = m.M (c + m.η) := m.scores.step_eq fun x j => by have := gap c ⟨x, j⟩; grind
    have eG : G t = Y c := by
      rw [e, eM]
      refine le_antisymm (sup_le (h c).1 (Finset.sup_le fun d _ => ?_)) (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ c) (by simp [k.2])))
      split_ifs; swap; exact bot_le
      obtain rfl | n := eq_or_ne d c
      exacts [le_rfl, (h d).2.trans ((m.M.antitone (by have := gap c d; have := gap d c; grind)).trans (h c).1)]
    rw [Fintype.sum_eq_single c fun d n => Set.indicator_of_notMem (by have := gap c d; have := gap d c; grind) _, Set.indicator_of_mem k, eM, eG]
    unfold gain; nlinarith [k.2, rk_mono (ρ.mono (h c).1)]
  · have : G t = m.M t := (e t).trans <| sup_eq_left.2 <| Finset.sup_le fun c _ => by
      split_ifs; exacts [(h c).2.trans (m.M.antitone (by have := k c; grind)), bot_le]
    simp [this, Set.indicator_of_notMem (k _)]

end

variable {L : Lin} [Ranked L] {ι α C : Type} [Finite ι] [Finite α] [Fintype C] [LinearOrder C]

omit [Ranked L] in
private theorem mem_ite {p : Prop} [Decidable p] {x} : x ∈ (if p then ⊤ else ⊥ : L.Sub α) ↔ (¬p → x = 0) := by split_ifs <;> simp [*]

def leading (U : L.Sub (C × α)) (c : C) : L.Sub α := (U ⊓ pi fun d => if d ≤ c then ⊤ else ⊥).map (.pull (c, ·))

omit [Ranked L] in
theorem mem_leading {U : L.Sub (C × α)} {c y} : y ∈ leading U c ↔ ∃ x ∈ U, (∀ d > c, ∀ i, x (d, i) = 0) ∧ (fun i => x (c, i)) = y := by
  simp [leading, mem_ite, funext_iff, and_assoc]

theorem sum_leading (U : L.Sub (C × α)) : ∑ c, rk (leading U c) = rk U := by
  have (s : Finset C) (h : ∀ c ∈ s, ∀ d ≤ c, d ∈ s) : ∑ c ∈ s, rk (leading U c) = rk (U ⊓ pi fun d => if d ∈ s then ⊤ else ⊥) := by
    induction s using Finset.induction_on_max with
    | empty => exact (rk_nonneg _).antisymm ((rk_mono inf_le_right).trans (by simp))
    | insert c s l ih =>
      have e d : d ∈ s ↔ d < c := by have := h c (by simp) d; grind
      simp only [Finset.sum_insert (show c ∉ s by grind), ih (by grind), show ∀ d, d ∈ insert c s ↔ d ≤ c by grind, e]
      rw [eq_comm, ← rk_exact (.pull (c, ·)), add_comm, leading]; congr 2; ext; simp [mem_ite, funext_iff]; grind
  rw [this _ (by simp)]; congr; ext; simp

theorem rk_inf_right_le (X : C → L.Sub (ι × α)) (U : L.Sub (C × α)) : rk (block X ⊓ U.right ι) ≤ ∑ c, rk (X c ⊓ (leading U c).right ι) := by
  rw [← rk_reindex (κ := C × ι × α) ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩, ← sum_leading]
  refine Finset.sum_le_sum fun c _ => rk_mono fun y m => ?_
  obtain ⟨x, k, z, rfl⟩ := mem_leading.1 m
  replace m := mem_inf.1 (mem_reindex.1 k)
  rw [mem_block, mem_right] at m; exact ⟨m.1 c, mem_right.2 fun i => mem_leading.2 ⟨_, m.2 i, fun d l _ => z d l _, rfl⟩⟩

namespace Mesh
variable [Nonempty α] (m : Mesh (L.Sub α)) (a : GaussianFoundations.Flag (L.Sub (ι × α)))

theorem exists_graded (Y : m.sub.lin.Sub Unit) : ∃ Z : m.F → L.Sub α, (∀ c : m.F, m.M (c + m.η) ≤ Z c ∧ Z c ≤ m.M c) ∧
    Nat.card α * (m.grade a).meanOn (Y.pow ι) ≤ ∑ c : m.F, (gain a c ((Z c).right ι) - gain a c ((m.M (c + m.η)).right ι)) := by
  obtain ⟨U, e⟩ : Repeated (m.sub.lift Y) := repeated_iff.2 (by ext; simp [Unique.forall_iff])
  have lo : m.sub.bot ≤ U := by simpa [← e] using diagonal.mono (m.sub.le_lift Y)
  have hi : U ≤ m.sub.top := by simpa [← e] using diagonal.mono (m.sub.lift_le Y)
  refine ⟨leading U, fun c => ⟨fun x k => mem_leading.2 ⟨fun p => if p.1 = c then x p.2 else 0, lo (mem_pi.2 fun d => by by_cases h : d = c <;> simp [h, k]),
    fun d l => by simp [l.ne'], by simp⟩, fun y k => by obtain ⟨x, j, -, rfl⟩ := mem_leading.1 k; exact mem_pi.1 (hi j) c⟩, ?_⟩
  refine ((integrates_meanOn ..).mul _).le (.sum _ fun c => (integrates_gain ..).sub (integrates_gain ..)) fun t => ?_
  have r := m.sub.rk_lift Y
  rw [← e, repeats_apply, rk_right, ← sum_leading U, m.size_sub, show rk m.sub.bot = _ from rk_pi _] at r
  have l : m.sub.lift (Y.pow ι) ≤ U.right ι := fun x k => by
    obtain ⟨u, j, rfl⟩ := (m.sub.mem_lift _).1 k
    exact mem_right.2 fun i => mem_right.1 (e.ge ((m.sub.flat_mem_lift Y (t := fun _ => u i)).2 (mem_pow.1 j i))) ()
  have q := m.sub.rk_induce (m.sub.lift (Y.pow ι) ⊓ block fun c : m.F => a (t + c))
  rw [m.sub.induce_inf (m.sub.le_lift _), m.sub.induce_lift, ← grade_apply, inf_comm, m.size_sub, inf_comm (m.sub.lift _), inf_assoc, inf_assoc,
    inf_eq_left.2 (m.sub.lift_le (Y.pow ι)), inf_eq_right.2 (m.sub.le_lift (Y.pow ι)), show m.sub.bot.right ι = _ from right_pi _, block_inf, rk_block] at q
  have := (rk_mono (inf_le_inf_left _ l)).trans (rk_inf_right_le (fun c : m.F => a (t + c)) U)
  simp only [Nat.card_unique, Nat.cast_one] at r
  split_ifs <;> simp only [Finset.sum_sub_distrib, rk_right, rk_pow, ← Finset.mul_sum]
  exacts [by linear_combination q + this + Nat.card ι * r, by linarith]

end Mesh

variable [Nonempty ι] [Complete L] (a : GaussianFoundations.Flag (L.Sub (ι × α)))

def depth : ℝ := d2 a ((average a).map (repeats ι)) ^ 2

theorem depth_le (F : GaussianFoundations.Flag (L.Sub α)) : depth a ≤ d2 a (F.map (repeats ι)) ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans (d2_average a F)

variable [Nonempty α] (m : Mesh (L.Sub α)) {a} {e : ℝ}

theorem Mesh.semistable (h : d2 a (m.M.map (repeats ι)) ^ 2 ≤ depth a + e * m.η * (Nat.card ι * Nat.card α)) (Y : m.sub.lin.Sub Unit) :
    (m.grade a).meanOn (Y.pow ι) ≤ (e / 2 + m.η) * Nat.card ι := by
  obtain ⟨Z, k, l⟩ := m.exists_graded a Y
  obtain ⟨G, g⟩ := m.exists_raise (repeats ι) a k
  have r := m.rk_sub; simp only [rk_pi] at r
  have := (Finset.sum_le_sum fun c _ => rk_mono (k c).2).trans_eq (eq_add_of_sub_eq r)
  have s c X : gain a (c + m.η) (repeats ι X) = gain a c (X.right ι) - m.η * Nat.card ι * rk X := by simp [gain]; ring
  simp only [s, ← Finset.mul_sum, Finset.sum_sub_distrib] at g l
  have p := m.pos
  refine le_of_mul_le_mul_left ?_ (mul_pos p (Nat.cast_pos.2 (Nat.card_pos (α := α))))
  linear_combination m.η * l + g + (h + depth_le a G) / 2 + m.η ^ 2 * Nat.card ι * this

theorem Mesh.abs_mean (h : d2 a (m.M.map (repeats ι)) ^ 2 ≤ depth a + e * m.η * (Nat.card ι * Nat.card α)) :
    |(m.grade a).mean| ≤ (e / 2 + m.η) * Nat.card ι := by
  refine abs_le.2 ⟨?_, le_of_eq_of_le (by rw [← meanOn_top]; congr; ext; simp) (m.semistable h ⊤)⟩
  have := depth_le a (m.M.shift (-(2 * m.η)))
  rw [map_shift, d2_sq, pair_shift_right, norm_shift_sq, rk_top, Nat.card_prod, Nat.cast_mul] at this; rw [d2_sq] at h
  have p := m.pos
  have z := sub_nonneg.2 (depth_le a m.M); rw [d2_sq] at z
  refine le_of_mul_le_mul_left ?_ (mul_pos p (Nat.cast_pos.2 (Nat.card_pos (α := α))))
  linear_combination (this + z) / 4 + h / 2 - m.η * m.mean_grade a

end Maass.HardSubspace₂.Copies
