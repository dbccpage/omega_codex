import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.LinearSystems

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations Maass RankTwoForms Filling Filter Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Fintype ι] [Fintype κ] (Y : Fibre n K) {D E F : Filling.Divisor n}
  {ε : ℝ}

theorem deg_mono (l : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact Finset.sum_nonneg fun w _ => smul_nonneg (sub_nonneg.2 (l w)) (Pi.single_nonneg.2 zero_le_one)

abbrev col (a : ι → P → Bop K) : P → K.Map Unit ι := ev (.of fun i _ => a i)

theorem rk_col_le (a : ι → P → Bop K) (y) : rk (col a y).range ≤ ∑ i, (a i y).rank := by
  refine (rk_mono fun _ m => ?_).trans ((rk_map_le (.pull (·, ())) _).trans (rk_pi _).le)
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
  exact Lin.Sub.mem_map.2 ⟨fun p => Bop.val (a p.1 y) x p.2, by simp, by ext; simp⟩

theorem Formula.excess_column_range_le {Y : Fibre n K} {S} (Φ : Formula Y S ι) (x w y) :
    exc (col x y).range (Φ.sub y) ≤ ∑ m, (∑ i, Φ.f m i y * x i y + ∑ k, Φ.h m k y * (w : Φ.κ → Y.Pt → Bop K) k y).rank := by
  rw [sub, excess_preimage_eq_excess_image₂, ← Lin.Map.image_comp]
  refine ((excess_mono₃ le_rfl (by rw [Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top)).trans
    (Lin.Map.excess_image_le_rk_sub _ ((ev Φ.h y).comp (-col w y)) _)).trans (le_of_eq_of_le ?_ (rk_col_le (fun m y => ∑ i, Φ.f m i y * x i y + ∑ k, Φ.h m k y * w k y) y))
  congr 2; ext; simp

abbrev Acts (D : Filling.Divisor n) (a : Y.Pt → Bop K) : Prop := a ∈ Y.forms D ∧ Off Y.sites a

theorem acts_zero : Acts Y D 0 := ⟨zero_mem _, (all Y _).zero_mem.2⟩
theorem acts_one (l : D ≤ E) : Acts Y (E - D) 1 := ⟨Y.forms_mono (sub_nonneg.2 l) (Y.const_mem 1), (all Y _).one_mem.2⟩

@[simp] theorem act_zero : Y.act D E 0 = 0 := by simpa using Y.act_add (acts_zero Y (D := E - D)).1 (acts_zero Y).1 (all Y _).zero_mem.2 (all Y _).zero_mem.2

def acts (D E : Filling.Divisor n) (g : Matrix κ ι (Y.Pt → Bop K)) : K.Map (ι × Fin (Y.dim D)) (κ × Fin (Y.dim E)) := .matrix fun k i => Y.act D E (g k i)

structure Sections (D : Filling.Divisor n) (A : Y.Pt → K.Sub ι) (Z : K.Sub (ι × Fin (Y.dim D))) : Prop where
  le : Z ≤ (Y.frame D).right ι
  solves : ∃ Φ : Formula Y Y.sites ι, (∀ y, Φ.sub y ≤ A y) ∧
    ∀ᶠ E in atTop, ∀ᶠ F in atTop, ∀ z ∈ Z, Φ.Holds (Y.act E F · ·) fun i => Y.act D E 1 fun p => z (i, p)

variable {Y}

namespace Acts

variable {a b : Y.Pt → Bop K}

theorem mem (h : Acts Y D a) : a ∈ all Y Y.sites := ⟨⟨D, h.1⟩, h.2⟩

theorem mul (h : Acts Y (F - E) a) (k : Acts Y (E - D) b) : Acts Y (F - D) (a * b) := ⟨by simpa using Y.mul_mem h.1 k.1, (mul_mem h.mem k.mem).2⟩

theorem act_act (h : Acts Y (F - E) a) (k : Acts Y (E - D) b) (v) : Y.act E F a (Y.act D E b v) = Y.act D F (a * b) v := by
  rw [Y.act_mul h.1 k.1 h.2 k.2]; rfl

theorem act_neg (h : Acts Y (E - D) a) : Y.act D E (-a) = -Y.act D E a :=
  eq_neg_of_add_eq_zero_left (by simp [← Y.act_add (neg_mem h.1) h.1 (neg_mem h.mem).2 h.2])

omit [Fintype ι]

theorem sum {a : ι → Y.Pt → Bop K} (h : ∀ i, Acts Y D (a i)) (s) : Acts Y D (∑ i ∈ s, a i) := ⟨sum_mem fun i _ => (h i).1, (sum_mem fun i _ => (h i).mem).2⟩

theorem act_sum {a : ι → Y.Pt → Bop K} (h : ∀ i, Acts Y (E - D) (a i)) (s) : Y.act D E (∑ i ∈ s, a i) = ∑ i ∈ s, Y.act D E (a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Y.act_add (h i).1 (sum h s).1 (h i).2 (sum h s).2, ih]

theorem eventually (h : Acts Y (F - D) a) : ∀ᶠ E in atTop, ∀ᶠ E' in atTop,
    ∀ v, Y.act E E' 1 (Y.act F E 1 (Y.act D F a v)) = Y.act E E' a (Y.act D E 1 v) := by
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop F] with E d f
  filter_upwards [eventually_ge_atTop E, eventually_mem h.mem E] with E' e m v
  rw [(acts_one Y f).act_act h, (acts_one Y e).act_act ((acts_one Y f).mul h), act_act ⟨m, h.2⟩ (acts_one Y d)]; simp

end Acts

namespace Sections

variable {A B : Y.Pt → K.Sub ι} {C : Y.Pt → K.Sub κ} {Z : K.Sub (ι × Fin (Y.dim D))} {Z' : K.Sub (κ × Fin (Y.dim E))} {g : Matrix κ ι (Y.Pt → Bop K)}

theorem mono (h : Sections Y D A Z) (l : ∀ y, A y ≤ B y) : Sections Y D B Z := ⟨h.le, h.solves.imp fun _ h => ⟨fun y => (h.1 y).trans (l y), h.2⟩⟩

theorem top : Sections Y D (fun _ => ⊤) ((Y.frame D).right ι) := ⟨le_rfl, .top, by simp, .of_forall fun _ => .of_forall fun _ _ _ => ⟨0, nofun⟩⟩

theorem bot : Sections Y D A ⊥ := ⟨bot_le, .bot, by simp, .of_forall fun _ => .of_forall fun _ _ m => ⟨0, by simp [Lin.Sub.mem_bot.1 m]⟩⟩

theorem eventually (m : ∀ k i, Acts Y (E - D) (g k i)) : ∀ᶠ F in atTop, ∀ᶠ F' in atTop, Y.act F F' (-1) = -Y.act F F' 1 ∧ ∀ z k,
    Y.act F F' 1 (Y.act E F 1 fun p => acts Y D E g z (k, p)) = ∑ i, Y.act F F' (g k i) (Y.act D F 1 fun p => z (i, p)) := by
  filter_upwards [eventually_all.2 fun p : κ × ι => (m p.1 p.2).eventually] with F h
  filter_upwards [eventually_all.2 h, eventually_ge_atTop F] with F' h l
  exact ⟨(acts_one Y l).act_neg, fun z k => by simp only [acts, Lin.Map.matrix_apply, ← Finset.sum_apply, map_sum, h (_, _)]⟩

theorem pull (h : Sections Y D A Z) (k : Sections Y E C Z') (m : ∀ k i, Acts Y (E - D) (g k i)) :
    Sections Y D (fun y => A y ⊓ (ev g y).preimage (C y)) (Z ⊓ (acts Y D E g).preimage Z') := by
  obtain ⟨l, Φ, a, h⟩ := h
  obtain ⟨-, Ψ, c, k⟩ := k
  refine ⟨inf_le_left.trans l, Φ.pull Ψ fun k i => (m k i).mem, fun y => by grw [Formula.sub_pull, a, c], ?_⟩
  filter_upwards [h, k, eventually m] with F h k e
  filter_upwards [h, k, e] with F' h k e z m
  exact (Formula.holds_pull _ _ (by simp)).2 ⟨_, _, h z m.1, k _ (Lin.Map.mem_preimage.1 m.2), by simp [e.1], by simp [e.1, e.2]⟩

theorem push (h : Sections Y D A Z) (k : Sections Y E C Z') (m : ∀ k i, Acts Y (E - D) (g k i)) :
    Sections Y E (fun y => C y ⊔ (ev g y).image (A y)) (Z' ⊔ (acts Y D E g).image Z) := by
  obtain ⟨-, Φ, a, h⟩ := h
  obtain ⟨l, Ψ, c, k⟩ := k
  refine ⟨sup_le l (Lin.Map.image_le_iff.2 fun z _ => Lin.Map.mem_preimage.2 (mem_right.2 fun k => ?_)), Φ.push Ψ fun k i => (m k i).mem,
    fun y => by grw [Formula.sub_push, a, c], ?_⟩
  · simp only [acts, Lin.Map.matrix_apply, ← Finset.sum_apply]
    exact sum_mem fun i _ => Lin.Map.mem_image.2 ⟨_, trivial, ((acts_one Y le_rfl).act_act (m k i) _).trans (by rw [one_mul])⟩
  filter_upwards [h, k, eventually m] with F h k e
  filter_upwards [h, k, e] with F' h k e _ m
  obtain ⟨v, b, _, n, rfl⟩ := Lin.Sub.mem_sup.1 m
  obtain ⟨z, mem, rfl⟩ := Lin.Map.mem_image.1 n
  refine (Formula.holds_push _ _ (by simp)).2 ⟨_, _, h z mem, k v b, fun k => ?_⟩
  simp only [Pi.add_apply, ← Pi.add_def (fun p => v (k, p)), map_add, e.1, Lin.Map.neg_apply, e.2]; abel

theorem solve (h : Sections Y D A Z) {E : κ → Filling.Divisor n} {g : Matrix ι κ (Y.Pt → Bop K)} (ample : ∀ k, (E k).Ample)
    (m : ∀ i k, Acts Y (D - E k) (g i k)) {j} {X} (l : X ≤ Y.frame (E j))
    (H : ∀ z ∈ X, ∃ w : ∀ k, Fin (Y.dim (E k)) → K.M, w j = z ∧ (fun p => ∑ k, Y.act (E k) D (g p.1 k) (w k) p.2) ∈ Z) (e : 0 < ε) :
    ∃ x : κ → Y.Pt → Bop K, (∀ k, x k ∈ Y.forms (E k)) ∧ Y.gauss.mean (fun y => exc (col (g.mulVec x) y).range (A y)) ≤ ε ∧
      rk X ≤ rk (Y.frame (E j)) * Y.gauss.mean (fun y => (x j y).rank) + ε := by
  obtain ⟨Φ, a, h⟩ := h.solves
  obtain ⟨F, h, d, big⟩ := (h.and ((eventually_ge_atTop D).and (eventually_ge_atTop (E j)))).exists
  obtain ⟨F', h, f, hid⟩ := (h.and ((eventually_all.2 fun m => eventually_all.2 fun i => eventually_mem (Φ.f_mem m i) F).and
    (eventually_all.2 fun m => eventually_all.2 fun i => eventually_mem (Φ.h_mem m i) F))).exists
  replace f (r i) : Acts Y (F' - F) (Φ.f r i) := ⟨f r i, (Φ.f_mem r i).2⟩
  have f' (r i) : Acts Y (F' - D) (Φ.f r i) := by simpa using (f r i).mul (acts_one Y d)
  obtain ⟨δ, d₀, small⟩ := exists_pos_mul_lt e (Fintype.card Φ.μ + 1)
  have : 0 ≤ Fintype.card Φ.μ * δ := by positivity
  obtain ⟨x, form, zero, rank⟩ := exists_solution Y (D := Sum.elim E fun _ => F) (F := F') (a := .fromCols (Φ.f * g) Φ.h) (j := .inl j)
    (Sum.forall.2 ⟨ample, fun _ k => (ample j k).trans_le (deg_mono big k)⟩)
    (fun r => Sum.forall.2 ⟨fun k => Acts.sum (fun i => (f' r i).mul (m i k)) _, fun k => ⟨hid r k, (Φ.h_mem r k).2⟩⟩) l (fun z mem => by
      obtain ⟨w, e, mem⟩ := H z mem
      obtain ⟨v, h⟩ := h _ mem
      refine ⟨Sum.rec w v, e, fun r => (Fintype.sum_sum_type _).trans (.trans (congrArg (· + _) ?_) (h r))⟩
      show ∑ k, Y.act (E k) F' (∑ i, Φ.f r i * g i k) (w k) = _
      simp only [(f r _).act_act (acts_one Y d), mul_one]
      simp only [← Finset.sum_apply, map_sum, fun i k => (f' r i).act_act (m i k), fun k => Acts.act_sum fun i => (f' r i).mul (m i k), Lin.Map.sum_apply]
      rw [Finset.sum_comm]; simp only [Finset.sum_apply]) d₀
  refine ⟨(x <| .inl ·), (form <| .inl ·), ?_, rank.trans (add_le_add le_rfl (by linarith))⟩
  refine (Y.gauss.mean.mono (g := fun y => ∑ r, (∑ i, Matrix.fromCols (Φ.f * g) Φ.h r i y * x i y).rank) (fun y => ?_) (.exc ..) (.sum _ fun _ => .rk _)).trans ?_
  · refine ((excess_mono₃ le_rfl (a y)).trans (Φ.excess_column_range_le _ (x <| .inr ·) y)).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, Finset.sum_comm (γ := ι)]
  · grw [Weight.map_sum, Finset.sum_le_sum fun r _ => zero r]; simp; linarith

theorem rk_le (h : Sections Y D A Z) (ample : D.Ample) : rk Z ≤ rk (Y.frame D) * Y.gauss.mean fun y => rk (A y) := by
  classical
  obtain ⟨s, z⟩ : ∃ s : Finset ι, ∀ z ∈ Z, ∀ i ∉ s, ∀ p, z (i, p) = 0 := ⟨.univ, by simp⟩
  have unit (i j : ι) : Acts Y (D - D) ((1 : Matrix ι ι (Y.Pt → Bop K)) i j) := by rw [Matrix.one_apply]; split; exacts [acts_one Y le_rfl, acts_zero Y]
  induction s using Finset.induction generalizing A Z with
  | empty => rw [show Z = ⊥ from bot_unique fun x m => funext fun p => z x m p.1 (by simp) p.2, rk_bot]
             exact mul_nonneg (rk_nonneg _) (Weight.nonneg _ (by simp))
  | insert i s _ ih =>
    have e {x} (m : x ∈ Z) (i p) : ∑ j, Y.act D D ((1 : Matrix ι ι _) i j) (fun p => x (j, p)) p = x (i, p) := by
      obtain ⟨v, -, e⟩ := Lin.Map.mem_image.1 (mem_right.1 (h.le m) i)
      rw [Fintype.sum_eq_single i fun j n => by simp [n.symm], ← e, (unit i i).act_act (acts_one Y le_rfl)]; simp [e]
    have r (y) : ev (.of fun _ : Unit => (1 : Matrix ι ι (Y.Pt → Bop K)) i) y = .ofMat (.pull fun _ => i) := by
      ext; rw [ev_apply, Fintype.sum_eq_single i fun j n => by simp [n.symm]]; simp
    have k := h.pull (bot (A := fun _ => ⊥)) (g := .of fun _ : Unit => (1 : Matrix ι ι _) i) fun _ => unit i
    rw [show Z ⊓ _ = Z ⊓ ker (.pull (i, ·)) from SetLike.ext fun x => and_congr_right fun m => by
      change _ ∈ Lin.Map.preimage _ _ ↔ _ ∈ Lin.Sub.ker _; simp [funext_iff, acts, e m]] at k
    replace ih := ih k fun x m j n p => if q : j = i then by have := (Lin.Sub.mem_inf.1 m).2; simp_all [funext_iff] else z x m.1 j (by simp [q, n]) p
    have top : rk (Z.map (.pull (i, ·))) ≤ rk (Y.frame D) * Y.gauss.mean fun y => rk ((A y).map (.pull fun _ : Unit => i)) := by
      refine Jets.le_of_small (f := fun _ => rk (Z.map (.pull (i, ·))))
        (g := fun ε => rk (Y.frame D) * (Y.gauss.mean (fun y => rk ((A y).map (.pull fun _ : Unit => i))) + ε) + ε) fun ε p => ?_
      obtain ⟨x, -, small, rank⟩ := h.solve (E := fun _ => D) (j := i) (X := Z.map (.pull (i, ·))) (fun _ => ample) unit
        (map_le_iff.2 fun x m => by simpa using mem_right.1 (h.le m) i) (fun _ m => by
          obtain ⟨x, n, rfl⟩ := Lin.Sub.mem_map.1 m
          refine ⟨fun j p => x (j, p), by simp, ?_⟩
          simpa only [e n]) p
      refine rank.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) le_rfl)
      grw [← small, ← Weight.map_add, Matrix.one_mulVec]
      refine Weight.mono _ (fun y => ?_) (.rk _)
      grw [← excess_map_le₃ (.pull fun _ : Unit => i), ← rk_le_rk_add_excess, ← Lin.Map.image_ofMat, ← Lin.Map.image_comp]
      exact (congrArg (fun f : K.Map _ _ => rk f.range) (by ext; simp)).le
    simp only [r, Lin.Map.preimage_ofMat] at ih
    grw [← rk_exact (.pull (i, ·)) Z, ih, top, ← mul_add, ← Weight.map_add]
    exact (congrArg (_ * Y.gauss.mean ·) (funext fun y => rk_exact ..)).le

end SteinbergForms.HodgeMetricFramesVote.Sections
