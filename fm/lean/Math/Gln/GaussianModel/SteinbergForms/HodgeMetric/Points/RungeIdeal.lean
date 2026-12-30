import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IdealSections

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Divisor (deg std)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)
  {D E : Divisor n} {A : Set Y.Pt} {e : Y.Pt → Bop K} {b : Fin 2 → ℝ} {c r s t θ : ℝ} {i j : ℕ}

abbrev ray (r : ℝ) : Y.Vertex := deep T fun _ => r

theorem ray_zero : ray T 0 = Y.gauss := deep_zero T

theorem height_ray (h : D ∈ toric n) (r) : (ray T r).height D = r * (ray T 1).height D := by
  rw [toric, Finsupp.supported_eq_span_single] at h
  exact LinearMap.eqOn_span (f := (ray T r).height) (g := r • (ray T 1).height) (by rintro _ ⟨_, ⟨k, i, rfl⟩, rfl⟩; simp) h

theorem above_le_ray (h : D ∈ toric n) (d : 0 ≤ deg D) (p : 0 ≤ r) (l : t + (ray T r).height D ≤ s) : above (ray T 0) D s ≤ above (ray T r) D t :=
  above_le_above T d (by simpa [height_ray T h 0, p])

theorem act_above (v : Y.Vertex) (l : D ≤ E) : (Y.act D E 1).act (above v D t) = sub (Y.act D E 1).range ⊓ above v E t := by
  rw [← preact_above v l, act_inf_preact, act_sub, (Frames.Acts.one l).image_frame]

omit [n.AtLeastTwo] in
theorem act_act {F} (l : D ≤ E) (k : E ≤ F) (M) : (Y.act E F 1).act ((Y.act D E 1).act M) = (Y.act D F 1).act M := by
  rw [← act_comp, ← (Frames.Acts.one k).act_mul (.one l), one_mul]

theorem above_le_sup (h : D ∈ toric n) (p : 0 ≤ r) {x : ℝ} (q : 0 ≤ x) (d : ∀ k, n * x ≤ deg D k) (o : 0 ≤ b) (l : t + (ray T r).height D ≤ x * r) :
    above (ray T 0) (D + std n b) 0 ≤ (Y.act D _ 1).act (above (ray T 0) D 0) ⊔ above (ray T r) _ t := by
  have z (k) : 0 ≤ (.single (.coord k 0) (b k) : Divisor n) := by simpa using o k
  have one {D} (h : D ∈ toric n) (d : ∀ k, n * x ≤ deg D k) (l : t + (ray T r).height D ≤ x * r) (k) :
      above (ray T 0) (D + .single (.coord k 0) (b k)) 0 ≤ (Y.act D _ 1).act (above (ray T 0) D 0) ⊔ above (ray T r) _ t := by
    have h' := add_mem h (single_toric k 0 (b k))
    have a : (ray T 0).lattice _ = above (ray T 0) (D + .single (.coord k 0) (b k)) 0 := by rw [above, height_ray T h']; simp
    rw [← a, (graded_deep T _).lattice_eq (k := k) (e := fun i => if i = 0 then b k else x) (fun _ => rfl) (fun _ => by split; exacts [o k, q])
      ((Finset.sum_le_sum (g := fun i => x + if i = 0 then b k else 0) fun _ _ => by split <;> simp [q]).trans (by simp [Finset.sum_add_distrib, d])), a]
    refine Finset.sup_le fun i _ => ?_
    split_ifs with i0
    · subst i0; unfold Frames.part
      rw! [add_sub_cancel_right]
      rw [inf_comm, ← act_above _ (le_add_of_nonneg_right (z k))]; exact le_sup_left
    have u := sub_le_self (D + .single (.coord k 0) (b k)) (b := .single (.coord k i) x) (by simpa)
    rw [Frames.part, inf_comm, ← act_above _ u]
    refine le_sup_of_le_right ((act_mono _ (above_le_ray T (t := t) (sub_mem h' (single_toric ..)) (fun j => ?_) p (by simp [i0]; linarith))).trans
      ((act_above _ u).trans_le inf_le_right))
    have := (le_mul_of_one_le_left q (mod_cast NeZero.one_le)).trans (d j)
    simp [Pi.single_apply]; split <;> linarith [show 0 ≤ b k from o k]
  rw [Divisor.std_apply, Fin.sum_univ_two, ← add_assoc]
  have u := le_add_of_nonneg_right (a := D) (z 0)
  have v := le_add_of_nonneg_right (a := D + .single (.coord 0 0) (b 0)) (z 1)
  grw [one (add_mem h (single_toric 0 0 (b 0))) (fun k => (d k).trans (Divisor.deg_le u k)) (by simpa), one h d l, act_sup, act_act u v, act_above _ v, inf_le_right]
  simp

structure IsLabel (A : Set Y.Pt) (e : Y.Pt → Bop K) (b : Fin 2 → ℝ) (c : ℝ) : Prop where
  form : IsForm Y.toFrames (std n b) e
  nonneg : 0 ≤ b
  pos : 0 < c
  values {r : ℝ} : 0 ≤ r → ∀ᶠ y in (ray T r).mean.ae, (y ∈ A → (e y).lattice = ball 0) ∧ (y ∉ A → (e y).lattice ≤ ball c)

namespace IsLabel

variable {T} (h : IsLabel T A e b c)
include h

theorem pow (o : j ≠ 0) : IsLabel T A (e ^ j) (j • b) (j * c) := by
  refine ⟨map_nsmul (std n) j b ▸ h.form.pow j, nsmul_nonneg h.nonneg j, mul_pos (by positivity) h.pos, fun p => (h.values p).mono fun y ⟨u, v⟩ => ?_⟩
  clear o
  induction j with
  | zero => simp
  | succ j i =>
    simp only [pow_succ', Pi.mul_apply, Bop.lattice_mul]
    exact ⟨fun m => by rw [i.1 m]; exact u m, fun m => (act_mono _ (i.2 m)).trans (by simpa [add_mul] using SteinbergRankThree.Divisible.act_le (v m) (j * c))⟩

theorem le_ball (p : 0 ≤ r) : ∀ᶠ y in (ray T r).mean.ae, (e y).lattice ≤ ball 0 :=
  (h.values p).mono fun y ⟨u, v⟩ => (em _).elim (fun m => (u m).le) fun m => (v m).trans (ball_le_ball h.pos.le)

theorem above_le (p : 0 ≤ r) : above (ray T r) D t ≤ productValuationModule (ray T r) D (std n b) e t := above_le_vanishingModule _ h.form (h.le_ball p)

theorem le_productValuationModule' {g c'} (k : IsForm Y.toFrames E g) (p : 0 ≤ r) (l : t ≤ s + c')
    (i : ∀ᶠ y in (ray T r).mean.ae, (g y).lattice ≤ ball 0 ∧ (y ∉ A → (g y).lattice ≤ ball c')) :
    above (ray T r) D s ⊓ productValuationModule (ray T r) D (std n b) e t ≤ productValuationModule (ray T r) D E g t := Points.above_inf_productValuationModule_le _ h.form k <| by
  filter_upwards [i, h.values p] with y u v
  by_cases m : y ∈ A
  · have q {a : Bop K} (h : a.lattice = ball 0) : (Bop.val a).submodulePreimage (ball t) = ball t := by
      have : (Bop.val a).ker = ⊥ := by simpa [← a.span_lattice, h] using (Bop.val a).rk_ker_add_range
      simpa [this, act_ball _ t, show (Bop.val a).act (ball 0) = _ from h] using preact_act (Bop.val a) (ball t)
    rw [q (v.1 m)]; exact inf_le_right.trans (act_le_iff.1 (by simpa using SteinbergRankThree.Divisible.act_le u.1 t))
  exact inf_le_left.trans (act_le_iff.1 ((SteinbergRankThree.Divisible.act_le (u.2 m) s).trans (ball_le_ball l)))

theorem above_inf_productValuationModule_ray_le {e' b' c'} (k : IsLabel T A e' b' c') (p : 0 ≤ r) (l : t ≤ s + c) :
    above (ray T r) D s ⊓ productValuationModule (ray T r) D (std n b') e' t ≤ productValuationModule (ray T r) D (std n b) e t :=
  k.le_productValuationModule' h.form p l ((h.le_ball p).and ((h.values p).mono fun _ => And.right))

theorem runge {f b'} {x : ℝ} (k : IsLabel T A f b' (x * r)) (m : D ∈ toric n) (p : 0 ≤ r) (q : 0 ≤ x) (d : ∀ k, n * x ≤ deg D k)
    (l : t + (ray T r).height D ≤ x * r) :
    above (ray T 0) D 0 ⊓ productValuationModule (ray T 0) D (std n b) e c ≤ above (ray T 0) D c ⊔ productValuationModule (ray T r) D (std n b') f t := by
  have d0 : 0 ≤ deg D := fun k => le_trans (by simp; positivity) (d k)
  have le := le_add_of_nonneg_right (a := D) (Divisor.std_nonneg h.nonneg)
  have fe : IsLabel T A (f * e) (b' + b) c := ⟨map_add (std n) b' b ▸ k.form.mul h.form, add_nonneg k.nonneg h.nonneg, h.pos, fun p => by
    filter_upwards [h.values p, k.values p, k.le_ball p] with y u v w
    simp only [Pi.mul_apply, Bop.lattice_mul]
    exact ⟨fun m => by rw [u.1 m]; exact v.1 m, fun m => (act_mono _ (u.2 m)).trans (by simpa using SteinbergRankThree.Divisible.act_le w c)⟩⟩
  set Q := productValuationModule (ray T r) (D + std n b) (std n b') f t
  have inj : above (ray T 0) D 0 ⊓ (Y.act _ _ e).submodulePreimage Q ≤ productValuationModule (ray T r) D (std n b') f t := by
    refine le_trans ?_ (k.above_inf_productValuationModule_ray_le fe p (s := -(ray T r).height D) (by linarith))
    rw [← preact_vanishingModule_eq_mul _ k.form (h.form.acts D) fe.form]
    exact le_inf (inf_le_left.trans (above_le_ray T m d0 p (by simp))) (inf_le_inf_right _ (Points.above_le _))
  have w : above (ray T 0) _ 0 ≲ Q := ((above_le_ray T (add_mem m (std_toric b)) (d0.trans (Divisor.deg_le le)) p (neg_add_cancel _).le).trans_within
    (above_within ..)).trans_le (k.above_le p)
  have int := act_le_iff.2 ((h.above_le (D := D) (t := 0) le_rfl).trans inf_le_right)
  have inc := (act_above (ray T 0) (t := 0) le).trans_le inf_le_right
  have w' : above (ray T 0) D 0 ≲ (Y.act _ _ e).submodulePreimage Q := (act_le_iff.1 int).trans_within (w.submodulePreimage_mono _)
  have onto : above (ray T 0) _ 0 ≤ (Y.act D _ e).act (above (ray T 0) D 0) ⊔ Q := by
    refine le_of_len (by within) ?_
    have := len_mono_left ((above_le_sup T m p q d h.nonneg l).trans (sup_le_sup_left (k.above_le p) _)) Q (sup_within_iff.2 ⟨inc.trans_within w, .rfl⟩)
    rw [len_sup, FilledFibreForms.len_act_eq _ _ _ (inc.trans_within w)] at this
    have u := len_mono_right (above (ray T 0) D 0) (inj.trans (c := (Y.act D _ 1).submodulePreimage Q) (by
      simpa only [mul_one] using (preact_vanishingModule_eq_mul (ray T r) (t := t) k.form (.one le) (H := std n b') (by simpa using k.form)).ge.trans inf_le_right))
    rw [ValuedField.len_inf, ← FilledFibreForms.len_act_eq (Y.act _ _ e) _ _ (int.trans_within w)] at u
    linarith [len_eq_of_le_left int Q]
  replace onto := (twist c).mono onto
  simp only [Hom.map_sup, ← act_twist, twist_above, add_zero] at onto
  replace onto := onto.trans (sup_le_sup_left (twist_le Q h.pos.le) _)
  intro z ⟨u, _, v⟩
  obtain ⟨_, a', y, q, s⟩ := mem_sup.1 (onto ((mem_preact _).1 v))
  obtain ⟨g, a, rfl⟩ := (mem_act _).1 a'
  exact Lin.Sub.mem_sup.2 ⟨g, a, z - g, inj ⟨AddSubgroup.sub_mem _ u (above_mono _ h.pos.le a), (mem_preact _).2 (by rwa [map_sub, ← s, add_sub_cancel_left])⟩, by simp⟩

end IsLabel

end SteinbergForms.Cover.Points
