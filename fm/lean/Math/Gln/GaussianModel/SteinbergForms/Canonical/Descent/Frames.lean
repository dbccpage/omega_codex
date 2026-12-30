import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Congruences
import Gln.GaussianModel.SteinbergForms.Canonical.Rigidity

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable {K : Lin} [Tensor K] [ValuedField K] {θ : ℝ}

section
variable {ι κ m P : Type} [Finite ι] [Finite κ] [Finite m]

theorem act_right (f : K.Map ι κ) (M : K.Mod ι) : (f.right m).act (M.right m) = (f.act M).right m := by
  ext z; simp only [mem_act, mem_right]
  refine ⟨fun ⟨x, h, e⟩ j => ⟨_, h j, by simp [← e]⟩, fun h => ?_⟩
  choose x h e using h
  exact ⟨fun p => x p.1 p.2, h, funext fun ⟨j, k⟩ => by simpa using congrFun (e j) k⟩

theorem preact_right (f : K.Map ι κ) (M : K.Mod κ) : (f.right m).submodulePreimage (M.right m) = (f.submodulePreimage M).right m := by ext; simp [mem_preact]

def clip (θ : ℝ) (M J : K.Mod ι) : ℝ := len (M ⊓ ball (-1)) (J ⊔ ball θ)

@[fun_prop] theorem bounded_clip (θ) (M J : P → K.Mod ι) : Bdd fun y => clip θ (M y) (J y) := bdd_len_of_twist (θ + 1) fun _ => by grw [inf_le_right]; simp

theorem clip_eq_len {M J : K.Mod ι} (m : M ≤ ball (-1)) (j : ball θ ≤ J) : clip θ M J = len M J := by rw [clip, inf_eq_left.2 m, sup_eq_left.2 j]

theorem le_pole {M : K.Mod ι} (m : M ≤ ball 0) : M ≤ ball (-1) := m.trans (by gcongr; simp)

theorem len_add_maps (f g : K.Map ι κ) {M} (a : f.act M ≤ ball (-1)) (b : g.act M ≤ ball (-1)) :
    len ((f + g).act M) (ball θ) ≤ len (f.act M) (ball θ) + len (g.act M) (ball θ) :=
  (len_mono_left (act_add_le ..) _ (torsion (sup_le a b) le_rfl)).trans (len_sup_le _ _ _ (torsion (sup_le a b) le_rfl))

theorem len_kill (f : K.Map ι κ) {M J} (a : f.act (ball 0) ≤ ball (-1)) (m : M ≤ ball 0) (j : ball θ ≤ J) :
    len (f.act M) (ball θ) ≤ len M J + len (f.act (ball 0 ⊓ J)) (ball θ) := by
  have w {N} (n : N ≤ ball 0) : f.act N ≲ ball θ := torsion ((act_mono f n).trans a) le_rfl
  have v : M ≲ ball 0 ⊓ J := within_inf_iff.2 ⟨m.within, torsion m j⟩
  grw [len_triangle _ _ _ (v.act f) (w inf_le_left), len_image f _ _ (v.act f), len_mono_right M (act_le_iff.1 le_rfl) v, inf_comm, len_inf_of_le m]

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] (Y : Fibre n K) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {u v w E : Fin 2 → ℝ}

def germs (u E : Fin 2 → ℝ) := (Y.gauss.jet (std n u) (std n E)).image (Y.frame (std n u))

def IsMat (v : Fin 2 → ℝ) (f : Matrix κ ι (Y.Pt → Bop K)) : Prop := ∀ k j, Y.Integral (std n v) (f k j) ∧ Off Y.sites (f k j)

def onFrames (u w : Fin 2 → ℝ) (f : Matrix κ ι (Y.Pt → Bop K)) := Lin.Map.matrix fun k j => Y.act (std n u) (std n w) (f k j)

abbrev valueAt {P : Type} (f : Matrix κ ι (P → Bop K)) (y : P) := Bop.toMap (f.map (· y))

abbrev valueOf (f : Matrix κ ι (Y.Pt → Bop K)) := Bop.toMap (f.map Y.gauss.value)

theorem jet_into (l : u ≤ E) (θ) : sub (Y.frame (std n u)) ⊓ (Y.gauss.jet (std n u) (std n E)).submodulePreimage (ball θ) = sub (Y.frame _) ⊓ ball θ := by
  have := Y.gauss.into (D := std n u) (E := std n E) (by simpa)
  rw [height_std, Y.gauss_lattice] at this
  simpa [← preact_twist, twist_lat] using congr(twist θ $this)

theorem jet_lat (l : u ≤ E) : (Y.gauss.jet (std n u) (std n E)).act (lat (Y.frame _)) = lat (germs Y u E) := by
  rw [lat, ← jet_into Y l, act_inf_preact, act_sub]; rfl

theorem germs_le : germs Y u E ≤ Y.gauss.jets (std n E) := by simpa [germs, Y.gauss_lattice] using span.mono (Y.gauss.jet_le (std n u) (std n E))

theorem on_germs (u E) : On Y.sites (germs Y u E) := Class.HasMap.image (Y.gauss.on_jet ..) (Y.on_frame _)

theorem germs_mono (l : u ≤ v) : germs Y u E ≤ germs Y v E := by
  have a : Y.Acts (std n u) (std n v) 1 := .one (std_mono l)
  have e := Y.gauss.jet_act (std n E) a.1 a.2
  rw [show Y.gauss.value 1 = 1 from (FilledFibreForms.Rep.jets Y.gauss 0).φ.map_one] at e; simp at e
  rw [germs, ← e, Lin.Map.image_comp]; exact Lin.Map.image_mono _ (a.image_le _)

variable {Y}

namespace IsMat
variable {f : Matrix κ ι (Y.Pt → Bop K)} (h : IsMat Y v f)
include h

theorem valued : Valued Y (valueAt f) (valueOf Y f) := .toMap f fun k j => ⟨_, (h k j).1, by simp, (h k j).2⟩

omit [Fintype ι] [Fintype κ] in
theorem mono (l : v ≤ w) : IsMat Y w f := fun k j => by
  have := Y.gauss.vanishes_one (sub_nonneg.2 (std_mono (n := n) l))
  exact ⟨mul_one (f k j) ▸ (h k j).1.mul (Fibre.integral_iff.1 (Frames.List.Vanishes.integral (D := std n w - std n v) (by simpa using this))), (h k j).2⟩

omit [Fintype κ] [Fintype μ] in
theorem mul {g : Matrix ι μ _} (k : IsMat Y w g) : IsMat Y (v + w) (f * g) := fun i j =>
  Finset.sum_induction _ (fun a => Y.Integral _ a ∧ Off _ a) (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨.zero, .zero⟩
    fun l _ => ⟨(h i l).1.mul (k l j).1 (_root_.map_add ..).symm, (h i l).2.mul (k l j).2⟩

omit [Fintype ι] [Fintype κ] in
theorem acts (u k j) : Y.Acts (std n u) (std n (u + v)) (f k j) := ⟨by simpa using (h k j).1.1, (h k j).2⟩

theorem act_le (u) : (onFrames Y u (u + v) f).act (ball 0) ≤ (lat (Y.frame _)).right κ := fun _ i => by
  obtain ⟨x, m, rfl⟩ := (mem_act _).1 i
  refine mem_right.2 fun k => ?_
  have := sum_mem (t := .univ) fun j _ => le_inf ((h.acts u k j).act_le_sub _) (Y.act_le (by simpa using (h k j).1) (h k j).2)
    ((mem_act _).2 ⟨_, mem_right.1 ((ball_right 0).ge m) j, rfl⟩)
  simpa [onFrames, Finset.sum_fn, lat] using this

theorem act_frame (u) : (onFrames Y u (u + v) f).act ((lat (Y.frame _)).right ι) = (onFrames Y u (u + v) f).act (ball 0) := by
  rw [← act_one_ball, ← act_right, ← act_comp, ball_right]; congr 1; ext
  simp [onFrames, ← Lin.Map.comp_apply (Y.act ..), (h.acts u _ _).comp_one]

theorem jet (u E) : ((Y.gauss.jet _ E).right κ).comp (onFrames Y u (u + v) f) = ((valueOf Y f).left _).comp ((Y.gauss.jet _ E).right ι) := by
  ext x ⟨k, i⟩
  have e j := congr($(Y.gauss.jet_act E (h.acts u k j).1 (h.acts u k j).2) (fun i => x (j, i)) i)
  simp [onFrames, ← Finset.sum_fn, Bop.toMap_apply] at e ⊢; simp [e, Reduction.ValuationRanks.Valuations.diag_apply]

theorem len_jets (l : u ≤ E) (p : 0 < θ) {I J} (s : Sees Y θ I (J : K.Mod κ)) :
    len ((lat (germs Y u E)).right ι) (((valueOf Y f).submodulePreimage J).left _) =
      len ((onFrames Y u (u + v) f).act (ball 0)) (((Y.gauss.jet _ (std n E)).right κ).submodulePreimage (J.left _)) := by
  have w : ((valueOf Y f).left _).act ((lat (germs Y u E)).right ι) ≲ J.left _ := ((within_left (by grw [lat_le_ball, ball_right])
    ((s.sees_preact h.valued).len_eq p 0).1).act _).trans_le (by rw [act_le_iff, preact_left])
  rw [← preact_left, ← len_image _ _ _ w]
  rw [← jet_lat Y l, ← act_right, ← act_comp, ← h.jet, act_comp, h.act_frame] at w ⊢
  exact len_image _ _ _ w

theorem len_eq (z : 0 ≤ v) (l : u + v ≤ E) (p : 0 < θ) :
    len ((lat (germs Y u E)).right ι) (((valueOf Y f).submodulePreimage (ball θ)).left _) = len ((onFrames Y u (u + v) f).act (ball 0)) (ball θ) := by
  have m := (h.act_le u).trans (right_mono (lat_le_sub _))
  rw [h.len_jets ((le_add_of_nonneg_right z).trans l) p .ball, ball_left, ← ball_right θ, preact_right, ← len_inf_of_le m, ← right_inf, inf_comm, jet_into Y l, inf_comm,
    right_inf, len_inf_of_le m, ball_right]

theorem len_mono {u'} (z : 0 ≤ v) (l : v ≤ w) (k : u ≤ u') (p : 0 < θ) :
    len ((onFrames Y u (u + v) f).act (ball 0)) (ball θ) ≤ len ((onFrames Y u' (u' + w) f).act (ball 0)) (ball θ) := by
  rw [← h.len_eq z (add_le_add k l) p, ← (h.mono l).len_eq (z.trans l) le_rfl p]
  exact len_mono_left (right_mono (lat_mono (germs_mono Y k))) _ (within_left (by grw [lat_le_ball, ball_right]) ((Sees.ball.sees_preact h.valued).len_eq p 0).1)

end IsMat
end SteinbergForms.Canonical
