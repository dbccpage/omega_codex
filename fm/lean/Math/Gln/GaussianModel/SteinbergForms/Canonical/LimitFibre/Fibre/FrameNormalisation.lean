import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Filling Filling.FilledFibreForms Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (deg volume mono)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open scoped NNReal
variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

variable [SteinbergRankThree.Datum] (Y : Fibre n K)

structure Good (D : Divisor n) (t : ℝ) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms D
  off : Off Y.sites a
  deep : ∀ᶠ y in Y.gauss.mean.ae, Deep t (a y)

abbrev val (κ : Type) [Finite κ] (a : Y.Pt → Bop K) := diag κ (Bop.val (Y.gauss.value a))

structure Plain (d : Divisor n → ℕ) (unit : ℝ) where
  act (D E : Divisor n) : (Y.Pt → Bop K) → K.Map (Fin (d D)) (Fin (d E))
  jet (D E : Divisor n) : K.Map (Fin (d D)) (Fin (d E))
  part (D E : Divisor n) : K.Sub (Fin (d E))
  act_eq (h : Y.dim = d) {D E a} : Y.gauss.height (E - D) = 0 → act D E a = h ▸ Y.act D E a
  jet_eq (h : Y.dim = d) {D E} : Y.gauss.height D = 0 → jet D E = (scalarMap 0).comp (h ▸ Y.gauss.jet D E : K.Map (Fin (d D)) (Fin (d E)))
  act_le {D E t a} : Good Y (E - D) t a → (act D E a).act (ball 0) ≤ ball t
  one_comp {D E a} : Y.Acts D E a → (act E E 1).comp (act D E a) = act D E a
  jet_act {D E a} (F) : Y.Acts D E a → (jet E F).comp (act D E a) = (val Y _ a).comp (jet D F)
  on_act (D) : On Y.sites (act D D 1).graph
  on_jet (D E) : On Y.sites (jet D E).graph
  act_one {D E} : D ≤ E → (act D E 1).act (ball 0) = lat (part D E)
  rk_part {D E} : D ≤ E → rk (part D E) = unit * volume D
  jet_self (D) : ∃ X, (jet D D).act (ball 0) = lat X
  jet_le (D E) : (jet D E).act (ball 0) ≤ (jet E E).act (ball 0)
  onto {D E : Divisor n} : deg E ≤ deg D → (jet D E).act (ball 0) = (jet E E).act (ball 0)
  into {D E : Divisor n} : deg D ≤ deg E → ∃ ρ : K.Map _ _, ρ.act (ball 0) ≤ ball 0 ∧ ρ.comp (jet D E) = act D D 1
  len_jets {a} (E s t) : a ∈ Y.ring → Off Y.sites a →
    len ((val Y _ a).act ((jet E E).act (ball 0)) ⊓ ball s) (ball t) = unit * volume E * Y.gauss.length s t a
  distrib (D) (s : Finset (Fin 2 → Fin n → ℝ≥0)) (e) :
    (s.sup fun f => part (D - mono .coord f) D) ⊓ part (D - mono .coord e) D = s.sup fun f => part (D - mono .coord (f ⊔ e)) D
  saturated (D) (s : Finset (Fin 2 → Fin n → ℝ≥0)) : lat (s.sup fun f => part (D - mono .coord f) D) = s.sup fun f => lat (part (D - mono .coord f) D)
  sections {J A ι : Type} [Fintype J] [Finite A] [Finite ι] {D : J → Divisor n} {F E G : A → Divisor n} {X : ∀ j, K.Map ι (Fin (d (D j)))}
    {c : A → J → Y.Pt → Bop K} {θ : A → ℝ} {ε : ℝ} {S : Set Site} : 0 < ε → (∀ a, 0 < θ a) → S.Countable → (∀ j, (X j).act (ball 0) ≤ ball 0) →
    (∀ a j, Good Y (F a - D j) 0 (c a j)) → (∀ a, deg (F a) ≤ deg (G a) ∧ deg (F a + E a) ≤ deg (G a)) →
    ∃ s : J → Y.Pt → Bop K, (∀ j, Good Y (D j) 0 (s j)) ∧ ∀ a, letI B := (∑ j, (val Y _ (c a j)).comp ((jet (D j) (G a)).comp (X j))).act (ball 0)
      len B (ball (θ a)) ≤ unit * volume (F a) * Y.gauss.length 0 (θ a) (∑ j, c a j * s j) + ε ∧
        ∀ N, N ≲ ball 0 → (∀ r, Good Y (E a) 0 r → Off S r → (val Y _ r).act B ≤ N) →
          unit * volume (E a) * Y.gauss.length 0 (θ a) (∑ j, c a j * s j) ≤ len N (ball (θ a)) + ε

variable {Y} {D E F : Divisor n} {a : Y.Pt → Bop K} {t : ℝ}

theorem Good.vanishes (h : Good Y D t a) : Y.gauss.Vanishes D (t + Y.gauss.height D) a :=
  (Y.gauss.vanishes_iff_ae h.mem).2 (by simpa [Bop.deep_iff] using h.deep)

theorem Good.of_vanishes {s} (h : Y.gauss.Vanishes D s a) (o : Off Y.sites a) (e : t = s - Y.gauss.height D := by simp) : Good Y D t a :=
  ⟨h.mem, o, by simpa [Bop.deep_iff, e] using h.ae⟩

namespace Plain
variable (Y) in
abbrev shift (D E : Divisor n) : Bop K := (Bop.power K (Y.gauss.height E))⁻¹.1 * Bop.power K (Y.gauss.height D)

theorem on_shift (S) : (shift Y D E).On S := ((Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)).mul (Bop.on_power ..)

theorem acts_shift (h : Y.Acts D E a) (D' E') : Y.Acts D E ((fun _ => shift Y D' E') * a) := (Frames.Acts.const (on_shift _)).mul h

theorem good_shift (h : Good Y F t a) (D E) : Good Y F (t - Y.gauss.height (E - D)) ((fun _ => shift Y D E) * a) :=
  ⟨Y.mul_mem' (Y.const_mem _) h.mem, .mul (fun _ => on_shift _) h.off, h.deep.mono fun _ h => ((Deep.power_inv _).mul (.power _) le_rfl).mul h (by simp; linarith)⟩

variable (Y) in
abbrev jet' (D E : Divisor n) := (scalarMap (Y.gauss.height D)).comp (Y.gauss.jet D E)

theorem jet'_act (h : Y.Acts D E a) (F) : (jet' Y E F).comp (Y.act D E ((fun _ => shift Y D E) * a)) = (val Y _ a).comp (jet' Y D F) := by
  rw [Lin.Map.comp_assoc, Y.gauss.jet_act F (acts_shift h ..).mem (acts_shift h ..).off, Y.gauss.value_mul (Y.const_mem _) h.mem (fun _ => on_shift _) h.off,
    Y.gauss.value_const (on_shift _), ← Lin.Map.comp_assoc, ← Lin.Map.comp_assoc]
  have : (Bop.power K (Y.gauss.height E)).1 * (shift Y D E * Y.gauss.value a) = Y.gauss.value a * Bop.power K (Y.gauss.height D) := by
    simpa [mul_assoc] using ((Bop.on_power ∅ _).central _).eq
  congr 1; simpa only [map_mul, Bop.val_power, diag_scalarMap] using! congr(diag (Fin (Y.dim F)) (Bop.val $this))

theorem proj_ball (D) : (Y.act D D 1).act (ball 0) = Y.gauss.lattice D := by
  rw [Y.gauss_lattice]
  exact le_antisymm (le_inf ((Frames.Acts.one le_rfl).act_le_sub _) (Y.act_le (by simpa [Fibre.integral_iff] using Frames.List.Integral.one (v := Y.gauss.toList)) .one))
    ((Y.act_self (lat_le_sub _)).ge.trans (act_mono _ (lat_le_ball _)))

theorem jet'_ball (D E) : (jet' Y D E).act (ball 0) = twist (Y.gauss.height D) ((Y.gauss.jet D E).act (Y.gauss.lattice D)) := by
  rw [act_comp, act_scalarMap, ← proj_ball, ← act_comp, Y.gauss.jet_one le_rfl]

theorem jet'_preact (l : deg D ≤ deg E) (t) : sub (Y.frame D) ⊓ (jet' Y D E).submodulePreimage (ball t) = twist t (Y.gauss.lattice D) := by
  rw [← Y.gauss.into l, Hom.map_inf, ← preact_twist]; congr 1; · simp
  exact eq_of_forall_le_iff fun _ => by simp [← act_le_iff, twist_le_iff, add_comm]

theorem len_jet' (l : deg D ≤ deg E) {B} (b : B ≤ Y.gauss.lattice D) (t) : len ((jet' Y D E).act B) (ball t) = len B (twist t (Y.gauss.lattice D)) := by
  rw [← jet'_preact l, inf_comm, len_inf_of_le (b.trans inf_le_left)]
  exact FilledFibreForms.len_act_eq _ _ _ (within_ball (s := 0) (act_le_iff.2 (b.trans (by simpa using (jet'_preact (Y := Y) l 0).ge.trans inf_le_right))) _)

theorem exists_left (l : deg D ≤ deg E) : ∃ ρ : K.Map _ _, ρ.act (ball 0) ≤ ball 0 ∧ ρ.comp (jet' Y D E) = Y.act D D 1 := by
  have P : (jet' Y D E).comp (Y.act D D 1) = jet' Y D E := by rw [Lin.Map.comp_assoc, Y.gauss.jet_one le_rfl]
  have I := jet'_preact (Y := Y) l 0
  generalize jet' Y D E = J at *
  obtain ⟨e, -, fix, b⟩ := exists_proj_act (ball 0) (J.image (Y.frame D))
  obtain ⟨ρ, i, r⟩ := SteinbergRankThree.exists_comp_of_act_le (a := e) (b := J) (by
    rw [b, inf_comm, ← act_sub, ← act_inf_preact, I, Y.gauss_lattice]; exact act_mono _ (by simpa using lat_le_ball _))
  refine ⟨(Y.act D D 1).comp ρ, by grw [act_comp, i, proj_ball, Y.gauss_lattice, lat_le_ball], ?_⟩
  have z : Y.frame D ⊓ J.ker = ⊥ := by simpa [Y.gauss_lattice, lat] using congr(core $I)
  ext1 x
  have p (x) : J (Y.act D D 1 x) = J x := congr($P x)
  refine sub_eq_zero.1 (Lin.Sub.mem_bot.1 (z.le <| Lin.Sub.mem_inf.2 ⟨sub_mem (Lin.Map.mem_image.2 ⟨_, mem_top, rfl⟩) (Lin.Map.mem_image.2 ⟨_, mem_top, rfl⟩), ?_⟩))
  have : J (ρ (J x)) = J x := congr($r (J x)).trans (fix _ (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨_, mem_top, rfl⟩, p x⟩))
  simp [p, this]
end Plain

open Plain in
variable (Y) in
theorem nonempty_plain {d u} (h : Y.dim = d) (k : Y.unit = u) : Nonempty (Plain Y d u) := by
  subst h k
  have one (D) : ((fun _ => shift Y D D) * 1 : Y.Pt → Bop K) = 1 := by ext1; simp
  have self (D E : Divisor n) (l : deg E ≤ deg D) : (jet' Y D E).act (ball 0) = lat (Y.gauss.jets E) := by rw [jet'_ball, Y.gauss.onto l]; simp
  refine ⟨{
    act D E a := Y.act D E ((fun _ => shift Y D E) * a), jet := jet' Y, part D E := (Y.act D E 1).range
    act_eq _ D E a e := congrArg (Y.act D E) (by rw [map_sub, sub_eq_zero] at e; ext1; simp [shift, e])
    jet_eq _ D E e := congrArg (scalarMap · |>.comp (Y.gauss.jet D E)) e
    act_le {D E t a} h := ?_
    one_comp h := by rw [one]; exact (acts_shift h ..).one_comp
    jet_act F h := jet'_act h F
    on_act D := by rw [one]; simpa using (Frames.Acts.one (Y := Y.toFrames) (le_refl D)).on (S := ∅) (by simp)
    on_jet D E := Class.HasMap.comp (on_scalarMap ..) (Y.gauss.on_jet D E)
    act_one {D E} l := ?_
    rk_part l := by rw [← (Frames.Acts.one l).image_frame, Y.gauss.rk_image_one l le_rfl, Y.rk_frame]
    jet_self D := ⟨_, self D D le_rfl⟩
    jet_le D E := by rw [self E E le_rfl, jet'_ball, twist_le_iff]; exact Y.gauss.jet_le D E
    onto l := by rw [self _ _ l, self _ _ le_rfl]
    into l := by rw [one]; exact exists_left l
    len_jets E s t h o := by rw [self E E le_rfl, Y.gauss.len_jets E s t h.choose_spec o, Y.rk_frame]
    distrib := Y.graded.distrib
    saturated D s := ?_
    sections {J A ι _ _ _ D F E G X c θ ε S} p q cS x g l := ?_ }⟩
  · have k := good_shift h D E
    grw [← Frames.Acts.comp_one ⟨k.mem, k.off⟩, act_comp, proj_ball, Y.gauss.act_le k.vanishes k.off, Y.gauss_lattice, lat_le_ball]; simp
  · have a := Frames.Acts.one (Y := Y.toFrames) l
    have e := Y.gauss.lattice_inf_part (sub_nonneg.2 l) (add_sub_cancel D E)
    rw [Frames.part_eq (add_sub_cancel D E), Y.gauss_lattice, lat, inf_right_comm, inf_eq_right.2 (sub.mono (a.image_le ⊤))] at e
    refine .trans (Function.LeftInverse.injective (f := (twist (Y.gauss.height E) ·)) (g := (twist (-Y.gauss.height E) ·)) (fun _ => by simp) ?_) e.symm
    dsimp only
    rw [(Frames.Acts.const (on_shift _)).act_mul a, Y.act_const _ (on_shift _), Lin.Map.comp_assoc, a.one_comp, ← proj_ball, ← act_comp, a.comp_one, act_comp,
      ← act_scalarMap, ← diag_scalarMap, ← Bop.val_power, ← act_mul, ← map_mul, ← map_mul, Units.mul_inv_cancel_left]
    simp [diag_scalarMap]
  · have e {X} (l : X ≤ Y.frame D) : Y.gauss.lattice D ⊓ sub X = lat X := by rw [Y.gauss_lattice, lat, inf_right_comm, inf_eq_right.2 (sub.mono l)]; rfl
    have l (f) : Y.part D (mono .coord f) ≤ Y.frame D := Y.part_le D (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (by simp))
    simpa only [e (l _), e (Finset.sup_le fun f _ => l f)] using! Y.graded.saturated D s
  have k (a j) := good_shift (g a j) (D j) (F a)
  have int (a j) : Y.gauss.Integral (F a - D j) ((fun _ => shift Y (D j) (F a)) * c a j) := ((k a j).vanishes.mono (by simp)).integral
  have x' (j) : ((Y.act (D j) (D j) 1).comp (X j)).act (ball 0) ≤ Y.gauss.lattice (D j) := by grw [act_comp, x, proj_ball]
  obtain ⟨s, i, H⟩ := Y.sections (E := E) p q cS x' fun a j => ⟨int a j, (k a j).off⟩
  refine ⟨fun j => pw (Y.gauss.height (D j)) * s j, fun j => .of_vanishes ((i j).1.vanishes.vanishes_power_mul _) (Off.pw.mul (i j).2), fun a => ?_⟩
  obtain ⟨lo, hi⟩ := H a
  have L : Y.gauss.length 0 (θ a) (∑ j, c a j * (pw (Y.gauss.height (D j)) * s j)) = Y.gauss.depth (F a) (θ a) (∑ j, (fun _ => shift Y (D j) (F a)) * c a j * s j) := by
    rw [Frames.List.depth, ← zero_sub, ← Y.gauss.length_power_mul, Finset.mul_sum]; congr! 2 with j
    rw [← mul_assoc, ← power_comm₂]; ext1; simp [mul_assoc]
  have B : (∑ j, (Y.act (D j) (F a) ((fun _ => shift Y (D j) (F a)) * c a j)).comp ((Y.act (D j) (D j) 1).comp (X j))).act (ball 0) ≤ Y.gauss.lattice (F a) :=
    Filling.Limit.sum_act_le fun j => by grw [act_comp, x', Y.gauss.act_le_lattice (int a j) (k a j).off]
  have e : ∑ j, (val Y _ (c a j)).comp ((jet' Y (D j) (G a)).comp (X j)) =
      (jet' Y (F a) (G a)).comp (∑ j, (Y.act (D j) (F a) ((fun _ => shift Y (D j) (F a)) * c a j)).comp ((Y.act (D j) (D j) 1).comp (X j))) := by
    have (j) (u) := congr($(jet'_act ⟨(g a j).mem, (g a j).off⟩ (G a)) u)
    have o (j) (u) := congr($(Frames.Acts.comp_one ⟨(k a j).mem, (k a j).off⟩) u)
    simp only [Lin.Map.comp_apply] at this o
    ext1; simp [o, this]
  rw [L, e, act_comp, len_jet' (l a).1 B, ← Y.rk_frame, ← Y.rk_frame]
  refine ⟨lo, fun N w h => (hi (Y.gauss.lattice _ ⊓ (jet' Y _ (G a)).submodulePreimage N) inf_le_left fun r i o => le_inf ?_ (act_le_iff.1 ?_)).trans ?_⟩
  · exact (act_mono _ B).trans (Y.gauss.act_le_lattice (by simpa) o.left)
  · have y := good_shift (.of_vanishes i.vanishes o.left rfl) (F a + E a) (F a)
    have := jet'_act (D := F a) (E := F a + E a) ⟨by simpa using y.mem, y.off⟩ (G a)
    rw [show (fun _ => shift Y (F a) (F a + E a)) * ((fun _ => shift Y (F a + E a) (F a)) * r) = r by ext1; simp [mul_assoc]] at this
    rw [← act_comp, this, act_comp]; exact h _ (by simpa using y) (.mul (fun _ => on_shift _) o.right)
  · rw [← len_jet' (l a).2 inf_le_left]; gcongr; exact act_le_iff.2 inf_le_right

theorem Plain.exists_near {d u} (P : Plain Y d u) {E'} (l : E ≤ E') (h : Good Y (E' - D) t a) : ∃ A : K.Map _ _, A.act (ball 0) ≤ ball t ∧
    ∀ F, rk ((val Y _ a).comp (P.jet D F) - (P.jet E F).comp A).range ≤ u * volume E' - u * volume E := by
  obtain ⟨e, -, fix, b⟩ := exists_proj_act (ball 0) (P.part E E')
  obtain ⟨ρ, i, r⟩ := SteinbergRankThree.exists_comp_of_act_le (a := e) (b := P.act E E' 1) (by rw [b, P.act_one l, inf_comm]; rfl)
  refine ⟨ρ.comp (P.act D E' a), by grw [act_comp, P.act_le h, act_ball, i]; simp, fun F => ?_⟩
  have J := P.jet_act F (.one l); simp only [val, Y.gauss.value_one, _root_.map_one] at J
  have R {D} (l : D ≤ E') : (P.act D E' 1).range = P.part D E' := by simpa using congr(span $(P.act_one l))
  have in' {D a} (h : Y.Acts D E' a) : (P.act D E' a).range ≤ P.part E' E' := by
    rw [← R le_rfl, ← P.one_comp h]; exact (Lin.Map.image_comp ..).le.trans (Lin.Map.image_mono _ le_top)
  rw [← P.jet_act F ⟨h.mem, h.off⟩, show P.jet E F = _ from (Lin.Map.one_comp _).symm.trans J.symm, ← P.rk_part le_rfl, ← P.rk_part l,
    show _ - _ = ((P.jet E' F).comp (1 - e)).comp (P.act D E' a) by subst r; ext1; simp]
  have k : P.part E E' ≤ ((P.jet E' F).comp (1 - e)).preimage ⊥ := fun x m => by simp [fix x m]
  have := excess_mono₃ (in' ⟨h.mem, h.off⟩) k
  rw [excess_preimage₄, excess_bot₂, exc, sup_eq_left.2 (R l ▸ in' (.one l)), ← Lin.Map.image_comp] at this
  exact this

end SteinbergForms.Canonical.Limit
