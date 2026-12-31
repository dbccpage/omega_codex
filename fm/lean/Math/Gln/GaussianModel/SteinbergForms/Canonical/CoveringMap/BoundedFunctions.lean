import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.FunctionSequenceRing
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Remez
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg ample_std)
set_option linter.unusedSectionVars false

section
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Finite κ] {s t θ ε δ : ℝ}

theorem gens_act (f : K.Map ι κ) (X Z) : gens (f.act X) Z = gens X (f.submodulePreimage Z) := gens_eq_of_len fun t _ => by
  rw [len_act_eq _ _ _ ⟨t, le_sup_right⟩, ← act_twist]
  refine congrArg _ (le_antisymm (fun z m => ?_) (sup_le (preact_mono _ le_sup_left) (act_le_iff.1 le_sup_right)))
  obtain ⟨i, k, _, l, e⟩ := mem_sup.1 ((mem_preact _).1 m)
  obtain ⟨y, l', rfl⟩ := (mem_act _).1 l
  exact mem_sup.2 ⟨z - y, (mem_preact _).2 (by simpa [← e]), y, l', by simp⟩

theorem gens_le_slab_of_within_ball (X : K.Mod ι) (w : X ≲ ball 0 := by within) : gens X (ball t) ≤ len (X ⊓ ball t) (ball (t + 1)) := by
  refine le_trans ?_ (mul_rk_lead_le X (le_add_of_nonneg_right zero_le_one))
  rw [add_sub_cancel_left, one_mul]
  refine le_of_tendsto (tendsto_gens ..) (eventually_nhdsWithin_of_forall fun s (p : 0 < s) => (div_le_iff₀ p).2 ?_)
  have a := len_twist s X (ball (t - s))
  simp only [twist_ball, add_sub_cancel] at a
  linarith [len_eq_of_le_left (twist_le X p.le) (ball t), congrArg (len X) (sup_comm (twist s X) (ball t)), len_eq_of_le_right X (ball_le_ball (sub_le_self t p.le)),
    le_mul_rk_lead X (sub_le_self t p.le)]

def tail (t : ℝ) (f : K.Map Unit Unit) : ℝ := gens (f.act (ball 0)) (ball (-t))

variable (f g : K.Map Unit Unit)

theorem tail_le (t) : tail t f ≤ rk f.range := (gens_le_rk ..).trans (by simp [Lin.Map.range])

@[fun_prop] theorem bdd_tail {P : Type} (t) (f : P → K.Map Unit Unit) : Bdd fun y => tail t (f y) :=
  ⟨1, fun _ => (abs_of_nonneg (gens_nonneg ..)).trans_le ((tail_le ..).trans (rk_le_one _))⟩

theorem tail_anti (l : s ≤ t) : tail t f ≤ tail s f := gens_anti _ (by gcongr)

theorem tail_split (t) (Z : K.Mod Unit) : gens (ball 0) Z ≤ tail t g + gens (ball 0 ⊓ g.submodulePreimage (ball (-t))) Z := by
  rw [tail, gens_act, ← gens_inf _ (g.submodulePreimage _)]; exact gens_triangle ..

theorem tail_add (t) : tail t (f + g) ≤ tail t g + tail t f := by
  rw [tail, gens_act]
  refine (tail_split g t _).trans (add_le_add le_rfl ?_)
  rw [tail, gens_act]
  refine (gens_anti _ (Z := (ball 0 ⊓ g.submodulePreimage (ball (-t))) ⊓ f.submodulePreimage (ball (-t))) (act_le_iff.1 ((act_add_le ..).trans
    (sup_le (act_le_iff.2 inf_le_right) (act_le_iff.2 (inf_le_left.trans inf_le_right)))))).trans ?_
  rw [gens_inf]; exact gens_mono inf_le_left le_rfl

theorem tail_mul (s t) : tail (s + t) (f * g) ≤ tail t g + tail s f := by
  rw [tail, act_mul, gens_act, gens_act]
  refine (tail_split g t _).trans (add_le_add le_rfl ?_)
  rw [← gens_act, tail, ← gens_twist (-t) (f.act _), ← act_twist, gens_act f]
  exact gens_mono (by simpa using act_le_iff.2 inf_le_right) (by simp)

theorem lenIn_le_tail (a : Bop K) (t) : lenIn (-t - 2) (-t - 2 + 1) a ≤ tail t (Bop.val a) := (le_mul_rk_lead _ (by simp)).trans <| by
  simpa [lead_eq_bot (le_refl (ball (-t) : K.Mod Unit)) (show -t - 2 + 1 < -t by linarith)] using! excess_lead_le_gens (-t - 2 + 1) a.lattice (ball (-t)) (a.lattice_within.trans_le le_sup_right)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {u v : Y.Pt → Bop K} {D : Filling.Divisor n}

variable (Y) in
structure Flat (θ ε : ℝ) (u : Y.Pt → Bop K) : Prop where
  integral : Y.gauss.Integral (ε • std n 1) u
  long : (1 - ε) * θ ≤ Y.gauss.depth (ε • std n 1) θ u

theorem deep_of_integral (h : Y.gauss.Integral D u) (z : Y.gauss.height D = 0) : ∀ᶠ y in Y.gauss.mean.ae, (u y).lattice ≤ ball 0 := by simpa [z] using h.vanishes.ae

theorem depth_eq (h : Y.gauss.Integral (ε • std n 1) u) (θ) : Y.gauss.depth (ε • std n 1) θ u = Y.gauss.mean fun y => lenIn 0 θ (u y) := by
  simp [Frames.List.depth, Y.height_standard, Frames.List.length]

namespace Flat
variable (h : Flat Y θ ε u)
include h

theorem deep : ∀ᶠ y in Y.gauss.mean.ae, (u y).lattice ≤ ball 0 := deep_of_integral h.integral (by simp [Y.height_standard])

theorem narrow (p : 0 < θ) : Y.Narrow ε u := ⟨h.integral.mem, le_of_mul_le_mul_right ((h.long.trans (Y.gauss.length_le (by linarith) u)).trans_eq (by ring)) p⟩

theorem mono (p : 0 < θ) (l : θ ≤ t) : Flat Y t ε u := ⟨h.integral, (le_div_iff₀ (p.trans_le l)).1 <| ((le_div_iff₀ p).2 h.long).trans <| by
  simp only [depth_eq h.integral, ← Weight.div_const]
  exact Weight.mono _ fun y => rkMod_mono l (le_refl (u y).lattice)⟩

theorem mul (k : Flat Y θ δ v) (p : 0 < θ) : Flat Y θ (ε + δ) (u * v) := by
  have int := h.integral.mul k.integral (add_smul ..).symm
  have := Y.gauss.mean.mono_ae (f := fun y => lenIn 0 θ (u y) + lenIn 0 θ (v y)) (g := fun y => lenIn 0 θ ((u * v) y) + θ) <| by
    filter_upwards [h.deep, k.deep, deep_of_integral int (by simp [Y.height_standard])] with y a b c
    rw [lenIn_eq a, lenIn_eq b, lenIn_eq c]
    have x := (Bop.deep_iff.2 a).len_le_mul θ (v y); have z := len_eq_of_le_left b (ball θ)
    simp only [Bop.len, Bop.colen, Pi.mul_apply] at x ⊢
    linarith [show len (ball 0 : K.Mod Unit) (ball θ) = θ by simpa using len_lat_ball (⊤ : K.Sub Unit) p.le]
  have a := h.long; have b := k.long
  refine ⟨int, ?_⟩
  simp only [depth_eq, int, h.integral, k.integral, Weight.map_add, mean_const] at a b this ⊢; linarith

end Flat

theorem exists_trim {a : ι → _} (m : ∀ i, a i ∈ Y.forms D) (z : Y.gauss.height D = 0) (p : 0 < ε)
    (small : (D + ε • std n 1).volume * ∑ i, (Y.gauss.mean fun y => tail t (Bop.val (a i y))) ≤ (ε • std n 1).volume * ε) :
    ∃ c, Flat Y 1 ε c ∧ ∀ i, Y.gauss.Vanishes (D + ε • std n 1) (-t - 2) (a i * c) := by
  wlog o : ∀ i, Off Y.sites (a i) generalizing a with H
  · obtain ⟨g, -, o⟩ := Y.exists_fixing (fun i => ⟨_, m i⟩) Set.countable_empty Y.countable (by simp)
    have e (c : Bop K) : tail t (Bop.val (g • c)) = tail t (Bop.val c) := .trans (congrArg₂ gens (Bop.lattice_perm ..) (by simp)) (gens_move g _ (ball (-t)))
    obtain ⟨c, f, k⟩ := H (a := (g • a ·)) (fun i => Y.perm_mem g (m i)) (by simpa only [Pi.smul_apply, e]) o
    exact ⟨g⁻¹ • c, ⟨f.integral.perm _, by simpa using f.long⟩, fun i => by simpa [smul_mul'] using (k i).perm g⁻¹⟩
  have acts (i) : Y.Acts (ε • std n 1) (D + ε • std n 1) (a i) := .of_mem (m i) (o i)
  let B (i) := (Y.act (ε • std n 1) (D + ε • std n 1) (a i)).submodulePreimage (twist (-t - 2) (Y.gauss.lattice _))
  obtain ⟨c, int, -, -, long, zero⟩ := Y.gauss.exists_form (inf_le_left (a := Y.gauss.lattice _) (b := Finset.univ.inf B))
  refine ⟨c, ⟨int, ?_⟩, fun i => zero (acts i) (act_le_iff.2 (inf_le_right.trans (Finset.inf_le (f := B) (Finset.mem_univ i))))⟩
  have w := Y.gauss.bounded (ε • std n 1)
  have each (i) : gens (Y.gauss.lattice _) (B i) ≤ rk (Y.frame (D + ε • std n 1)) * Y.gauss.mean fun y => tail t (Bop.val (a i y)) := by
    have flat : Y.gauss.height (D + ε • std n 1) = 0 := by simp [z, Y.height_standard]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono fun y => lenIn_le_tail (a i y) t) (rk_nonneg _))
    have e := Y.gauss.len_jets (D + ε • std n 1) (-t - 2) (-t - 2 + 1) (m i) (o i)
    have le : (Y.gauss.jet (D + ε • std n 1) (D + ε • std n 1)).act ((Y.act (ε • std n 1) _ (a i)).act (Y.gauss.lattice _)) ≤
        (Reduction.ValuationRanks.Valuations.diag _ (Bop.val (Y.gauss.value (a i)))).act (lat (Y.gauss.jets _)) := by
      rw [Y.gauss.act_jet (acts i)]; exact act_mono _ (by simpa [Y.height_standard] using Y.gauss.jet_le (ε • std n 1) (D + ε • std n 1))
    have w := diag_within (t := 0) (M := lat (Y.gauss.jets (D + ε • std n 1))) (Y.gauss.value (a i))
    refine le_trans ?_ e.le
    rw [← gens_act, ← gens_inf]
    refine le_trans ?_ ((gens_mono le (le_refl (ball (-t - 2))) (w.trans_le le_sup_right)).trans (gens_le_slab_of_within_ball _ w))
    rw [gens_act (Y.gauss.jet ..), ← gens_inf _ (Lin.Map.submodulePreimage ..)]
    exact gens_anti _ (le_inf inf_le_left ((Y.gauss.le_twist_iff (inf_le_left.trans ((acts i).act_le_sub _))).2 (by simpa only [flat, sub_zero] using act_le_iff.2 inf_le_right)))
  have x := (len_sup_twist_le (Y.gauss.lattice _) (Y.gauss.lattice _ ⊓ Finset.univ.inf B) zero_le_one).trans_eq (one_mul _)
  have y := Cover.Flags.gens_le_sum .univ B w (Y.gauss.lattice _ ⊓ Finset.univ.inf B)
  have e := len_eq_of_le_left (inf_le_left (a := Y.gauss.lattice _) (b := Finset.univ.inf B)) (twist 1 (Y.gauss.lattice _))
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  specialize long 1
  rw [gens_of_le le_rfl] at y
  rw [len_twist_self _ zero_le_one, Y.gauss.span_lattice] at e
  simp only [← Finset.mul_sum, Y.rk_frame] at sum e long
  have pu := Y.unit_pos
  exact le_of_mul_le_mul_left (by linear_combination x + y + e + sum + long + Y.unit * small) (mul_pos pu ((ample_std (n := n)).smul p).volume_pos)
end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} {l : Filter (ℕ × I)} {K : ℕ × I → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {M : I → ℝ}
  {x y : Germs l Y} {f : Ops Y}

variable (M) in
def Germs.Tight (x : Germs l Y) : Prop := ∃ f, germ l f = x ∧ ∀ ε > 0, ∃ t : ℕ → ℝ, ∀ᶠ j in l, ((Y j).gauss.mean fun y => tail (t j.1 * M j.2) (f j y)) ≤ ε

theorem tight_form {a : BoundedOperatorFamily Y} (h : ∀ᶠ j in l, ∀ᶠ y in (Y j).gauss.mean.ae, (a j y).lattice ≤ ball 0) : (form l a).Tight M :=
  ⟨_, rfl, fun ε p => ⟨0, h.mono fun j h => (Weight.mono_ae _ (f := fun y => tail _ (vals a j y)) (g := fun _ => ε) (h.mono fun y k => (gens_of_le (by simpa using! k)).trans_le p.le)).trans (by simp)⟩⟩

namespace Germs.Tight

theorem mul : x.Tight M → y.Tight M → (x * y).Tight M := by
  rintro ⟨f, rfl, a⟩ ⟨g, rfl, b⟩
  refine ⟨_, map_mul .., fun ε p => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
  refine ⟨s + t, (a.and b).mono fun j h => ?_⟩
  rw [Pi.add_apply, add_mul]; exact (Weight.mono _ fun y => tail_mul (f j y) (g j y) ..).trans (by rw [Weight.map_add]; linarith [h.1, h.2])

theorem add (pos : ∀ i, 0 < M i) : x.Tight M → y.Tight M → (x + y).Tight M := by
  rintro ⟨f, rfl, a⟩ ⟨g, rfl, b⟩
  refine ⟨_, map_add .., fun ε p => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
  refine ⟨s ⊔ t, (a.and b).mono fun j h => (Weight.mono _ fun y => (tail_add (f j y) (g j y) _).trans (add_le_add (tail_anti _ (mul_le_mul_of_nonneg_right
    (le_max_right (s j.1) (t j.1)) (pos j.2).le)) (tail_anti _ (mul_le_mul_of_nonneg_right (le_max_left (s j.1) _) (pos j.2).le)))).trans (by rw [Weight.map_add]; linarith [h.1, h.2])⟩

theorem eventually {ε} (p : 0 < ε) : (germ l f).Tight M → ∃ t : ℕ → ℝ, ∀ᶠ j in l, ((Y j).gauss.mean fun y => tail (t j.1 * M j.2) (f j y)) ≤ ε := fun ⟨g, e, h⟩ =>
  (h _ (half_pos p)).imp fun t h => (h.and ((germ_eq.1 e.symm).eventually_le_const (half_pos p))).mono fun j h => by
    have := (Y j).gauss.mean.mono fun y => (tail_add (f j y - g j y) (g j y) (t j.1 * M j.2)).trans (add_le_add le_rfl (tail_le ..))
    simp only [sub_add_cancel, Weight.map_add] at this
    exact this.trans ((add_le_add h.1 h.2).trans (by simp))

end Germs.Tight
end SteinbergForms.Canonical.Map
