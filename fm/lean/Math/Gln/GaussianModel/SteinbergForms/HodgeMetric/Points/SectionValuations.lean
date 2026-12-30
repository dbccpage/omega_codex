import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

section
variable {Y : Filling.Frames n K} (v : Y.Vertex) {D E F : Divisor n} {a b : Y.Pt → Bop K} {s t u : ℝ}

def above (D : Divisor n) (t : ℝ) : K.Mod (Fin (Y.dim D)) := twist (t + v.height D) (v.lattice D)

def productValuationModule (D E : Divisor n) (a : Y.Pt → Bop K) (t : ℝ) : K.Mod (Fin (Y.dim D)) := sub (Y.frame D) ⊓ (Y.act D (D + E) a).submodulePreimage (above v (D + E) t)

@[simp] theorem twist_above : twist s (above v D t) = above v D (s + t) := by simp [above, add_assoc]

@[simp] theorem twist_vanishingModule : twist s (productValuationModule v D E a t) = productValuationModule v D E a (s + t) := by rw [productValuationModule, productValuationModule, ← twist_above, preact_twist, Hom.map_inf, twist_sub]

@[gcongr] theorem above_mono (h : s ≤ t) : above v D t ≤ above v D s := twist_le_twist (by simpa) le_rfl

@[gcongr] theorem productValuationModule_anti (h : s ≤ t) : productValuationModule v D E a t ≤ productValuationModule v D E a s := by unfold productValuationModule; gcongr

theorem above_le : above v D t ≤ sub (Y.frame D) := twist_le_sub.2 inf_le_left

theorem above_within (D s t) : above v D s ≲ above v D t := by simp [above]

theorem above_bounded (D t) : above v D t ≲ ball 0 := by simpa [above] using v.bounded D

theorem len_above (h : s ≤ t) : len (above v D s) (above v D t) = (t - s) * rk (Y.frame D) := by
  simpa [above, v.span_lattice, ← add_assoc] using len_twist_self (above v D s) (sub_nonneg.2 h) (above_bounded ..)

theorem above_eq (h : deg D ≤ deg F) : above v D t = sub (Y.frame D) ⊓ (v.jet D F).submodulePreimage (ball t) := by
  rw [above, ← v.into h, Hom.map_inf, ← preact_twist, twist_sub, twist_ball, add_neg_cancel_right]

theorem jet_above : (v.jet D D).act (above v D t) = twist t (lat (v.jets D)) := by simp [above, v.onto le_rfl]

theorem jet_le (h : deg D ≤ deg F) : (v.jet D F).act (above v D t) ≤ twist t (lat (v.jets F)) := twist_lat t (v.jets F) ▸
  le_inf (span_le_iff.1 (by grw [span_act, le_top (a := span _)]; exact v.range_le ..)) (act_le_iff.2 ((above_eq v h).trans_le inf_le_right))

theorem disjoint_jet (h : deg D ≤ deg F) : Disjoint (Y.frame D) (v.jet D F).ker := disjoint_iff.2 <| sub_le_ball_iff.1 <| sub_within_iff.1 <|
  LE.le.trans_within (by rw [above_eq v h, Hom.map_inf, ← preact_sub]; gcongr; simp) (above_bounded v D 0)

omit [SteinbergRankThree.Datum] in
theorem preact_comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : K.Map κ μ) (g : K.Map ι κ) (M) : (f.comp g).submodulePreimage M = g.submodulePreimage (f.submodulePreimage M) :=
  eq_of_forall_le_iff fun _ => by simp only [← act_le_iff, act_comp]

variable (Y) in
structure IsForm (E : Divisor n) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms E
  off : Off Y.sites a

theorem IsForm.acts (h : IsForm Y E a) (D) : Y.Acts D (D + E) a := .of_mem h.1 h.2

theorem IsForm.one : IsForm Y 0 1 := ⟨Y.one_mem le_rfl, .one⟩

theorem IsForm.mul (h : IsForm Y E a) (k : IsForm Y F b) : IsForm Y (E + F) (a * b) := ⟨Y.mul_mem h.1 k.1, h.2.mul k.2⟩

theorem IsForm.pow (h : IsForm Y E a) (j : ℕ) : IsForm Y (j • E) (a ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j i => simpa only [succ_nsmul, pow_succ] using i.mul h

theorem preact_frame (h : Y.Acts D E a) (M) : (Y.act D E a).submodulePreimage (sub (Y.frame E) ⊓ M) = (Y.act D E a).submodulePreimage M :=
  eq_of_forall_le_iff fun _ => by simp only [← act_le_iff, le_inf_iff, h.act_le_sub, true_and]

theorem vanishingModule_eq_inf_preact (h : IsForm Y E a) (l : deg (D + E) ≤ deg F) : productValuationModule v D E a t = sub (Y.frame D) ⊓ (v.jet D F).submodulePreimage ((v.onJets F a).submodulePreimage (ball t)) := by
  rw [productValuationModule, above_eq v l, preact_frame (h.acts D), ← preact_comp, v.jet_act F (h.acts D).1 h.2, preact_comp]

theorem onJets_one : v.onJets F 1 = 1 := by
  rw [Frames.List.onJets, show v.value 1 = 1 from v.value_const .one]; ext; simp [Reduction.ValuationRanks.Valuations.diag_apply]

theorem productValuationModule_zero_one : productValuationModule v D 0 1 t = above v D t := by
  rw [vanishingModule_eq_inf_preact v .one (F := D) (by simp), above_eq v le_rfl, onJets_one, ← preact_comp]; rfl

theorem preact_vanishingModule_eq_mul [NeZero n] (h : IsForm Y E a) (k : Y.Acts D F b) {H} (m : IsForm Y H (a * b)) :
    sub (Y.frame D) ⊓ (Y.act D F b).submodulePreimage (productValuationModule v F E a t) = productValuationModule v D H (a * b) t := by
  obtain ⟨B, p, q⟩ : ∃ B : Divisor n, deg (F + E) ≤ deg B ∧ deg (D + H) ≤ deg B := ⟨.std n (deg (F + E) ⊔ deg (D + H)), by simp⟩
  rw [vanishingModule_eq_inf_preact v h p, vanishingModule_eq_inf_preact v m q, preact_frame k, ← preact_comp, v.jet_act B k.1 k.2, preact_comp, ← preact_comp (v.onJets B a)]
  congr 3; ext; simp [v.value_mul h.1 k.1 h.2 k.2, Reduction.ValuationRanks.Valuations.diag_apply]

theorem preact_above [NeZero n] (l : D ≤ F) : sub (Y.frame D) ⊓ (Y.act D F 1).submodulePreimage (above v F t) = above v D t := by
  simpa [productValuationModule_zero_one] using preact_vanishingModule_eq_mul v (t := t) .one (.one l) (H := 0) (by simpa using .one)

theorem act_one_vanishingModule_le [NeZero n] (h : IsForm Y E a) (l : D ≤ F) : (Y.act D F 1).act (productValuationModule v D E a t) ≤ productValuationModule v F E a t :=
  act_le_iff.2 (by simpa only [mul_one] using (preact_vanishingModule_eq_mul v (t := t) h (.one l) (H := E) (by simpa)).ge.trans inf_le_right)

theorem vanishingModule_le_preact_ball (h : IsForm Y E a) (d : 0 ≤ deg E) : productValuationModule v D E a t ≤ ((v.onJets D a).comp (v.jet D D)).submodulePreimage (ball t) := by
  rw [← v.jet_act D (h.acts D).1 h.2, preact_comp]
  exact inf_le_right.trans (preact_mono _ (act_le_iff.1 (by grw [above, act_twist, v.onto (by simpa), lat_le_ball]; simp [-map_add])))

theorem reads_twist {A M} (h : v.Reads E A M) (t) : v.Reads E (fun y => twist t (A y)) (twist t M) := by
  induction h with
  | top => simpa only [show twist t (⊤ : K.Mod Unit) = ⊤ by simp, twist_sub] using .top
  | bot => simpa using .bot
  | ball => simpa using .ball _
  | sup _ _ i j => simpa using i.sup j
  | inf _ _ i j => simpa using i.inf j
  | act _ m o i => simpa using i.act m o
  | preact _ m o i => simpa only [preact_twist, Hom.map_inf, twist_sub] using i.preact m o

theorem le_of_reads {A M} (h : v.Reads E A M) (w : M ≲ ball 0) (l : ∀ᶠ y in v.mean.full, A y ≤ ball t) : M ≤ ball t := by
  obtain ⟨s, m⟩ := within_ball_iff.1 w
  rw [← len_eq_zero, ← inf_eq_left.2 m, h.len_eq, v.mean.congr_ae (g := fun _ => 0) (l.mono fun _ h => len_of_le (inf_le_left.trans h))]; simp

theorem above_inf_productValuationModule_le [NeZero n] (h : IsForm Y E a) (k : IsForm Y F b)
    (l : ∀ᶠ y in v.mean.full, ball s ⊓ (Bop.val (a y)).submodulePreimage (ball t) ≤ (Bop.val (b y)).submodulePreimage (ball u)) : above v D s ⊓ productValuationModule v D E a t ≤ productValuationModule v D F b u := by
  obtain ⟨B, o, p, q⟩ : ∃ B : Divisor n, deg D ≤ deg B ∧ deg (D + E) ≤ deg B ∧ deg (D + F) ≤ deg B :=
    ⟨.std n (deg D ⊔ (deg (D + E) ⊔ deg (D + F))), by simp only [← sup_le_iff, Divisor.deg_std, le_rfl]⟩
  have := le_of_reads v (E := B) (.act (.inf (.ball s) (.preact (.ball t) h.1 h.2)) k.1 k.2)
    (diag_within _ (by within)) (l.mono fun _ => act_le_iff.2)
  rw [vanishingModule_eq_inf_preact v h p, vanishingModule_eq_inf_preact v k q]
  refine le_inf (inf_le_right.trans inf_le_left) (act_le_iff.1 (le_trans ?_ (act_le_iff.1 this)))
  have j : (v.jet D B).act (above v D s) ≤ sub (v.jets B) := by grw [jet_le v o, twist_le_sub, lat_le_sub]
  refine le_inf (by grw [inf_le_left, jet_le v o]) (le_inf (by grw [inf_le_left, j]) (act_le_iff.1 (twist_lat t (v.jets B) ▸
    le_inf ?_ (act_le_iff.2 (act_le_iff.2 (inf_le_right.trans inf_le_right))))))
  grw [← v.act_jet (h.acts D), ← span_le_iff, span_act, le_top (a := span _)]; exact v.range_le ..

theorem above_le_vanishingModule [NeZero n] (h : IsForm Y E a) (l : ∀ᶠ y in v.mean.full, (a y).lattice ≤ ball 0) : above v D t ≤ productValuationModule v D E a t := by
  simpa [productValuationModule_zero_one] using above_inf_productValuationModule_le v (D := D) (s := t) (t := t) (u := t) .one h
    (l.mono fun _ h => inf_le_left.trans (act_le_iff.1 (by simpa using SteinbergRankThree.Divisible.act_le h t)))

end

variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) [NeZero n] {D E : Divisor n} {r r' : Fin 2 → ℝ} {s t u τ : ℝ}

def deep (r : Fin 2 → ℝ) : Y.Vertex := T.vertex 1 fun k i => if i = 0 then 0 else r k

theorem deep_zero : deep T 0 = Y.gauss := by simpa [deep] using! T.vertex_zero

@[simp] theorem height_coord (k i) : (deep T r).height (.single (.coord k i) t) = t * if i = 0 then 0 else r k := by
  simpa [deep] using (map_smul _ t _).trans congr(t • $(T.height_eq 1 (fun k i => if i = 0 then 0 else r k) k i))

@[simp] theorem height_std (w) : (deep T r).height (.std n w) = 0 := by simp [Divisor.std_apply]

theorem graded_deep (r) : (deep T r).Graded Wall.coord := by simpa using! T.graded 1 fun k i => if i = 0 then 0 else r k

theorem above_le_above (p : 0 ≤ deg D) (h : t + (deep T r').height D + ∑ k, deg D k * max (r k - r' k) 0 ≤ s + (deep T r).height D) :
    above (deep T r) D s ≤ above (deep T r') D t := by
  refine ((twist _).mono (T.lattice_le_twist 1 _ 1 (fun k i => if i = 0 then 0 else r' k) D)).trans ((twist_twist ..).trans_le (twist_le_twist ?_ le_rfl))
  refine le_add_neg_iff_add_le.2 (le_trans (add_le_add_right (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) (p k)) _) h)
  rw [T.height_eq]; split <;> simp

theorem above_concave (m : τ ∈ Set.Icc 0 1) {ρ} (e : τ • r + (1 - τ) • r' = ρ) (l : u ≤ τ * s + (1 - τ) * t) (w) :
    above (deep T r) (.std n w) s ⊓ above (deep T r') (.std n w) t ≤ above (deep T ρ) (.std n w) u := by
  simp only [above, height_std, add_zero]
  refine (T.concave _ _ _ _ _ _ m).trans (twist_le_twist l (le_of_eq ?_))
  rw [deep, ← e]; congr 3; ext k i; by_cases h : i = 0 <;> simp [h]

theorem vanishingModule_deep_inf_le (m : τ ∈ Set.Icc 0 1) {ρ} (e : τ • r + (1 - τ) • r' = ρ) (l : u ≤ τ * s + (1 - τ) * t) (w b a) :
    productValuationModule (deep T r) (.std n w) (.std n b) a s ⊓ productValuationModule (deep T r') (.std n w) (.std n b) a t ≤ productValuationModule (deep T ρ) (.std n w) (.std n b) a u := by
  have := above_concave T m e l (w + b)
  rw [map_add] at this
  rw [productValuationModule, productValuationModule, ← inf_inf_distrib_left]
  exact inf_le_inf_left _ ((Lin.Map.preimage_inf ..).ge.trans (preact_mono _ this))

end SteinbergForms.Cover.Points
