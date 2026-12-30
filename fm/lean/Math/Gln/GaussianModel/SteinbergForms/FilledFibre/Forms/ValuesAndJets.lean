import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace Frames.Vertex
variable {Y : Frames n K} (v w : Y.Vertex) {D E F : Divisor n} {a b : Y.Pt → Bop K} {s t θ : ℝ}

theorem vanishes_of_length (h : a ∈ Y.forms D) (l : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball s) (z : v.length s (t - v.height D) a ≤ 0) : v.Vanishes D t a :=
  ⟨h, v.maximum h fun _ => (v.mean.mono_ae (l.mono fun _ l => len_mono_left (inf_le_of_left_le (le_inf le_rfl l)) _) (bdd_lenIn ..) (bdd_lenIn ..)).trans z⟩

theorem length_eq_zero (l : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball t) (s) : v.length s t a = 0 :=
  (v.mean.congr_ae (g := fun _ => 0) (l.mono fun _ l => len_of_le (inf_le_of_left_le l))).trans (by simp)

theorem vanishes_iff_ae (h : a ∈ Y.forms D) : v.Vanishes D t a ↔ ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball (t - v.height D) :=
  ⟨(·.ae), fun l => v.vanishes_of_length h l (v.length_eq_zero l _).le⟩
theorem vanishes_of_ae (h : a ∈ Y.forms D) (l : ∀ᶠ y in v.mean.full, ‖a y‖ ≤ (ℓ : ℝ) ^ (v.height D - t)) : v.Vanishes D t a :=
  (v.vanishes_iff_ae h).2 (l.mono fun _ => norm_le_iff_ball.1)
theorem vanishes_iff_length (h : a ∈ Y.forms D) : v.Vanishes D t a ↔ ∀ s, v.length s (t - v.height D) a = 0 :=
  ⟨fun k => v.length_eq_zero k.ae, fun z => let ⟨s, l⟩ := v.exists_ae_le h; v.vanishes_of_length h l (z s).le⟩
theorem vanishes_of_depth (h : v.Integral D a) (z : v.depth D t a ≤ 0) : v.Vanishes D t a := v.vanishes_of_length h.1 (by simpa using h.vanishes.ae) z
theorem vanishes_iff_value (h : a ∈ Y.forms D) (o : Off Y.sites a) : v.Vanishes D t a ↔ (v.value a).lattice ≤ ball (t - v.height D) := by
  simp only [v.vanishes_iff_length h, le_ball_iff_len (Bop.lattice_within _), ← v.lenIn_value _ _ h o, lenIn]

theorem exists_vanishes (h : a ∈ Y.forms D) : ∃ t, v.Vanishes D t a :=
  let ⟨s, l⟩ := v.exists_ae_le h; ⟨s + v.height D, (v.vanishes_iff_ae h).2 (by simpa using l)⟩
theorem eventually_integral (h : a ∈ Y.forms D) : ∀ᶠ t in atTop, v.Integral D (pw t * a) :=
  let ⟨s, h⟩ := v.exists_vanishes h; (eventually_ge_atTop (-s)).mono fun t l => ((h.vanishes_power_mul t).mono (by linarith)).integral

variable {v} in
theorem _root_.SteinbergForms.Filling.Frames.List.Vanishes.change (h : v.Vanishes D t a) (m : a ∈ Y.forms E) (l : s - v.height E ≤ t - v.height D) : v.Vanishes E s a :=
  (v.vanishes_iff_ae m).2 (h.ae.mono fun _ h => h.trans (ball_le_ball l))
theorem vanishes_one (h : 0 ≤ D) : v.Vanishes D (v.height D) 1 := List.Integral.one.vanishes.change (Y.one_mem h) (by simp)

theorem eq_of_ae (h : a ∈ Y.forms D) (k : b ∈ Y.forms D) (e : a =ᶠ[v.mean.full] b) : a =ᶠ[Y.large] b :=
  eventuallyEq_iff_sub.2 <| List.Vanishes.eq_zero fun _ => (v.vanishes_iff_ae (sub_mem h k)).2 (e.mono fun _ e => by simp [e])

@[simp] theorem value_zero : v.value 0 = 0 := v.value_const .zero
@[simp] theorem value_one : v.value 1 = 1 := v.value_const .one
theorem value_sub (h : a ∈ Y.forms D) (k : b ∈ Y.forms D) (o : Off Y.sites a) (p : Off Y.sites b) : v.value (a - b) = v.value a - v.value b := by
  rw [eq_sub_iff_add_eq, ← v.value_add (sub_mem h k) k (o.sub p) p, sub_add_cancel]

theorem value_sum {α : Type*} {s : Finset α} {a : α → Y.Pt → Bop K} (h : ∀ j, a j ∈ Y.forms D) (o : ∀ j, Off Y.sites (a j)) :
    v.value (∑ j ∈ s, a j) = ∑ j ∈ s, v.value (a j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ i => rw [Finset.sum_cons, Finset.sum_cons, v.value_add (h j) (sum_mem fun j _ => h j) (o j) (.sum fun j _ => o j), i]

theorem eq_zero_of_rank (h : a ∈ Y.forms D) (z : v.rank a ≤ 0) : a =ᶠ[Y.large] 0 := by
  obtain ⟨g, o⟩ := Y.exists_off Y.countable h
  have h := Y.perm_mem g h
  have z : v.value (g • a) = 0 := Bop.rank_eq_zero.1 ((v.rank_value h o).trans ((v.rank_perm g).trans (z.antisymm (v.rank_nonneg a))))
  exact (List.Vanishes.eq_zero fun _ => (v.vanishes_iff_value h o).2 (by simp [z])).mono fun _ => (smul_eq_zero_iff_eq g).1

@[simp] theorem span_lattice (D) : span (v.lattice D) = Y.frame D := by simp [List.lattice]
theorem lattice_le_sub (D) : v.lattice D ≤ sub (Y.frame D) := inf_le_left
theorem lies_lattice (D) : Lies Y.sites (v.lattice D) := (Lies _).inf (lies_sub.2 (Y.on_frame D)) (Lies.lies_submodulePreimage (lies_ball ..) (v.on_jet D D))
theorem twist_lattice (t D) : twist t (v.lattice D) = sub (Y.frame D) ⊓ (v.jet D D).submodulePreimage (ball (t - v.height D)) := by
  rw [List.lattice, Hom.map_inf, twist_sub, ← preact_twist, twist_ball, sub_eq_add_neg]

theorem jet_one (l : D ≤ E) (F) : (v.jet E F).comp (Y.act D E 1) = v.jet D F := by simp [v.jet_act F (Acts.one l).1 .one]
theorem image_jet (D F) : (v.jet D F).image (Y.frame D) = (v.jet D F).range := by rw [← Lin.Map.image_comp, v.jet_one le_rfl]
theorem act_jet (h : Y.Acts D E a) (F M) : (v.jet E F).act ((Y.act D E a).act M) = (v.onJets F a).act ((v.jet D F).act M) := by
  rw [← act_comp, v.jet_act F h.1 h.2, act_comp]

theorem frame_inf_ker (D) : Y.frame D ⊓ (v.jet D D).ker = ⊥ := by
  have : sub (Y.frame D ⊓ (v.jet D D).ker) ≤ v.lattice D := by rw [Hom.map_inf, ← preact_sub, List.lattice]; gcongr; simp
  exact sub_le_ball_iff.1 (sub_within_iff.1 (this.trans_within (v.bounded D)))
theorem rk_jet {X} (l : X ≤ Y.frame D) : rk ((v.jet D D).image X) = rk X := by
  simpa [le_bot_iff.1 ((inf_le_inf_right _ l).trans (v.frame_inf_ker D).le)] using (v.jet D D).rk_exact X
@[simp] theorem rk_jets (D) : rk (v.jets D) = rk (Y.frame D) := by rw [← v.rk_jet le_rfl, image_jet]

theorem preact_one (h : D ≤ E) : sub (Y.frame D) ⊓ (Y.act D E 1).submodulePreimage (v.lattice E) = twist (v.height D - v.height E) (v.lattice D) := by
  rw [← v.into (Divisor.deg_le h), Hom.map_inf, twist_sub, ← preact_twist, twist_ball, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  congr 1
  refine eq_of_forall_le_iff fun M => ?_
  rw [← act_le_iff, List.lattice, le_inf_iff, ← act_le_iff, ← act_comp, v.jet_one h, act_le_iff (a := v.jet D E), and_iff_right ((Acts.one h).act_le_sub M)]

theorem jet_le (D F) : (v.jet D F).act (v.lattice D) ≤ twist (-v.height D) (lat (v.jets F)) := by
  have l : D ≤ D ⊔ F := le_sup_left
  have := act_mono (v.jet _ F) (act_le_iff.2 ((v.preact_one l).ge.trans inf_le_right))
  rw [← act_comp, v.jet_one l, v.onto (Divisor.deg_le le_sup_right), act_twist, twist_le_iff, twist_twist] at this
  exact this.trans (twist_le_twist (by linarith) le_rfl)

variable {M : K.Mod (Fin (Y.dim E))}
theorem le_twist_iff (l : M ≤ sub (Y.frame E)) : M ≤ twist t (v.lattice E) ↔ (v.jet E E).act M ≤ ball (t - v.height E) := by
  rw [twist_lattice, le_inf_iff, act_le_iff, and_iff_right l]
theorem jet_within (F) (w : M ≲ v.lattice E) : (v.jet E F).act M ≲ ball t := by within [w.act (v.jet E F), v.jet_le E F]

theorem len_eq_jet (t) (w : M ≲ v.lattice E) : len M (twist t (v.lattice E)) = len ((v.jet E E).act M) (ball (t - v.height E)) := by
  rw [twist_lattice, inf_comm, len_inf_of_le (within_sub_iff.1 (w.trans_le inf_le_left)), len_act_eq _ _ _ (v.jet_within E w)]
theorem len_jet_le (F t) (w : M ≲ v.lattice E) : len ((v.jet E F).act M) (ball (t - v.height E)) ≤ len M (twist t (v.lattice E)) := by
  rw [len_act_eq _ _ _ (v.jet_within F w)]
  refine len_mono_right _ (act_le_iff.1 ?_)
  grw [act_twist, jet_le, lat_le_ball]; simp [sub_eq_add_neg]

theorem act_le (h : v.Vanishes (E - D) t a) (o : Off Y.sites a) : (Y.act D E a).act (v.lattice D) ≤ twist t (v.lattice E) := by
  have k : Y.Acts D E a := ⟨h.1, o⟩
  grw [v.le_twist_iff (k.act_le_sub _), v.act_jet k, jet_le, twist_lat, diag_le_ball ((v.vanishes_iff_value h.1 o).1 h) inf_le_right]
  exact ball_le_ball (by rw [_root_.map_sub]; linarith)
theorem act_le_lattice (h : v.Integral (E - D) a) (o : Off Y.sites a) : (Y.act D E a).act (v.lattice D) ≤ v.lattice E := by
  simpa using v.act_le h.vanishes o
theorem act_within (h : Y.Acts D E a) : (Y.act D E a).act (v.lattice D) ≲ v.lattice E := by
  within [v.act_le (v.exists_vanishes h.1).choose_spec h.2]

theorem len_onJets (h : a ∈ Y.forms D) (o : Off Y.sites a) (E t) :
    len ((v.onJets E a).act (lat (v.jets E))) (ball t) = rk (Y.frame E) * len (v.value a).lattice (ball t) := by
  obtain ⟨s, l⟩ := (v.value a).exists_divisible
  rw [← lenIn_eq l, v.lenIn_value _ _ h o, ← v.len_jets E s t h o, inf_eq_left.2 (by simpa using diag_le_ball l (lat_le_ball (v.jets E)))]

theorem rk_onJets (h : a ∈ Y.forms D) (o : Off Y.sites a) (E) : rk ((v.onJets E a).image (v.jets E)) = rk (Y.frame E) * v.rank a := by
  have p := tendsto_len_div_atTop _ (diag_within (M := lat (v.jets E)) (v.value a))
  have q := (tendsto_len_div_atTop _ (v.value a).lattice_within).const_mul (rk (Y.frame E))
  simpa [List.rank, ← v.rank_value h o] using show _ = _ * (v.value a).rank from
    (tendsto_nhds_unique p (q.congr fun t => by rw [v.len_onJets h o, mul_div_assoc])).trans (by rw [Bop.span_lattice, Bop.rank])

theorem depth_eq_value (h : v.Integral D a) (o : Off Y.sites a) (θ) : v.depth D θ a = len (v.value a).lattice (ball (θ - v.height D)) := by
  rw [List.depth, ← v.lenIn_value _ _ h.1 o, lenIn_eq (by simpa using (v.vanishes_iff_value h.1 o).1 h.vanishes)]

theorem len_twisted (h : Y.Acts D E a) (F θ) : len ((v.onJets F a).act (twist (-v.height D) (lat (v.jets F)))) (ball (θ - v.height E)) =
    rk (Y.frame F) * len (v.value a).lattice (ball (θ - v.height (E - D))) := by
  rw [act_twist, len_twist_left _ _ _ (diag_within _), twist_ball, v.len_onJets h.1 h.2, _root_.map_sub]; congr 3; ring

theorem len_value_le (h : Y.Acts D E a) (θ) :
    rk (Y.frame D) * len (v.value a).lattice (ball (θ - v.height (E - D))) ≤ len ((Y.act D E a).act (v.lattice D)) (twist θ (v.lattice E)) := by
  grw [← v.len_jet_le D θ (v.act_within h), v.act_jet h, v.onto le_rfl, v.len_twisted h]

theorem le_len_act (h : v.Integral (E - D) a) (o : Off Y.sites a) (θ) :
    rk (Y.frame D) * v.depth (E - D) θ a ≤ len ((Y.act D E a).act (v.lattice D)) (twist θ (v.lattice E)) :=
  v.depth_eq_value h o θ ▸ v.len_value_le ⟨h.1, o⟩ θ

theorem len_act_le (h : v.Integral (E - D) a) (o : Off Y.sites a) (θ) :
    len ((Y.act D E a).act (v.lattice D)) (twist θ (v.lattice E)) ≤ rk (Y.frame E) * v.depth (E - D) θ a := by
  have k : Y.Acts D E a := ⟨h.1, o⟩
  rw [v.len_eq_jet θ (v.act_within k), v.act_jet k, v.depth_eq_value h o, ← v.len_twisted k]
  exact len_mono_left (act_mono _ (v.jet_le D E)) _ (diag_within _)

theorem le_rk_act (h : Y.Acts D E a) : rk (Y.frame D) * v.rank a ≤ rk (Y.act D E a).range := by
  grw [← (v.jet E D).rk_image_le, ← Lin.Map.image_comp, v.jet_act D h.1 h.2, Lin.Map.image_comp, v.rk_onJets h.1 h.2]

theorem rk_act_le (h : Y.Acts D E a) : rk (Y.act D E a).range ≤ rk (Y.frame E) * v.rank a := by
  grw [← v.rk_jet (h.image_le _), ← Lin.Map.image_comp, v.jet_act E h.1 h.2, Lin.Map.image_comp, ← v.rk_onJets h.1 h.2]
  exact rk_mono (Lin.Map.image_mono _ (v.range_le D E))

theorem vanishes_of_act_le (p : Ample D) (h : Y.Acts D E a) (l : (Y.act D E a).act (v.lattice D) ≤ twist t (v.lattice E)) : v.Vanishes (E - D) t a :=
  (v.vanishes_iff_value h.1 h.2).2 <| le_of_len (by within [(v.value a).lattice_within]) <|
    nonpos_of_mul_nonpos_right ((v.len_value_le h t).trans_eq (len_of_le l)) (Y.rk_frame_pos p)

include v in
theorem act_congr (h : Y.Acts D E a) (k : Y.Acts D E b) (e : a =ᶠ[Y.large] b) : Y.act D E a = Y.act D E b := by
  have := v.rk_act_le (h.sub k)
  rw [v.rank_congr (eventuallyEq_iff_sub.1 e), h.act_sub k] at this
  refine Lin.Map.graph_injective (dist_le_zero.1 ?_)
  grw [Lin.Map.dist_graph, this]; simp [List.rank]

include v in
theorem eq_of_act_eq (p : Ample D) (h : Y.Acts D E a) (k : Y.Acts D E b) (e : Y.act D E a = Y.act D E b) : a =ᶠ[Y.large] b :=
  eventuallyEq_iff_sub.2 <| List.Vanishes.eq_zero fun _ => v.vanishes_of_act_le p (h.sub k) (by simp [h.act_sub k, e])

theorem rank_eq (h : a ∈ Y.forms D) : v.rank a = w.rank a := by
  have := v.neZero
  suffices k : ∀ v w : Y.Vertex, v.rank a ≤ w.rank a from (k v w).antisymm (k w v)
  intro v w
  obtain ⟨g, o⟩ := Y.exists_off Y.countable h
  refine one_mul (w.rank a) ▸ ge_of_tendsto ((Divisor.ample_std.tendsto_volume D).mul_const (w.rank a)) ((eventually_gt_atTop 0).mono fun t p => ?_)
  have k : Y.Acts (t • .std n 1) (D + t • .std n 1) (g • a) := .of_mem (Y.perm_mem g h) o
  have := (v.le_rk_act k).trans (w.rk_act_le k)
  rwa [Y.rk_frame, Y.rk_frame, mul_assoc, mul_assoc, mul_le_mul_iff_right₀ Y.unit_pos, List.rank_perm, List.rank_perm,
    ← le_div_iff₀' (Divisor.ample_std.smul p).volume_pos, mul_div_right_comm] at this

include v in
theorem eq_zero_of_deg [n.AtLeastTwo] (h : a ∈ Y.forms D) (z : ¬0 ≤ Divisor.deg D) : a =ᶠ[Y.large] 0 := by
  obtain ⟨g, o⟩ := Y.exists_off Y.countable h
  obtain ⟨j, z⟩ := not_forall.1 z
  let E := Divisor.std n fun _ => -Divisor.deg D j
  have k : Y.Acts E (D + E) (g • a) := .of_mem (Y.perm_mem g h) o
  have := (v.le_rk_act k).trans (v.rk_act_le k)
  rw [Y.frame_eq_bot (D := D + E) fun p => by simpa [E] using p j, rk_bot, zero_mul, List.rank_perm] at this
  exact v.eq_zero_of_rank h (nonpos_of_mul_nonpos_right this (Y.rk_frame_pos fun _ => by simpa [E] using z))
end Frames.Vertex

end SteinbergForms.Filling
