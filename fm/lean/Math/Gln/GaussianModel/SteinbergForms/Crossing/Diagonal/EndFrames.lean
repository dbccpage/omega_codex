import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.GoodLatticeTransfer
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Jets
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.FormImages

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Finset Filter Topology Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg volume)
open Sections (secs)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {U S : Set Site} {m : K.Sub Unit} {θ t η : ℝ} {e : ℝ × ℝ}
set_option linter.unusedSectionVars false
attribute [local simp] diag_apply Frames.List.onJets

theorem Near.iff_gens {X Y : K.Mod ι} (w : X ≲ ball 0) : Near e X Y ↔ 0 ≤ e.1 ∧ gens (twist e.1 X) Y ≤ e.2 := by
  refine ⟨fun h => ⟨h.1, le_of_tendsto (tendsto_gens ..) (eventually_mem_nhdsWithin.mono fun t p => (div_le_iff₀' p).2 ?_)⟩, fun h => ?_⟩
  · have := Near.out_le (e := (0, e.2)) (X := twist e.1 X) (Y := Y) (t := t) ⟨le_rfl, by simpa only [twist_zero] using h.2⟩ (le_of_lt p)
    rwa [twist_zero, len_self, zero_add] at this
  obtain ⟨E, -, k, r⟩ := exists_generators (twist e.1 X) Y
  exact ⟨h.1, span E, r ▸ h.2, by grw [k, ← span_le_iff.1 le_rfl]⟩

protected theorem Near.smul {X Y : K.Mod ι} (h : Near e X Y) (w : X ≲ ball 0) (o : On Uᶜ m) (x : Lies U X) (y : Lies U Y) : Near (e.1, rk m * e.2) (lat m • X) (lat m • Y) := by
  refine (iff_gens ((smul_within).trans w)).2 ⟨h.1, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((iff_gens w).1 h).2 (rk_nonneg m))⟩
  refine tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun t => ?_)
  rw [← smul_twist, ← smul_twist, ← smul_sup_eq, len_smul_right _ _ _ ((within_twist ..).trans_le le_sup_right)]; simp [mul_div_assoc]

protected theorem Near.move {X Y : K.Mod ι} (h : Near e X Y) (π) : Near e (move π X) (move π Y) := let ⟨p, E, r, l⟩ := h
  ⟨p, perm π E, by simpa, by simpa using (move_le_move_iff (g := π)).2 l⟩

theorem act_finsetSup {κ α : Type} [Finite κ] (f : K.Map ι κ) (s : Finset α) (X) : f.act (s.sup X) = s.sup (f.act <| X ·) := Sections.image_finsetSup ..

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Fibre n K} {H D D' d : Filling.Divisor n} {a b : Y.Pt → Bop K}

theorem on_value (h : a ∈ Y.ringOff Y.sites) (o : ∀ y, (a y).On S) : (Y.gauss.value a).On (Y.sites ∪ S) := by
  obtain ⟨⟨D, m⟩, off⟩ := h
  obtain ⟨T, c, t⟩ := Y.exists_on m
  refine ⟨Y.sites ∪ T ∩ S, by gcongr; simp, Y.countable.union (c.mono (by simp)), fun g f => ?_⟩
  have e : g • a = a := funext fun y => ((t y).inter (o y)).fixed fun s m => f s (.inr m)
  have := Y.gauss.value_perm m off fun s m => f s (.inl m)
  rw [e] at this; rw [Hom.map_graph]; exact congr((Bop.val $this.symm).graph)

theorem hasMap_diag {f : SideOperator K} (h : (On U).HasMap f) : (On U).HasMap (Reduction.ValuationRanks.Valuations.diag ι f) := .comp (.ofMat _) (.comp (.right h) (.ofMat _))

theorem on_range {κ μ : Type} [Finite κ] [Finite μ] {f : K.Map κ μ} (h : (On U).HasMap f) : On U f.range := h.image (Class.top _)

theorem act_jet_lat (z : Y.gauss.height D = 0) (l : deg D ≤ deg H) : (Y.gauss.jet D H).act (lat (Y.frame D)) = lat (secs D H Y) := by
  rw [← Y.gauss_lattice, ← Y.gauss.into l, act_inf_preact, act_sub, Y.gauss.image_jet, z, neg_zero]; rfl

theorem on_sites_frameSections : On Y.sites (secs D H Y) := on_range (Y.gauss.on_jet D H)

section
variable (P : FilledFibreForms.Packing K ι S)

def packMap : K.Map ι Unit := ∑ i, (Bop.val (P.u i)).comp (.ofMat (.pull fun _ => i))

theorem packMap_apply (x) : packMap P x = ∑ i, Bop.val (P.u i) fun _ => x i := by simp [packMap, Function.comp_def]

theorem on_packMap : (On Sᶜ).HasMap (packMap P) := .sum fun i _ => .comp (P.on_u i) (.ofMat _)

theorem exists_unpack : ∃ f : K.Map Unit _, (packMap P).comp f = 1 ∧ f.comp (packMap P) = Reduction.ValuationRanks.Valuations.diag _ (Bop.val P.q) ∧ f.act (ball 0) ≤ ball 0 := by
  refine ⟨(Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.pi (Bop.val <| P.w ·)).comp (.ofMat (.pull fun _ => ()))), Lin.Map.ext fun x => ?_, ?_, ?_⟩
  · simpa [packMap_apply, Function.comp_def] using congr(Bop.val $P.sum x)
  · ext x i; classical
    have this (j) : Bop.val (P.w i) (Bop.val (P.u j) fun _ => x j) = if i = j then Bop.val P.q fun _ => x j else 0 := by
      rw [← Lin.Map.mul_apply, ← map_mul]; split; subst j; rw [P.w_u]; simp [P.w_u_ne ‹_›]
    suffices Bop.val (P.w i) ((packMap P) x) () = _ by simpa [Function.comp_def] using this
    simp only [packMap_apply, map_sum, this, sum_ite_eq]; simp
  grw [act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, ← pi_ball, act_pi]
  exact map_le_ball _ (le_of_le_of_eq (b := .pi fun _ => ball 0) (Lin.Sub.pi_mono fun i => by simpa using! FilledFibreForms.norm_le_iff_ball (s := 0) (t := 0) |>.1 (by simpa using P.norm_w i)) (pi_ball 0))

end

structure End (Y : Fibre n K) (H : Filling.Divisor n) where
  π : Equiv.Perm Site
  home : Set Site
  spare : Set Site
  le : Y.sites ⊆ home
  fix : ∀ s ∉ home, π s = s
  disjoint : Disjoint home spare
  countable : (home ∪ spare).Countable
  P : FilledFibreForms.Packing K (Fin (Y.dim H)) spareᶜ

namespace End
variable (E : End Y H) {X Z : K.Mod (Fin (Y.dim H))}

abbrev own : Set Site := E.π '' Y.sites
abbrev sites : Set Site := E.own ∪ E.spare
abbrev ring := Y.ringOff (E.home ∪ E.spare)

def pack : K.Map (Fin (Y.dim H)) Unit := packMap E.P

def R (D : Filling.Divisor n) : K.Sub Unit := perm E.π (E.pack.image (secs D H Y))

def op (a : Y.Pt → Bop K) : SideOperator K := (perm E.π).onMap (Bop.val (Y.gauss.value a))

abbrev Q : K.Sub Unit := (Bop.val E.P.q).range

def unit : ℝ := rk E.Q * Y.unit

abbrev M (m : K.Sub Unit) (D : Filling.Divisor n) : K.Mod Unit := lat (E.R D ⊓ m)

theorem image_eq (h : Disjoint E.home S) : E.π '' S = S := Set.EqOn.image_eq_self fun s m => E.fix s (Set.disjoint_right.1 h m)

theorem auxiliary_le : E.own ⊆ E.home := Set.image_subset_iff.2 fun s m => by_contra fun h => h (by rw [Set.mem_preimage, E.π.injective (E.fix _ h)]; exact E.le m)

theorem pack_apply (x) : E.pack x = ∑ i, Bop.val (E.P.u i) fun _ => x i := packMap_apply ..

theorem on_pack : (On E.spare).HasMap E.pack := .sum fun i _ => .comp (compl_compl E.spare ▸ E.P.on_u i :) (.ofMat _)

include E in
theorem nonempty : Nonempty (Fin (Y.dim H)) := (Nat.card_ne_zero.1 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul_eq_one E.P.rank_q))).1

theorem on_q : E.P.q.On E.spare := by have := E.nonempty; simpa using E.P.on_q

theorem on_R (D) : On E.sites (E.R D) := by
  simpa only [Set.image_union, E.image_eq E.disjoint] using! On.image (Class.HasMap.image (On.inr E.on_pack) (On.inl (on_sites_frameSections (D := D)))) E.π

theorem rk_Q_pos : 0 < rk E.Q := pos_of_mul_pos_right (E.P.rank_q ▸ one_pos) (Nat.cast_nonneg _)

theorem unit_pos : 0 < E.unit := mul_pos E.rk_Q_pos Y.unit_pos

theorem exists_unpack : ∃ f : K.Map Unit _, E.pack.comp f = 1 ∧ f.comp E.pack = Reduction.ValuationRanks.Valuations.diag _ (Bop.val E.P.q) ∧ f.act (ball 0) ≤ ball 0 := Diagonal.exists_unpack E.P

theorem lattice_le {c : Bop K} (h : ‖c‖ ≤ 1) : (Bop.val c).act (ball 0) ≤ ball 0 := by simpa using! (FilledFibreForms.norm_le_iff_ball (s := 0) (t := 0) (a := c)).1 (by simpa)

theorem pack_le : E.pack.act (ball 0) ≤ ball 0 := sum_induction _ (fun f : K.Map _ _ => f.act (ball 0) ≤ ball 0) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp)
  fun i _ => by grw [act_comp, act_ofMat, map_ball_le, lattice_le (E.P.norm_u i)]

theorem pack_spec (x : Lies E.spareᶜ X) (w : X ≲ ball 0) : E.pack.act (lat E.Q • X) = E.pack.act X ∧
    ∃ f : K.Map Unit _, E.pack.comp f = 1 ∧ f.act (E.pack.act X) = lat E.Q • X ∧ f.act (ball 0) ≤ ball 0 := by
  obtain ⟨f, a, b, c⟩ := E.exists_unpack; have := E.nonempty
  have q : E.P.q.lattice = lat E.Q := (le_lat_iff.2 ⟨by simp [Bop.lattice], lattice_le E.P.norm_q⟩).antisymm <| by
    rw [← act_one (lat _), act_congr (b := Bop.val E.P.q) (by
      rw [span_lat]; exact Lin.Map.image_le_iff.2 fun x _ => by simpa [sub_eq_zero] using congr(Bop.val $E.P.q_q.symm x))]
    exact act_mono _ (lat_le_ball _)
  have e : f.act (E.pack.act X) = lat E.Q • X := by rw [← act_comp, b, Tame.diag_eq_smul E.on_q x w, q]
  exact ⟨by rw [← e, ← act_comp, a, act_one], f, a, e, c⟩

theorem pack_lat {V} (o : On E.spareᶜ V) : E.pack.act (lat V) = lat (E.pack.image V) ∧ rk (E.pack.image V) = rk E.Q * rk V := by
  obtain ⟨a, f, b, c, d⟩ := E.pack_spec (lies_lat.2 o) (lat_within_ball ..)
  have q : On E.spare E.Q := on_range E.on_q
  have x := congr(span $a); have y := congr(span $c)
  simp only [span_act, span_smul, span_lat] at x y
  refine ⟨(le_lat_iff.2 ⟨by simp, by grw [lat_le_ball, E.pack_le]⟩).antisymm ?_, Eq.trans (b := rk (V ⊓ E.Q.pow _))
    (le_antisymm (x ▸ Lin.Map.rk_image_le ..) (y ▸ Lin.Map.rk_image_le ..)) (by have := fibreRank_smul (lat E.Q) (lat V); rw [lat_smul_lat] at this; simpa using this)⟩
  rw [← act_one (lat (E.pack.image V)), ← b, act_comp]
  exact act_mono _ (le_lat_iff.2 ⟨by simp [y], by grw [lat_le_ball, d]⟩)

theorem sites_subset_compl_spare : Y.sites ⊆ E.spareᶜ := E.le.trans E.disjoint.subset_compl_right

theorem rk_R (l : deg D ≤ deg H) : rk (E.R D) = E.unit * volume D := by
  simp [-Hom.map_image, R, (E.pack_lat (On.mono on_sites_frameSections E.sites_subset_compl_spare)).2, Sections.rk_frameSections Y l, unit, mul_assoc]

theorem R_le (D) : E.R D ≤ E.R H := by unfold R; gcongr; exact Y.gauss.range_le D H

theorem R_mono (l : D ≤ D') : E.R D ≤ E.R D' := by unfold R; gcongr; exact Sections.sections_mono₃ Y l

variable {E}

theorem off (h : a ∈ E.ring) : Off Y.sites a := Off.mono h.2 (E.le.trans le_sup_left)

theorem exists_sites (h : a ∈ E.ring) (o : Off U a) : ∃ S, S.Countable ∧ Disjoint (E.home ∪ E.spare ∪ U) S ∧ ∀ y, (a y).On S :=
  let ⟨_, m⟩ := h.1; let ⟨S, c, k⟩ := Y.exists_on m
  ⟨S \ _, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun y => On.inter (k y) (Off.union h.2 o y)⟩

theorem on_op (h : a ∈ E.ring) (o : ∀ y, (a y).On S) : (On (E.own ∪ S)).HasMap (E.op a) := by
  have := On.image (on_value ⟨h.1, off h⟩ (S := S \ E.home) fun y => On.inter (o y) (Off.left h.2 y)) E.π
  rw [Set.image_union, E.image_eq Set.disjoint_sdiff_right, Hom.map_graph] at this
  exact On.mono this (Set.union_subset_union_right _ Set.sdiff_subset)

@[simp] theorem op_one : E.op 1 = 1 := by simp [op]

theorem op_mul (h : a ∈ E.ring) (k : b ∈ E.ring) : E.op (a * b) = E.op a * E.op b := by
  simp [op, Y.gauss.value_mul h.1.choose_spec k.1.choose_spec (off h) (off k), Lin.Map.mul_eq_comp]

theorem op_add (h : a ∈ E.ring) (k : b ∈ E.ring) : E.op (a + b) = E.op a + E.op b := by
  obtain ⟨D, -, m⟩ := Y.exists_divisor (a := (cond · a b)) (Bool.forall_bool.2 ⟨k.1, h.1⟩)
  simp [op, Y.gauss.value_add (a := a) (b := b) (m true) (m false) (off h) (off k)]

theorem op_le (h : a ∈ E.ring) (i : Y.Integral d a) (z : Y.gauss.height d = 0) : (E.op a).act (ball 0) ≤ ball 0 := by
  have := (Y.gauss.vanishes_iff_value i.1 (off h)).1 (Y.integral_iff.2 i).vanishes
  rwa [z, sub_zero, ← move_le_ball (g := E.π), Bop.lattice, move_act, move_ball] at this

theorem pack_comm (h : a ∈ E.ring) : E.pack.comp (Y.gauss.onJets H a) = (Bop.val (Y.gauss.value a)).comp E.pack := Lin.Map.ext fun x => by
  have c (i) := Bop.On.commute (On.mono (on_value ⟨h.1, off h⟩ (Off.right h.2)) (Set.union_subset E.sites_subset_compl_spare le_rfl)) (E.P.on_u i) disjoint_compl_right
  simp only [Lin.Map.comp_apply, pack_apply, map_sum]
  exact sum_congr rfl fun i _ => by simpa using congr(Bop.val $(Commute.eq (Commute.symm (c i))) fun _ => x i)

theorem op_R (h : a ∈ E.ring) (f : a ∈ Y.forms d) (l : D + d ≤ D') : (E.op a).image (E.R D) ≤ E.R D' := by
  rw [op, R, ← Hom.map_image, ← Lin.Map.image_comp, ← pack_comm h, Lin.Map.image_comp, R]
  gcongr; exact Sections.image_sections₂ ⟨Y.forms_mono (le_sub_iff_add_le'.2 l) f, off h⟩

structure Const (E : End Y H) (U : Set Site) (m : K.Sub Unit) : Prop where
  on : On U m
  disjoint : Disjoint E.sites U

namespace Const
variable (c : E.Const U m)
include c

theorem off_op (h : a ∈ E.ring) (o : Off U a) : (On Uᶜ).HasMap (E.op a) := On.mono (on_op h o) (Set.union_subset (le_sup_left.trans c.2.subset_compl_right) le_rfl)

theorem on' : On Uᶜᶜ m := by simpa using c.1

theorem M_eq (D) : E.M m D = lat m • lat (E.R D) := by have := E.on_R D; obtain ⟨_, _⟩ := c; rw [lat_smul_lat]; simp

theorem rk_eq (l : deg D ≤ deg H) : rk (E.R D ⊓ m) = rk m * E.unit * volume D := by
  have := E.on_R D; obtain ⟨_, _⟩ := c; rw [Indep.rk_inf (by sites), E.rk_R l]; ring

theorem keeps (h : a ∈ E.ring) (o : Off U a) : (E.op a).image m ≤ m := by
  simpa using image_pow_le (On.indep_compl (c.off_op h o) c.on')

theorem act_M (h : a ∈ E.ring) (o : Off U a) (i : Y.Integral d a) (z : Y.gauss.height d = 0) (l : (E.op a).image (E.R D) ≤ E.R D') : (E.op a).act (E.M m D) ≤ E.M m D' :=
  le_lat_iff.2 ⟨by rw [span_act, span_lat]; exact le_inf (by grw [inf_le_left, l]) (by grw [inf_le_right, c.keeps h o]), (act_mono _ (lat_le_ball _)).trans (op_le h i z)⟩

theorem near {f : ι → Y.Pt → Bop K} (h : a ∈ E.ring ∧ Off U a) (k : ∀ i, f i ∈ E.ring ∧ Off U (f i))
    (x : Near e ((Y.gauss.onJets H a).act (lat (secs D H Y))) (twist t (univ.sup fun i => (Y.gauss.onJets H (f i)).act (lat (secs D' H Y))))) :
    Near (e.1, rk m * (rk E.Q * e.2)) ((E.op a).act (E.M m D)) (twist t (univ.sup fun i => (E.op (f i)).act (E.M m D'))) := by
  have s (D) : On E.spareᶜ (secs D H Y) := On.mono on_sites_frameSections E.sites_subset_compl_spare
  have l {a} (D) (h : a ∈ E.ring) : Lies E.spareᶜ ((Y.gauss.onJets H a).act (lat (secs D H Y))) := Lies.act (lies_lat.2 (s D))
    (hasMap_diag (On.mono (on_value ⟨h.1, off h⟩ (Off.right h.2)) (Set.union_subset E.sites_subset_compl_spare le_rfl)))
  have w (a D) : (Y.gauss.onJets H a).act (lat (secs D H Y)) ≲ ball 0 := FilledFibreForms.diag_within _
  have q {a} (D) (h : a ∈ E.ring) : move E.π (E.pack.act (lat E.Q • (Y.gauss.onJets H a).act (lat (secs D H Y)))) = (E.op a).act (lat (E.R D)) := by
    rw [(E.pack_spec (l D h) (w ..)).1, ← act_comp, pack_comm h, act_comp, (E.pack_lat (s D)).1, move_act, move_lat]; rfl
  have sup {κ : Type} [Finite κ] {U m} {X : ι → K.Mod κ} (o : On Uᶜ m) (h : ∀ i, Lies U (X i)) : Lies U (twist t (univ.sup X)) ∧
      lat m • twist t (univ.sup X) = twist t (univ.sup (lat m • X ·)) :=
    ⟨lies_twist.2 ((Lies U).finsetSup fun i _ => h i), by rw [smul_twist, smul_finsetSup fun i _ => Lies.apart (lies_lat.2 o) (h i) disjoint_compl_left]⟩
  have o : On E.spareᶜᶜ E.Q := by simpa using on_range E.on_q
  have u := sup o fun i => l D' (k i).1
  have y := ((x.smul (w ..) o (l D h.1) u.1).act E.pack).move E.π
  rw [u.2, act_twist, move_twist, act_finsetSup, (move E.π).map_finsetSup] at y; simp only [q _ h.1, q _ (k _).1] at y
  have r (D) := lies_lat.2 (On.mono (E.on_R D) c.2.subset_compl_right)
  have v := sup c.on' fun i => Lies.act (r D') (c.off_op (k i).1 (k i).2)
  have z := y.smul (by rw [← q D h.1, (E.pack_spec (l D h.1) (w ..)).1, ← move_ball E.π]; exact (((w a D).act _).trans_le E.pack_le).move _)
    c.on' (Lies.act (r D) (c.off_op h.1 h.2)) v.1
  simpa only [v.2, c.M_eq, act_lat_smul c.on' (c.off_op h.1 h.2) (r _), fun i => act_lat_smul c.on' (c.off_op (k i).1 (k i).2) (r D')] using z

theorem near_one (h : a ∈ E.ring ∧ Off U a) (k : b ∈ E.ring ∧ Off U b)
    (x : Near (t, Y.unit * η) ((Y.gauss.onJets H a).act (lat (secs D H Y))) (twist θ ((Y.gauss.onJets H b).act (lat (secs D' H Y))))) :
    Near (t, rk m * E.unit * η) ((E.op a).act (E.M m D)) (twist θ ((E.op b).act (E.M m D'))) := by
  simpa [unit, mul_assoc] using c.near (f := fun _ : Unit => b) (e := (t, Y.unit * η)) h (fun _ => k) (by simpa using x)

variable (h : a ∈ E.ring ∧ Off U a) (i : Y.Integral d a) (z : Y.gauss.height d = 0) (z' : Y.gauss.height D = 0)
include h i z

theorem near_jets (p : 0 < t) (u : t * (1 - η) ≤ Y.gauss.length 0 t a) : Near (t, rk m * E.unit * (volume H * η)) (E.M m H) ((E.op a).act (E.M m H)) := by
  have j : (Y.gauss.onJets H a).act (lat (secs H H Y)) ≤ lat (secs H H Y) := le_lat_iff.2
    ⟨by simpa using! (Sections.image_sections₂ (D' := H + d) (.of_mem i.1 (off h.1))).trans (Y.gauss.range_le ..), by
      simpa [z] using FilledFibreForms.diag_le_ball ((Y.gauss.vanishes_iff_value i.1 (off h.1)).1 (Y.integral_iff.2 i).vanishes) (lat_le_ball _)⟩
  have s := size_eq (θ := t) j
  rw [size_eq_mul p.le, freeRk_lat, twist_lat _ (secs H H Y), inf_comm, len_inf_of_le (j.trans (lat_le_sub _)), Sections.rk_frameSections Y le_rfl] at s
  have l := Y.gauss.len_jets H 0 t i.1 (off h.1)
  erw [inf_eq_left.2 (j.trans (lat_le_ball _)), Y.rk_frame] at l
  simpa using c.near_one (a := 1) (θ := 0) ⟨one_mem _, .one⟩ h (by
    simpa using Near.of_out (e := (t, Y.unit * (volume H * η))) (Y := (Y.gauss.onJets H a).act (lat (secs H H Y))) (lat_within_ball (secs H H Y) 0) p le_rfl (by
      dsimp only [secs] at *; linarith [mul_le_mul_of_nonneg_left u (mul_nonneg Y.unit_pos.le H.volume_nonneg)]))

include z'
variable (l : deg (D + d) ≤ deg H) (pos : 0 ≤ d)
include l pos

theorem near_unit (p : 0 < t) (u : t * (1 - η) ≤ Y.gauss.length 0 t a) :
    Near (t, rk m * E.unit * (volume (D + d) - volume D * (1 - η))) (E.M m D) ((E.op a).act (E.M m D)) := by
  have j : Y.gauss.Integral (D + d - D) a := Y.integral_iff.2 (by simpa)
  have x := Y.gauss.le_len_act j (off h.1) t
  have s := size_eq (θ := t) (Y.gauss.act_le_lattice j (off h.1))
  simp only [Y.gauss_lattice, Frames.List.depth, add_sub_cancel_left, z, neg_zero, sub_zero, size_eq_mul p.le, freeRk_lat, Y.rk_frame] at x s
  have y := (Near.of_out (e := (t, Y.unit * (volume (D + d) - volume D * (1 - η)))) (Y := (Y.act D (D + d) a).act (lat (Y.frame D))) (lat_within_ball (Y.frame (D + d)) 0) p le_rfl (by
    dsimp only; linarith [mul_le_mul_of_nonneg_left u (mul_nonneg Y.unit_pos.le D.volume_nonneg)])).act (Y.gauss.jet _ H)
  rw [Y.gauss.act_jet ⟨j.1, off h.1⟩, act_jet_lat (by simp [z, z']) l, act_jet_lat z' (l.trans' (Filling.Divisor.deg_le (by simpa)))] at y
  simpa using c.near_one (a := 1) (θ := 0) (D := D) ⟨one_mem _, .one⟩ h (by simpa using y.left (lat_mono (Sections.sections_mono₃ Y (D := D) (by simpa))))

theorem near_low (p : θ < t) (le : D + d ≤ D') : Near (0, rk m * E.unit * (volume (D + d) * Y.gauss.length 0 t a / (t - θ))) ((E.op a).act (E.M m D)) (twist θ (E.M m D')) := by
  have j : Y.gauss.Integral (D + d - D) a := Y.integral_iff.2 (by simpa)
  have x := Y.gauss.len_act_le j (off h.1) t
  have s := Y.gauss.act_le_lattice j (off h.1)
  simp only [Y.gauss_lattice, Frames.List.depth, add_sub_cancel_left, z, neg_zero, sub_zero, Y.rk_frame] at x s
  have y := ((Near.iff_gens (e := (0, Y.unit * (volume (D + d) * Y.gauss.length 0 t a / (t - θ)))) (Y := twist θ (lat (Y.frame (D + d)))) (s.trans (lat_le_ball _)).within).2
    ⟨le_rfl, by
      rw [← gens_twist (t - θ), twist_zero, twist_twist, sub_add_cancel, ← mul_div_assoc, le_div_iff₀' (sub_pos.2 p), ← mul_assoc]
      exact (mul_gens_le_len _ _ (sub_pos.2 p).le (s.trans_within (within_twist ..))).trans x⟩).act (Y.gauss.jet _ H)
  rw [Y.gauss.act_jet ⟨j.1, off h.1⟩, act_twist, act_jet_lat (D := D + d) (by simp [z, z']) l, act_jet_lat z' (l.trans' (Filling.Divisor.deg_le (by simpa)))] at y
  simpa using c.near_one (b := 1) (D' := D') h ⟨one_mem _, .one⟩ (by simpa using y.right (twist_le_twist le_rfl (lat_mono (Sections.sections_mono₃ Y le))))

omit z' in
theorem near_narrow : Near (0, rk m * E.unit * (volume (D + d) - volume D)) ((E.op a).act (E.M m D)) (E.M m D) :=
  (((Near.near_of_excess_le₂ (A := E.R (D + d) ⊓ m) (B := E.R D ⊓ m) le_rfl (by
    rw [exc, sup_eq_left.2 (inf_le_inf_right _ (E.R_mono (by simpa))), c.rk_eq l, c.rk_eq (l.trans' (Filling.Divisor.deg_le (by simpa))), ← mul_sub])).inf (ball 0)).mono
      (inf_comm ..).le (inf_comm ..).le).left (c.act_M h.1 h.2 i z (op_R h.1 i.1 le_rfl))

end Const
end End
end SteinbergForms.Crossing.Diagonal
