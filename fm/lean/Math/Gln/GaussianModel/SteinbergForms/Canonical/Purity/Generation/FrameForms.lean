import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Jets
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Maps
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.FormImages
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions
import Gln.GaussianModel.RankTwo.Leaf.Tube.ValueLengths

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Cover.Lengths (sections Reads value)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {S U V : Set Site} {d e θ ν t u v w : ℝ}
set_option linter.unusedSectionVars false

section
variable {M N : K.Mod ι}

theorem nearly_act (h : Nearly d e M N) (f : K.Map ι κ) : Nearly d e (f.act M) (f.act N) := h.relImage _

theorem nearly_of_gens (h : gens (twist d M) N ≤ e) (p : 0 ≤ d) (i : M ≤ ball 0) : Nearly d e M N :=
  .of_twist_left (by simpa [core_eq_bot i.within] using (Nearly.of_gens (twist d M) N).mono le_rfl h) p

theorem nearly_sup {M N : α → K.Mod ι} (h : ∀ a, Nearly d e (M a) (N a)) (s : Finset α) : Nearly (s.card * d) (s.card * e) (s.sup M) (s.sup N) := by
  induction s using Finset.cons_induction with
  | empty => simpa using .refl ⊥
  | cons a s m ih => simpa [add_mul, add_comm] using (h a).sup_sup ih

theorem nearly_inf {N : α → K.Mod ι} (h : ∀ a, Nearly d e M (N a)) (s : Finset α) : Nearly (s.card * d) (s.card * e) M (s.inf N) := by
  induction s using Finset.cons_induction with
  | empty => simpa using .of_le le_top
  | cons a s m ih => simpa [add_mul, add_comm] using (h a).inf ih

theorem excess_span_le_gens (i : M ≤ ball 0) (N) : exc (span M) (span N) ≤ gens M N := (nearly_of_gens (d := 0) (by simp) le_rfl i).excess_span_le

theorem excess_sup_le_card_mul {A : α → K.Sub ι} {Z} (h : ∀ a, exc (A a) Z ≤ e) (s : Finset α) : exc (s.sup A) Z ≤ s.card * e := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons a s m ih => grw [Finset.sup_cons, excess_sup_le₂, ih, h]; simp [add_mul, add_comm]

theorem excess_image_le₂ (f : K.Map ι κ) (A) {B Z} (l : f.image B ≤ Z) : exc (f.image A) Z ≤ exc A B :=
  (FilledFibreForms.excess_preimage₄ ..).ge.trans (excess_mono₃ le_rfl (Lin.Map.image_le_iff.1 l))

theorem dep_image {f : K.Map ι κ} (h : f.act (ball 0) ≤ ball 0) (i : M ≤ ball 0) {Z} (l : f.act N ≤ Z) : dep θ (f.act M) Z ≤ dep θ M N :=
  (dep_act h i Z).trans_le (dep_mono le_rfl (act_le_iff.1 (le_sup_of_le_right l)))

theorem nearly_of_dep {Z} (p : 0 < θ) (i : M ⊔ N ≤ ball 0) (h : θ * (exc (span (M ⊔ N)) Z - e) ≤ dep θ N (sub Z)) : Nearly θ e M (N ⊔ sub Z) := by
  have w := i.within
  refine .of_le_left (.of_len_sup (Y := M ⊔ N) p (by simp [core_eq_bot w]) ?_) le_sup_left
  have v : M ⊔ N ≲ twist θ (M ⊔ N) ⊔ sub Z := (within_twist θ _).trans_le le_sup_left
  have a := len_eq_of_le_left (le_sup_right : N ≤ M ⊔ N) _ v
  have b := len_mono_right N (sup_le_sup_right (((twist θ).mono i).trans_eq (by simp)) (sub Z) : _ ≤ ball θ ⊔ sub Z) (le_sup_right.trans_within v)
  rw [dep_eq (le_sup_right.trans i)] at h
  rw [SteinbergForms.Pure.len_sup_sub p _ _ w] at a
  rw [sup_assoc, sup_comm (sub Z)]; linarith

theorem le_dep (p : 0 ≤ d) (q : 0 ≤ θ) (i : M ≤ ball 0) (Z) : (θ - d) * exc ⊤ Z - θ * gens (ball d) (M ⊔ sub Z) ≤ dep θ M (sub Z) := by
  have a := dep_split (θ := θ) i i (sub Z)
  have b := dep_triangle q (ball 0) (ball d ⊔ sub Z) (M ⊔ sub Z)
  have c : dep θ (ball 0) (ball d ⊔ M ⊔ sub Z) ≤ d * exc ⊤ Z := by
    rw [← dep_ball p]; exact len_mono_right _ (sup_le (le_sup_of_le_right (le_sup_of_le_left le_sup_left)) (le_sup_of_le_right le_sup_right))
  have l : (ball d : K.Mod ι) ≤ ball 0 := ball_le_ball p
  have f := dep_split (θ := θ) l l (M ⊔ sub Z)
  have g : dep θ (ball d) (M ⊔ sub Z) ≤ θ * gens (ball d) (M ⊔ sub Z) := by
    rw [dep_eq l]
    exact le_trans (len_mono_right _ (sup_le le_sup_right (le_sup_of_le_left (by simpa using ball_le_ball (by linarith))))) (len_sup_twist_le _ _ q)
  rw [dep_ball q] at a; rw [sup_assoc] at c; linarith

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {s : Scales} {f g : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {c : Bop K}

theorem norm_le : ‖c‖ ≤ 1 ↔ c.lattice ≤ ball 0 := by simpa using FilledFibreForms.norm_le_iff_ball (a := c) (s := 0) (t := 0)

theorem lattice_mul (a b : Bop K) : (a * b).lattice = (Bop.val a).act b.lattice := act_comp ..

theorem dep_unit {M : K.Mod Unit} {Z} (p : 0 ≤ θ) (i : c.lattice ≤ ball 0) (j : M ≤ ball 0) (o : c.On S) (m : Lies Sᶜ M) (z : On Sᶜ Z) :
    dep θ M ((Bop.val c).act M ⊔ sub Z) ≤ (θ - lenIn 0 θ c) * exc ⊤ Z := by
  have k : Lies S c.lattice := Lies.act (by simp) o
  have e : (Bop.val c).act M = c.lattice • M := by rw [← Tame.diag_eq_smul o m j.within]; congr 1; ext; simp [Maass.Reduction.ValuationRanks.Valuations.diag_apply]
  have h := RankTwoForms.Leaf.Tube.len_smul_values (I := ball 0) (J := ball θ ⊔ c.lattice) (A := ⊥) (by within) j.within m z (by simp) (by simpa using Class.sup _ (by simp) k) (Class.bot _)
  have a := dep_split (θ := θ) i i (sub ⊥)
  rw [dep_ball p, dep_eq le_rfl] at a
  simp only [Lax.map_bot, sup_bot_eq, excess_bot₂, dep] at a
  rw [e, dep_eq j, show θ - lenIn 0 θ c = len (ball 0) (ball θ ⊔ c.lattice) by simp at a; unfold lenIn; linarith]
  simp only [ball_smul, twist_zero, Lax.map_bot, sup_bot_eq] at h
  refine le_trans (len_mono_right _ ?_ ?_) (h.trans_le (mul_le_mul_of_nonneg_left (excess_mono₃ le_top le_rfl) (len_nonneg ..)))
  all_goals rw [sup_smul_eq, ball_smul]
  · grw [(twist θ).mono j]; simp [sup_assoc]
  exact (within_twist θ M).trans_le (le_sup_of_le_left le_sup_left)

theorem level_eq : level s n t = t • s.div 1 := by simp only [level, Scales.div, ← map_smul]; congr 1; ext; simp [mul_comm]

theorem level_sub : level s n t - level s n u = level s n (t - u) := by simp only [level_eq, sub_smul]

@[simp] theorem height_std (w) : Y.gauss.height (.std n w) = 0 := by
  simp [Filling.Divisor.std_apply, ← Finsupp.smul_single_one _ (w _), -Finsupp.smul_single, Y.gauss_height]

@[simp] theorem height_level : Y.gauss.height (level s n t) = 0 := height_std _

theorem widen {D E} (h : Y.gauss.Integral D f) (l : D ≤ E) (z : Y.gauss.height D = Y.gauss.height E := by simp) : Y.gauss.Integral E f :=
  (h.vanishes.change (Y.forms_mono l h.mem) (by simp [z])).integral

section
variable (Y s)

noncomputable abbrev op (u t : ℝ) := Y.act (level s n u) (level s n t)

noncomputable abbrev im (u t : ℝ) (f) := (op Y s u t f).act (ball 0)

noncomputable abbrev R (t : ℝ) := lat (Y.frame (level s n t))

noncomputable abbrev size (t : ℝ) := rk (Y.frame (level s n t))

noncomputable abbrev sec (t : ℝ) (B) := sections Y (level s n t) B

structure Form (w : ℝ) (f : Y.Pt → Bop K) : Prop where
  integral : Y.gauss.Integral (level s n w) f
  off : Off Y.sites f

theorem size_mul (p : 0 ≤ t) (k) : size Y s (t * k) = t ^ (2 * (n - 1)) * size Y s k := by
  simp only [size, Y.rk_frame]; rw [level_eq, level_eq, mul_smul, Filling.Divisor.volume_smul p]; ring

theorem size_pos (p : 0 < t) : 0 < size Y s t := Y.rk_frame_pos fun k => by simpa [Scales.div] using mul_pos (s.pos k) p

end

namespace Form

theorem mono (h : Form Y s w f) (l : w ≤ v := by linarith) : Form Y s v f := ⟨widen h.1 (s.div_mono fun _ => l), h.2⟩

theorem mul (h : Form Y s w f) (k : Form Y s v g) : Form Y s (w + v) (f * g) := ⟨h.1.mul k.1 (by simp only [level_eq, add_smul]), h.2.mul k.2⟩

theorem const (i : c.lattice ≤ ball 0) (o : c.On Y.sitesᶜ) : Form Y s 0 fun _ => c := ⟨by simpa [level_eq] using .const (norm_le.2 i), fun _ => o⟩

theorem one : Form Y s 0 1 := ⟨by simpa [level_eq] using .one, .one⟩

theorem sum {f : α → _} (h : ∀ a, Form Y s w (f a)) : Form Y s w (∑ a, f a) := ⟨.sum fun a _ => (h a).1, .sum fun a _ => (h a).2⟩

variable (h : Form Y s w f)
include h

theorem ring : f ∈ Y.ringOff Y.sites := ⟨⟨_, h.1.1⟩, h.2⟩

theorem ae : ∀ᶠ y in Y.gauss.mean.ae, (f y).lattice ≤ ball 0 := by simpa using h.1.vanishes.ae

theorem acts (u t) (l : w ≤ t - u := by linarith) : Y.Acts (level s n u) (level s n t) f := ⟨by rw [level_sub]; exact (h.mono l).1.1, h.2⟩

theorem act_R (u t) (l : w ≤ t - u := by linarith) : (op Y s u t f).act (R Y s u) = im Y s u t f := by
  refine le_antisymm (act_mono _ (lat_le_ball _)) ?_
  nth_rw 1 [im, op, ← (h.acts u t l).comp_one, act_comp]
  exact act_mono _ (le_inf ((Frames.Acts.one le_rfl).act_le_sub _) (Y.act_le (by simpa using .one) .one))

theorem im_le (u t) (l : w ≤ t - u := by linarith) : im Y s u t f ≤ R Y s t := by
  simpa only [← h.act_R u t l, Y.gauss_lattice] using Y.gauss.act_le_lattice (by rw [level_sub]; exact (h.mono l).1) h.2

theorem im_ball (u t) (l : w ≤ t - u := by linarith) : im Y s u t f ≤ ball 0 := (h.im_le u t l).trans (lat_le_ball _)

theorem op_mul (k : Form Y s v g) (u m t) (l : w ≤ t - m := by linarith) (l' : v ≤ m - u := by linarith) : op Y s u t (f * g) = (op Y s m t f).comp (op Y s u m g) :=
  (h.acts m t l).act_mul (k.acts u m l')

theorem image_sec (b : Fam Y V B) (o : Off V f) (u t) (l : w ≤ t - u := by linarith) : (op Y s u t f).image (sec Y s u B) ≤ sec Y s t B :=
  b.reads.act_sections (h.acts u t l) fun y => (On.indep_compl (b.on y) (o y)).symm

theorem preimage (b : Fam Y V B) (o : ∀ y, (f y).On V) : Fam Y V fun y => (Bop.val (f y)).preimage (B y) :=
  .of (SteinbergForms.Sections.reads_form h.ring b.reads).2 fun y => Class.HasMap.preimage (o y) (b.on y)

theorem image (b : Fam Y V B) (o : ∀ y, (f y).On V) : Fam Y V fun y => (Bop.val (f y)).image (B y) :=
  .of (SteinbergForms.Sections.reads_form h.ring b.reads).1 fun y => Class.HasMap.image (o y) (b.on y)

theorem dep_jet (b : Fam Y V B) (p : 0 < θ) (u t) (l : w ≤ t - u := by linarith) :
    dep θ ((Y.gauss.jet _ (level s n u)).act (im Y s u t f)) (sub ((value Y B).pow _)) = size Y s u * Y.gauss.mean fun y => dep θ (f y).lattice (sub (B y)) := by
  have e (y) : HodgeMetricFramesVote.ev (.of fun _ _ : Unit => f) y = Bop.val (f y) := by ext; simp [HodgeMetricFramesVote.ev_apply]
  have k := (len_jets b.reads (f := .of fun _ _ : Unit => f) (fun _ _ => h.ring) (by simp only [e]; exact h.ae) (level s n u) p).2
  simp only [e] at k
  refine Eq.trans ?_ k
  rw [dep_eq ((act_mono _ (h.im_ball u t l)).trans (s.jet_ball ..)), ← h.act_R u t l, Y.gauss.act_jet (h.acts u t l), R, ← Y.gauss_lattice, Y.gauss.onto le_rfl, height_level]
  rw [neg_zero, twist_zero, ← one_mul (len _ _), ← show (Nat.card Unit : ℝ) = 1 by simp, ← len_right _ _ ((FilledFibreForms.diag_within _).trans_le le_sup_left)]
  congr 1
  · rw [Cover.Lengths.gaussValueMap, ← HodgeMetricFramesVote.toMap_eq]; exact (FilledFibreForms.columns_unit (.of fun _ _ => Y.gauss.value f)).symm
  rw [right_sup, ball_right, ← Lax.map_right]; congr 2; ext; simp [mem_pow, Unique.forall_iff]

theorem dep_le (b : Fam Y V B) (p : 0 < θ) (u t) (l : w ≤ t - u := by linarith) :
    size Y s u * (Y.gauss.mean fun y => dep θ (f y).lattice (sub (B y))) ≤ dep θ (im Y s u t f) (sub (sec Y s t B)) :=
  (h.dep_jet b p u t l).ge.trans <| dep_image (s.jet_ball ..) (h.im_ball u t l) <| by
    rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact inf_le_of_right_le (iInf_le _ _)

theorem dep_mul {M : Y.Pt → K.Mod Unit} (p : 0 < d) (l : d ≤ θ) (unit : (1 - e) * d ≤ Y.gauss.length 0 d f) (i : ∀ᶠ y in Y.gauss.mean.ae, M y ≤ ball 0)
    (o : ∀ y, (f y).On S ∧ Lies Sᶜ (M y) ∧ On Sᶜ (B y)) (r : ∀ y, exc ⊤ (B y) ≤ ν) :
    (Y.gauss.mean fun y => dep θ (M y) ((Bop.val (f y)).act (M y) ⊔ sub (B y))) ≤ e * θ * ν := by
  have q := p.trans_le l
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  have z := (exc_nonneg ..).trans (r y)
  have k : (1 - e) * θ ≤ Y.gauss.length 0 θ f := (le_div_iff₀ q).1 <| ((le_div_iff₀ p).2 unit).trans <| by
    simp only [Frames.List.length, ← Weight.div_const]; exact Weight.mono _ fun y => rkMod_mono l (le_refl (f y).lattice)
  refine (Y.gauss.mean.mono_ae (g := fun y => (θ - lenIn 0 θ (f y)) * ν) ((h.ae.and i).mono fun y k => (dep_unit q.le k.1 k.2 (o y).1 (o y).2.1 (o y).2.2).trans
    (mul_le_mul_of_nonneg_left (r y) (sub_nonneg.2 (by simpa [dep, lenIn] using dep_le_card q.le (f y).lattice ⊥))))).trans ?_
  rw [Weight.mul_const, Weight.map_sub, mean_const]; gcongr ?_ * _
  unfold Frames.List.length at k; linarith

end Form

theorem rank_eq : c.rank = rk (span c.lattice) := by simp [Bop.rank, Bop.lattice]

theorem exists_const {M : K.Mod Unit} (i : M ≤ ball 0) (u : U.Countable) (o : Lies Uᶜ M) : ∃ c : Bop K, c.On Uᶜ ∧ c.lattice = M := by
  obtain ⟨f, -, k, -, -, -, rfl⟩ := exists_basis Unit i.within (by simpa using rk_le_card (span M)) u o
  obtain ⟨x, rfl⟩ := FilledFibreForms.exists_toMap i.within
  have e : Bop.toMap x = Bop.val (x () ()) := by ext; simp [Bop.toMap_apply]
  rw [e] at k ⊢; exact ⟨_, k, rfl⟩

theorem act_const {D M} (o : c.On S) (l : Disjoint Y.sites S) (m : Lies Sᶜ M) (i : M ≤ lat (Y.frame D)) : (Y.act D D fun _ => c).act M = c.lattice • M := by
  rw [Y.act_const _ (o.mono l.subset_compl_left), act_comp, Y.act_self (i.trans (lat_le_sub _)), Tame.diag_eq_smul o m (i.trans (lat_le_ball _)).within]

theorem nearly_const {D M N} (h : Nearly d e M N) (j : c.lattice ≤ ball 0) (o : c.On S) (l : Disjoint Y.sites S) (m : Lies Sᶜ M) (k : Lies Sᶜ N) (i : M ⊔ N ≤ lat (Y.frame D)) :
    Nearly d (c.rank * e) ((Y.act D D fun _ => c).act M) ((Y.act D D fun _ => c).act N) := by
  have a : Lies S c.lattice := Lies.act (by simp) o
  rw [act_const o l m (le_sup_left.trans i), act_const o l k (le_sup_right.trans i)]
  refine nearly_of_gens ?_ h.depth ((smul_le_left j).trans (by simpa [ball_smul] using le_sup_left.trans (i.trans (lat_le_ball _))))
  rw [← smul_twist, SteinbergForms.Pure.gens_smul _ _ _, eq_len, len_twist_self _ zero_le_one]
  simpa [Bop.lattice, Bop.rank] using mul_le_mul_of_nonneg_left h.gens_le (rk_nonneg (span c.lattice))

theorem exists_source {f : α → _} (h : ∀ a, Form Y s w (f a)) (b : Fam Y V B) (o : ∀ a y, (f a y).On V) (cV : V.Countable) (cU : U.Countable) (l : Disjoint U V)
    (r : ∀ y, exc ⊤ (B y) ≤ ν) (p : 0 < e) : ∃ (x : α → Bop K) (q : Bop K), (∀ a, (x a).lattice ≤ ball 0 ∧ (x a).On Uᶜ) ∧ q.lattice ≤ ball 0 ∧ q.On Uᶜ ∧ q.rank ≤ ν ∧
      (Y.gauss.mean fun y => gens (Finset.univ.sup fun a => (f a y).lattice) (((∑ a, f a y * x a) * q).lattice ⊔ sub (B y))) ≤ e := by
  let ρ := HodgeMetricFramesVote.ev (.of fun _ : Unit => f)
  have z : Fam Y V fun y => (ρ y).preimage (B y) := .of (by simpa using Reads.top.pull b.reads (g := .of fun _ : Unit => f) fun _ a => (h a).ring) fun y =>
    Class.HasMap.preimage (HodgeMetricFramesVote.on_ev.2 fun _ a => o a y) (b.on y)
  have := z.old
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  have k (y) : exc ⊤ ((ρ y).preimage (B y)) ≤ min ν 1 := by
    grw [FilledFibreForms.excess_preimage₄, excess_mono₃ le_top le_rfl]; exact le_min (r y) ((excess_le_rk₂ ..).trans (by simp))
  obtain ⟨W, i, small, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := fun y => (ρ y).preimage (B y)) (R := ⊤) (U := ball 0) (ε := e) _ cV z.on (by simp)
    ((exc_nonneg ..).trans (k y)) (by simpa [k, -le_inf_iff])
  obtain ⟨T, t, oW⟩ := exists_lies W
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint cV t cU l
  have j : move g W ≤ ball 0 := by simpa using (move g).mono i
  have size : rk (span (move g W)) ≤ min ν 1 := by simpa using small
  obtain ⟨x, Q, ox, oQ, rank, onto, all⟩ := exists_basis Unit j.within (by simpa using size.trans inf_le_right) cU (Lies.compl (Lies.image oW g) far)
  obtain ⟨x, rfl⟩ := FilledFibreForms.exists_toMap (all.trans_le j).within
  obtain ⟨q, oq, hq⟩ := exists_const (lat_le_ball Q) cU (lies_lat.2 oQ)
  refine ⟨(x · ()), q, fun a => ⟨?_, (HodgeMetricFramesVote.on_ev (a := x.map fun c (_ : Unit) => c) (y := ())).1 (by rwa [← HodgeMetricFramesVote.toMap_eq]) a ()⟩, hq.trans_le (lat_le_ball _), oq, ?_,
    le_trans (Weight.mono _ fun y => ?_) gen⟩
  · rw [Bop.lattice, show Bop.val (x a ()) = (Lin.Map.ofMat (.pull fun _ => a)).comp (Bop.toMap x) by ext; simp [Bop.toMap_apply]]
    grw [act_comp, all, j, act_ofMat, map_ball_le]
  · rw [rank_eq, hq, span_lat, rank]; exact size.trans inf_le_left
  have e : ((∑ a, f a y * x a ()) * q).lattice = (ρ y).act (move g W) := by
    rw [lattice_mul, hq, ← onto, ← act_comp]; congr 1; ext; simp [ρ, HodgeMetricFramesVote.ev_apply, Bop.toMap_apply]
  rw [← gens_move g (ball 0), Hom.map_sup, move_sub, On.fixed (z.on y) fix, move_ball, ← preact_sub, ← Cover.Rational.preact_sup_act, ← Tame.gens_act_eq, e]
  refine gens_mono (Finset.sup_le fun a _ => ?_) le_rfl ?_
  · classical
    grw [← map_ball_le (Mat.push fun _ : Unit => a), ← act_ofMat, ← act_comp]
    apply le_of_eq; rw [Bop.lattice]; congr 1; ext; rw [Lin.Map.comp_apply, HodgeMetricFramesVote.ev_apply, Fintype.sum_eq_single a fun b h => by simp [h.symm, ← Pi.zero_def]]; simp
  simp only [ρ, ← HodgeMetricFramesVote.toMap_eq]; exact (Bop.act_toMap_within _).trans_le le_sup_right

end SteinbergForms.Canonical.Folding.Generate
