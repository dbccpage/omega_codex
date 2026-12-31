import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.LinearCongruences
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.FrameProductReading
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SectionsInLattice
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Basic
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.GenericPointFamily
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameMultiple
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GeneralColumns

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover.Lengths (Reads value sections)
open PairedFactors (Fam Weighs dep_eq dep_act dep_mono dep_split dep_triangle dep_nonneg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {θ ε : ℝ} {ι κ J : Type} [Finite ι] [Finite κ] [Fintype J]
  {u v w d : Fin 2 → ℝ} {f P : Y.Pt → Bop K} {s : J → Y.Pt → Bop K} {A : Y.Pt → K.Sub Unit} {U : Set Site} {M N Z : K.Mod ι} {X : K.Sub ι} {E : Filling.Divisor n}
set_option linter.unusedSectionVars false

theorem dep_add_le (l : M ≤ lat X) (m : M ≤ Z) (k : N ≤ Z) : dep θ M N + dep θ (lat X) Z ≤ dep θ (lat X) N := by
  rw [dep_split l (l.trans (lat_le_ball _)) N, add_comm]; gcongr; exact sup_le m k

theorem dep_lat (l : M ≤ lat X) (p : 0 ≤ θ) : dep θ (lat X) M = θ * rk X - len M (ball θ) := by
  rw [dep_eq (lat_le_ball _), sup_comm, ← len_lat_ball _ p, len_eq_of_le_left l (ball θ)]; ring

theorem tendsto_dep (i : M ≤ ball 0) (X) : Tendsto (fun θ => dep θ M (sub X) / θ) atTop (𝓝 (exc (span M) X)) := by
  have j := sup_le i (lat_le_ball X)
  have := (Canonical.Limit.tendsto_len_ball j).sub_const (rk X)
  rw [Hom.map_sup, span_lat] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun θ p => ?_)
  dsimp only
  rw [dep_eq i, ← len_inf_of_le i, sup_inf_assoc_of_le _ (ball_le_ball p.le), len_eq_of_le_left le_sup_right (ball θ) (within_ball j θ), len_lat_ball _ p.le,
    ← len_sup, sup_assoc, sup_left_idem, len_sup, sup_comm, lat]
  field_simp; ring

theorem Form.int (h : Form Y v f) (e : u + v = w := by first | rfl | abel1) : (Y.act (std n u) (std n w) f).act (ball 0) ≤ ball 0 := (h.act_le e).trans (lat_le_ball _)
theorem form_one (l : 0 ≤ w) : Form Y w 1 := Form.mono ⟨by simpa using .one, .one⟩ l

theorem jet_ball (w E) : (Y.gauss.jet (std n w) E).act (ball 0) ≤ ball 0 := by
  have := PairedFactors.Scales.jet_ball (Y := Y) ⟨1, 1, by simp⟩ w E
  rwa [show (PairedFactors.Scales.div ⟨1, 1, by simp⟩ w : Filling.Divisor n) = std n w by simp [PairedFactors.Scales.div]] at this

theorem len_image_mono (h : ∀ j, Form Y v (s j)) (l : u ≤ w) : len (image Y u (u + v) s) (ball θ) ≤ len (image Y w (w + v) s) (ball θ) := by
  have one := form_one (Y := Y) (sub_nonneg.2 l)
  rw [← len_image_eq h (le_add_of_nonneg_left (sub_nonneg.2 l)), show u + (w - u + v) = w + v by abel]
  refine len_mono_left (Finset.sup_mono_fun fun j _ => ?_) _ (within_ball ((image_le h rfl).trans (lat_le_ball _)) θ)
  nth_rw 1 [← mul_one (s j), ((h j).acts (u := w) rfl).act_mul (one.acts (u := u)), act_comp]; exact act_mono _ one.int

theorem len_image_le {c x : J → _} (h : ∀ j, Form Y v (s j) ∧ Form Y d (c j) ∧ Form Y (d + v) (x j) ∧ Above Y θ (s j * c j + x j)) (e : u + d + v = w) (p : 0 ≤ θ) :
    len (image Y (u + d) w s) (ball θ) ≤ ∑ j, (θ * rk (Y.frame (std n (u + d))) - rk (Y.frame (std n u)) * Y.gauss.length 0 θ (c j)) + len (image Y u w x) (ball θ) := by
  choose hs hc hx deep using h
  have e' := (add_assoc ..).symm.trans e
  have i := (image_le hs e).trans (lat_le_ball _)
  have t := dep_triangle p (image Y (u + d) w s) (image Y u w x) ⊥
  simp only [dep_eq i, dep_eq ((image_le hx e').trans (lat_le_ball _)), sup_bot_eq] at t
  refine t.trans (add_le_add_left ((len_finsetSup_le _ _ _ fun j _ => (within_ball ((hs j).int e) θ).trans_le le_sup_left).trans (Finset.sum_le_sum fun j _ => ?_)) _)
  have long := Y.gauss.le_len_act (D := std n u) (E := std n (u + d)) (Fibre.integral_iff.2 (by simpa using (hc j).1)) (hc j).2 θ
  rw [Y.gauss_lattice, Y.gauss_lattice, act_lat ((hc j).acts rfl), twist_lat, inf_comm, len_inf_of_le (((hc j).acts rfl).act_le_sub _)] at long
  simp only [Frames.List.depth, map_sub, height_std, sub_zero, neg_zero] at long
  rw [← dep_eq ((hs j).int e), ← act_lat ((hs j).acts e), dep_act ((hs j).int e) (lat_le_ball _)]
  refine (dep_mono le_rfl (act_le_iff.1 ?_)).trans ((dep_lat ((hc j).act_le (u := u) rfl) p).trans_le (by linarith))
  have a := (((hs j).acts e).mul ((hc j).acts (u := u) rfl)).add ((hx j).acts e')
  rw [← act_comp, ← ((hs j).acts e).act_mul ((hc j).acts rfl), ← add_neg_cancel_right (s j * c j) (x j), a.act_add ((hx j).acts e').neg, ((hx j).acts e').act_neg]
  refine (act_add_le ..).trans (sup_le_sup ?_ (by simpa using le_image x j))
  grw [← act_lat a, ← Y.gauss_lattice, Y.gauss.act_le (t := θ) ((Y.gauss.vanishes_iff_ae a.mem).2 (by simpa [← deep_iff] using! deep j)) a.off, Y.gauss_lattice, twist_lat]
  exact inf_le_right

def Inside (A : Y.Pt → K.Sub Unit) (θ : ℝ) (f : Y.Pt → Bop K) : Prop := ∀ᶠ y in Y.gauss.mean.ae, (f y).lattice ≤ ball θ ⊔ sub (A y)

theorem Inside.perm {g : Equiv.Perm Site} (h : Inside A θ f) (o : ∀ y, On U (A y)) (e : ∀ s ∈ U, g s = s) : Inside A θ (g • f) :=
  Eventually.mono h fun y l => by simpa [move_sub, On.fixed (o y) e] using (move g).mono l

variable (Y) in
def null (A : Y.Pt → K.Sub Unit) (θ : ℝ) (w E) := (Y.gauss.jet (std n w) E).submodulePreimage ((ball θ ⊔ sub (value Y A)).pow _)

theorem sections_le : sub (sections Y (std n w) A) ≤ null Y A θ w E := by
  grw [null, ← le_sup_right, ← Lax.map_pow, preact_sub]; exact sub.mono (inf_le_of_right_le (iInf_le _ E))

theorem dep_null {M} (i : M ≤ ball 0) : dep θ M (null Y A θ w E) = dep θ ((Y.gauss.jet _ E).act M) (sub ((value Y A).pow _)) := by
  simp [dep_act (jet_ball ..) i, null, Lin.Sub.pow_sup]

theorem Inside.le (h : Inside A θ f) (a : Fam Y U A) (k : Form Y v f) (p : 0 < θ) (e : u + v = w) : (Y.act (std n u) _ f).act (ball 0) ≤ null Y A θ w E := by
  have i : ((Y.act (std n u) (std n w) f).act (ball 0)).right Unit ≤ ball 0 := by simpa using Cover.Lengths.right_le_iff.2 (k.int e)
  have z := Labels.dep_over_le (E := E) ((Weighs.ball 0).act (PairedFactors.reads_val (σ := ⟨1, 1, by simp⟩) (v := v) ⟨by simpa [Chart.div] using k.1, k.2⟩)) a.reads.weighs p i
    fun x m => (Labels.mem_right_preact _).2 fun j => by
      obtain ⟨z, m, eq⟩ := (mem_act _).1 (Lin.Sub.mem_right.1 m ())
      have : (Lin.Map.ofMat (.pull fun _ : Unit => j)).comp ((Y.gauss.jet _ E).comp (Y.act (std n u) (std n w) f)) =
          (Bop.val (Y.gauss.value f)).comp ((Lin.Map.ofMat (.pull fun _ => j)).comp (Y.gauss.jet _ E)) := by
        rw [Y.gauss.jet_act E (k.acts e).1 k.2]; ext; simp [Reduction.ValuationRanks.Valuations.diag_apply]
      exact (mem_act _).2 ⟨_, mem_ball_iff.1 (jet_ball _ E ((mem_act _).2 ⟨_, m, rfl⟩)) j, by simpa [eq] using congr(sub.onMap $this.symm z)⟩
  rw [Y.gauss.mean.congr_ae (f := fun y => dep θ ((Bop.val (f y)).act (ball 0)) (sub (A y))) (g := fun _ => 0) (Eventually.mono h fun _ h => PairedFactors.dep_of_le (inf_le_of_left_le h)), PairedFactors.mean_const, mul_zero, dep_eq i] at z
  have l := (le_of_len ((within_ball i θ).trans_le le_sup_left) z).trans (sup_le (fun x m => (Labels.mem_right_preact _).2 fun j => le_sup_left (α := K.Mod Unit) (a := ball θ)
    (mem_ball_iff.1 (act_ball_le (jet_ball w E) θ ((mem_act _).2 ⟨_, mem_ball_iff.2 fun i => mem_ball_iff.1 m ((), i), rfl⟩)) j)) le_rfl)
  exact fun x m => (mem_preact _).2 (Lin.Sub.mem_pow.2 ((Labels.mem_right_preact _).1 (@l (x ·.2) (Lin.Sub.mem_right.2 fun _ => m))))

theorem range_le (h : ∀ θ, Inside A θ f) (a : Fam Y U A) (k : Form Y v f) (e : u + v = w) : (Y.act (std n u) _ f).range ≤ sections Y (std n w) A :=
  le_inf ((k.acts e).image_le _) <| le_iInf fun E => Lin.Map.image_le_iff.1 <| excess_eq_zero₂.1 <| by
    simpa using! tendsto_nhds_unique (tendsto_dep ((act_mono _ (k.int e)).trans (jet_ball w E)) ((value Y A).pow _)) <| tendsto_const_nhds.congr' <|
      (eventually_gt_atTop 0).mono fun θ p => show 0 = _ by
        dsimp only; rw [← dep_null (k.int e), PairedFactors.dep_of_le (inf_le_of_left_le (le_sup_of_le_right ((h θ).le a k p e))), zero_div]

theorem eventually_near (a : Fam Y U A) (w) (p : 0 < ε) : ∀ᶠ θ in atTop, ∀ M ≤ lat (Y.frame _), (∀ E, M ≤ null Y A θ w E) → dep θ M (lat (sections Y (std n w) A)) ≤ θ * ε := by
  obtain ⟨s, near⟩ := ((Cover.tendsto_excess₂ (tendsto_const_nhds (x := Y.frame (std n w))) a.reads.tendsto_sections).eventually_const_lt (sub_lt_self _ p)).exists
  have eq x j : sub.onMap (Cover.Lengths.probe Y s (std n w)) x j = sub.onMap (Y.gauss.jet _ j.1) x j.2 := by
    have : (Lin.Map.ofMat (.pull fun _ : Unit => j)).comp (Cover.Lengths.probe Y s (std n w)) = (Lin.Map.ofMat (.pull fun _ => j.2)).comp (Y.gauss.jet _ j.1) := by ext; simp
    simpa using congr(sub.onMap $this x ())
  have i : (Cover.Lengths.probe Y s (std n w)).act (ball 0) ≤ ball 0 := act_le_iff.2 fun x m => (mem_preact _).2 (mem_ball_iff.2 fun j =>
    eq x j ▸ mem_ball_iff.1 (jet_ball w j.1 ((mem_act _).2 ⟨_, m, rfl⟩)) _)
  rw [inf_comm, Cover.Rational.excess_inf_right_of_le₃ le_rfl, HodgeMetricFramesVote.excess_preimage_eq_excess_image₂] at near
  filter_upwards [(tendsto_dep ((act_mono _ (lat_le_ball (Y.frame _))).trans i) _).eventually_const_le (by simpa using near), eventually_gt_atTop 0] with θ long p M l k
  rw [dep_act i (lat_le_ball _), le_div_iff₀ p] at long
  have up {M} (k : ∀ E, M ≤ null Y A θ w E) : M ≤ (Cover.Lengths.probe Y s (std n w)).submodulePreimage (ball θ ⊔ sub ((value Y A).pow _)) := fun x m => by
    rw [mem_preact, Lax.map_pow, ← ball_pow, ← Lin.Sub.pow_sup]
    exact Lin.Sub.mem_pow.2 fun j => eq x j ▸ Lin.Sub.mem_pow.1 ((mem_preact _).1 (k _ m)) _
  have le : sections Y (std n w) A ≤ Y.frame _ := inf_le_left
  have := dep_add_le (θ := θ) l (up k) (up fun _ => (lat_le_sub _).trans sections_le)
  rw [dep_lat (lat_mono le) p.le, len_lat_ball _ p.le] at this; rw [excess_of_ge₂ le] at long; linarith

variable (R : Rules Y)

structure Rules.Cuts (U : Set Site) (A : Y.Pt → K.Sub Unit) (P : Y.Pt → Bop K) : Prop where
  fam : Fam Y U A
  countable : U.Countable
  off : Disjoint Y.sites U
  mem : P ∈ R.ring ∧ Above Y 0 P
  iff {θ : ℝ} {f : Y.Pt → Bop K} : Above Y θ (P * f) ↔ Inside A θ f
  solve {w : Fin 2 → ℝ} : (∀ k, 0 < w k) → ∀ b > 0, ∀ δ > 0, ∃ e k, (∀ i, e i ∈ Set.Ioc 0 δ) ∧ ∀ θ ≥ 1, ∀ c,
    (∀ E, dep θ (lat (Y.frame _)) (null Y A θ w E) ≤ c) → Solvable R.ring θ e w P k (c + θ * b)

namespace Rules.Cuts
variable {R} (h : R.Cuts U A P)
include h

theorem exists_deeper {δ Θ} (k : Form Y v f) (z : 0 ≤ v) (p : 0 < δ) (one : 1 ≤ θ) (l : θ ≤ Θ) (pos : 0 < ε) (eq : (fun _ => δ) + v = w) :
    ∃ c x, Form Y (fun _ => δ) c ∧ Form Y (w + fun _ => δ) x ∧ Above Y θ (f * c + x) ∧ Above Y Θ (P * x) ∧ rk (Y.frame (std n fun _ => δ)) * (θ - Y.gauss.length 0 θ c) ≤
      dep θ ((Y.act (std n fun _ => δ) _ f).act (ball 0)) (lat (sections Y (std n w) A)) + ε := by
  have θ₀ : 0 < θ := by positivity
  have Θ₀ := θ₀.trans_le l
  obtain ⟨e, m, small, H⟩ := h.solve (w := w) (fun k => eq ▸ add_pos_of_pos_of_nonneg p (z k)) _ (div_pos pos Θ₀) δ p
  obtain ⟨s, sol, long⟩ := H Θ (one.trans l) _ (le_ciSup ⟨_, Set.forall_mem_range.2 fun _ => PairedFactors.dep_le_card Θ₀.le ..⟩)
  have form j := (sol j).1.1
  have inc := form_one (Y := Y) (w := e) (small · |>.1.le)
  obtain ⟨c, x, hc, hx, deep, near⟩ := exists_multiple (d := fun _ => δ) (e := e) form (inc.mul k rfl) (by rw [← eq]; abel) θ₀.le
  refine ⟨c, s ⬝ᵥ x, hc, Form.mono ⟨integral_sum fun j => ((form j).mul (hx j) rfl).1, .sum fun j _ => (form j).2.mul (hx j).2⟩ (add_le_add le_rfl (small · |>.2)), by simpa using deep,
    by simpa only [dotProduct, Finset.mul_sum, mul_assoc] using Above.sum (t := Θ) (u := .univ) fun j => (sol j).1.2.mul (hx j).1.above, near.trans ?_⟩
  have jet E M : (Y.gauss.jet (std n (e + w)) E).act ((Y.act (std n w) _ 1).act M) = (Y.gauss.jet _ E).act M := by
    rw [← act_comp, Y.gauss.jet_one (std_le (le_add_of_nonneg_left (small · |>.1.le)))]
  have le X := (act_mono _ (lat_le_ball X)).trans (inc.act_le (u := w) (add_comm ..))
  rw [(inc.acts (u := w) (add_comm ..)).act_mul (k.acts eq), act_comp, sup_comm, ← dep_eq ((act_mono _ (k.int eq)).trans (inc.int (add_comm ..)))]
  refine (dep_triangle θ₀.le _ ((Y.act (std n w) _ 1).act (lat (sections Y _ A))) _).trans (add_le_add ?_ ?_)
  · rw [dep_act (inc.int (add_comm ..)) (k.int eq)]; exact dep_mono le_rfl (act_le_iff.1 le_sup_right)
  refine (len_mono_right _ (sup_le_sup_right (ball_le_ball l) _)).trans (show dep Θ _ _ ≤ _ from ?_)
  rw [mul_div_cancel₀ _ Θ₀.ne', ← sub_le_iff_le_add, gap, ← dep_lat (image_le form rfl) Θ₀.le] at long
  refine (sub_le_sub_iff_left _).1 (long.trans (ciSup_le fun E => le_sub_iff_add_le'.2 (le_trans (add_le_add le_rfl ?_) (dep_add_le (Z := null Y A Θ _ E) (le _)
    (act_le_iff.1 ((jet ..).trans_le (act_le_iff.2 ((lat_le_sub _).trans sections_le)))) (Finset.sup_le fun j _ => (h.iff.1 (sol j).1.2).le h.fam (form j) Θ₀ rfl)))))
  rw [dep_null (lat_le_ball _), dep_null (lat_le_ball _), ← jet]; exact dep_mono (act_mono _ (le _)) le_rfl

theorem exists_lift {δ : ℚ} {v : RationalModelWeight} (z : 0 ≤ v) (p : 0 < δ) (pos : 0 < ε) : ∀ᶠ θ in atTop, ∀ f, Form Y (v ·) f → Above Y θ (P * f) → IsRationalToDepth R.ring θ f →
    ∃ c x, (Form Y (fun _ => 2 * δ) c ∧ Form Y ((fun _ => 2 * (δ : ℝ)) + fun k => (v k : ℝ)) x ∧ Above Y θ (f * c + x)) ∧ x ∈ R.ring ∧ (∀ t, Inside A t x) ∧
      θ * (1 - 2 * ε) ≤ Y.gauss.length 0 θ c := by
  have δ₀ : (0 : ℝ) < δ := mod_cast p
  have vol := Y.rk_frame_pos (D := std n fun _ => (δ : ℝ)) fun _ => by simpa
  filter_upwards [eventually_near h.fam ((fun _ => (δ : ℝ)) + fun k => (v k : ℝ)) (mul_pos vol pos), eventually_ge_atTop 1] with θ near one f form sol ⟨g, mem, close⟩
  have θ₀ : 0 < θ := by positivity
  have div (w : RationalModelWeight) : Poles.div (n := n) (∑ k, Pi.single k (Pi.single 0 (w k))) = std n (w ·) := by simp [Divisor.std_apply]
  obtain ⟨x, rat, eq, long⟩ := R.exists_solution (D := fun b : Bool => ∑ k, Pi.single k (Pi.single 0 (2 * δ + bif b then 0 else v k))) (T := fun _ => .univ)
    (F := fun (i : Option ℕ) b => i.elim (bif b then g else 1) fun _ => bif b then 0 else P) (θ := (·.elim θ (↑))) (o := true) (l := θ * (1 - 2 * ε)) θ₀
    (fun b => by rw [map_sum]; exact Finset.sum_nonneg fun k _ => by have : 0 ≤ v k := z k; cases b <;> simp <;> positivity)
    (by rintro (_ | _) (_ | _); exacts [⟨one_mem _, .one⟩, ⟨mem, by simpa using form.1.above.sub close.mono⟩, h.mem, ⟨zero_mem _, .zero⟩]) fun s => by
    obtain ⟨Θ, l, big⟩ := ((eventually_ge_atTop θ).and ((eventually_all_finset s).2 fun i _ => eventually_ge_atTop (i.elim θ (↑)))).exists
    obtain ⟨c, x, hc, hx, a, b, long⟩ := h.exists_deeper form (fun k => by simpa using z k) δ₀ one l (mul_pos θ₀ (mul_pos vol pos)) rfl
    refine ⟨(bif · then c else x), ?_, ?_, le_of_mul_le_mul_left ?_ vol⟩
    · rintro (_ | _) <;> rw [div]
      exacts [(hx.mono fun _ => by simp; linarith).1, (hc.mono fun _ => by simp; linarith).1]
    · rintro (_ | _) m
      exacts [by convert a.sub (close.mul hc.1.above) using 1 <;> simp; noncomm_ring, by simpa using b.mono (big _ m)]
    grw [near _ (form.act_le rfl) fun _ => (h.iff.1 sol).le h.fam form θ₀ rfl] at long; simp only [Bool.cond_true]; linear_combination long
  simp only [div] at rat
  obtain ⟨⟨S, s, o⟩, T, t, on⟩ := And.intro (Y.exists_on form.1.mem) (Y.exists_sites fun b => ⟨_, (rat b).1.mem⟩)
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint (h.countable.union (s.mono (Set.inter_subset_left (t := Y.sitesᶜ)))) t Y.countable (by have := h.off; sites)
  have same : σ • f = f := funext fun y => ((o y).inter (form.2 y)).fixed fun _ m => fix _ (.inr m)
  have moved b : Form Y _ (σ • x b) := ⟨(rat b).1.perm σ, fun y => ((on b y).perm σ).mono off.subset_compl_left⟩
  refine ⟨_, _, ⟨(moved true).mono fun _ => by simp, (moved false).mono fun _ => by simp, ?_⟩, R.smul_mem σ (rat _).2,
    fun t => (h.iff.1 (by simpa using (eq (some ⌈t⌉₊)).mono (Nat.le_ceil t))).perm h.fam.on fun _ m => fix _ (.inl m), by simpa⟩
  have : Above Y θ (f * x true + x false) := by convert (close.mul (rat true).1.above : Above Y θ _).add (eq none) using 1; simp; noncomm_ring
  simpa [same] using this.perm σ

theorem exists_row {w : RationalModelWeight} (z : ∀ k, 0 < w k) (pos : 0 < ε) : ∃ (N : ℕ) (v : RationalModelWeight) (x : Fin N → _), 0 ≤ v ∧ (∀ k, v k < w k) ∧
    (∀ j, x j ∈ R.ring ∧ Form Y (v ·) (x j) ∧ ∀ t, Inside A t (x j)) ∧ rk (sections Y (std n (w ·)) A) ≤ rk (span (image Y ((w - v) ·) (w ·) x)) + 3 * ε := by
  have small {P : ℝ → Prop} (h : ∀ᶠ δ in 𝓝 0, P δ) : ∃ δ : ℚ, 0 < δ ∧ P δ := ((Rat.continuous_coe_real.tendsto' 0 0 (by simp)).eventually h).exists_gt
  obtain ⟨δ, δ₀, low, vol⟩ := small ((eventually_all.2 fun k => eventually_lt_nhds (half_pos (Rat.cast_pos.2 (z k)))).and
    ((Continuous.tendsto (f := fun δ : ℝ => rk (Y.frame (std n fun k => w k - 2 * δ))) (by fun_prop) 0).eventually_const_le
      (u := rk (Y.frame (std n (w ·))) - ε) (by simpa [Y.rk_frame])))
  obtain ⟨v, rfl⟩ : ∃ v, w = (fun _ => 2 * δ) + v := ⟨_, (add_sub_cancel ..).symm⟩
  have v₀ k : (0 : ℝ) < v k := by have := low k; simp at this; linarith
  obtain ⟨e, k, thin, H⟩ := h.solve v₀ ε pos δ (mod_cast δ₀)
  obtain ⟨η, η₀, le, loss⟩ := small ((eventually_lt_nhds (Rat.cast_pos.2 δ₀)).and ((Continuous.tendsto (f := fun η : ℝ =>
    k * (rk (Y.frame (std n ((fun _ => 2 * δ - 2 * η) + fun _ => 2 * η))) - rk (Y.frame (std n fun _ => 2 * δ - 2 * η)) * (1 - 2 * η))) (by fun_prop) 0).eventually_le_const
      (u := ε) (by simpa [Y.rk_frame, ← Pi.zero_def])))
  obtain ⟨θ, lift, one⟩ := ((h.exists_lift (v := v) (fun k => Rat.cast_nonneg.1 (v₀ k).le) η₀ (Rat.cast_pos.2 η₀)).and (eventually_ge_atTop 1)).exists
  have θ₀ : 0 < θ := by positivity
  have part (D) : sections Y D A ≤ Y.frame _ := inf_le_left
  obtain ⟨s, sol, long⟩ := H θ one _ fun _ => (dep_mono le_rfl ((lat_le_sub _).trans sections_le)).trans (dep_lat (lat_mono (part _)) θ₀.le).le
  choose c x form mem inside unit using fun j => lift _ (sol j).1.1 (sol j).1.2 (sol j).2
  have eq : (fun k => ((((fun _ => 2 * δ) + v - ((fun _ => 2 * η) + v) : RationalModelWeight) k : ℚ) : ℝ)) = fun _ => 2 * (δ : ℝ) - 2 * η := by simp
  refine ⟨k, (fun _ => 2 * η) + v, x, fun k => add_nonneg (by positivity) (Rat.cast_nonneg.1 (v₀ k).le), fun _ => by simpa using le,
    fun j => ⟨mem j, (form j).2.1.mono fun _ => by simp, inside j⟩, le_of_mul_le_mul_left ?_ θ₀⟩
  rw [eq]; rw [show (fun k => ((((fun _ => 2 * δ) + v : RationalModelWeight) k : ℚ) : ℝ) - 2 * δ) = fun k => (v k : ℝ) by simp] at vol
  have ew : ((fun _ => 2 * (δ : ℝ) - 2 * η) + fun _ => 2 * (η : ℝ)) + (fun k => (v k : ℝ)) = fun k => ((((fun _ => 2 * δ) + v : RationalModelWeight) k : ℚ) : ℝ) := by ext; simp
  rw [← ew] at vol ⊢
  have a := (len_image_mono (u := e) (sol · |>.1.1) fun k => by have := thin k; simp at this ⊢; linarith).trans
    (len_image_le (u := fun _ => 2 * δ - 2 * η) (fun j => ⟨(sol j).1.1, form j⟩) rfl θ₀.le)
  have i := (image_le (u := fun _ => 2 * δ - 2 * η) (form · |>.2.1) (add_assoc ..).symm).trans (lat_le_ball _)
  grw [Finset.sum_le_sum fun j _ => sub_le_sub_left (mul_le_mul_of_nonneg_left (unit j) (rk_nonneg _)) _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at a
  have b := (len_mono_left (le_lat_iff.2 ⟨le_rfl, i⟩) (ball θ)).trans (len_lat_ball _ θ₀.le).le
  have c {D E} (l : D ≤ E) : rk (Y.frame D) - rk (sections Y D A) ≤ rk (Y.frame E) - rk (sections Y E A) := by
    rw [← excess_of_ge₂ (part _), ← excess_of_ge₂ (part _), ← h.fam.reads.preimage_sections l, inf_comm, Cover.Rational.excess_inf_right_of_le₃ le_rfl, HodgeMetricFramesVote.excess_preimage_eq_excess_image₂]
    gcongr; exact (Frames.Acts.one l).image_le _
  rw [gap, len_lat_ball _ θ₀.le] at long
  linear_combination a + b + long + θ * (loss + vol + frame_mono (Y := Y) (le_add_of_nonneg_left (a := fun k => (v k : ℝ)) (b := e) (thin · |>.1.le)) +
    c (std_le (le_add_of_nonneg_left (a := fun k => (v k : ℝ)) (b := (fun _ => 2 * (δ : ℝ) - 2 * η) + fun _ => 2 * (η : ℝ)) fun _ => by simp [δ₀.le])))

theorem spans [HasRationals K] : R.rationals.Spans U fun w => sections Y (wt n w) A := fun w z ε p S s d => by
  obtain ⟨N, v, x, v₀, lt, H, long⟩ := h.exists_row (ε := ε / 3) z (by positivity)
  choose mem form inside using H
  obtain ⟨T, t, on⟩ := Y.exists_sites fun j => ⟨_, (form j).1.mem⟩
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint (Y.countable.union h.countable) t (s.mono (Set.sdiff_subset (t := Y.sites))) (by sites)
  have moved j : Form Y (v ·) (g • x j) := ⟨(form j).1.perm g, (form j).2.perm fun _ m => fix _ (.inl m)⟩
  have eq (u : RationalModelWeight) : (fun k => ((u - v) k : ℝ)) + (fun k => (v k : ℝ)) = fun k => (u k : ℝ) := by ext; simp
  have le j u : (Y.act (wt n (u - v)) (wt n u) (g • x j)).range ≤ sections Y _ A :=
    range_le (fun t => (inside j t).perm h.fam.on fun _ m => fix _ (.inr m)) h.fam (moved j) (eq u)
  refine ⟨N, v, (g • x ·), v₀, lt, fun j => ⟨R.smul_mem g (mem j), (moved j).1,
    ((moved j).2.union fun y => ((on j y).perm g).mono off.subset_compl_left).mono (by simp), fun u _ => le j u⟩, ?_⟩
  have e : (Finset.univ.sup fun j => (Y.act (wt n (w - v)) (wt n w) (g • x j)).range) = perm g (span (image Y ((w - v) ·) (w ·) x)) := by
    rw [image, Hom.map_finsetSup, Hom.map_finsetSup]
    exact Finset.sup_congr rfl fun j _ => (congrArg _ (Y.act_perm ((form j).acts (eq w)).mem (form j).2 fun _ m => fix _ (.inl m))).trans (by simp [Lin.Map.range]; rfl)
  rw [excess_of_ge₂ (Finset.sup_le fun j _ => le j w), e]
  exact sub_le_iff_le_add'.2 (long.trans (add_le_add ((perm g).rk_eq _).ge (by linarith)))

end Rules.Cuts

end SteinbergForms.Canonical.Model.Const
