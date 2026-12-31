import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Lines
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Nets

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Cover.Lengths (sections value)
open Filling.Divisor (std deg)
open SteinbergForms.Atom (rg)
open Lin.Map (image_le_iff image_mono image_comp)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {ι α μ : Type} [Finite ι] [Finite α] [Finite μ]
  {S T U V W : Set Site} {b c d e r t u v w z γ ε θ ν ρ : ℝ} {f κ : Y.Pt → Bop K} {A B : Y.Pt → K.Sub Unit} {q : Bop K}
set_option linter.unusedSectionVars false

theorem exists_lift_off {a : K.Map ι μ} {b : K.Map α μ} {Z} (l : a.act (ball 0) ≤ b.act (ball 0) ⊔ sub Z) (cU : U.Countable) (cS : S.Countable) (d : Disjoint S U)
    (x : On U a.graph) (y : On U b.graph) (z : On U Z) : ∃ (c : K.Map ι α) (W : _), Set.Countable W ∧ Disjoint S W ∧ On W c.graph ∧ c.act (ball 0) ≤ ball 0 ∧ (a - b.comp c).range ≤ Z := by
  obtain ⟨c, i, k⟩ := exists_lift l
  obtain ⟨W, w, o⟩ := exists_on c.graph
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint cU w cS d
  have same {ι : Type} [Finite ι] {a : K.Map ι μ} (o : On U a.graph) : (perm g).onMap a = a := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed o fix])
  exact ⟨(perm g).onMap c, _, w.image g, far, by rw [← Hom.map_graph]; exact On.image o g, by simpa [move_act] using (move g).mono i,
    by simpa [same x, same y, On.fixed z fix] using (perm g).mono k⟩

theorem twist_le_ball {M : K.Mod ι} (p : 0 ≤ d) (i : M ≤ ball 0) : twist d M ≤ ball 0 := by simpa using twist_le_twist p i

theorem act_le_of_range {a b : K.Map ι μ} {Z} (l : (a - b).range ≤ Z) (M) : a.act M ≤ b.act M ⊔ sub Z ∧ b.act M ≤ a.act M ⊔ sub Z := by
  have k : (a - b).act M ≤ sub Z := span_le_iff.1 (by rw [span_act]; exact (image_mono _ le_top).trans l)
  exact ⟨by simpa using (act_add_le b (a - b) M).trans (sup_le_sup_left k _), by simpa using (act_sub_le a (a - b) M).trans (sup_le_sup_left k _)⟩

theorem _root_.SteinbergForms.Canonical.Folding.Base.eventually (h : Base Y B (deg (level s n v)) (deg (level s n w)) κ) (o : Off Y.sites κ) (l : v ≤ u) :
    ∀ᶠ t in atTop, Form Y s (t - (u + w)) κ ∧ u ≤ t ∧ im Y s (u + w) t κ ≤ im Y s u t 1 ⊔ sub (sec Y s t B) := by
  obtain ⟨r, int, h⟩ := h
  have big : Tendsto (fun t k => s.scale k * t) atTop atTop := tendsto_atTop.2 fun r => eventually_all.2 fun k => (tendsto_id.const_mul_atTop (s.pos k)).eventually_ge_atTop _
  filter_upwards [big.eventually (h (s.scale · * u) (by simpa [Scales.div] using Filling.Divisor.deg_le (s.div_mono (n := n) (v := fun _ => v) fun _ => l))),
    (big.comp (tendsto_atTop_add_const_right _ (-(u + w)) tendsto_id)).eventually_ge_atTop r, eventually_ge_atTop u] with t k x y
  refine ⟨⟨widen int (std_mono x), o⟩, y, ?_⟩
  have e : std n ((s.scale · * u) + deg (level s n w)) = level s n (u + w) := congrArg _ (by ext; simp [Scales.div, mul_add])
  exact e.subst (motive := fun D => (Y.act D (level s n t) κ).act (ball 0) ≤ _) k

def Long (B : Y.Pt → K.Sub Unit) (b d ρ : ℝ) (f : Y.Pt → Bop K) : Prop := ∀ θ > 0, b * (θ * (1 - ρ) - d) ≤ Y.gauss.mean fun y => dep θ (f y).lattice (sub (B y))

theorem Form.long (h : Form Y s w f) (p : 0 ≤ d) (r : ∀ y, exc ⊤ (B y) ≤ b) (l : (Y.gauss.mean fun y => gens (ball d) ((f y).lattice ⊔ sub (B y)) + (b - exc ⊤ (B y))) ≤ ρ * b) :
    Long B b d ρ f := fun θ q => by
  refine le_trans ?_ (Y.gauss.mean.mono_ae (f := fun y => b * (θ - d) - θ * (gens (ball d) ((f y).lattice ⊔ sub (B y)) + (b - exc ⊤ (B y))))
    (h.ae.mono fun y i => le_trans (by nlinarith [r y]) (le_dep p q.le i (B y))))
  rw [Weight.map_sub, mean_const, Weight.const_mul]; nlinarith

theorem Long.exists_source (h : Long B b d ρ f) (form : Form Y s w f) (z : Fam Y V B) (o : ∀ y, (f y).On V) (cV : V.Countable) (cS : S.Countable) (far : Disjoint S V)
    (r : ∀ y, exc ⊤ (B y) ≤ b) (p : 0 < ρ * b) (sub : Y.sites ⊆ S) :
      ∃ (q : Bop K) (W : _), W.Countable ∧ V ⊆ W ∧ Disjoint S W ∧ (q.lattice ≤ ball 0 ∧ q.On W ∧ q.rank ≤ b) ∧ Long B b d (2 * ρ) (f * fun _ => q) := by
  obtain ⟨x, q, hx, i, oq, rank, gen⟩ := Generate.exists_source (α := Unit) (fun _ => form) z (fun _ => o) cV cS far r p
  have j : (x () * q).lattice ≤ ball 0 := (lattice_mul ..).trans_le ((act_mono _ i).trans (hx _).1)
  obtain ⟨W, l, c, k⟩ := On.exists_countable ((hx ()).2.mul oq)
  refine ⟨_, _, cV.union c, le_sup_left, far.union_right (Set.subset_compl_iff_disjoint_left.1 l), ⟨j, On.inr k, (Bop.rank_mul_le_right ..).trans rank⟩, fun θ q => ?_⟩
  have := Y.gauss.mean.mono_ae ((form.ae.and (form.mul (.const j (((hx ()).2.mul oq).mono (by simpa)))).ae).mono fun y i =>
    (dep_step q.le _ i.2 (ValuedField.sub (B y))).trans (add_le_add (dep_le_gens q.le i.1 _) le_rfl))
  rw [Weight.map_add, Weight.const_mul] at this
  simp [mul_assoc] at gen this ⊢; nlinarith [h θ q]

theorem le_of_depths {a : ℝ} (h : ∀ θ > 0, θ * a - c ≤ θ * b) : a ≤ b := le_of_not_gt fun l =>
  have ⟨θ, p, k⟩ := exists_pos_lt_mul (sub_pos.2 l) c; by linarith [h θ p]

theorem Long.exists_trivial (h : Long B ν d ρ κ) (z : Fam Y V B) (o : ∀ y, (κ y).On V) (cV : V.Countable) (cS : S.Countable) (far : Disjoint (Y.sites ∪ S) V) (r : ∀ y, exc ⊤ (B y) ≤ ν)
    (p : 0 < ρ * ν) (base : Form Y s (t - u) κ ∧ b ≤ t ∧ im Y s u t κ ≤ im Y s b t 1 ⊔ sub (sec Y s t B)) (few : exc (Y.frame _) (sec Y s b B) ≤ ν * e) :
      ∃ W q, V ⊆ W ∧ Disjoint S W ∧ Trivial s W B κ q ν u b t (e - (1 - 2 * ρ) * size Y s u) (2 * ρ) := by
  obtain ⟨q, W, cW, sub, dW, source, long⟩ := h.exists_source base.1 z o cV (Y.countable.union cS) far r p le_sup_left
  have fq : Form Y s 0 fun _ => q := .const source.1 (source.2.1.mono (by sites))
  have form := base.1.mul fq
  have one := (Form.one (Y := Y) (s := s)).acts b t (by linarith [base.2.1])
  refine ⟨W, q, sub, dW.mono_left le_sup_right, cW, dW.mono_left le_sup_left, z.mono sub, base.1, fun y => (o y).mono sub, source, base.2.1, le_of_depths (c := ν * d) fun θ p => ?_, ?_⟩
  · rw [← Weight.const_mul]
    exact le_of_eq_of_le (by ring) ((long θ p).trans (Weight.mono _ fun y => (dep_sub_le_mul_excess_span p.le (κ y * q).lattice (B y)).trans_eq (by rw [Bop.lattice, span_act, span_ball])))
  have low : size Y s u * ν * (1 - 2 * ρ) ≤ exc (op Y s u t (κ * fun _ => q)).range (sec Y s t B) := le_of_depths (c := size Y s u * ν * d) fun θ p =>
    le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (long θ p) (rk_nonneg _)).trans ((form.dep_le z p u t).trans (by simpa using dep_sub_le_mul_excess_span p.le (im Y s u t (κ * fun _ => q)) _)))
  have high := (excess_image_le₂ (op Y s b t 1) _ (Form.one.image_sec z .one b t (by linarith [base.2.1]))).trans few
  have le : (op Y s u t (κ * fun _ => q)).range ≤ (op Y s b t 1).range ⊔ sec Y s t B := by
    rw [base.1.op_mul fq u u t le_rfl]; exact (image_comp ..).trans_le ((image_mono _ le_top).trans (by simpa using span.mono base.2.2))
  rw [one.image_frame] at high
  unfold exc at *; rw [sup_left_comm, sup_eq_right.2 le]; linarith

variable (p : X.Pack (fun _ => t) (level s n t))

structure Lifts (T : Set Site) (B : Y.Pt → K.Sub Unit) (w b d ρ : ℝ) (σ : K.Map (Fin (Y.dim (level s n (t + w)))) Unit) : Prop where
  integral : σ.act (ball 0) ≤ ball 0
  jets {A : Y.Pt → K.Sub Unit} : Fam Y T A → HasJets p.φ (σ.image (sec Y s (t + w) A)) fun y => A y ⊔ B y
  long {I} {c e θ : ℝ} : I ≤ R Y s (t + w) → Lies (Y.sites ∪ T) I → Nearly c e (R Y s (t + w)) I → c < θ →
    rk p.Q * b * (size Y s (t + w) * ((θ - c) * (1 - ρ) - d) - θ * e) ≤ (Scales.reader p fun _ => t + w).length θ B (σ.act I)

theorem Long.exists_lifts (h : Long B b d ρ κ) (fam : Fam Y U B) (o : ∀ y, (κ y).On U) (cU : U.Countable) (cS : S.Countable) (far : Disjoint (p.R.sites ∪ S) U) (off : Disjoint S p.R.sites)
    (r : ∀ y, exc ⊤ (B y) ≤ b) (pos : 0 < ρ * b) (base : Form Y s (z - (t + w)) κ ∧ t ≤ z ∧ im Y s (t + w) z κ ≤ im Y s t z 1 ⊔ sub (sec Y s z B)) :
      ∃ σ W, W.Countable ∧ Disjoint S W ∧ On W σ.graph ∧ Lifts p S B w b d (2 * ρ) σ := by
  have eq := p.sites_eq; have := p.disjoint; have := base.2.1
  obtain ⟨q, V, cV, sub, dV, ⟨iq, oq, rank⟩, long⟩ := h.exists_source base.1 fam o cU (p.R.countable.union cS) far r pos (le_sup_of_le_left (eq ▸ le_sup_left))
  rw [eq] at dV off
  obtain ⟨π, oπ, hπ⟩ := exists_const (lat_le_ball p.Q) ((Y.countable.union cS).union cV) (lies_lat.2 (On.compl p.on_Q (by sites)))
  have act {M : K.Mod Unit} (o : Lies V M) (w : M ≲ ball 0) : (Bop.val π).act M = M ⊓ (ValuedField.sub p.Q).pow Unit := by
    have := p.on_Q
    rw [← lat_smul, ← hπ, ← Tame.diag_eq_smul oπ (Lies.mono o (by sites)) w]; congr 1; ext; simp [Maass.Reduction.ValuationRanks.Valuations.diag_apply]
  obtain ⟨P, lP, cP, oP⟩ := On.exists_countable oπ
  have iπ : (π * q).lattice ≤ ball 0 := by grw [lattice_mul, iq, ← Bop.lattice, hπ, lat_le_ball]
  have fπ : Form Y s 0 fun _ => π := .const (hπ.trans_le (lat_le_ball _)) (oπ.mono (by sites))
  have fq : Form Y s 0 fun _ => q := .const iq (oq.mono (by sites))
  have fc : Form Y s 0 fun _ => π * q := (fπ.mul fq).mono
  have form := base.1.mul fc
  have oc : (π * q).On (V ∪ P) := .mul (On.inr oP) (oq.mono le_sup_left)
  have on (y) : (κ y * (π * q)).On (V ∪ P) := ((o y).mono (le_sup_of_le_left sub)).mul oc
  have dP : Disjoint (Y.sites ∪ S) (V ∪ P) := by sites
  have comm : (κ * fun _ => π * q) = (fun _ => π) * (κ * fun _ => q) := (Off.commute (a := fun _ => π) (fun _ => oπ.mono (by sites)) o).symm.left_comm fun _ => q
  have oR : On (p.R.sites ∪ (V ∪ P)) (op Y s t z 1).graph := On.mono ((Form.one.acts t z).on (S := ∅) fun _ => .one) (by rw [eq]; sites)
  obtain ⟨σ, W, cW, dW, oσ, int, le⟩ := exists_lift_off (a := op Y s (t + w) z (κ * fun _ => π * q)) (b := (op Y s t z 1).comp p.φ) (Z := sec Y s z B) (by
    grw [comm, fπ.op_mul (base.1.mul fq) _ z z, base.1.op_mul fq _ (t + w) z le_rfl, act_comp, act_comp, show (op Y s _ _ fun _ => q).act _ ≤ _ from fq.im_ball _ _,
      show (op Y s _ _ κ).act _ ≤ _ from base.2.2, act_sup, act_sub, fπ.image_sec fam (fun _ => oπ.mono (by sites)) z z, ← act_comp, ← fπ.op_mul .one t z z, mul_one,
      ← one_mul (fun _ => π), Form.one.op_mul fπ t t z, act_comp, act_comp, p.onto, ← im, ← fπ.act_R t t]
    have := p.on_Q; have := Y.on_frame (level s n t)
    rw [act_const oπ (by sites) (by sites) le_rfl, hπ, lat_smul_lat]) (p.R.countable.union (cV.union cP)) cS (by rw [eq]; sites)
    (On.mono ((form.acts _ _).on on) (by rw [eq]; sites)) (Class.HasMap.comp oR (On.inl p.on_φ)) (On.mono (fam.reads.on_sections cU fam.on) (by rw [eq]; sites))
  have jet (E) : (Y.gauss.jet _ E).comp p.φ = (Y.gauss.jet _ E).comp ((op Y s t z 1).comp p.φ) := by rw [← Lin.Map.comp_assoc, Y.gauss.jet_one (s.div_mono fun _ => this)]
  have null (A E) : (Y.gauss.jet _ E).image (sec Y s z A) ≤ (value Y A).pow _ := image_le_iff.2 (inf_le_of_right_le (iInf_le _ E))
  refine ⟨σ, W, cW, dW, oσ, int, fun {A} a E => ?_, fun {I c e θ} i lies near lt => ?_⟩
  · have k := span.mono (act_le_of_range le (ValuedField.sub (sec Y s _ A))).2
    simp only [Hom.map_sup, span_act, span_sub] at k
    have both := a.reads.sup fam.reads
    grw [jet, image_comp, ← image_comp σ, k, form.image_sec a (fun y => (on y).mono (by sites)) _ _, ← null]
    exact image_mono _ (sup_le (a.reads.sections_mono both fun _ => le_sup_left) (fam.reads.sections_mono both fun _ => le_sup_right))
  have pθ := near.depth.trans lt.le
  set J := Y.gauss.jet (level s n z) (level s n (t + w))
  have k := nearly_act (nearly_act (nearly_const near iπ oc (dP.mono_left le_sup_left) (lies_lat.2 (On.compl (Y.on_frame _) (by sites))) (Lies.compl lies dP.symm) (sup_le le_rfl i))
    (op Y s _ z κ)) J
  simp only [← act_comp _ (op Y s _ z κ), ← base.1.op_mul fc (t + w) (t + w) z le_rfl, form.act_R (t + w) z] at k
  have i₁ : J.act (im Y s (t + w) z (κ * fun _ => π * q)) ≤ ball 0 := (act_mono _ (form.im_ball _ _)).trans (s.jet_ball ..)
  have i₂ : ((Y.gauss.jet _ (level s n (t + w))).comp p.φ).act (σ.act I) ≤ ball 0 := by
    grw [i, R, lat_le_ball, int, act_comp, p.onto, lat_le_ball]; exact s.jet_ball ..
  have step := dep_step pθ (twist c (J.act (im Y s (t + w) z (κ * fun _ => π * q)))) i₂ (ValuedField.sub ((value Y B).pow _))
  grw [dep_twist near.depth i₁, form.dep_jet fam (sub_pos.2 lt) _ _, dep_le_gens pθ (twist_le_ball near.depth i₁), (k.trans_le (by
    grw [(act_le_of_range le I).1, act_sup, act_sub, null, jet]; simp only [act_comp]; rfl)).gens_le] at step
  have e₁ (y) : dep (θ - c) ((κ * fun _ : Y.Pt => π * q) y).lattice (ValuedField.sub (B y)) = rk p.Q * dep (θ - c) (κ y * q).lattice (ValuedField.sub (B y)) := by
    have l : Lies V (κ y * q).lattice := Lies.act (by simp) (((o y).mono sub).mul oq)
    have := (fam.mono sub).on y
    rw [comm, Pi.mul_apply, lattice_mul, Pi.mul_apply, act l (Bop.lattice_within _), dep_inf_pow p.on_Q]
  have e₂ : (π * q).rank = rk p.Q * q.rank := by
    have := excess_inf_pow₂ (on_range₂ oq) (Class.bot _) (On.compl p.on_Q (by sites))
    rw [rank_eq, lattice_mul, act (M := q.lattice) (Lies.act (by simp) oq) iq.within]; simpa [Bop.lattice] using! this
  have e₃ : (Scales.reader p fun _ => t + w).length θ B (σ.act I) = dep θ (((Y.gauss.jet _ (level s n (t + w))).comp p.φ).act (σ.act I)) (ValuedField.sub ((value Y B).pow _)) := by
    rw [← one_mul (dep ..), ← show (Nat.card Unit : ℝ) = 1 by simp, ← dep_right, Reader.length, wide, act_comp, act_ofMat, ← act_right, ← Lax.map_left, ← Lax.map_right]
    congr 2
    · ext x; exact ⟨fun ⟨_, m, e⟩ => e ▸ mem_right.2 fun _ => by simpa, fun m => ⟨_, mem_right.1 m (), by simp⟩⟩
    ext; simp [mem_pow, Unique.forall_iff]
  simp only [e₁, Weight.const_mul, e₂] at step
  have := near.nonneg; have := rk_nonneg p.Q; have := rk_nonneg (Y.frame (level s n (t + w)))
  grw [← show _ ≤ Y.gauss.mean fun y => dep (θ - c) (κ y * q).lattice _ from long _ (sub_pos.2 lt), rank] at step
  linarith

end SteinbergForms.Canonical.Folding.Generate
