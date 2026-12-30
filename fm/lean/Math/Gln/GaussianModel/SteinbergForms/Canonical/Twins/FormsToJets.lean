import Gln.GaussianModel.SteinbergForms.Canonical.Twins.GaussLengths
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Congruences
import Gln.GaussianModel.SteinbergForms.Canonical.Rigidity
import Gln.GaussianModel.SteinbergForms.Canonical.MapHypotheses

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {S U : Set Site} {θ η : ℝ} {u v w : Width}

section
variable {a t : K.Map ι Unit} {q : K.Map Unit Unit} {c : K.Map ι ι} (p : 0 ≤ θ) (ia : a.act (ball 0) ≤ ball 0) (iq : q.act (ball 0) ≤ ball 0)
  (it : t.act (ball 0) ≤ ball 0) (ic : c.act (ball 0) ≤ ball 0)

theorem dep_le_add (M N N' : K.Mod ι) : dep θ M N ≤ dep θ M N' + dep θ (M ⊓ (ball θ ⊔ N')) N := by
  rw [← dep_inf, ← dep_sup_ball]; exact dep_mono le_rfl inf_le_right

include p iq it ic

theorem dep_kernel (i : (a - q.comp (t.comp c)).act (ball 0) ≤ ball 0) (B) :
    dep θ (c.submodulePreimage (ball θ ⊔ sub B)) (a.submodulePreimage (ball θ)) ≤ θ * exc B t.ker + dep θ ((a - q.comp (t.comp c)).act (ball 0)) ⊥ := by
  refine (dep_le_add _ _ (c.submodulePreimage (ball θ ⊔ sub t.ker))).trans (add_le_add ?_ ?_)
  · grw [← dep_inf_ball, ← dep_act ic inf_le_right, act_le_iff.2 inf_le_left, dep_sub_le p _ _ B, dep_of_le inf_le_left, zero_add]
  · have l : ball θ ⊔ c.submodulePreimage (ball θ ⊔ sub t.ker) ≤ (q.comp (t.comp c)).submodulePreimage (ball θ) := by
      grw [← act_le_iff, act_comp, act_comp, act_sup, act_le_iff.2 (le_refl (c.submodulePreimage _)), act_ball_le ic, sup_left_idem, act_sup, act_ball_le it]
      rw [act_sub, Lin.Map.image_preimage]; simpa using act_ball_le iq θ
    grw [inf_le_right, l, dep_le_add _ _ ((a - q.comp (t.comp c)).submodulePreimage (ball θ)), dep_of_le (N := a.submodulePreimage _), dep_act i le_rfl, ← dep_top]
    · simpa [-dep_top] using dep_mono le_top le_rfl
    · rw [sup_eq_right.2 (act_le_iff.1 (act_ball_le i θ))]
      exact fun x ⟨⟨u, v⟩, _⟩ => mem_right_sup ((mem_preact _).2 (by simpa using add_mem ((mem_preact _).1 u) ((mem_preact _).1 v)))

theorem dep_values (i : (a - q.comp (t.comp c)).act (ball 0) ≤ ball 0) (H I : K.Mod Unit) :
    dep θ (c.act (ball 0 ⊓ a.submodulePreimage (ball θ ⊔ H))) (t.submodulePreimage (ball θ ⊔ I)) ≤
      dep θ H (q.act (ball 0 ⊓ I)) + dep θ ((a - q.comp (t.comp c)).act (ball 0)) ⊥ + (θ - dep θ (q.act (ball 0)) ⊥) := by
  have u := (act_mono c (inf_le_left (b := a.submodulePreimage (ball θ ⊔ H)))).trans ic
  have sup {A : K.Mod Unit} (l : A ≤ ball 0) (B N) : dep θ (A ⊔ B) N ≤ dep θ A N + dep θ B N := by
    rw [dep, sup_inf_assoc_of_le _ l, dep_eq l]; exact len_sup_le _ _ _
  grw [← dep_act it u, dep_triangle p _ (q.submodulePreimage (ball θ ⊔ q.act (ball 0 ⊓ I))), ← dep_act iq ((act_mono t u).trans it)]
  gcongr ?_ + ?_
  · have := act_sub_le a (a - q.comp (t.comp c)) (ball 0 ⊓ a.submodulePreimage (ball θ ⊔ H))
    rw [sub_sub_cancel, act_comp, act_comp] at this
    grw [this, act_le_iff.2 (inf_le_right (b := a.submodulePreimage _)), inf_le_left (b := a.submodulePreimage _), sup_comm, sup i, dep_ball_sup p, add_comm]; gcongr; simp
  · have := dep_inf (θ := θ) ⊤ (q.submodulePreimage (ball θ)) ⊥
    have k := dep_ball (K := K) (ι := Unit) p ⊥
    rw [inf_eq_right.2 (by simp), dep_sup_ball, top_inf_eq, dep_ball_sup p] at this
    grw [sup_comm, Cover.Rational.preact_sup_act, sup inf_le_left, dep_of_le (inf_le_of_left_le (inf_le_of_right_le le_sup_right)), dep_act iq le_rfl,
      ← bot_le (a := I)]
    simp [excess_of_ge₂] at *; linarith
end

structure Scales where
  scale : Fin 2 → ℝ
  swap : Equiv.Perm (Fin 2)
  pos (k) : 0 < scale k

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {E : Filling.Divisor n} {f : Y.Pt → Bop K}
set_option linter.unusedSectionVars false

namespace Scales
variable (σ)

variable (Y) in
abbrev chart : Chart n := ⟨K, Y, σ.scale, σ.swap, σ.pos⟩
def div (w : Width) := Filling.Divisor.std n fun k => σ.scale k * w (σ.swap k)
theorem chart_div : (σ.chart Y).div = σ.div := rfl

theorem div_mono (l : v ≤ w) : (σ.div v : Filling.Divisor n) ≤ σ.div w := std_mono fun k => mul_le_mul_of_nonneg_left (l _) (σ.pos k).le
theorem div_sub (e : u + v = w) : (σ.div w - σ.div u : Filling.Divisor n) = σ.div v := by simp only [div, ← map_sub, ← e]; congr 1; ext; simp [mul_add]

variable (Y) in
def unit := rk (Y.frame (σ.div 1))

theorem rk_eq (p : 0 ≤ w) : rk (Y.frame (σ.div w)) = Y.unit * (∏ k, σ.scale k) ^ (n - 1) * (∏ k, w k) ^ (n - 1) := by
  rw [Y.rk_frame, mul_assoc, ← mul_pow, ← σ.swap.prod_comp Finset.univ w (by simp), ← Finset.prod_mul_distrib]
  simp [Filling.Divisor.volume, div, mul_nonneg (σ.pos _).le (p _)]

variable (Y) in
theorem unit_pos : 0 < σ.unit Y := by rw [unit, σ.rk_eq zero_le_one]; have := Y.unit_pos; have := σ.pos 0; have := σ.pos 1; simp; positivity

theorem rk_frame (X : Target Y) (p : w.Pos) : rk (Y.frame (σ.div w)) = σ.unit Y * X.G.vol w := by
  rw [unit, σ.rk_eq zero_le_one, σ.rk_eq (p · |>.le), show n - 1 = X.G.m by have := X.dim; omega]; simp [DimGroup.vol, mul_pow]

theorem jet_le (v E) : (Y.gauss.jet (σ.div v) E).act (ball 0) ≤ lat (Y.gauss.jets E) := by
  unfold div; generalize (fun k => σ.scale k * _) = v
  have l := le_sup_left (a := v) (b := Filling.Divisor.deg E)
  grw [← Y.gauss.jet_one (std_mono l), act_comp, act_one_le l, ← Y.gauss_lattice, Y.gauss.onto (by simp)]; simp

theorem jet_ball (v E) : (Y.gauss.jet (σ.div v) E).act (ball 0) ≤ ball 0 := (σ.jet_le v E).trans (lat_le_ball _)

theorem dep_jet (l : v ≤ w) {M} (i : M ≤ (lat (Y.frame (σ.div v))).right ι) : dep θ M ⊥ ≤ dep θ (((Y.gauss.jet _ (σ.div w)).right ι).act M) ⊥ := by
  have j : M ≤ ball 0 := by grw [i, lat_le_ball, ball_right]
  have k := congr(twist θ $(Y.gauss.into (D := σ.div v) (E := σ.div w) fun k => by simpa [div] using mul_le_mul_of_nonneg_left (l _) (σ.pos k).le))
  simp only [Y.gauss_lattice, twist_lat, Hom.map_inf, twist_sub, ← preact_twist, twist_ball, show Y.gauss.height (σ.div v) = 0 from height_std .., neg_zero,
    add_zero] at k
  rw [dep_act (by grw [← ball_right, act_right, jet_ball, ball_right]) j, dep_eq j, dep_eq j, sup_bot_eq, sup_bot_eq, ← len_inf M (ball θ ⊔ _),
    sup_eq_right.2 (by grw [← act_le_iff, ← ball_right, act_right, act_ball_le (σ.jet_ball ..), ball_right]), ← len_inf M (ball θ)]
  refine len_mono_right _ (le_inf inf_le_left fun x ⟨a, b⟩ => ?_) (.inf .rfl ⟨θ, ?_⟩)
  · rw [← ball_right] at b ⊢
    exact mem_right.2 fun s => (k.le ⟨(mem_right.1 (i a) s).1, (mem_preact _).2 (by simpa using mem_right.1 ((mem_preact _).1 b) s)⟩).2
  · grw [j, twist_ball, add_zero, ← act_le_iff, ← ball_right, act_right, act_ball_le (σ.jet_ball ..), ball_right]

variable {σ}

abbrev reader (p : X.Pack v (σ.div v)) (w : Width) : Reader X := ⟨p, σ.div w, (act_mono _ (lat_le_ball _)).trans (σ.jet_ball ..)⟩

theorem unit_eq (p : X.Pack v (σ.div v)) : p.R.unit = rk p.Q * σ.unit Y := by
  have z : v.Pos := p.width_eq ▸ p.R.width_pos
  have := p.on_Q; have := p.disjoint; have := Y.on_frame (σ.div v)
  have a := congr(rk (span $p.onto))
  rw [span_act, span_ball, span_lat, rk_inf_pow (by sites), Lin.Map.rk_image, ← p.compl.sup_eq_top, excess_sup_self₆, excess_eq_rank_sub_rank_inf₂, p.compl.inf_eq_bot, rk_bot, p.R.rk_space,
    p.width_eq, σ.rk_frame X z] at a
  exact mul_right_cancel₀ (X.G.vol_pos z).ne' (by linarith)

theorem size_eq (p : X.Pack v (σ.div v)) (z : w.Pos) : (reader p w).size = p.R.unit * X.G.vol w := by
  rw [Reader.size, unit_eq, mul_assoc, ← σ.rk_frame X z]

end Scales

theorem acts (h : (σ.chart Y).IsForm v f) (e : u + v = w) : Y.Acts (σ.div u) (σ.div w) f := ⟨(σ.div_sub (n := n) e).symm ▸ h.1.mem, h.2⟩

theorem act_le (h : (σ.chart Y).IsForm v f) (e : u + v = w) : (Y.act (σ.div u) (σ.div w) f).act (ball 0) ≤ lat (Y.frame _) :=
  le_inf ((acts h e).act_le_sub _) (Y.act_le (by rw [σ.div_sub e]; exact h.1) h.2)

section
variable {a : Matrix κ ι (Y.Pt → Bop K)} (h : ∀ k i, (σ.chart Y).IsForm v (a k i)) (e : u + v = w)
include h

theorem valued : Valued Y (fun y => toMap (a.map (· y))) (toMap (a.map Y.gauss.value)) := .toMap a fun k i => ⟨_, (h k i).1, height_std .., (h k i).2⟩

include e

theorem matrix_le : (Lin.Map.matrix fun k i => Y.act (σ.div u) (σ.div w) (a k i)).act (ball 0) ≤ (lat (Y.frame _)).right κ := by
  rw [← ball_right, act_le_iff]
  refine fun x m => (mem_preact _).2 (mem_right.2 fun k => ?_)
  convert sum_mem (t := .univ) fun i _ => act_le (h k i) e ((mem_act _).2 ⟨_, mem_right.1 m i, rfl⟩); simp

theorem jet_matrix (E M) : ((Y.gauss.jet _ E).right κ).act ((Lin.Map.matrix fun k i => Y.act (σ.div u) (σ.div w) (a k i)).act M) =
    ((toMap (a.map Y.gauss.value)).left _).act (((Y.gauss.jet _ E).right ι).act M) := by
  rw [← act_comp, ← act_comp]; congr 1; ext x ⟨k, j⟩
  have q i := congr($(Y.gauss.jet_act E (acts (h k i) e).1 (h k i).2) fun j => x (i, j))
  simp only [Lin.Map.comp_apply] at q
  simp [← Finset.sum_fn, q, diag_apply, Bop.toMap_apply]
end

theorem _root_.SteinbergForms.Canonical.Valued.graph {f φ} (h : Valued Y f (φ : K.Map ι κ)) : Reads Y (fun y => (f y).graph) φ.graph := by
  obtain ⟨-, g, a, b⟩ := (Valued.ofMat (1 : Mat ι ι)).pair h
  replace a y : HodgeMetricFramesVote.ev (g.map Subtype.val) y = _ := (HodgeMetricFramesVote.toMap_eq ..).symm.trans (a y)
  replace b : Cover.Lengths.gaussValueMap Y (g.map Subtype.val) = _ := (HodgeMetricFramesVote.toMap_eq ..).symm.trans b
  have e (f : K.Map ι κ) : ((Lin.Map.ofMat (1 : Mat ι ι)).pair f).range = f.graph := by
    ext x; rw [Lin.Map.mem_graph, Lin.Map.mem_image]; exact ⟨by rintro ⟨v, -, rfl⟩; simp, fun e => ⟨(x <| .inl ·), mem_top, by ext (_ | _) <;> simp [e]⟩⟩
  simpa only [a, b, e] using Reads.top.image (Y := Y) (g := g.map Subtype.val) fun k i => (g k i).2

theorem exists_packed {D} (p : X.Pack v D) {M} (i : M ≤ (lat (Y.frame D)).right ι) (o : Lies (Y.sites ∪ U) M) (d : Disjoint U p.sites) :
    ∃ N ≤ ball 0, Lies (p.R.sites ∪ U) N ∧ ∀ E, (wide ι ((Y.gauss.jet D E).comp p.φ)).act N = lat p.Q • ((Y.gauss.jet D E).right ι).act M := by
  have := p.on_Q; have := p.disjoint; have := p.sites_eq.ge; have := Y.on_frame D
  refine ⟨ball 0 ⊓ (wide ι p.φ).submodulePreimage (lat p.Q • M), inf_le_left, Class.inf _ (by simp) (Lies.lies_submodulePreimage (by sites) (On.inl (on_wide p.on_φ))), fun E => ?_⟩
  have : On Y.sites ((Y.gauss.jet D E).right ι).graph := Class.HasMap.right (P := On _) (Y.gauss.on_jet D E)
  rw [show wide ι ((Y.gauss.jet D E).comp p.φ) = ((Y.gauss.jet D E).right ι).comp (wide ι p.φ) by ext; simp [wide], act_comp, act_inf_preact, inf_eq_right.2,
    SteinbergRankThree.act_smul (lies_lat.2 p.on_Q) (by sites) (by sites)]
  rw [wide_ball, p.onto, ← lat_smul_lat, ← smul_right_eq]; exact smul_le_right i

structure Row (σ : Scales) (U : Set Site) (θ e l : ℝ) (u v w : Width) (a : Matrix Unit ι (Y.Pt → Bop K)) (c : Matrix ι ι (Y.Pt → Bop K))
    (B : Y.Pt → K.Sub ι) : Prop where
  countable : U.Countable
  fam : Fam Y U B
  form (k i) : (σ.chart Y).IsForm w (a k i)
  narrow (k i) : (σ.chart Y).IsForm v (c k i)
  on_a (k i y) : (a k i y).On U
  on_c (k i y) : (c k i y).On U
  spans : l ≤ len ((Lin.Map.matrix fun k i => Y.act (σ.div u) (σ.div (w + u)) (a k i)).act (ball 0)) (ball θ)
  kernel : (Y.gauss.mean fun y => dep θ ((toMap (c.map (· y))).submodulePreimage (ball θ ⊔ sub (B y))) ((toMap (a.map (· y))).submodulePreimage (ball θ))) ≤ e

theorem on_matrix {a : Matrix κ ι (Y.Pt → Bop K)} (h : ∀ k i, (σ.chart Y).IsForm v (a k i)) (e : u + v = w) (o : ∀ k i y, (a k i y).On U) :
    (On (Y.sites ∪ U)).HasMap (Lin.Map.matrix fun k i => Y.act (σ.div u) (σ.div w) (a k i)) := .matrix fun k i => (acts (h k i) e).on (o k i)

theorem Row.exists_module {e l a c B z z'} (h : Row (Y := Y) (ι := ι) σ U θ e l u v w a c B) (p : X.Pack z (σ.div z)) (d : Disjoint U p.sites) (pos : 0 < θ)
    (le : u + v ≤ z) (le' : w + u ≤ z') (E) {I : K.Mod Unit} (o : Lies (Y.sites ∪ U) I) : ∃ M ≤ ball 0, Lies (p.R.sites ∪ U) M ∧
      (wide ι ((Y.gauss.jet _ E).comp p.φ)).act M ≤ ((toMap (c.map Y.gauss.value)).act (ball 0 ⊓ (toMap (a.map Y.gauss.value)).submodulePreimage (ball θ ⊔ I))).left _ ∧
      rk p.Q * (l - dep θ (lat (Y.frame (σ.div (w + u)))) ((Y.gauss.jet _ E).submodulePreimage ((ball θ ⊔ I).pow _)) - rk (Y.frame (σ.div z')) * e) ≤
        (Scales.reader p z').length θ B M := by
  have ia := matrix_le h.form (add_comm u w); have ja := jet_matrix h.form (add_comm u w); have oa := on_matrix h.form (add_comm u w) h.on_a
  have ic := matrix_le (u := u) h.narrow rfl; have jc := jet_matrix (u := u) h.narrow rfl; have oc := on_matrix (u := u) h.narrow rfl h.on_c
  have spans := h.spans
  generalize Lin.Map.matrix (fun k i => Y.act _ _ (a k i)) = A at ia ja oa spans
  generalize Lin.Map.matrix (fun k i => Y.act _ _ (c k i)) = C at ic jc oc
  have oj {ι : Type} [Finite ι] D E : (On (Y.sites ∪ U)).HasMap ((Y.gauss.jet D E).right ι) := .right (On.inl (Y.gauss.on_jet D E))
  set N := (Y.gauss.jet (σ.div (w + u)) E).submodulePreimage ((ball θ ⊔ I).pow _)
  have deep : ball θ ≤ N := act_le_iff.1 <| by grw [act_ball_le (σ.jet_ball ..), pow_sup, ball_pow, ← le_sup_left]
  set M := ball 0 ⊓ A.submodulePreimage (N.right Unit)
  have i : M ≤ ball 0 := inf_le_left
  have oM : Lies (Y.sites ∪ U) M := Class.inf _ (by simp) (Lies.lies_submodulePreimage (Class.right _ (Lies.lies_submodulePreimage (by sites) (On.inl (Y.gauss.on_jet ..)))) oa)
  have one := Frames.Acts.one (Y := Y.toFrames) (σ.div_mono le)
  obtain ⟨P, j, oP, eq⟩ := exists_packed p (M := ((Y.act _ _ 1).right ι).act (C.act M))
    (by grw [i, ic, act_right, lat_le_ball]; exact right_mono (act_one_le fun k => mul_le_mul_of_nonneg_left (le _) (σ.pos k).le))
    (Lies.act (Lies.act oM oc) (.right (one.on fun _ => .one))) d
  replace eq E := (eq E).trans <| congrArg _ <| .trans (by rw [← act_comp, ← Y.gauss.jet_one (σ.div_mono le) E]; congr 1; ext; simp) (jc E M)
  have jM E : ((Y.gauss.jet _ E).right ι).act M ≤ (lat (Y.gauss.jets E)).right ι := by grw [i, ← ball_right, act_right, σ.jet_le]
  have bM E : ((Y.gauss.jet _ E).right ι).act M ≤ ball 0 := by grw [jM, lat_le_ball, ball_right]
  have oC E := jc E M ▸ Lies.act (Lies.act oM oc) (oj _ E)
  have dj : Disjoint p.sites (Y.sites ∪ U) := p.disjoint.symm.union_right d.symm
  refine ⟨P, j, oP, ?_, ?_⟩
  · grw [eq, smul_le_self (lat_le_ball _) (Lies.apart (lies_lat.2 p.on_Q) (oC E) dj), ← ValuedField.act_left, left_inf, ball_left, ← preact_left]
    refine act_mono _ (le_inf (bM E) ?_)
    grw [← act_le_iff, ← ja, act_le_iff.2 (show M ≤ A.submodulePreimage _ from inf_le_right), act_right, act_le_iff.2 (le_refl N)]; intro x; simp [Unique.forall_iff]
  have va := valued h.form; have vc := valued h.narrow
  have int {κ} [Fintype κ] {f φ} (h : Valued Y f (φ : K.Map ι κ)) : (φ.left (Fin (Y.dim (σ.div z')))).act (ball 0) ≤ ball 0 := by
    have := act_le_iff.2 ((Sees.ball.sees_preact h).len_eq pos 0).1
    grw [← ball_left, ValuedField.act_left, show φ.act (ball 0) ≤ ball 0 by simpa [← act_twist] using (twist (-θ)).mono this, ball_left]
  have := h.fam.reads.on h.countable h.fam.on
  have x := (((Weighs.ball θ).sup (((Weighs.ball θ).sup h.fam.reads.weighs).weighs_preact vc.graph))).dep_le ((Weighs.ball θ).weighs_preact va.graph) pos (σ.div z')
    (inf_le_of_left_le ((jM _).trans (right_mono (lat_le_sub _)))) inf_le_right
  have y := σ.dep_jet (θ := θ) le' ((act_mono A i).trans ia)
  grw [ja, dep_act (int va) (bM _), sup_bot_eq, ← ball_left, preact_left,
    dep_le_add (Lin.Map.act (.right _ _) M) _ (((toMap (c.map Y.gauss.value)).submodulePreimage (ball θ ⊔ sub (value Y B))).left _)] at y
  have k := dep_le_add (θ := θ) (A.act (ball 0)) ⊥ (N.right Unit)
  rw [sup_eq_right.2 (by grw [← deep, ball_right]), ← act_inf_preact, dep_eq (by grw [ia, lat_le_ball, ball_right]), sup_bot_eq] at k
  have m := dep_mono (θ := θ) ia (le_refl (N.right Unit))
  simp only [dep_ball_sup pos.le, left_sup, ball_left, dep_right, Nat.card_unique, Nat.cast_one] at x m
  rw [Reader.length, Reader.ρ, eq, lat_smul (Lies.apart (lies_sub.2 p.on_Q) (oC _) dj),
    dep_inf_pow p.on_Q (Lies.compl (oC _) dj) (Lies.compl (Class.left _ (lies_sub.2 this)) dj), dep_act (int vc) (bM _), ← ball_left θ, ← left_sup, preact_left]
  exact mul_le_mul_of_nonneg_left (by linear_combination spans + k + m + y + x + mul_le_mul_of_nonneg_left h.kernel (rk_nonneg (Y.frame (σ.div z')))) (rk_nonneg _)

end SteinbergForms.Canonical.PairedFactors
