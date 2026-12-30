import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.TermRepresentatives

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Cover.Frac
open ValuedField hiding Lies Basis
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations renaming diag → copies

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {v : Y.Vertex}
  {m u : Frac Y 𝒰} {r r' : ℕ → Y.Pt → Bop K} {V : ℕ → Y.ring} {J : Type} [Fintype J] {s t z w ε : ℝ} {Q : Set (Frac Y 𝒰)} {β : Frac Y 𝒰 × Frac Y 𝒰}

theorem act_act {a b} (h : Y.Acts (wt n s) (wt n t) a) (k : Y.Acts (wt n z) (wt n s) b) (M) :
    (op Y s t a).act ((op Y z s b).act M) = (op Y z t (a * b)).act M := by rw [op, op, op, h.act_mul k, act_comp]

theorem copies_act {c : Bop K} {a} (o : c.On Y.sitesᶜ) (h : Y.Acts (wt n s) (wt n t) a) (M) :
    (copies _ (Bop.val c)).act ((op Y s t a).act M) = (op Y s t ((fun _ => c) * a)).act M := by
  rw [← act_act (.const o) h, op, op, Y.act_const _ o, act_comp, Y.act_self (h.act_le_sub M)]

theorem relation {a} {G b : Option J → Y.Pt → Bop K} (hG : ∀ j, Y.Acts (wt n w) (wt n t) (G j)) (ha : Y.Acts (wt n s) (wt n w) a)
    (hb : ∀ j, Y.Acts (wt n z) (wt n s) (b j)) (c : ∀ j, Commute a (b j)) (h : ∀ j, Y.Acts (wt n w) (wt n t) (G j * b j)) (l : z ≤ s) :
    letI M (j) := (op Y w t (G j)).act ((op Y s w a).act (im Y z s (b j)))
    M none ≤ Finset.univ.sup (M <| some ·) ⊔ sub (op Y w t (∑ j, G j * b j)).range := by
  have k (j) := (hG j).mul (ha.mul (hb j))
  have e := Frames.Acts.act_sum (s := .univ) fun j _ => k j
  conv_lhs at e => simp only [(c _).eq, ← mul_assoc, ← Finset.sum_mul]
  rw [(Frames.Acts.sum fun j _ => h j).act_mul (mul_one a ▸ ha.mul (.one (wt_mono l))), Fintype.sum_option (M := K.Map _ _), ← sub_eq_iff_eq_add] at e
  simp only [im, act_act ha (hb _), act_act (hG _) (ha.mul (hb _))]
  grw [op, ← e, act_sub_le, sup_comm]
  refine sup_le_sup (Finset.sum_induction _ (Lin.Map.act · (Λ Y z) ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp)
    fun j m => Finset.le_sup_of_le m le_rfl) (span_le_iff.1 ?_)
  rw [act_comp, span_act]; exact Lin.Map.image_mono _ le_top

theorem relations {I : Type} [Fintype I] {a c} {η δ : ℝ} {x : I → _} {G : Option J → _} {b : I → Option J → _} {q : J → ℝ} (fc : Fits Y η c) (hx : ∀ e, Fits Y δ (x e))
    (gen : Λ Y (s - η) ≤ Finset.univ.sup fun e => im Y (s - η - δ) _ (x e)) (hG : ∀ j, Y.Acts (wt n w) (wt n t) (G j)) (ha : Y.Acts (wt n s) (wt n w) a)
    (hb : ∀ e j, Y.Acts (wt n (s - η - δ)) (wt n s) (b e j)) (neg : ∀ e, b e none = -(c * x e)) (comm : ∀ e j, Commute a (b e j))
    (h : ∀ e j, Y.Acts (wt n w) (wt n t) (G j * b e j)) (low : ∀ e j, Y.gauss.Vanishes (wt n δ + wt n ε) (q j - ε) (b e (some j))) :
    twist ε ((op Y w t (G none)).act ((op Y s w a).act (im Y (s - η) s c))) ≤ (Finset.univ.sup fun j => twist (q j) ((op Y w t (G (some j))).act (im Y s w a))) ⊔
      sub (Finset.univ.sup fun e => (op Y w t (∑ j, G j * b e j)).range) := by
  rw [twist_le_iff, act_le_iff, act_le_iff, im, act_le_iff]
  refine gen.trans (Finset.sup_le fun e m => ?_)
  rw [← act_le_iff, ← act_le_iff, ← act_le_iff, ← twist_le_iff, fc.act_im (hx e) _ _ _,
    show im Y (s - η - δ) s (c * x e) = im Y (s - η - δ) s (b e none) by rw [neg, im, im, op, ((fc.mul (hx e)).acts _ _).act_neg, act_neg]]
  refine (twist_le_twist le_rfl (relation hG ha (hb e) (comm e) (h e) (by linarith [fc.1, (hx e).1]))).trans ?_
  rw [Hom.map_sup, twist_sub, Hom.map_finsetSup]
  refine sup_le_sup (Finset.sup_mono_fun fun j _ => ?_) (sub.mono (Finset.le_sup_of_le m le_rfl))
  have l := Y.gauss.act_le ((low e j).change (s := q j - ε) (hb e j).mem (by simp)) (hb e j).off
  rw [Y.gauss_lattice, Y.gauss_lattice] at l
  exact (twist_le_twist le_rfl (act_mono _ (act_mono _ l))).trans (by simp [im])

variable (v Q) in
structure Term (β : Frac Y 𝒰 × Frac Y 𝒰) (r : ℕ → Y.Pt → Bop K) (V : ℕ → Y.ring) : Prop where
  mem : β.1 ∈ Q
  lies : Lies Y.sitesᶜ β.1
  rep : Rep v β.1 r
  basis : Basis β.2 V

namespace Kernels

variable (v Q) in
def Rows (𝒦 : Kernels Y) : Prop := ∀ ⦃J : Type⦄ [Fintype J] {x : J → Frac Y 𝒰} {r : J → _} (a : J → ℕ → Y.ring) {s t ε : ℝ}, 0 < s → s < t → 0 < ε →
  (∀ j, x j ∈ Q ∧ Lies Y.sitesᶜ (x j) ∧ Rep v (x j) (r j)) → ∑ j, x j * of 𝒰 (a j) = 0 → ∀ᶠ i in 𝒰, (∀ j, Y.Acts (wt n s) (wt n t) (a j i).1) →
    ∀ᶠ ψ in 𝒦.thin, (v.mean fun y => 𝒦.rank ψ y s t (∑ j, (fun _ => r j i y) * (a j i).1)) ≤ ε * 𝒦.ν ψ

namespace Stage

variable {𝒦 : Kernels Y} (σ : 𝒦.Stage 𝒰 t)

def lattice (V : ℕ → Y.ring) : σ.Fam := fun p _ => (op Y (3 / 4 * t) t (V (σ.i p)).1).act (im Y (σ.s p) _ (σ.a p))

theorem acts (h : Basis u V) : ∀ᶠ p in σ.l, Y.Acts (wt n (3 / 4 * t)) (wt n t) (V (σ.i p)).1 := σ.indices fun _ _ => h.acts _ _ (by linarith [σ.pos])

theorem bounded (h : Basis u V) : Bounded (σ.lattice V) := (σ.acts h).mono fun p a _ =>
  (act_mono _ ((σ.fits p).im_le _ _)).trans_within (by simpa only [Y.gauss_lattice] using Y.gauss.act_within a)

theorem lies {U : Set Site} (h : Basis u V) (c : U.Countable) (d : Disjoint Y.sites U) (o : Lies Uᶜ V) : ∀ᶠ p in σ.l, ∀ y, ValuedField.Lies Uᶜ (σ.lattice V p y) := by
  filter_upwards [σ.acts h, σ.off c] with p acts off y
  exact ValuedField.Lies.act ((σ.fits p).lies off d.subset_compl_right _ _) (On.mono (acts.on (on_of_lies (o.apply _))) (Set.union_subset d.subset_compl_right le_rfl))

variable {σ} {X A : σ.Fam}

theorem _root_.SteinbergForms.Tame.Rep.le (h : Rep v u r) (k : Rep v m r') (b : Bounded X) (e : u = m := by rfl) : IsNearlyContainedFamily v 0 (sm r X) (sm r' X) :=
  .congr b h.1 k.1 fun _ => rank_le v (by rw [← h.eq, ← k.eq, e])

omit [Unbounded (𝒰 : Filter ℕ)] in
@[simp] theorem one_familySmul : sm 1 X = X := by ext : 2; simp

theorem IsNearlyContainedFamily.cancel [v.Good] (h : IsNearlyContainedFamily v ε (sm r X) (sm r A)) (k : Rep v u r) (unit : IsUnit u) (o : Lies Y.sitesᶜ u) (x : Bounded X) (a : Bounded A) :
    IsNearlyContainedFamily v ε X A := by
  obtain ⟨r', i⟩ := exists_rep v (lies_inv o)
  replace h := h.sm i.1
  rw [familySmul_familySmul, familySmul_familySmul] at h
  simpa using (Rep.one.le (i.mul k) x (inv_mul unit).symm).left (h.right ((i.mul k).le .one a (inv_mul unit)))

theorem Absorbs.le (h : σ.Absorbs v) (b : Basis u V) {k : ℕ → _} (unit : ∀ η > 0, ∀ᶠ i in 𝒰, NearUnit Y η η (k i) ∧ Off Y.sites (k i)) :
    IsNearlyContainedFamily v 0 (σ.lattice V) fun p _ => (op Y (3 / 4 * t) t (V (σ.i p)).1).act (im Y (σ.s p - σ.η p) _ (σ.a p * k (σ.i p))) := by
  choose! L l using fun i (a : Y.Acts (wt n (3 / 4 * t)) (wt n t) (V i).1) => Y.gauss.act_within a
  refine .of_gap (σ.bounded b) fun ε e S => ?_
  filter_upwards [h k (S + L) ε e, σ.indices unit, σ.acts b] with p h u a
  refine (v.mean.mono fun y => gap_act _ ?_).trans ((h u.1 u.2).trans (by simp))
  rw [deep, act_sup, act_twist, act_sub, Pi.add_apply, ← twist_twist]
  exact sup_le_sup (by simpa [Y.gauss_lattice, -twist_twist] using l _ a) (sub.mono (𝒦.stable _ _ (by linarith [σ.pos]) (by linarith [σ.pos]) a))

theorem span (rows : 𝒦.Rows v Q) (absorbs : σ.Absorbs v) (pos : 0 ≤ s) (small : n * s ≤ t / 8) {θ : J → _} {R U : J → _} {q} (h : Term v Q β r V)
    (k : ∀ j, Term v Q (θ j) (R j) (U j)) (comb : Comb s θ q (β.1 * β.2)) :
    IsNearlyContainedFamily v 0 (sm r (σ.lattice V)) (Finset.univ.sup fun j => tw (q j) (sm (R j) (σ.lattice (U j)))) := by
  obtain ⟨z, c, f, hz, gen, eq, good⟩ := comb.exists_forms pos h.basis (k · |>.basis) (lies_prod.2 ⟨h.lies, lies_pi.2 (k · |>.lies)⟩)
  refine ((absorbs.le h.basis fun η p => (good η p).mono fun _ => And.left).sm h.rep.1).left fun ε pε S => ?_
  have pt := σ.pos
  have : s ≤ n * s := le_mul_of_one_le_left pos (Nat.one_le_cast.2 (NeZero.pos n))
  let R' : Option J → _ := Option.elim' r R
  let U' : Option J → _ := Option.elim' V U
  let b (e) : Option J → ℕ → Y.ring := Option.elim' (-(c * fun _ => z e)) (f e)
  have term : ∀ j, Term v Q (Option.elim' β θ j) (R' j) (U' j) := Option.forall.2 ⟨h, k⟩
  obtain ⟨δ, pδ, tiny⟩ := exists_pos_mul_lt pε (n * n)
  have acts (η) (p : η > 0) : ∀ᶠ i in 𝒰, ∀ e j x y, s + η = y - x → Y.Acts (wt n x) (wt n y) (b e j i).1 := (good η p).mono fun i g e => Option.forall.2
    ⟨fun x y _ => ((Fits.mul ⟨p.le, g.1.1.1, g.1.2⟩ (hz e)).acts x y).neg, fun j x y l => .of_mem (g.2 e j).1.mem (g.2 e j).2 (by rw [← _root_.map_add, l, map_sub])⟩
  have prod : ∀ᶠ i in 𝒰, ∀ e j, Y.Acts (wt n (3 / 4 * t)) (wt n t) (U' j i * b e j i).1 := by
    filter_upwards [acts (t / 16) (by linarith), eventually_all.2 fun j => (term j).basis.acts (13 / 16 * t + s) t] with i a u e j using (u j).mul (a e j _ _ (by ring))
  have values := eventually_all.2 fun e => rows (fun j => U' j * b e j) (s := 3 / 4 * t) (t := t) (by linarith) (by linarith) pδ
    (fun j => ⟨(term j).mem, (term j).lies, (term j).rep⟩) (by simp only [Fintype.sum_option, Option.elim', U', b, mul_neg, map_neg, eq, neg_add_cancel])
  obtain ⟨W, cW, on⟩ := Laurent.exists_lies b
  filter_upwards [σ.thin (P := fun _ i _ _ ψ => ∀ e, (v.mean fun y => 𝒦.rank ψ y (3 / 4 * t) t (∑ j, (fun _ => R' j i y) * (U' j i * b e j i).1)) ≤ δ * 𝒦.ν ψ)
      fun _ _ => (values.and prod).mono fun i h _ _ => eventually_all.2 fun e => h.1 e (h.2 e), σ.indices acts, σ.indices good, σ.indices fun _ _ => prod.and (good ε pε),
    σ.off cW, σ.cells 𝒦.pos, eventually_all.2 (σ.acts <| term · |>.basis)] with p values acts g ⟨prod, g'⟩ off pν hU
  refine ⟨fun y => Finset.univ.sup fun e => (op Y (3 / 4 * t) t (∑ j, (fun _ => R' j (σ.i p) y) * (U' j (σ.i p) * b e j (σ.i p)).1)).range, ?_, fun y => ?_⟩
  · refine (v.mean.mono fun y => Twigs.excess_finsetSup_le₂ ..).trans ?_
    rw [Weight.map_sum]
    exact (Finset.sum_le_sum fun e _ => values e).trans (by simpa [← mul_assoc, pν] using tiny.le)
  have le := σ.le p
  have pη := σ.η_pos p
  have fc : Fits Y (σ.η p) (c (σ.i p)).1 := ⟨pη.le, g.1.1.1, g.1.2⟩
  have const (j) := Frames.Acts.const (Y := Y.toFrames) (D := wt n t) ((term j).rep.off (σ.i p) y)
  have rel := relations (b := fun e j => (b e j (σ.i p)).1) fc hz (gen (σ.s p - σ.η p) (by linarith)) (fun j => (const j).mul (hU j)) ((σ.fits p).acts (σ.s p) (3 / 4 * t))
    (acts · · _ _ (by ring)) (fun _ => rfl) (fun e j => off.commute (on_of_lies (((on.apply e).apply j).apply _)))
    (fun e j => by rw [mul_assoc]; exact (const j).mul (prod e j)) (g'.2 · · |>.1)
  rw [(σ.fits p).act_im fc _ (σ.s p) _] at rel
  simp only [← copies_act ((term _).rep.off _ y) (hU _)] at rel
  rw [Finset.sup_apply, Finset.sup_apply]
  exact rel.trans (sup_le_sup le_sup_left (by simp only [mul_assoc, Subring.coe_mul, le_rfl]))

theorem scalar [v.Good] {x : Frac Y 𝒰} (b : Basis x V) (om : Lies Y.sitesᶜ m) (ou : Lies Y.sitesᶜ u) (d : m ⫫ (u, V)) (h : ∀ t < s, count (fun _ => v) (fun _ => t) m ≤ 0)
    (hr : Rep v (m * u) r) (hr' : Rep v u r') : IsNearlyContainedFamily v 0 (sm r (σ.lattice V)) (tw s (sm r' (σ.lattice V))) := .of_forall fun ε e => by
  obtain ⟨W, cW, o, on⟩ := d.exists_countable
  rw [lies_prod] at on
  obtain ⟨a, U, ha, cU, dU, oa⟩ := exists_deep v (h _ (sub_lt_self s e)) (cW.union Y.countable) (by simp) (by simpa using o.inter om)
  have le : W ∪ Y.sites ⊆ Uᶜ := dU.subset_compl_right
  rw [Set.union_subset_iff] at le
  obtain ⟨c, T, hc, -, dT, oc⟩ := exists_deep v (exists_count v u).choose_spec (cU.union Y.countable) (by simp) (by simpa using (on.1.mono le.1).inter ou)
  refine ((hr.le (ha.mul hc) (σ.bounded b)).tw ε).left (.left (.of_le fun δ q => ?_) ((hc.le hr' (σ.bounded b)).tw s))
  filter_upwards [σ.acts b, σ.off cU] with p acts off y
  grw [twist_le _ q.le, ← familySmul_familySmul, tw_apply, familySmul_apply, (oa _ y).1.act_diag_le _ (oa _ y).2]
  · simp
  exact ValuedField.Lies.act (ValuedField.Lies.act ((σ.fits p).lies off le.2 _ _) (On.mono (acts.on (on_of_lies (on.2.apply _))) (Set.union_subset le.2 le.1)))
    (Reduction.ValuationRanks.Valuations.hasMap_diag ((oc _ y).1.mono (dT.mono_left (by simp)).subset_compl_left))

theorem scalars [v.Good] {x : Frac Y 𝒰} (b : Basis x V) (om : Lies Y.sitesᶜ m) (ou : Lies Y.sitesᶜ u) (d : m ⫫ (u, V)) (unit : IsUnit m)
    (h : ∀ t < s, count (fun _ => v) (fun _ => t) m ≤ 0) (k : ∀ t < -s, count (fun _ => v) (fun _ => t) m⁻¹ ≤ 0) (hr : Rep v (m * u) r) (hr' : Rep v u r') :
    IsNearlyContainedFamily v 0 (sm r (σ.lattice V)) (tw s (sm r' (σ.lattice V))) ∧ IsNearlyContainedFamily v 0 (tw s (sm r' (σ.lattice V))) (sm r (σ.lattice V)) := by
  obtain ⟨a, ha⟩ := exists_rep v (lies_inv om)
  refine ⟨scalar b om ou d h hr hr', .cancel ?_ ha (isUnit_inv unit) (lies_inv om) (((σ.bounded b).sm hr'.1).tw s) ((σ.bounded b).sm hr.1)⟩
  rw [familySmul_familySmul]
  exact .left (by simpa using (scalar (σ := σ) b (lies_inv om) ou (d.imp fun _ => .imp_left lies_inv) k (ha.mul hr') hr').tw s)
    (hr'.le (ha.mul hr) (σ.bounded b) (by rw [← mul_assoc, inv_mul unit, one_mul]))

end Stage

end Kernels

end SteinbergForms.Tame
