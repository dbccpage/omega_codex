import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.ConstantFieldExtension
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SiegelAnnihilation

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations hiding deg
open GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {Γ P ι κ : Type} [Finite ι] [Finite κ] {S U : Set Site} {I I' Λ : K.Mod Unit} {ε δ τ θ C : ℝ}

theorem act_smul (f : K.Map κ ι) {X} (i : Lies U I) (x : Lies Uᶜ X) (o : On Uᶜ f.graph) : f.act (I • X) = I • f.act X := by
  rw [act_eq_relImage f X, smul_relImage, ← act_eq_relImage, left_eq_inf, ← Lax.map_pow, ← span_le_iff, span_act, span_smul, Twigs.image_inf_pow (by sites) (by sites)]
  exact inf_le_right

theorem gens_mul_le {A} (i : Lies Sᶜ I) (i' : Lies Sᶜ I') (l : Lies S Λ) (a : On S A) (w : Λ ≲ ball 0) : gens (I * Λ) (I' * Λ ⊔ sub A) ≤ exc (span Λ) A * gens I I' := by
  have le (I : K.Mod Unit) : I * sub A ≤ sub A := by simp
  rw [← fibreRank_sup_sub Λ A, ← Pure.gens_smul (Λ ⊔ sub A) I I', ← mul_eq_smul, ← mul_eq_smul, mul_comm _ I, mul_comm _ I', mul_sup_eq, mul_sup_eq, ← gens_sup]
  refine le_of_eq_of_le ?_ (gens_anti _ (sup_le_sup_left (le I') _))
  rw [← gens_sup (_ ⊔ I * sub A), sup_assoc, sup_of_le_right (le_sup_of_le_right (le I))]

variable [SteinbergRankThree.Datum]

theorem Ground.exists_near (h : Ground k k₀) {R} (r : k R) (a : Bop K) {s} (l : I ≤ ball s) (o : Lies U I) (u : U.Countable) (c : S.Countable) (d : Disjoint S U) :
    ∃ I' ≤ ball s, Lies Sᶜ I' ∧ (∀ Λ, Spanned k Λ → Lies S Λ → Spanned k (I' * Λ)) ∧
      gens I I' + gens I' I ≤ gens I a.lattice + gens a.lattice I + dist (Bop.val a).graph R := by
  let F (R : K.Sub (Unit ⊕ Unit)) : K.Mod Unit := ((ball 0).prod (ball s) ⊓ sub R).map .snd
  have le (R) : F R ≤ ball s := map_le_iff.2 (inf_le_of_left_le inf_le_right)
  have near (R R') : gens (F R) (F R') ≤ exc R R' := by
    rw [gens_map]
    refine (gens_anti _ (map_le_iff.1 le_rfl)).trans ((gens_inf_of_le inf_le_left _).trans_le ((Pure.generators_le_excess₂ ((ball 0).prod (ball s) ⊓ sub R) _).trans (by simp)))
  have eq : F (Bop.val a).graph = ball s ⊓ a.lattice := by ext; rw [mem_map_snd, Bop.lattice, act_eq_relImage]; simp [Lin.Sub.Rel, -Hom.map_graph]; tauto
  have top (t) : Spanned k (ball t : K.Mod Unit) := by simpa using (h.lat (ι := Unit) k.top).twist h t
  obtain ⟨κ, _, b, m, e⟩ : Spanned k (F R) := (((top 0).prod (top s)).inf_sub h r).map _
  obtain ⟨g, f, off⟩ := exists_move u c d (sub b.graph)
  rw [move_sub, lies_sub, Hom.map_graph] at off
  replace e : move g (F R) = ((perm g).onMap b).act (ball 0) := by rw [← e, move_act, move_ball]
  refine ⟨_, (move_le_ball (g := g)).2 (le R), e ▸ Lies.act (lies_ball ..) off, fun Λ x o => ?_, ?_⟩
  · rw [e, mul_comm, mul_eq_smul, ← act_smul _ o (lies_ball ..) off, smul_ball_eq, twist_zero]; exact x.pow.act (by simpa using k.perm_mem g m)
  nth_rw 1 2 [← Lies.fixed o f]
  have := le R; have := le (Bop.val a).graph; have := a.lattice_within
  have p := gens_triangle I (F (Bop.val a).graph) (F R); have q := gens_triangle (F R) (F (Bop.val a).graph) I
  grw [near, eq] at p q
  rw [gens_inf_of_le l] at p; rw [gens_move, gens_move, dist_eq_excess_add_excess]
  linarith [gens_mono (inf_le_right : ball s ⊓ a.lattice ≤ _) (le_refl I)]

theorem gens_ratio {s t : K.Map Unit ι} {A : K.Sub ι} {L X : K.Mod ι} (z : Bop K) (tL : t.act (ball 0) ≤ L) (sX : s.act (ball 0) ≤ X) (wL : L ≲ ball 0) (wX : X ≲ ball 0)
    (wI : I ≲ ball 0) (i : Lies U I) (l : Lies Uᶜ L) (a : On Uᶜ A) (o : On Uᶜ t.graph) (θ) :
    letI e := gens L (t.act (ball 0) ⊔ sub A) + gens X (s.act (ball 0) ⊔ sub A) + rk (t.preimage A) + dist (Bop.val z).graph ((s.copair (-t)).preimage A)
    gens (twist θ z.lattice) I ≤ gens (twist θ X) (I • L ⊔ sub A) + e ∧ gens (twist θ I) z.lattice ≤ gens (twist θ (I • L)) (X ⊔ sub A) + e := by
  have wz := z.lattice_within; have wt := wz.act t; have wIL : I • L ≲ L := smul_within wI
  have tI : t.act I = I • t.act (ball 0) := by simpa [twist_zero] using act_smul t i (lies_ball _ 0) o
  have ot := Lies.act (lies_ball Uᶜ 0) o
  have le : t.act I ≤ I • L := tI ▸ smul_le_right tL
  have down (M N : K.Mod Unit) (w : M ⊔ N ≲ ball 0) : gens (twist θ M) N ≤ gens (twist θ (t.act M)) (t.act N ⊔ sub A) + rk (t.preimage A) := by
    rw [← act_twist, gens_act_eq, preact_sup_act, preact_sub]
    simpa only [Lax.map_bot, sup_bot_eq, excess_bot₂] using Pure.gens_sup_sub (twist θ M) N ⊥ (t.preimage A)
  have d : exc (s - t.comp (Bop.val z)).range A ≤ dist (Bop.val z).graph ((s.copair (-t)).preimage A) := by
    grw [← excess_le_dist₂, FilledFibreForms.excess_preimage₄]
    exact excess_mono₃ (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim x (Bop.val z x), Lin.Map.mem_graph.2 rfl,
      by simp [sub_eq_add_neg]⟩)) le_rfl
  have r : (s - t.comp (Bop.val z)).act (ball 0) ≤ sub (s - t.comp (Bop.val z)).range := span_le_iff.1 (by rw [span_act, span_ball])
  have d₁ := Pure.gens_sup_sub (s.act (ball 0)) (t.act z.lattice) A (s - t.comp (Bop.val z)).range
  have d₂ := Pure.gens_sup_sub (t.act z.lattice) X A (s - t.comp (Bop.val z)).range
  rw [gens_of_le (Z := _ ⊔ sub (Lin.Map.range _)) (by grw [← r, Bop.lattice, ← act_comp, ← act_add_le, add_sub_cancel])] at d₁
  rw [gens_of_le (Z := _ ⊔ sub (Lin.Map.range _)) (by grw [← r, ← sX, ← act_sub_le, sub_sub_cancel, act_comp, Bop.lattice])] at d₂
  have g : gens (I • L) (t.act I ⊔ sub A) ≤ gens L (t.act (ball 0) ⊔ sub A) := by
    refine (gens_anti _ ?_).trans ((Pure.gens_smul I L (t.act (ball 0) ⊔ sub A)).trans_le (mul_le_of_le_one_left (gens_nonneg ..) ((fibreRank_le I).trans (rk_le_one _))))
    rw [smul_sup_eq, tI]; gcongr; simp
  constructor
  · grw [down _ _ (by within), gens_trans (twist θ (t.act z.lattice)) (twist θ X), gens_twist_sub, gens_trans (twist θ X) (I • L) (t.act I)]
    linarith [gens_nonneg X (s.act (ball 0) ⊔ sub A)]
  · grw [down _ _ (by within), gens_mono ((twist θ).mono le) (le_refl (t.act z.lattice ⊔ sub A)), ← gens_twist_sub (-θ), gens_twist_sub, gens_trans (twist θ (I • L)) X (t.act _),
      gens_trans X (s.act (ball 0)) (t.act _)]
    linarith [gens_nonneg L (t.act (ball 0) ⊔ sub A)]

omit [SteinbergRankThree.Datum] in
theorem gens_pow (X M : K.Mod Unit) (A : K.Sub Unit) (t) : gens (twist t (X.pow ι)) (M.pow ι ⊔ sub (A.pow ι)) = Nat.card ι * gens (twist t X) (M ⊔ sub A) := by
  refine tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun s => ?_)
  rw [← mul_div_assoc, ← len_pow _ _ ⟨s, le_sup_right⟩]; simp [pow_sup]

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v}

theorem turns_emb (h : φ.Contains k k₀) {X : K.Sub ι} (x : v.field X) {b : K.Map κ ι} (m : k b.graph) : Turns k₀ Y.gauss.mean fun y => b.preimage (φ.emb y X) := by
  intro _ _ C g S c s f ε e
  obtain ⟨U, u, o⟩ := GaussianFoundations.exists_on X
  obtain ⟨σ, d⟩ := Site.exists_disjoint u s
  obtain ⟨Θ, t, -, p, near⟩ := v.rich.exists_swap_family (X := fun _ : Unit => perm σ X) (fun _ => v.field_le_overfield_const (v.field.perm_mem σ x)) σ⁻¹ Set.countable_empty (by simp)
    (by positivity : 0 < ε / 3)
  have fix (x) (m : x ∈ σ '' U) : g x = x := f x (Set.disjoint_right.1 d m)
  obtain ⟨Φ, t', off, q, l⟩ := h.rich.exists_swap_family (X := fun _ : Unit => perm g⁻¹ ((C.prod b.graph).prod (packAlong ι Θ)))
    (fun _ => h.le_old (k.perm_mem _ (k.prod (k.prod (h.le c) m) (k.toClass.packAlong (h.const t))))) g (u.image σ) fix (by positivity : 0 < ε / 3)
  let E := (turnEmb q).comp (perm g⁻¹)
  have eq {ι : Type} [Finite ι] (X : K.Sub ι) : turn Φ (perm g⁻¹ X) = E X := by simp only [E, Emb.comp_apply, turnEmb_apply]
  refine ⟨Φ, t', q, ?_⟩
  replace l := l (); simp only [eq, perm_perm_inv] at l ⊢; simp only [Lax.map_prod, dist_prod] at l
  refine (add_le_add le_rfl (Y.gauss.mean.le_const (c := dist (E b.graph) b.graph + (ε / 3 + dist (E (packAlong ι Θ)) (packAlong ι Θ) + ε / 3)) fun y => ?_)).trans_lt
    (by linarith)
  have a : dist (turn Θ (perm σ (φ.emb y X))) (φ.emb y X) ≤ ε / 3 := by
    have y' := v.field.perm_mem σ x
    have z := turn_value (σ := φ.emb y) (x := (φ.emb y).toPPoint) ⟨le_rfl, fun _ => rfl⟩ (v.const_le t) p y'
    change turn _ (φ.emb y _) = φ.emb y _ at z
    rw [φ.emb_const y t, (φ.emb y).map_perm σ x] at z
    rw [z, (φ.emb y).dist_eq (show v.field (turn Θ _) from v.field.pack (v.field.packAlong (v.const_le t)) (v.field.left y')) x]; simpa using (near ()).le
  have o' : On (σ '' U) (perm σ (φ.emb y X)) := On.image ((φ.emb y).on x o) σ
  have same : E (perm σ (φ.emb y X)) = perm σ (φ.emb y X) := by
    rw [← eq, On.fixed o' fun x m => Equiv.Perm.inv_eq_iff_eq.2 (fix x m).symm]; exact q.pack_left (On.indep_compl o' off)
  rw [Lin.Map.preimage, Hom.map_relPreimage]
  refine (dist_relPreimage ..).trans (add_le_add le_rfl ((dist_triangle4 _ (E (turn Θ (perm σ (φ.emb y X)))) _ _).trans (add_le_add_three (by rwa [E.dist_eq, dist_comm]) ?_ a)))
  rw [turn, Hom.map_pack, Lax.map_left, same]; unfold pack; grw [dist_map_le, dist_inf_inf]; simp

variable {Q : Frame K G P} {β : Cell G}

theorem exists_column (h : φ.Contains k k₀) (mem : Q ∈ v.frames) (f : V.Fits Q β) (card : Nat.card ι * (Q.unit * β.area) ≤ 1) {X : K.Mod ι} (x : Spanned k X)
    (w : span X ≤ Q.space.pow ι) (e : 0 < ε) : ∃ s : K.Map Unit ι, k s.graph ∧ s.act (ball 0) ≤ X ∧
      (Y.gauss.mean fun y => gens X (s.act (ball 0) ⊔ sub ((Q.K (φ.pt y) β).pow ι))) ≤ ε := by
  obtain ⟨κ, _, b, m, rfl⟩ := x
  have t : Turns .. := turns_emb h (v.field.pow (v.field_K mem β)) m
  simp only [(φ.emb _).map_pow (v.field_K mem β), φ.emb_K (φ.generic _) mem] at t
  obtain ⟨W, c, r, l⟩ := h.exists_lat b t Q.countable (fun _ => Class.pow _ (Q.on_K ..)) zero_le_one e
  obtain ⟨u, m', eq⟩ := h.exists_basis (ι := Unit) (h.le c) (by simpa)
  refine ⟨b.comp u, Class.HasMap.comp m m', by grw [act_comp, eq, lat_le_ball], ?_⟩
  rw [act_comp, eq]
  refine l.trans (add_le_of_nonpos_left (Weight.le_const _ fun y => max_le ?_ le_rfl))
  rw [span_act, span_ball] at w; grw [Lin.Map.range, w]; simpa [V.exc_K f]

structure Ratio (k : SubField K) (φ : Mapped T v) where
  Q : Frame K G P
  β : Cell G
  m : ℕ
  (s t : K.Map Unit (Fin m))
  mem : Q ∈ v.frames
  fits : V.Fits Q β
  ne_zero : β ≠ 0
  card : m * (Q.unit * β.area) ≤ 1
  rational : k s.graph ∧ k t.graph
  bounded : s.act (ball 0) ≲ lat (Q.space.pow _) ∧ t.act (ball 0) ≲ lat (Q.space.pow _)

namespace Ratio
variable (R : Ratio k φ)

def kernel (y : Y.Pt) := (R.Q.K (φ.pt y) R.β).pow (Fin R.m)

def graph (y : Y.Pt) := (R.s.copair (-R.t)).preimage (R.kernel y)

def loss : ℝ := Y.gauss.mean fun y => rk (R.t.preimage (R.kernel y))

theorem formula : φ.Formula k R.graph := by
  have := Mapped.Formula.emb (φ := φ) (k := k) (ι := Fin R.m) (v.field.pow (v.field_K R.mem R.β))
  simp only [(φ.emb _).map_pow (v.field_K R.mem R.β), φ.emb_K (φ.generic _) R.mem] at this
  exact .map _ (.inf (this.comap _) (.const (Class.HasMap.copair R.rational.1 (.neg R.rational.2))))

theorem exc_range_sup_range_kernel_le_one (y) : exc (R.s.range ⊔ R.t.range) (R.kernel y) ≤ 1 :=
  (excess_mono₃ (c := R.Q.space.pow _) (by simpa using (R.bounded.1.sup R.bounded.2).span_le) le_rfl).trans (by simpa [kernel, V.exc_K R.fits] using R.card)

theorem rk_graph : (Y.gauss.mean fun y => |rk (R.graph y) - 1|) ≤ R.loss ∧ (Y.gauss.mean fun y => 1 - rk ((R.graph y).map .fst)) ≤ R.loss := by
  have a (y) : 1 ≤ rk (R.graph y) := by
    have : (R.s.copair (-R.t)).range ≤ R.s.range ⊔ R.t.range := Lin.Map.image_le_iff.2 fun x _ => by
      simpa only [Lin.Map.mem_preimage, Lin.Map.copair_apply] using Lin.Sub.mem_sup.2 ⟨_, by simp, _, by simp, rfl⟩
    grw [graph, Lin.Map.rk_preimage, this, R.exc_range_sup_range_kernel_le_one]; norm_num
  have b (y) : rk (R.graph y) = rk ((R.graph y).map .fst) + rk (R.t.preimage (R.kernel y)) := by
    rw [← rk_map_fst_add (R.graph y)]; congr 2; ext; simp [graph]
  constructor <;> refine Weight.mono _ fun y => ?_
  · rw [abs_of_nonneg (sub_nonneg.2 (a y))]; linarith [b y, rk_le_one ((R.graph y).map .fst)]
  · linarith [a y, b y]

variable (φ) in
theorem fraction [V.Generating] (e : 0 < ε) : ∃ κ > 0, ∀ {η δ : ℝ} {D : Filling.Divisor n} (R : Ratio k φ), 0 < η → 0 < δ → (∀ k, R.Q.width k ≤ κ * η) → R.loss ≤ κ →
    (∀ k, η ≤ deg D k) → ∃ c f : Y.forms D, 1 - ε ≤ Y.gauss.rank c.1 ∧
      ∀ z, Y.gauss.rank (z * c.1 - f.1) ≤ δ + R.loss + Y.gauss.mean fun y => dist (Bop.val (z y)).graph (R.graph y) := by
  obtain ⟨κ, κ₀, main⟩ := φ.chow.fraction_off T (fun u => (φ.onto u⁻¹).imp fun g e => ⟨φ.tendsto g, by simpa [e] using φ.pt_move g⟩) 1 e
  refine ⟨κ, κ₀, fun {η δ D} R η₀ δ₀ w loss big => ?_⟩
  have ex {s : K.Map Unit (Fin R.m)} (h : s.act (ball 0) ≲ lat (R.Q.space.pow _)) : ∃ a : _ → Bop K, ∀ y : Y.Pt, HodgeMetricFramesVote.col (fun i _ => a i) y = s := by
    obtain ⟨a, rfl⟩ := FilledFibreForms.exists_toMap (h.trans (lat_within_ball _ 0)); exact ⟨(a · ()), fun _ => by ext; simp [Bop.toMap_apply]⟩
  obtain ⟨s, es⟩ := ex R.bounded.1; obtain ⟨t, et⟩ := ex R.bounded.2
  obtain ⟨U, u, sub, os, ot⟩ := Site.exists_large ((Site.eventually_subset R.Q.countable).and
    ((eventually_all.2 fun i => eventually_on (Bop.val (s i)).graph).and (eventually_all.2 fun i => eventually_on (Bop.val (t i)).graph)))
  obtain ⟨g, off⟩ := Site.exists_disjoint u Y.countable
  have m := v.move_mem R.mem g
  have same (y) : perm g (R.kernel y) = ((R.Q.move g).K (φ.pt y) R.β).pow _ := by simp [kernel]
  have acts {a : Fin R.m → Bop K} (o : ∀ i, (a i).On U) (i) : HodgeMetricFramesVote.Acts Y 0 ((g • fun i (_ : Y.Pt) => a i) i) :=
    ⟨Y.perm_mem g (Y.const_mem _), HodgeMetricFramesVote.off_smul (c := fun _ => a i) (fun _ => o i) off⟩
  obtain ⟨c, mc, f, mf, rank, l⟩ : HodgeMetricFramesVote.Fraction Y R.kernel (fun i _ => s i) (fun i _ => t i) 0 D ε δ := by
    refine .of_perm g ?_
    simp only [same]
    have twig := isTwig_leaf (w := κ * η + κ * η) m (R.fits.move g) R.ne_zero fun i => le_add_of_le_of_nonneg (w i) (by positivity)
    replace main := @main η _ _ _ _ (Fin R.m) _ (g • fun i (_ : Y.Pt) => s i) (g • fun i (_ : Y.Pt) => t i) 0 D δ η₀ δ₀ twig (R.Q.move g).countable
      (off.mono_right (Set.image_mono sub)) (v.const_space m) (φ.chow.near R.β m) (by simpa using R.card) (by simp [η₀.le]) (by simpa using big)
    refine main (acts (a := s) os) (acts (a := t) ot) (le_trans (Weight.mono _ fun y => ?_) loss)
    have := R.exc_range_sup_range_kernel_le_one y
    rw [HodgeMetricFramesVote.col_smul, HodgeMetricFramesVote.col_smul, ← same, ← Hom.map_sup, HodgeMetricFramesVote.excess_perm₃, es, et, Lin.Map.rk_preimage]
    simp only [exc, sup_assoc, sup_comm (R.kernel y)] at this ⊢; simp; linarith
  refine ⟨⟨c, by simpa using mc⟩, ⟨f, mf⟩, rank, fun z => le_trans ?_ (add_le_add (add_le_add l le_rfl) le_rfl)⟩
  rw [Ratio.loss, ← Weight.map_add, ← Weight.map_add]
  refine Weight.mono _ fun y => ?_
  grw [Bop.rank, ← excess_bot₂, excess_triangle₄ _ (R.t.preimage (R.kernel y)) ⊥, excess_bot₂, add_right_comm, ← excess_le_dist₂, graph, FilledFibreForms.excess_preimage₄, FilledFibreForms.excess_preimage₄, ← excess_sup_le₂]
  refine add_le_add (excess_mono₃ ?_ le_rfl) le_rfl
  rw [← Lin.Map.image_comp]
  refine Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩, _,
    neg_mem <| Lin.Map.mem_image.2 ⟨Sum.elim (Bop.val (c y) x) (Bop.val (z y) (Bop.val (c y) x)), Lin.Map.mem_graph.2 rfl, rfl⟩, ?_⟩)
  rw [show HodgeMetricFramesVote.col _ y x = R.s (Bop.val (c y) x) - R.t (Bop.val (f y) x) by rw [← es y, ← et y]; ext; simp]; simp; abel

end Ratio
end SteinbergForms.Cover.Rational
