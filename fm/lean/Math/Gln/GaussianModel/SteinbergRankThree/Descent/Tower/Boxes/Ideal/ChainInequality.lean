import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {R Z : Set Site} {C N K A I J A' D : Ω.Sub Unit} {H ν a b e e' : V.Cl} {ε : ℝ}

theorem eventually_near (t : Timelike ν) (n : Nef ν) {P : V.Cl → Prop} (h : ∀ᶠ a in 𝓝 ν, P a) :
    ∃ δ > 0, ∀ a, Nef a → ν ⬝ ν - δ ≤ a ⬝ a → ν ⬝ a ≤ ν ⬝ ν + δ → P a := by
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨C, c, le⟩ := t.exists_norm_le
  have v := t.pos
  obtain ⟨δ, d, lt⟩ := (((show Continuous fun δ : ℝ => C * (2 * δ ^ 2 + ν ⬝ ν * (3 * δ)) by fun_prop).tendsto 0).eventually_lt_const
    (u := ε ^ 2) (by simpa using pow_pos e 2)).exists_gt
  refine ⟨δ, d, fun a x lo hi => h (lt_of_pow_lt_pow_left₀ 2 e.le (lt.trans_le' ?_))⟩
  have p := n.dot_nonneg x
  have : ν ⬝ ν - δ ≤ ν ⬝ a := not_lt.1 fun l => by nlinarith [t.index a]
  grw [dist_eq_norm, le]
  simp only [dot_sub, sub_dot, dot_comm a ν]
  gcongr C * ?_
  nlinarith

theorem chern_add_le_of_rawHull {X Y W : Sys Ω} (x : V.Finite X) (y : 0 < Y.rank → V.Finite Y) (w : 0 < W.rank → V.Finite W)
    (s : V.const Y.source) (t : V.const W.source) (e : Y.rank + W.rank = X.rank)
    (h : ∀ M : Sys Ω, V.const M.source → ∀ Λ, 0 ≤ Λ → (Y * M).raw V.const Λ + (W * M).raw V.const Λ ≤ (X * M).raw V.const Λ) :
    V.chern Y + V.chern W ≤ V.chern X := by
  have := sum_cls_nonneg (V := V) (c := ![X.rank, -Y.rank, -W.rank]) (Y := ![X, Y, W]) (fun i z => by
    fin_cases i
    exacts [x, y (Y.rank_nonneg.lt_of_ne' (neg_ne_zero.1 z)), w (W.rank_nonneg.lt_of_ne' (neg_ne_zero.1 z))]) (by simp [Fin.sum_univ_three, ← e])
    fun M m Λ l => by
      simp only [Fin.sum_univ_three, Matrix.cons_val, neg_mul, Sys.rank_mul_hull_mul x.over.source m l, Sys.rank_mul_hull_mul s m l,
        Sys.rank_mul_hull_mul t m l]
      have := m.pos
      linear_combination h M m.source Λ l / M.rank
  rw [← sub_nonneg]
  convert this using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val, chern]
  module

omit [Complete Ω] in
theorem rawHull_mul_sup_relations {k : SubField Ω} {M : Sys Ω} {Λ : ℝ} (d : k D) (le : D ≤ A) (m : k M.source) (l : 0 ≤ Λ) :
    (sys (N ⊔ D) A * M).raw k Λ = (sys N A * M).raw k Λ := by
  obtain ⟨P, B, S, n, a, o, -, p, b, rfl⟩ := M.exists_apart₄ N A D D
  rw [sys_mul n a p b, sys_mul (Class.sup _ n o) a p b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, (On.indep_compl n p).sup_inf (On.indep_compl o p)]
  exact unnormalisedHull_sup_of_le (Class.inf _ d (Sys.source_mem_sys.1 m)) l (inf_le_left.trans (le.trans le_sup_left))

variable (V) in
structure IsFactor (R S : Set Site) (C N K J I A D : Ω.Sub Unit) : Prop where
  countable : S.Countable
  «on» : On S J ∧ On S I ∧ On S A ∧ On (R ∪ S) D
  const : V.const J ∧ V.const I ∧ V.const D
  finite : V.Finite (sys J A)
  le : I ≤ J
  rank : exc I A = exc J A
  relations : D ≤ K ⊔ A
  divides : C ⊓ J ≤ N ⊓ I ⊔ D

variable (V) in
def Divides (H e : V.Cl) (R : Set Site) (C N K : Ω.Sub Unit) : Prop := ∃ w ≥ (0 : ℝ), ∀ Z : Set Site, Z.Countable → ∃ᶠ c in 𝓝 (w • H, w • H - e),
  ∃ S J I A D, Disjoint Z S ∧ V.IsFactor R S C N K J I A D ∧ (V.cls (sys J A), V.cls (sys I A)) = c

theorem cls_le_of_rank (x : V.Finite (sys J A)) (i : V.const I) (l : I ≤ J) (r : exc J A ≤ exc I A) : V.cls (sys I A) ≤ V.cls (sys J A) := by
  have e := r.antisymm' (excess_mono₃ l le_rfl)
  have := chern_add_le x i l
  simp only [chern, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le l, e, sub_self, zero_smul, add_zero] at this
  exact le_of_smul_le_smul_left this (Sys.over_sys.1 x.over).2.2

namespace IsFactor
variable {S S' : Set Site} {I' J' D' : Ω.Sub Unit} (f : V.IsFactor R S C N K J I A D)
include f

theorem finite_sub : V.Finite (sys I A) := f.finite.sub f.const.2.1 f.le (f.rank ▸ (Sys.over_sys.1 f.finite.over).2.2)

theorem chern_le {M Y : Ω.Sub Unit} (d : Disjoint Z S) (o : On Z N ∧ On Z A' ∧ On Z Y ∧ On Z M) (n : On R N) (m : On Rᶜ M) (k : V.const M)
    (x : V.Finite (sys (N ⊓ M) A')) (ge : K ≤ A') (y : V.const Y) (le : Y ≤ C ⊓ M) (sub : C ≤ N) :
    V.chern (sys Y A') + V.chern (sys (N ⊓ M) (A' ⊔ Y)) + exc Y A' • (V.cls (sys J A) - V.cls (sys I A)) ≤ V.chern (sys (N ⊓ M) A') := by
  obtain ⟨oN, oA', oY, oM⟩ := o
  obtain ⟨oJ, oI, oA, oD⟩ := f.on
  have l : Y ≤ N ⊓ M := le.trans (inf_le_inf_right _ sub)
  have off : On (R ∪ S)ᶜ M := Set.compl_union .. ▸ On.inter m (On.compl oM d.symm)
  have mul {P B Q} (p : On Z P) (b : On Z B) (q : On S Q) := sys_mul_of_disjoint d p b q oA
  have times {X W : Sys Ω} (x : 0 < X.rank → V.Finite X) (w : V.Finite W) : V.chern (X * W) = W.rank • (V.chern X + X.rank • V.cls W) := by
    obtain z | p := X.rank_nonneg.eq_or_lt
    · simp [chern, ← z]
    · rw [chern, chern, cls_mul (x p) w, Sys.rank_mul]; module
  have a (p : 0 < (sys Y A').rank) := x.sub y l (by simpa using p)
  have b (p : 0 < (sys (N ⊓ M) (A' ⊔ Y)).rank) := x.quot y l (by simpa using p)
  have pos {X W : Sys Ω} (p : 0 < (X * W).rank) : 0 < X.rank := pos_of_mul_pos_left (Sys.rank_mul X W ▸ p) W.rank_nonneg
  have := chern_add_le_of_rawHull (x.mul f.finite_sub) (fun p => (a (pos p)).mul f.finite) (fun p => (b (pos p)).mul f.finite_sub)
    (Sys.source_mem_mul (by simpa) f.finite.over.source) (Sys.source_mem_mul (by simpa using x.over.source) f.finite_sub.over.source)
    (by simp only [Sys.rank_mul, Sys.rank_sys, f.rank, Hulls.exc_sup_eq_sub_of_le l]; ring) fun W w Λ z => by
      rw [mul oY oA' oJ, mul (by in_class) (by in_class) oI, mul (by in_class) oA' oI,
        ← rawHull_mul_sup_relations (N := N ⊓ M ⊓ I) (A := A' ⊔ A) (Class.inf _ f.const.2.2 k) (inf_le_left.trans (f.relations.trans (by gcongr))) w z]
      refine le_trans ?_ (Sys.mul_add_quot (Class.inf _ y f.const.1) z ?_ _ W)
      · exact add_le_add le_rfl (Sys.unnormalizedHull_mul_mono z le_sup_left (by grw [sup_right_comm, inf_le_left]) W)
      · grw [le, inf_right_comm, f.divides, (On.indep_compl (Class.inf _ (On.inl n) (On.inr oI)) off).sup_inf (On.indep_compl oD off), inf_right_comm]
  simp only [times a f.finite, times b f.finite_sub, times (fun _ => x) f.finite_sub, Sys.rank_sys, f.rank, ← smul_add, Hulls.exc_sup_eq_sub_of_le l] at this
  rw [← sub_nonneg]
  convert sub_nonneg.2 (le_of_smul_le_smul_left this (Sys.over_sys.1 f.finite.over).2.2) using 1
  module

theorem mul (g : V.IsFactor R S' C N K J' I' A' D') (r : Disjoint R S) (d : Disjoint (R ∪ S) S') (c : On R C) (n : On R N) :
    ∃ L B E, V.IsFactor R (S ∪ S') C N K L (I ⊓ I') B E ∧ V.cls (sys (I ⊓ I') B) = V.cls (sys I A) + V.cls (sys I' A') ∧
      V.cls (sys J A) + V.cls (sys I' A') ≤ V.cls (sys L B) ∧ V.cls (sys I A) + V.cls (sys J' A') ≤ V.cls (sys L B) ∧
        V.cls (sys L B) ≤ V.cls (sys J A) + V.cls (sys J' A') := by
  obtain ⟨⟨oJ, oI, oA, oD⟩, ⟨oJ', oI', oA', oD'⟩, ⟨j, i, _⟩, j', i', _⟩ := And.intro f.on (And.intro g.on (And.intro f.const g.const))
  have ⟨r', s⟩ := Set.disjoint_union_left.1 d
  have d' : Disjoint (R ∪ S') S := Set.disjoint_union_left.2 ⟨r, s.symm⟩
  have mul {P Q} (p : On S P) (q : On S' Q) := sys_mul_of_disjoint s p oA q oA'
  have rank {P Q} (p : On S P) (q : On S' Q) := excess_inf_sup_of_on_compl₂ p oA (On.compl q s) (On.compl oA' s)
  have ind {U W} (d : Disjoint U W) {P Q : Ω.Sub Unit} (p : On U P) (q : On W Q) := On.indep_compl p (On.compl q d)
  have le : J ⊓ I' ⊔ I ⊓ J' ≤ J ⊓ J' := by grw [f.le, g.le, sup_idem]
  have ge : I ⊓ I' ≤ J ⊓ I' ⊔ I ⊓ J' := le_sup_of_le_left (by grw [f.le])
  have k : V.const (J ⊓ I' ⊔ I ⊓ J') := by in_class
  have e : exc (J ⊓ I' ⊔ I ⊓ J') (A ⊔ A') = exc J A * exc J' A' :=
    ((excess_mono₃ le le_rfl).trans (rank oJ oJ').le).antisymm (by rw [← f.rank, ← g.rank, ← rank oI oI']; exact excess_mono₃ ge le_rfl)
  have x := mul oJ oJ' ▸ f.finite.mul g.finite
  have y := x.sub k le (by rw [e, ← rank oJ oJ']; exact (Sys.over_sys.1 x.over).2.2)
  refine ⟨_, _, D ⊓ I' ⊔ D' ⊓ I, ⟨f.countable.union g.countable, ?_, ⟨k, by in_class, by in_class⟩, y, ge, by rw [e, rank oI oI', f.rank, g.rank], ?_, ?_⟩,
    by rw [← mul oI oI', cls_mul f.finite_sub g.finite_sub], ?_, ?_, ?_⟩
  · have h {P Q : Ω.Sub Unit} (p : On S P) (q : On S' Q) : On (S ∪ S') (P ⊓ Q) := Class.inf _ (On.inl p) (On.inr q)
    exact ⟨Class.sup _ (h oJ oI') (h oI oJ'), h oI oI', Class.sup _ (On.inl oA) (On.inr oA'),
      Class.sup _ (Class.inf _ (On.mono oD (by gcongr; simp)) (On.inr (On.inr oI'))) (Class.inf _ (On.mono oD' (by gcongr; simp)) (On.inr (On.inl oI)))⟩
  · grw [inf_le_left, inf_le_left, f.relations, g.relations, ← sup_sup_distrib_left]
  · grw [(ind (Set.disjoint_union_right.2 ⟨r, r'⟩) c (Class.inf _ (On.inl oJ) (On.inr oI'))).inf_sup
      (ind (Set.disjoint_union_right.2 ⟨r, r'⟩) c (Class.inf _ (On.inl oI) (On.inr oJ'))), inf_comm I J', ← inf_assoc C, ← inf_assoc C, f.divides, g.divides,
      (ind d (Class.inf _ (On.inl n) (On.inr oI)) oI').sup_inf (ind d oD oI'), (ind d' (Class.inf _ (On.inl n) (On.inr oI')) oI).sup_inf (ind d' oD' oI),
      sup_sup_sup_comm, inf_right_comm N I', sup_idem, inf_assoc]
  · rw [← cls_mul f.finite g.finite_sub, mul oJ oI']
    exact cls_le_of_rank y (by in_class) le_sup_left (by rw [e, rank oJ oI', g.rank])
  · rw [← cls_mul f.finite_sub g.finite, mul oI oJ']
    exact cls_le_of_rank y (by in_class) le_sup_right (by rw [e, rank oI oJ', f.rank])
  · rw [← cls_mul f.finite g.finite, mul oJ oJ']
    exact cls_le_of_rank x k le (by rw [e, rank oJ oJ'])

end IsFactor

namespace Divides

theorem of_le (l : C ≤ N) : V.Divides H 0 R C N K := ⟨0, le_rfl, fun Z _ => (frequently_pure.2 ⟨∅, ⊤, ⊤, ⊥, ⊥, by simp,
  ⟨by simp, ⟨Class.top _, Class.top _, Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _, Class.bot _⟩, .one, le_rfl, rfl, bot_le, by simpa⟩,
    by simp [← Sys.one_def, cls_one]⟩).filter_mono (pure_le_nhds _)⟩

theorem add (f : V.Divides H e R C N K) (g : V.Divides H e' R C N K) (nef : Nef H) (one : H ⬝ H = 1) (h : H ⬝ e = 0) (h' : H ⬝ e' = 0)
    (perp : e ⬝ e' = 0) (r : R.Countable) (c : On R C) (n : On R N) : V.Divides H (e + e') R C N K := by
  obtain ⟨⟨w, w0, f⟩, w', w1, g⟩ := And.intro f g
  refine ⟨w + w', add_nonneg w0 w1, fun Z z => frequently_iff.2 fun {U} u => ?_⟩
  obtain ⟨U₁, u₁, U₂, u₂, sub⟩ := mem_nhds_prod_iff.1 u
  obtain ⟨δ, d, near⟩ : ∃ δ > 0, ∀ a, Nef a → (w + w') ^ 2 - δ ≤ a ⬝ a → H ⬝ a ≤ w + w' + δ → a ∈ U₁ := by
    obtain p | p := (add_nonneg w0 w1).eq_or_lt'
    · obtain ⟨B, b, le⟩ := exists_norm_le_dot (nef.timelike (by simp [one]))
      obtain ⟨ε, e, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 u₁
      exact ⟨ε / B, by positivity, fun a x _ l => ball (by grw [p, zero_smul, mem_closedBall_zero_iff, le a x, l, p, zero_add, mul_div_cancel₀ _ b.ne'])⟩
    obtain ⟨δ, d, near⟩ := eventually_near ((nef.smul p.le).timelike (by simp [one, p])) (nef.smul p.le) u₁
    simp only [smul_dot, dot_smul, one] at near
    refine ⟨min δ (δ / (w + w')), by positivity, fun a x lo hi => near a x (by linarith [min_le_left δ (δ / (w + w'))]) ?_⟩
    grw [hi, min_le_right, mul_add, mul_div_cancel₀ _ p.ne', mul_one]
  have : ∀ᶠ p : (V.Cl × V.Cl) × V.Cl × V.Cl in 𝓝 ((w • H, w • H - e), w' • H, w' • H - e'),
      p.1.2 + p.2.2 ∈ U₂ ∧ (w + w') ^ 2 - δ < (p.1.1 + p.2.2) ⬝ (p.1.2 + p.2.1) ∧ H ⬝ (p.1.1 + p.2.1) < w + w' + δ :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by dsimp only; module)).eventually_mem u₂).and <|
      (continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop)) (by simp [one, h, dot_comm e', h', perp]; linarith)).and
        ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa [one]))
  obtain ⟨_, ⟨S, J, I, A, D, s, f, rfl⟩, this⟩ := ((f _ (z.union r)).and_eventually this.curry_nhds).exists
  obtain ⟨_, ⟨S', J', I', A', D', s', g, rfl⟩, m, lo, hi⟩ := ((g _ (z.union (r.union f.countable))).and_eventually this).exists
  rw [Set.disjoint_union_left] at s s'
  obtain ⟨L, B, E, k, eq, l₁, l₂, l₃⟩ := f.mul g s.2 s'.2 c n
  exact ⟨(_, _), sub ⟨near _ (nef_cls (sys L B)) (lo.le.trans ((((nef_cls _).add (nef_cls _)).dot_le l₂).trans (l₁ _))) ((nef.dot_le l₃).trans hi.le), m⟩,
    _, _, _, _, _, Set.disjoint_union_right.2 ⟨s.1, s'.1⟩, k, Prod.ext rfl eq⟩

theorem chern_le (f : V.Divides H e R C N K) {M Y : Ω.Sub Unit} (n : On R N) (m : On Rᶜ M) (k : V.const M) (x : V.Finite (sys (N ⊓ M) A))
    (ge : K ≤ A) (y : V.const Y) (le : Y ≤ C ⊓ M) (sub : C ≤ N) :
    V.chern (sys Y A) + V.chern (sys (N ⊓ M) (A ⊔ Y)) + exc Y A • e ≤ V.chern (sys (N ⊓ M) A) := by
  obtain ⟨w, -, f⟩ := f
  obtain ⟨Z, z, o⟩ := exists_on_family (ι := fun _ => Unit) ![N, A, Y, M]
  rw [← sub_sub_cancel (w • H) e]
  refine (isClosed_le (f := fun c : V.Cl × V.Cl => _ + exc Y A • (c.1 - c.2)) (by fun_prop) continuous_const).mem_of_frequently_of_tendsto
    ((f Z z).mono ?_) tendsto_id
  rintro _ ⟨S, J, I, A', D, d, f, rfl⟩
  exact f.chern_le d ⟨o 0, o 1, o 2, o 3⟩ n m k x ge y le sub

end Divides
end SteinbergRankThree.Hodge.Variety
