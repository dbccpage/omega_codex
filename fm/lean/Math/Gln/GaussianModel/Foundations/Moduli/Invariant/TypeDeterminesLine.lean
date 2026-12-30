import Gln.GaussianModel.Foundations.Moduli.Invariant.Line

noncomputable section
namespace GaussianFoundations.Moduli.Invariants
open Lin.Sub Filter Topology Galois Set Tripod
variable {Ω : Lin} [Tensor Ω] {β : Type} [Finite β] {k : Class Ω} {R : Set Site} {t : ℝ}

theorem exists_expr {V : Rough Ω β} (v : V.In k) (T : Tripod.Term) : ∃ e : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) β, ∀ᶠ t in atTop,
    ∀ {β' : Type} [Finite β'] {V' : Rough Ω β'} {R} (h : V'.HasLeg t) (o : V'.In (On R)) (l : k ≤ On Rᶜ),
      letI Y := h.leg.lift (e.eval ((h.times o).toPHom.restrict l) h.gen)
      V.zero.tens (V'.A t) ≤ Y ∧ V.eval V' T = Y ⊔ V.zero.left β' := by
  have sup (e e' : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) β) :
      ∃ s : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) β, ∀ {N : Lin} (φ : PHom k N) A, s.eval φ A = e.eval φ A ⊔ e'.eval φ A :=
    let ⟨p, h⟩ := e.exists_prod e'; (p.exists_map (.fst + .snd)).imp fun s m _ φ A => by rw [m, h, Lin.Sub.sup_eq_map]
  obtain ⟨z, zero⟩ := Expr.exists_const (fun _ : ℝ × ℝ × ℝ => Unit) v.1
  induction T with
  | zero =>
    refine ⟨z, .of_forall fun t β' _ V' R h o l => ?_⟩
    simp only [zero, PHom.restrict_apply, times_apply, lift_lax, Rough.eval, Tripod.Term.eval, Rough.null, tens]; constructor <;> order
  | box p q =>
    obtain ⟨a, u⟩ := Expr.exists_const (fun _ : ℝ × ℝ × ℝ => Unit) (v.mem_step p)
    let b : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) β := ⟨β, fun _ => q, (relOfMat (.pull Sigma.fst)).relSymm, k.relSymm k.relOfMat⟩
    have w {N : Lin} (φ : PHom k N) A : b.eval φ A = (A q).pow β := by ext; simp [b, Expr.eval]
    obtain ⟨c, i⟩ := a.exists_inf b; obtain ⟨e, s⟩ := sup c z
    refine ⟨e, ?_⟩
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop q.1] with t pos le β' _ V' R h o l
    have m : V'.step q ≤ V'.A t := inf_le_of_left_le (inf_le_of_left_le (h.mono le))
    have g : h.leg.lift ((h.gen q).pow β) = (V'.step q).right β := by
      refine Eq.trans ?_ ((h.lift_steps (p := ⟨t, pos, fun _ : β => q⟩)).trans (by simp [Rough.steps, m, Lin.Sub.right]))
      congr 1; ext x
      obtain ⟨x, rfl⟩ := h.leg.cls_surjective x
      rw [← h.leg.flat_mem_lift (h.leg.induce _), h.lift_steps (p := ⟨t, pos, _⟩), Lin.Sub.mem_pow]
      refine (forall_congr' fun a => (h.leg.flat_mem_lift (h.gen q) (t := fun _ => x a)).symm).trans ?_
      simp only [h.lift_gen pos, Rough.steps, mem_right, Lin.Sub.mem_pi, Unique.forall_iff]; rfl
    have n : V'.zero.right β ≤ (V'.step q).right β := g ▸ h.leg.le_lift _
    simp only [s, i, u, w, zero, Subquot.lift_sup, Subquot.lift_inf, g, PHom.restrict_apply, times_apply, lift_lax, Rough.eval, Tripod.Term.eval, Rough.null, tens]
    rw [sup_comm ((V.step p).left β' ⊓ (V'.A t).right β), sup_inf_assoc_of_le _ n, inf_assoc, inf_eq_right.2 (show (V'.step q).right β ≤ _ by gcongr)]
    constructor <;> order
  | sup _ _ a b =>
    obtain ⟨e, a⟩ := a; obtain ⟨e', b⟩ := b
    refine (sup e e').imp fun s m => (a.and b).mono fun t ⟨a, b⟩ β' _ V' R h o l => ?_
    obtain ⟨a, a'⟩ := a h o l; obtain ⟨b, b'⟩ := b h o l
    rw [m, Subquot.lift_sup, sup_sup_distrib_right, ← a', ← b']; exact ⟨le_sup_of_le_left a, rfl⟩
  | inf _ _ a b =>
    obtain ⟨e, a⟩ := a; obtain ⟨e', b⟩ := b
    refine (e.exists_inf e').imp fun s m => (a.and b).mono fun t ⟨a, b⟩ β' _ V' R h o l => ?_
    obtain ⟨a, a'⟩ := a h o l; obtain ⟨b, b'⟩ := b h o l
    have {N A Y Y' : Ω.Sub (β × β')} (y : Y ≤ A) (y' : Y' ≤ A) (n : N ⊓ A ≤ Y') : Y ⊓ Y' ⊔ N = (Y ⊔ N) ⊓ (Y' ⊔ N) := by
      have := sup_inf_assoc_of_le N y'; have := sup_inf_assoc_of_le Y (le_sup_right : N ≤ Y' ⊔ N); order
    rw [m, Subquot.lift_inf, this (h.leg.lift_le _) (h.leg.lift_le _) b, ← a', ← b']; exact ⟨le_inf a b, rfl⟩

theorem exists_rank {V : Rough Ω β} (v : V.In k) (T : Tripod.Term) : ∃ (α : Type) (_ : Finite α) (p : Pattern α) (K : Ω.Sub (α ⊕ β)), k K ∧
    ∀ {β' : Type} [Finite β'] {V' : Rough Ω β'} {R}, V'.HasLeg p.t → V'.In (On R) → k ≤ On Rᶜ →
      exc (V'.A p.t) V'.zero / V'.unit * (V'.type.rank p K - rk V.zero) / V.unit = V.rank V' T := by
  obtain ⟨e, a⟩ := exists_expr v T
  obtain ⟨t, a, p⟩ := (a.and (eventually_gt_atTop 0)).exists
  refine ⟨Σ _ : e.α, Unit, inferInstance, ⟨t, p, fun a => e.g a.1⟩, e.K, e.const, fun {β' _ V' R} h o l => ?_⟩
  obtain ⟨a, b⟩ := a h o l
  rw [h.rank_eq o (l e.const), ← h.eval_eq p o l]
  generalize e.eval ((h.times o).toPHom.restrict l) h.gen = Y at a b
  have r {Y : h.leg.lin.Sub β} (a : V.zero.tens (V'.A t) ≤ h.leg.lift Y) := rk_sup_add_inf (h.leg.lift Y) (V.zero.left β')
  have i {Y : h.leg.lin.Sub β} (a : V.zero.tens (V'.A t) ≤ h.leg.lift Y) : h.leg.lift Y ⊓ V.zero.left β' = V.zero.tens (V'.A t) :=
    le_antisymm (le_inf inf_le_right (inf_le_of_left_le (h.leg.lift_le Y))) (le_inf a inf_le_left)
  have z : V.zero.tens (V'.A t) ≤ h.leg.lift (h.leg.lax V.zero) := by rw [lift_lax]; exact le_sup_left
  have n : V.null V' = h.leg.lift (h.leg.lax V.zero) ⊔ V.zero.left β' := by simp only [lift_lax, Rough.null, tens]; order
  have : exc (V.eval V' T) (V.null V') = exc (V'.A t) V'.zero * (rk Y - rk V.zero) := by
    have u := r a; have w := r z
    rw [i a, h.leg.rk_lift] at u; rw [i z, h.leg.rk_lift, show rk (h.leg.lax V.zero) = _ from (h.times o).rk_eq (l v.1)] at w
    rw [b, excess_of_ge₂ (b := V.null V') (sup_le le_sup_right (le_sup_of_le_left (h.leg.le_lift Y))), n, ← h.size_eq]; linear_combination u - w
  rw [Rough.rank, this]; ring

variable [Complete Ω] [Tripod.Theory] {I J : Type} {ι : I → Type} {κ : J → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] {l : Filter I} {l' : Filter J}
  {U : ∀ i, Rough Ω (ι i)} {V : ∀ i, Rough Ω (κ i)} {F : SubField Ω}

omit [Tripod.Theory] in
theorem tendsto_size (h : Same l l U U) (p : 0 < t) : Tendsto (fun i => exc ((U i).A t) (U i).zero / (U i).unit) l (𝓝 t) :=
  Metric.tendsto_nhds.2 fun _ e =>
    let ⟨_, d, m⟩ := exists_between (lt_min e (inv_pos.2 p))
    (h.self d).mono fun _ c => (c.left.abs_size ⟨p.le, le_inv_of_le_inv₀ d (lt_min_iff.1 m).2.le⟩).trans_lt (lt_min_iff.1 m).1

theorem same_of_type [l.NeBot] [l'.NeBot] (k : F.HasPackings) (u : Same l l U U) (v : Same l' l' V V) (f : ∀ i, (U i).In F.toClass) (r : R.Countable)
    (o : ∀ i, (U i).In (On R)) (o' : ∀ i, (V i).In (On R))
    (h : ∀ {α : Type} [Finite α] (p : Pattern α) {K}, F K → TripodRankType.lim l' V p K = TripodRankType.lim l U p K) : Same l l' U V := by
  refine Same.of_frequently (k.mono le_top) u v fun ε e => ?_
  obtain ⟨δ, d, s, close⟩ := ByRanks.out ε e
  obtain ⟨g, dj⟩ := Site.exists_disjoint r r
  refine Frequently.uncurry (p := fun i j => (U i).Close ε (V j)) ((u δ d).curry.frequently.mono fun i c => ?_)
  let W := (U i).map (perm g ·)
  have w : W.In (On Rᶜ) := (o i).map fun _ o => On.compl (On.image o g) dj
  have w' : W.In F.toClass := (f i).map fun _ => F.perm_mem g
  have (T : Tripod.Term) : ∀ᶠ j in l' ×ˢ l, |W.rank (U j.2) T - W.rank (V j.1) T| ≤ δ := by
    obtain ⟨α, _, p, K, m, e⟩ := exists_rank (k := F.toClass ⊓ On Rᶜ) (V := W) (by simp [Rough.In, w.1, w.2, w'.1, w'.2]) T
    have t {I : Type} {ι : I → Type} [∀ i, Finite (ι i)] {l : Filter I} [l.NeBot] {U : ∀ i, Rough Ω (ι i)} (u : Same l l U U) (o : ∀ i, (U i).In (On R)) :
        Tendsto (fun i => W.rank (U i) T) l (𝓝 (p.t * ((TripodRankType.lim l U).rank p K - rk W.zero) / W.unit)) :=
      (((tendsto_size u p.pos).mul ((((u.tendsto_type p _).sub (u.tendsto_type p _)).add_const _).sub_const _)).div_const _).congr'
        ((u.approx p one_pos).mono fun i a => e a.1 (o i) inf_le_right)
    have := (((t u o).comp tendsto_snd).sub ((t v o').comp tendsto_fst)).abs
    simp only [TripodRankType.rank, h p (F.map m.1), h p (F.comap m.1), sub_self, abs_zero] at this
    exact this.eventually_le_const d
  refine ((s.eventually_all.2 fun T _ => this T).curry.and (v.self d)).frequently.mono fun j ⟨a, n⟩ => ?_
  obtain ⟨i', a, c⟩ := (a.and c).exists
  replace c : W.Close δ (U i') := Rough.close_perm_left.2 c
  exact Rough.close_perm_left.1 (close (Rough.Apart.symm ⟨R, o i', w⟩) (Rough.Apart.symm ⟨R, o' j, w⟩) c c.left n.left a)

end GaussianFoundations.Moduli.Invariants
