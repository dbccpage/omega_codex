import Gln.GaussianModel.RationalPoints.Construction.Peeling.SingleFibre

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Peel
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α]

def Bounds (D : Deg α) (X X' Y : α) (t b m : ℝ) : Prop := ∀ E, D.C E → X ≤ E → E ≤ X' → D.d E - D.d X + t * (rk E - rk X) - b * exc E Y ≤ m

theorem Bounds.point {D Q : Deg α} {X X' Y : α} {t b m ε : ℝ} {φ} (h : Bounds D X X' Y t b m) (p : Peel.Point D Q ε φ) (x : D.C X) (x' : D.C X') (y : D.C Y)
    (l : X ≤ X') (pos : 0 ≤ b) : Bounds Q (φ X) (φ X') (φ Y) t b (ε * m) := fun T c lo hi => le_of_forall_pos_le_add fun δ d => by
  have e := p.pos
  have := RankLattice.isModular (α := α)
  obtain ⟨K, k⟩ := D.exists_approxSlopeBoundPrice x (show 0 < δ / ε / 2 by positivity)
  obtain ⟨K', k'⟩ := D.exists_approxSlopeBoundPrice x' (show 0 < δ / ε / 2 by positivity)
  have n := k.nonneg; have n' := k'.nonneg
  have r := p.descent (w := [(.mk b pos, Y), (.mk (K + |t| + b) (by positivity), X), (.mk (K' + |t|) (by positivity), X')]) (s := t - b - (K' + |t|))
    (M := m + δ / ε + D.d X + (t + (K + |t| + b)) * rk X) (by linarith [le_abs_self t]) (by simp [Weights.WeightsInClass, x, x', y]) (fun E c => ?_) c
    ((bot_inf_eq X ▸ p.map_inf D.bot x).trans_le (inf_le_right.trans lo))
  · simp only [Weights.sum_cons, Weights.sum_nil, NNReal.coe_mk, inf_eq_right.2 lo, inf_eq_left.2 hi, p.rk_eq x, mul_add, mul_div_cancel₀ _ e.ne'] at r
    rw [p.d_eq x, p.rk_eq x, excess_eq_rank_sub_rank_inf₂]; linarith
  have a := h _ (D.sup (D.inf c x') x) le_sup_right (sup_le inf_le_right l)
  have u := k'.le (D.sup c x')
  have v := k.le (D.inf c x)
  have s := D.super (D.inf c x') x
  have q := rk_sup_add_inf (E ⊓ X') X
  rw [inf_assoc, inf_eq_right.2 l] at s q
  rw [dist_comm, dist_of_le le_sup_right, ← exc] at u
  rw [dist_of_le inf_le_right, inf_comm E X, ← excess_eq_rank_sub_rank_inf₂, inf_comm] at v
  have i : exc (E ⊓ X' ⊔ X) Y ≤ exc X E + exc E Y := (excess_triangle₄ _ E _).trans (add_le_add_left ((excess_sup_le₂ ..).trans (by simp [excess_eq_zero₂.2])) _)
  have e₁ := excess_eq_rank_sub_rank_inf₂ E X'
  have e₂ := inf_comm X E ▸ excess_eq_rank_sub_rank_inf₂ X E
  simp only [Weights.sum_cons, Weights.sum_nil, NNReal.coe_mk]
  linear_combination a + u + v + s + D.super c x' + b * i + b * excess_eq_rank_sub_rank_inf₂ E Y - t * q + (K' + |t| - t) * e₁ + (K + |t| + b + t) * e₂ +
    mul_le_mul_of_nonneg_right (le_abs_self t) (exc_nonneg E X') + mul_le_mul_of_nonneg_right (neg_le_abs t) (exc_nonneg X E)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι τ : Type} [Finite ι] [Fintype τ] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth]
  {V : Vars c} {S : Set Site} (P : Peel.Mixture c τ)

variable (V S ι) in
abbrev degreeOn : Deg (L.Sub ι) := (V.mix ι P).restrict (On S ·) (Class.bot _) (Class.sup _) (Class.inf _) (On.closed S ι)

private theorem within_eq {s} (e : V.axes ⊆ s) (φ) : (P.dir ι s φ).within V S = degreeOn ι V S P := by
  ext <;> simp [Direction.within, Deg.restrict, -Direction.mix_D, P.dir_base φ e, Fibres.LiesOnSites₂, Fibres.All]

variable (l : V.sites ⊆ S)
include l

private theorem of_countable {Q : Deg (L.Sub ι)} {ε φ} (R : Set Site → Deg (L.Sub ι)) (d : ∀ T, (R T).d = Q.d) (sub : ∀ T ⊆ S, ∀ X, (R T).C X → Q.C X)
    (ex : ∀ X, Q.C X → ∃ T ⊆ S, T.Countable ∧ ∀ T', T ⊆ T' → (R T').C X)
    (h : ∀ T ⊆ S, T.Countable → V.sites ⊆ T → Peel.Point (degreeOn ι V T P) (R T) ε φ) : Peel.Point (degreeOn ι V S P) Q ε φ := by
  have H {T} (s : T ⊆ S) (n : T.Countable) := h _ (Set.union_subset l s) (V.countable.union n) Set.subset_union_left
  have two {X Y} (x : (degreeOn ι V S P).C X) (y : (degreeOn ι V S P).C Y) :
      ∃ T ⊆ S, Peel.Point (degreeOn ι V T P) (R T) ε φ ∧ (degreeOn ι V T P).C X ∧ (degreeOn ι V T P).C Y :=
    let ⟨_, s, n, o⟩ := On.exists_countable x.2; let ⟨_, s', n', o'⟩ := On.exists_countable y.2
    ⟨_, Set.union_subset l (Set.union_subset s s'), H (Set.union_subset s s') (n.union n'), ⟨x.1, On.inr (On.inl o)⟩, y.1, On.inr (On.inr o')⟩
  refine ⟨(H S.empty_subset Set.countable_empty).pos, fun x => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun neg w b t lo => ?_⟩
  · obtain ⟨T, s, p, x, -⟩ := two x x; exact sub T s _ (p.mem x)
  · obtain ⟨T, -, p, x, y⟩ := two x y; exact p.map_inf x y
  · obtain ⟨T, -, p, x, -⟩ := two x x; exact p.rk_eq x
  · obtain ⟨T, -, p, x, -⟩ := two x x; exact d T ▸ p.d_eq x
  obtain ⟨T, s, n, t⟩ := ex _ t
  choose! T' s' n' o using fun p m => On.exists_countable (w p m).2
  have p := H (Set.union_subset s (Set.iUnion₂_subset s')) (n.union ((List.finite_toSet _).countable.biUnion n'))
  simpa only [d] using p.descent neg (fun q m => ⟨(w q m).1, On.inr (On.inr (On.mono (o q m) (Set.subset_iUnion₂ (s := fun q _ => T' q) q m)))⟩)
    (fun X x => b X ⟨x.1, On.mono x.2 (Set.union_subset l (Set.union_subset s (Set.iUnion₂_subset s')))⟩)
    (t _ (Set.subset_union_left.trans Set.subset_union_right)) lo

theorem point_tr {x} {y : c.Point} (f : V.Fits x) (g : y.General) : Peel.Point (degreeOn ι V S P) (degreeOn ι f.wide S P) 1 (V.tr y x ·) := by
  refine of_countable P l (degreeOn ι f.wide · P) (fun _ => rfl) (fun _ s _ x => ⟨x.1, On.mono x.2 s⟩)
    (fun _ x => let ⟨T, s, n, o⟩ := On.exists_countable x.2; ⟨T, s, n, fun _ s => ⟨x.1, On.mono o s⟩⟩) fun T _ n s => ?_
  have p := Direction.Base.point_tr (P.dir ι V.axes 0) ⟨subset_rfl, n, s, by simp [Weights.WeightsInClass]⟩ f g
  rw [within_eq P subset_rfl, within_eq (V := f.wide) (s := V.axes) P subset_rfl] at p
  convert p using 1; funext X; simp

theorem point_const {Q : L.Sub Unit} (q : c.C Q) (o : On Sᶜ Q) (n : Q ≠ ⊥) :
    Peel.Point (degreeOn ι V S P) ((V.mix ι P).restrict (· ≤ Q.pow ι) bot_le sup_le (fun h _ => inf_le_left.trans h) isClosed_Iic) (rk Q) (· ⊓ Q.pow ι) := by
  refine of_countable P l (fun _ => _) (fun _ => rfl) (fun _ _ _ x => x) (fun _ x => ⟨∅, S.empty_subset, Set.countable_empty, fun _ _ => x⟩) fun T t m s => ?_
  obtain ⟨U, u, k, o⟩ := On.exists_countable o
  let p : Spectator c := .ofConst k n.bot_lt (Class.bot _) q (Class.bot _) o
  have d : Disjoint T p.sites := disjoint_compl_right.mono t u
  have a := Direction.Base.point_times (P.dir ι V.axes 0) ⟨subset_rfl, m, s, by simp [Weights.WeightsInClass]⟩ (Spectator.flat_of_empty (p := p) rfl) d
    (Spectator.union_of_empty rfl (s.trans d.subset_compl_right))
    (Q := (V.mix ι P).restrict (· ≤ Q.pow ι) bot_le sup_le (fun h _ => inf_le_left.trans h) isClosed_Iic) (by rw [P.dir_base _ subset_rfl]; rfl) fun T => by
      rw [P.dir_base _ subset_rfl, Fibres.single_const]
      exact and_congr_right fun h => ⟨le_inf (Vars.mix_C.1 h).2.1, (·.trans inf_le_right)⟩
  rw [within_eq P subset_rfl] at a
  convert a using 1
  · simp [p, Spectator.ε, rk_bot]
  · funext X; simp [p, Spectator.times]

theorem point_grid {F w} {g : Grid c} (n : V.New F w) (d : Disjoint S F.sites) (good : g.Good) (lt : g.ε < w) (k : ℕ) (φ : τ → c.spectrum.N) :
    Peel.Point (degreeOn ι V S P) (n.vars.mix ι ⟨P.p, fun i => Function.update (P.v i) F (φ i), P.pos⟩) (g.ε / F.width)
      fun X => (g.J k F ⊓ n.vars.amb).pow ι ⊔ X ⊓ (F.T w).pow ι := by
  refine of_countable P l (fun _ => _) (fun _ => rfl) (fun _ _ _ x => x) (fun _ x => ⟨∅, S.empty_subset, Set.countable_empty, fun _ _ => x⟩) fun T t m s => ?_
  have a := Direction.Base.point_at (P.dir ι V.axes φ) ⟨subset_rfl, m, s, by simp [Weights.WeightsInClass]⟩ n (d.mono_left t) good lt k
  rw [within_eq P subset_rfl, P.dir_new φ n rfl] at a
  convert a using 1
  funext X
  rw [Fibres.single_atPoint, sup_comm, n.newVars_ambient, ← inf_assoc, pow_inf, inf_comm (V.amb.pow ι)]

end GaussianFoundations.Points.Construction.Flat
