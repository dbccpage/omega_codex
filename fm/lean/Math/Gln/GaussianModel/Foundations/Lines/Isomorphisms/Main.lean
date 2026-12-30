import Gln.GaussianModel.Foundations.Lines.Isomorphisms.Graphs
import Gln.GaussianModel.Foundations.Lines.Isomorphisms.StraightGraph
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

namespace GaussianFoundations.Lines
open Galois Isom Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' B : Flags Ω} {S : Space Ω} {a : ℝ} {L : ℝ → (A.space.tens A'.space).Sub}
  {φ : A.space.Sub → B.space.Sub}

namespace Isom

theorem carries_act (g : A.Iso A') : Carries 1 (A.times g.S) (A'.times g.S') (act g.iso) :=
  ⟨acts_act _, funext fun t => ((takes_iff _).1 (g.deg t)).symm, funext fun t => ((takes_iff _).1 (g.x t)).symm,
    funext fun t => ((takes_iff _).1 (g.m t)).symm⟩

theorem Carries.exists_graph (c : Carries a A B φ) (g : A.IsGraph A' L) :
    ∃ M, B.IsGraph A' M ∧ ∀ u v, Flags.Box M (fun t => φ (u t)) v ↔ Flags.Box L u v :=
  let ⟨_, h⟩ := c.tens (.refl A'.space); ⟨_, h.isGraph c (.refl A') g, fun _ _ => h.box c.toScaled (.refl _)⟩

theorem IsTens.exists_point {Φ D} (h : IsTens a a φ φ Φ) (c : Scaled a φ) (t : B.IsTripod) (u : B.unit = a * A.unit) (g : A.IsGraph A D)
    (g' : B.IsGraph B fun t => Φ (D t)) (z : A.Point) : ∃ w : B.Point, w.step = fun t => φ (z.step t) :=
  ⟨⟨_, c.flag z.flag, fun p => by rw [c.corank, z.corank p, u, mul_assoc, ENNReal.ofReal_mul c.pos.le],
    fun k => g'.unique t t k ▸ (h.box c c).2 (z.box g)⟩, rfl⟩

theorem Carries.exists_point [A.IsLine] [B.IsLine] (c : Carries a A B φ) (z : A.Point) : ∃ w : B.Point, w.step = fun t => φ (z.step t) :=
  let ⟨_, d⟩ := IsLine.diagonal (A := A); let ⟨_, h⟩ := c.tens c.toActs
  h.exists_point c.toScaled IsLine.tripod c.unit d.1 (h.isGraph c c d.1) z

theorem Carries.point_surjective [A.IsLine] [B.IsLine] (c : Carries a A B φ) (w : B.Point) : ∃ z : A.Point, w.step = fun t => φ (z.step t) := by
  obtain ⟨D, d, -⟩ := IsLine.diagonal (A := A)
  obtain ⟨M, g, b⟩ := c.exists_graph d
  obtain ⟨e, box⟩ := exists_equiv g
  obtain ⟨v, s⟩ := c.exists_point (e w)
  obtain rfl := e.injective ((box v (e w)).1 (s ▸ (b ..).2 ((e w).box d)))
  exact ⟨_, s⟩

end Isom

theorem Space.HasRank.pos (h : S.HasRank a) : 0 < a :=
  have := h.1.nontrivial
  ENNReal.ofReal_pos.1 (h.2 ▸ pos_iff_ne_zero.2 (by simp))

theorem exists_hasRank (rich : (⊤ : SubField Ω).Rich) (pos : 0 < a) : ∃ Q : Space Ω, Q.HasRank a := by
  obtain ⟨n, l⟩ := exists_nat_gt a
  have o := pos.trans l
  obtain ⟨X, -, -, e⟩ := Class.Ample.exists_rk (P := (⊤ : Class Ω)) (t := a / n) ⟨⟨Class.closed_top, fun _ _ => id⟩, rich.packings⟩
    Set.countable_empty (by positivity) ((div_le_one o).2 l.le)
  let Q : Space Ω := ⟨Fin n, ⊥, .of id (X.pow (Fin n)), bot_le⟩
  have r : (⊤ : Q.Sub).rank = .ofReal a := by
    change (Ind.of id (X.pow (Fin n))).excess ⊥ = _
    rw [Ind.excess_of, Ind.part_bot Function.injective_id]; congr 1
    simp [exc, e, rk_bot]; field_simp
  refine ⟨Q, ⟨inferInstanceAs (Finite (Fin n)), fun h => ?_⟩, r⟩
  rw [show (⊤ : Q.Sub) = ⊥ from Subtype.ext h.symm, Space.Sub.rank_bot] at r
  exact (ENNReal.ofReal_pos.2 pos).ne r

namespace Flags

theorem StrictlyIsomorphic.isomorphic : StrictlyIsomorphic A A' → Isomorphic A A' := fun ⟨_, _, _, j, g, _⟩ => ⟨_, _, _, j, ⟨g⟩⟩

theorem IsStraightGraph.isomorphic (g : IsStraightGraph A A' L) (rich : (⊤ : SubField Ω).Rich) (h : A.IsTripod) (h' : A'.IsTripod) :
    StrictlyIsomorphic A A' :=
  isomorphic_of_shifts rich h h' (fun δ _ => (remainder h h' g.1 δ).1) (fun δ _ => (remainder h h' g.1 δ).2) fun δ _ =>
    (remainder (isTripod_flip h) (isTripod_flip h') (isGraph_flip h h' g) δ).2

variable [A.IsLine] [A'.IsLine]

theorem Iso.exists_graph (g : Iso A A') :
    ∃ L, IsGraph A' A L ∧ ∀ (z : A.Point) (z' : A'.Point), g.Takes z.step z'.step ↔ Box L z'.step z.step := by
  have := isLine_times A g.spectators.1; have := isLine_times A' g.spectators.2
  have c := carries_times g.spectators.1 A; have c' := carries_times g.spectators.2 A'
  obtain ⟨D, d, -⟩ := IsLine.diagonal (A := A)
  obtain ⟨_, g₁, b₁⟩ := c.exists_graph d
  obtain ⟨_, g₂, b₂⟩ := (carries_act g).exists_graph g₁
  obtain ⟨L, l⟩ := (hasGraph_times A' g.spectators.2).symm.trans ⟨_, g₂⟩
  obtain ⟨_, g₃, b₃⟩ := c'.exists_graph l
  obtain rfl := g₂.unique IsLine.tripod IsLine.tripod g₃
  obtain ⟨e, box⟩ := exists_equiv g₂
  refine ⟨L, l, fun z z' => ?_⟩
  obtain ⟨u, s⟩ := c.exists_point z
  obtain ⟨v, t⟩ := (carries_act g).exists_point u
  obtain ⟨w, r⟩ := c'.exists_point z'
  have : e v = z := by rw [← box, t, b₂, s, b₁]; exact z.box d
  rw [← b₃, ← r, box]; conv_rhs => rw [← this, e.apply_eq_iff_eq, eq_comm]
  simp only [Point.ext_iff, t, s, r, funext_iff, Map.Takes, takes_iff]

theorem Isomorphic.hasGraph : Isomorphic A A' → HasGraph A A' := fun ⟨_, _, _, j, ⟨g⟩⟩ =>
  ((hasGraph_map j IsLine.tripod IsLine.tripod).1 (g.exists_graph.imp fun _ => And.left)).symm

theorem HasGraph.strict (h : HasGraph A A') (rich : (⊤ : SubField Ω).Rich) : StrictlyIsomorphic A A' :=
  h.choose_spec.isStraightGraph.isomorphic rich IsLine.tripod IsLine.tripod

theorem HasGraph.isomorphic (h : HasGraph A A') (rich : (⊤ : SubField Ω).Rich) : Isomorphic A A' := (h.strict rich).isomorphic

theorem proposition42 (A : Flags Ω) [A.IsLine] : A.LineUniquenessAndRescaling where
  unique := IsGraph.unique IsLine.tripod IsLine.tripod
  straight := IsGraph.isStraightGraph
  hasGraph := Isomorphic.hasGraph
  isomorphic rich h := h.strict rich
  symm := .symm
  trans := .trans
  rescale := isLine_rescale A
  space := exists_hasRank
  ofHasRank h := by
    have p := h.pos
    obtain ⟨s, r⟩ := h
    have := isLine_times A s
    refine ⟨isLine_rescale _ p, ?_, hasGraph_rescale p (hasGraph_times A s)⟩
    rw [this.tripod.unit_rescale p, (carries_times s A).unit, size, r, ENNReal.toReal_ofReal p.le, mul_div_cancel_left₀ _ p.ne']

theorem Symmetry.exists_point (g : A.Symmetry) (z : A.Point) : ∃ w : A.Point, g.Takes z.step w.step := by
  have := isLine_times A g.spectators.1; have := isLine_times A g.spectators.2
  obtain ⟨D, D', d, d', e⟩ := g.diagonal
  obtain ⟨Φ, h, k⟩ := exists_tensTakes g.iso g.iso
  obtain rfl := funext fun c => (k ..).1 (e c)
  obtain ⟨u, s⟩ := (carries_times g.spectators.1 A).exists_point z
  obtain ⟨v, t⟩ := h.exists_point (A := A.times g.S) (B := A.times g.S') (act_spec _).1 this.tripod
    (by simp only [unit, ← (takes_iff _).1 (g.deg 1), (act_spec _).1.rank]; simp) d d' u
  obtain ⟨w, r⟩ := (carries_times g.spectators.2 A).point_surjective v
  exact ⟨w, by simpa only [t, s, funext_iff, Map.Takes, takes_iff] using r⟩

theorem Symmetry.exists_iso (g : A.Symmetry) :
    ∃ b c : A.Point, b ≠ c ∧ ∃ h : Iso A (A.about b.step c.step), ∀ u v, h.Takes u v ↔ g.Takes u v := by
  obtain ⟨u, v, n, x, m⟩ := exists_points A
  obtain ⟨b, p⟩ := g.exists_point u
  obtain ⟨c, q⟩ := g.exists_point v
  refine ⟨b, c, fun e => n (Point.ext (funext fun t => ?_)), ⟨⟨_, _, g.spectators, g.iso, g.deg⟩, x ▸ p, m ▸ q⟩, fun _ _ => .rfl⟩
  exact (scaled_times g.spectators.1 _).injective ((act g.iso).injective (((takes_iff _).1 (p t)).trans (e ▸ ((takes_iff _).1 (q t)).symm)))

theorem Iso.exists_symmetry {b c : A.Point} (h : Iso A (A.about b.step c.step)) (n : b ≠ c) :
    ∃ g : A.Symmetry, (h.IsStrict → g.IsStrict) ∧ ∀ u v, h.Takes u v ↔ g.Takes u v := by
  obtain ⟨D, d, -⟩ := IsLine.diagonal (A := A)
  obtain ⟨D₁, d₁, -⟩ := (isLine_times A h.spectators.1).diagonal
  obtain ⟨Φ, p, k⟩ := exists_tensTakes h.iso h.iso
  have s := carries_times h.spectators.2
  obtain ⟨Ψ, q⟩ := (s A).tens (s A).toActs
  have t := isTripod_times (isLine_about n).tripod h.spectators.2
  have e := (p.isGraph (carries_act h) (carries_act h) d₁).unique t t (q.isGraph (s (A.about _ _)) (s (A.about _ _)) (d.about n).1)
  exact ⟨⟨⟨_, _, h.spectators, h.iso, h.deg⟩, _, _, d₁, q.isGraph (s A) (s A) d, fun c => (k ..).2 (congrFun e c)⟩, id, fun _ _ => .rfl⟩

end Flags
end GaussianFoundations.Lines
