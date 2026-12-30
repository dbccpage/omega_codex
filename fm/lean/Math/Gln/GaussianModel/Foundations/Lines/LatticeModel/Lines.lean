import Gln.GaussianModel.Foundations.Lines.LatticeModel.SubspaceLattice
import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function Space Model
set_option linter.unusedSectionVars false
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {F G : Space Ω} {A A' : Flags Ω}

section
variable {Λ : Type} [Finite Λ] [Nonempty Λ] {E : Λ → Space Ω} [∀ i, Nontrivial (E i).Sub] {S : Set Λ} {i j : Λ}

namespace Model.Chart
theorem isFlag_iff (c : Chart E S F) {u : ℝ → F.Sub} : IsFlag (fun t => c (u t)) ↔ IsFlag u := Space.isFlag_iff c c.le_iff (map_top _)
theorem homogeneous_iff (c : Chart E S F) {u v : ℝ → F.Sub} {X} :
    Homogeneous (fun t => c (u t)) (fun t => c (v t)) (c X) ↔ Homogeneous u v X := forall_congr' fun t => by rw [← c.le_iff (X := X)]; simp [-Chart.le_iff]
theorem pair_total (c : Chart E {i} F) (d : Chart E {j} G) (n u v t) :
    c.pair d n (Flags.total u v t) = total (fun t => c (u t)) (fun t => d (v t)) t := by simp [Flags.total, total]
theorem box_iff (c : Chart E {i} F) (d : Chart E {j} G) (n) {L a b} :
    Box (fun t => c.pair d n (L t)) (fun t => c (a t)) (fun t => d (b t)) ↔ Flags.Box L a b :=
  forall₂_congr fun u v => by rw [← (c.pair d n).le_iff (X := L _)]; simp [-Chart.le_iff]
end Model.Chart

structure Tripod.Models (T : Tripod (Model E) i) (A : Flags Ω) : Prop where
  space : E i = A.space
  deg : T.deg = fun t => leg E i space (A.deg t)
  x : T.x = fun t => leg E i space (A.x t)
  m : T.m = fun t => leg E i space (A.m t)
  isSpace (t) : (A.deg t).IsSpace

variable (E i) in
theorem Flags.IsTripod.exists_models (h : A.IsTripod) (e : E i = A.space) : ∃ T : Tripod (Model E) i, T.Models A := by
  let c := leg E i e
  have r t {a b} (p : 0 ≤ a) (q : 0 ≤ b) := (c.rank_eq _).trans (h.rank t p q); simp only [map_inf] at r
  exact ⟨⟨⟨A.unit, _, _, h.unit_pos, fun _ _ l => c.le_iff.2 (h.mono l), by rw [← map_iSup, h.union, map_top], c.isFlag_iff.2 h.flag_x,
    fun _ => c.lies _, fun _ => c.lies _, fun t a p => by simpa [h.flag_m.top] using r t p le_rfl⟩, _, c.isFlag_iff.2 h.flag_m, fun _ => c.lies _, r⟩,
    e, rfl, rfl, rfl, h.isSpace⟩


namespace Tripod.Models
variable {T : Tripod (Model E) i} {T' : Tripod (Model E) j} (h : T.Models A) (h' : T'.Models A')
include h

theorem unit : T.unit = A.unit := by
  have := T.rank_piece 1 le_rfl
  simp only [T.flag_x.top le_rfl, inf_top_eq, h.deg, Chart.rank_eq] at this
  simp [Flags.unit, this, T.unit_pos.le]

theorem isTripod : A.IsTripod := by
  let c := leg E i h.space
  refine ⟨by simpa [Monotone, h.deg] using T.mono, c.inj.1 (by rw [map_iSup, map_top, ← T.union, h.deg]), h.isSpace, c.isFlag_iff.1 (h.x ▸ T.flag_x),
    c.isFlag_iff.1 (h.m ▸ T.flag_m), h.unit ▸ T.unit_pos, fun t a b p q => ?_⟩
  rw [← c.rank_eq, ← h.unit, ← T.rank_eq t p q, h.deg, h.x, h.m, map_inf, map_inf]

theorem rescale (q : ℝ) (hq : 0 < q) : (T.rescale q hq).Models (A.rescale q) :=
  ⟨h.space, funext fun _ => congrFun h.deg _, funext fun _ => congrFun h.x _, funext fun _ => congrFun h.m _, fun _ => h.isSpace _⟩

theorem about {U : Tripod (Model E) i} {a b} (deg : U.deg = T.deg) (x : U.x = fun t => leg E i h.space (a t))
    (m : U.m = fun t => leg E i h.space (b t)) : U.Models (A.about a b) := ⟨h.space, deg.trans h.deg, x, m, h.isSpace⟩

abbrev pair (n : i ≠ j) : Chart E {i, j} (A.space.tens A'.space) := (leg E i h.space).pair (leg E j h'.space) n

include h'
theorem isGraph_iff (n : i ≠ j) {L} : T.IsGraph T' (fun t => h.pair h' n (L t)) ↔ A.IsGraph A' L := by
  have r c t := (h.pair h' n).rank_eq (L c ⊓ Flags.total A.deg A'.deg t); simp only [map_inf, Chart.pair_total, ← h.deg, ← h'.deg] at r
  have s c := (h.pair h' n).homogeneous_iff (u := Flags.total A.deg A'.deg) (v := Flags.total A.x A'.x) (X := L c)
  simp only [Chart.pair_total, ← h.deg, ← h'.deg, ← h.x, ← h'.x] at s
  have b := (leg E i h.space).box_iff (leg E j h'.space) n (L := L) (a := A.m) (b := A'.m); rw [← h.m, ← h'.m] at b
  constructor <;> intro g
  · exact ⟨(Chart.isFlag_iff _).1 g.flag, fun p => (s _).1 (g.homogeneous p), fun t p => by rw [← r, g.density t p, h.unit, h'.unit], b.1 g.box⟩
  · exact ⟨n, (Chart.isFlag_iff _).2 g.flag, fun _ => Chart.lies _ _, fun p => (s _).2 (g.homogeneous p),
      fun t p => by rw [r, g.density t p, h.unit, h'.unit], b.2 g.box⟩

theorem isStraightGraph_iff (n : i ≠ j) {L} : A.IsStraightGraph A' L ↔ A.IsGraph A' L ∧ T.Straight T' fun t => h.pair h' n (L t) := by
  have s c := (h.pair h' n).homogeneous_iff (u := Flags.total A.deg A'.deg) (v := Flags.total A.m A'.m) (X := L c)
  simp only [Chart.pair_total, ← h.deg, ← h'.deg, ← h.m, ← h'.m] at s
  exact ⟨fun g => ⟨g.1, fun c p => (s c).2 (g.2 p)⟩, fun g => ⟨g.1, fun p => (s _).1 (g.2 _ p)⟩⟩

theorem exists_graph {D} (g : T.IsGraph T' D) : ∃ L, A.IsGraph A' L ∧ D = fun t => h.pair h' g.ne (L t) := by
  choose L e using fun t => (h.pair h' g.ne).exists_eq (g.lies t)
  exact ⟨L, (h.isGraph_iff h' g.ne).1 (by simpa only [e]), (funext e).symm⟩

theorem hasGraph_iff (n : i ≠ j) : T.HasGraph T' ↔ A.HasGraph A' :=
  ⟨fun ⟨_, g⟩ => (h.exists_graph h' g).imp fun _ => And.left, fun ⟨_, g⟩ => ⟨_, (h.isGraph_iff h' n).2 g⟩⟩
end Tripod.Models
end

section
variable {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω} [∀ i, Nontrivial (E i).Sub] {r r' : N}

structure Line.Models (B : Line (Model E) r) (A : Flags Ω) : Prop where
  tripod (k) : (B.tripod k).Models A

variable (A E r) in
theorem Flags.exists_models [A.IsLine] (e : ∀ k, E (r, k) = A.space) : ∃ B : Line (Model E) r, B.Models A := by
  classical
  choose T h using fun k => (IsLine.tripod (A := A)).exists_models E (r, k) (e k)
  obtain ⟨D, g⟩ := IsLine.diagonal (A := A)
  have d k l (n : k ≠ l) : ∃ D, (T k).IsGraph (T l) D ∧ (T k).Straight (T l) D :=
    ⟨_, ((h k).isGraph_iff (h l) (by simpa)).2 g.1, (((h k).isStraightGraph_iff (h l) _).1 g).2⟩
  choose! D g s using d
  refine ⟨⟨A.unit, T, D, fun k => (h k).unit, g _ _, s _ _, fun σ => ?_⟩, ⟨h⟩⟩
  let π := Equiv.Perm.prodExtendRight r σ
  have a k : π (r, k) = (r, σ k) := Equiv.Perm.prodExtendRight_apply_eq ..
  have b i (n : i.1 ≠ r) : π i = i := Equiv.Perm.prodExtendRight_apply_ne σ n i.2
  have c : ∀ i, E (π i) = E i := fun ⟨s, k⟩ => by obtain rfl | n := eq_or_ne s r; exacts [by rw [a, e, e], by rw [b _ n]]
  exact ⟨relabel E π c, by simpa using a, by simpa only [leg_relabel] using b, fun k t => by
    simp only [(h _).deg, (h _).x, (h _).m, relabel_leg π c (a k) (e _) (e _), and_self]⟩

namespace Line.Models
variable {B : Line (Model E) r} {B' : Line (Model E) r'} (h : B.Models A) (h' : B'.Models A')
include h

abbrev leg (k) : Chart E {(r, k)} A.space := Model.leg E (r, k) (h.tripod k).space
abbrev pair {k l} (n : k ≠ l) : Chart E {(r, k), (r', l)} (A.space.tens A'.space) := (h.leg k).pair (h'.leg l) fun e => n (congrArg Prod.snd e)

theorem unit : B.unit = A.unit := (B.unit_eq 0).symm.trans (h.tripod 0).unit
theorem isLine : A.IsLine := by
  have n : (0 : Fin 8) ≠ 1 := by decide
  obtain ⟨D, g, e⟩ := (h.tripod 0).exists_graph (h.tripod 1) (B.isGraph n)
  exact ⟨(h.tripod 0).isTripod, D, ((h.tripod 0).isStraightGraph_iff (h.tripod 1) (B.isGraph n).ne).2 ⟨g, e ▸ B.straight n⟩⟩

theorem diag {D} (g : A.IsGraph A D) {k l} (n : k ≠ l) : B.diag k l = fun t => h.pair h n (D t) :=
  (B.isGraph n).unique (((h.tripod k).isGraph_iff (h.tripod l) _).2 g)

theorem exists_point : ∃ e : A.Point ≃ B.Point, ∀ z k, (e z).step k = fun t => h.leg k (z.step t) := by
  obtain ⟨D, g, -⟩ := h.isLine.diagonal
  have b {D} (g : A.IsGraph A D) {k l} (n : k ≠ l) {u v} :
    Box (B.diag k l) (fun t => h.leg k (u t)) (fun t => h.leg l (v t)) ↔ Flags.Box D u v := by rw [h.diag g n]; exact Chart.box_iff ..
  let f (z : A.Point) : B.Point := ⟨fun k t => h.leg k (z.step t), fun _ => (Chart.isFlag_iff _).2 z.flag, fun _ _ => Chart.lies _ _,
    fun k c p => by rw [Chart.corank_eq, z.corank p, h.unit], fun n => (b g n).2 (z.box g)⟩
  refine ⟨.ofBijective f ⟨fun z z' e => Flags.Point.ext (funext fun t => (h.leg 0).inj.1 (congrArg (·.step 0 t) e)), fun z => ?_⟩, fun _ _ => rfl⟩
  choose u e using fun k t => (h.leg k).exists_eq (z.lies k t)
  have flag k : IsFlag (u k) := (h.leg k).isFlag_iff.1 (by simpa only [e] using z.flag k)
  have corank k {c} (p : 0 ≤ c) : (u k c).corank = .ofReal (B.unit * c) := by rw [← (h.leg k).corank_eq, e, z.corank k p]
  have box {D} (g : A.IsGraph A D) k l (n : k ≠ l) : Flags.Box D (u k) (u l) := (b g n).1 (by simpa only [e] using z.box n)
  have same k : u k = u 0 := by
    obtain ⟨l, n, n'⟩ : ∃ l : Fin 8, 0 ≠ l ∧ k ≠ l := by clear * -; revert k; decide
    obtain ⟨y, p, q⟩ := Line.exists_point n ((b g n).2 (box g k l n')) ((Chart.isFlag_iff _).2 (flag k)) ((Chart.isFlag_iff _).2 (flag l))
      (fun _ => Chart.lies _ _) (fun _ => Chart.lies _ _) (fun _ p => by simpa using corank k p) fun _ p => by simpa using corank l p
    refine funext fun t => (h.leg 0).inj.1 ?_
    have := Line.swap_step B l 0 y l t
    rw [q] at this; simp only [e, Line.swap_step, Equiv.swap_apply_left, p] at this; rw [← this, e]
  exact ⟨⟨u 0, flag 0, fun p => h.unit ▸ corank 0 p, fun g => by simpa only [same 1] using box g 0 1 (by decide)⟩,
    Line.Point.ext (funext₂ fun k t => by rw [← e, same k])⟩

def point : A.Point ≃ B.Point := h.exists_point.choose
theorem step_point (z k) : (h.point z).step k = fun t => h.leg k (z.step t) := h.exists_point.choose_spec z k

include h'
theorem hasGraph_iff : B.HasGraph B' ↔ A.HasGraph A' :=
  ⟨fun g => ((h.tripod 0).hasGraph_iff (h'.tripod 1) (by simp)).1 (g (by decide)), fun g k l n => ((h.tripod k).hasGraph_iff (h'.tripod l) (by simp [n])).2 g⟩

theorem box_iff {k l} (n : k ≠ l) {L a b} :
    Box (fun t => h.pair h' n (L t)) ((h.point a).step k) ((h'.point b).step l) ↔ Flags.Box L a.step b.step := by
  rw [step_point, step_point]; exact Chart.box_iff ..
end Line.Models

variable (A : N → Flags Ω) [∀ r, (A r).IsLine]

instance (i) : (![] i : Flags Ω).IsLine := i.elim0
instance {n} {B : Flags Ω} {A : Fin n → Flags Ω} [B.IsLine] [∀ i, (A i).IsLine] (i) : (Matrix.vecCons B A i).IsLine :=
  i.cases ‹_› fun k => by rw [Matrix.cons_val_succ]; infer_instance

abbrev Model.Rows : Type := Model fun i : N × Fin 8 => (A i.1).space
def Model.line (r) : Line (Rows A) r := ((A r).exists_models (fun i : N × Fin 8 => (A i.1).space) r fun _ => rfl).choose
theorem Model.models (r) : (line A r).Models (A r) := ((A r).exists_models (fun i : N × Fin 8 => (A i.1).space) r fun _ => rfl).choose_spec
end

namespace Flags
variable (j : SitedFieldEmbedding Ω Ω')

theorem IsGraph.unique {L L'} (h : A.IsTripod) (h' : A'.IsTripod) (g : IsGraph A A' L) (g' : IsGraph A A' L') : L = L' := by
  have := h.nontrivial; have := h'.nontrivial
  obtain ⟨T, m⟩ := h.exists_models ![A.space, A'.space] 0 rfl
  obtain ⟨T', m'⟩ := h'.exists_models ![A.space, A'.space] 1 rfl
  exact funext fun t => (Chart.inj _).1 (congrFun (((m.isGraph_iff m' zero_ne_one).2 g).unique ((m.isGraph_iff m' zero_ne_one).2 g')) t)

theorem IsGraph.exists_map {L'} (h : A.IsTripod) (h' : A'.IsTripod) (g : IsGraph (A.map j) (A'.map j) L') :
    ∃ L, IsGraph A A' L ∧ L' = fun c => Sub.map₂ j (L c) := by
  have := h.nontrivial; have := h'.nontrivial
  let E := ![A.space, A'.space]; let E' i := (E i).map j
  obtain ⟨T, m⟩ := ((isTripod_map j).2 h).exists_models E' 0 rfl
  obtain ⟨T', m'⟩ := ((isTripod_map j).2 h').exists_models E' 1 rfl
  have o {i F} (a : E i = F) a' (X : F.Sub) := (leg_mem_range (E' := E') j (fun _ => rfl) a a').2 ⟨X, rfl⟩
  have p := T.ground_graph T' (extend E E' j fun _ => rfl).isGround
    (fun t => by rw [m.deg, m.x, m.m]; exact ⟨o rfl _ _, o rfl _ _, o rfl _ _⟩) (fun t => by rw [m'.deg, m'.x, m'.m]; exact ⟨o rfl _ _, o rfl _ _, o rfl _ _⟩)
  rw [← ((m.isGraph_iff m' zero_ne_one).2 g).eq_graph] at p
  choose L e using fun c => (pair_mem_range (E := E) (F := A.space) (G := A'.space) j _ rfl rfl m.space m'.space _).1 (p c)
  exact ⟨L, (isGraph_map j).1 (by simpa only [e]), (funext e).symm⟩

theorem hasGraph_map (h : A.IsTripod) (h' : A'.IsTripod) : HasGraph (A.map j) (A'.map j) ↔ HasGraph A A' :=
  ⟨fun ⟨_, g⟩ => (g.exists_map j h h').imp fun _ => And.left, fun ⟨_, g⟩ => ⟨_, (isGraph_map j).2 g⟩⟩

theorem isLine_map : (A.map j).IsLine ↔ A.IsLine := by
  refine ⟨fun ⟨h, _, g⟩ => ?_, fun _ => inferInstance⟩
  rw [isTripod_map] at h
  obtain ⟨D, -, rfl⟩ := g.1.exists_map j h h
  exact ⟨h, D, (isStraightGraph_map j).1 g⟩

variable [A.IsLine]

@[simps] def Point.map (z : A.Point) (j : SitedFieldEmbedding Ω Ω') : (A.map j).Point where
  step c := (z.step c).map j
  flag := by simpa using z.flag
  corank p := by simpa using z.corank p
  box g := by obtain ⟨D, h, rfl⟩ := g.exists_map j IsLine.tripod IsLine.tripod; exact (box_map j).2 (z.box h)

theorem Point.map_injective : Injective fun z : A.Point => z.map j :=
  fun _ _ e => Point.ext (funext fun c => (Sub.map_inj j).1 (congrArg (·.step c) e))

theorem Point.exists_map (z : (A.map j).Point) (h : ∀ c, ∃ X : A.space.Sub, X.map j = z.step c) : ∃ a : A.Point, a.map j = z := by
  choose u e using h
  exact ⟨⟨u, (Sub.isFlag_map j).1 (by simpa only [e] using z.flag), fun p => by simpa [← e] using z.corank p,
    fun g => (box_map j).1 (by simpa only [e] using z.box ((isGraph_map j).2 g))⟩, Point.ext (funext e)⟩

end Flags
end GaussianFoundations.Lines
