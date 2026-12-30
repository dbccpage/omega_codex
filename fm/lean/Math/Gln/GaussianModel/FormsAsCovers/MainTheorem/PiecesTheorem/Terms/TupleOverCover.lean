import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.RowInequalities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BoundedDegreeWords

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Closed

variable {P : Type} [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h u : Deg H} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows}

namespace Piece
section
variable {R : Type} [OpField R] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} (V : Piece N Z ω o h n) (p : V.inner.Poles N.splits)

abbrev letters : Set (Op A.L) := (V.plain p).ops ∩ Sites.polar V.G

def HasPole (x : Op A.L) : Prop := ∃ u s, (p.Mem u 1 ∧ 0 ≤ u.1) ∧ V.G.IsPolar u x s

structure HasAdmissiblePoles : Prop where
  ratio {x} : x ∈ (V.plain p).ops → ∃ w c, x * (w * c) = x ∧ c * w = w * c ∧ V.HasPole p c ∧ V.HasPole p (x * c) ∧ V.HasPole p (w * c)
  unit : p.Mem (T.deg 1) 1
  spans : Spanning (V.plain p) ((V.plain p).ops ∩ Sites.polar V.G)

variable {V p} (fair : V.HasAdmissiblePoles p)

theorem rk_pole (m : p.Mem u 1) {a : Deg H} (c k) : Mx.rk (V.R (a + u) k).P = Mx.rk (V.R a c).P := by
  have j := Inner.Poles.joins m c
  obtain ⟨W, -, f, e⟩ := p.inv m c
  rw [← Sites.rk_one V.R, ← Sites.rk_one V.R]; apply le_antisymm
  · rw [← e, ← mul_one (fun _ : ℕ × ℕ × ℕ => (1 : Subring.center Y.Ring).1), ← V.inner.mul (.one c) j]; exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  rw [← f, ← one_mul (fun _ : ℕ × ℕ × ℕ => (1 : Subring.center Y.Ring).1), ← V.inner.mul j (.one k)]; exact (Mx.rk_mul_le_right ..).trans (Mx.rk_mul_le_left ..)

theorem size_le (m : p.Mem u 1) (i) : ⌈T.limit V.Q (ω.deg d h i + o)⌉₊ ≤ 1 ∧ ⌈T.limit V.Q (ω.deg d h i + u + o)⌉₊ ≤ 1 :=
  have e (a c) := (V.R a c).generates.limit_eq (V.R a c).1.1
  ⟨V.one i, by rw [e _ (Inner.Poles.joins m (V.G.isConvex i)).2, rk_pole m (V.G.isConvex i), ← e]; exact V.one i⟩

include fair

theorem HasAdmissiblePoles.injects : Sites.Injects V.R := fun _ c => (p.inv fair.unit c).imp fun _ h => h.2.1

omit fair in
theorem isPolar_entry {i l s} {x : Matrix (Fin (V.inner.n (ω.deg d h i))) (Fin (V.inner.n (ω.deg d h l))) (Op A.L)} (m : p.Mem u 1) (pos : 0 ≤ u.1) (one : V.inner.act _ (ω.deg d h i) 1 * x = x)
    (j : Joins (ω.deg d h l) (ω.deg d h i + u) s) (e : V.inner.act (ω.deg d h i) (ω.deg d h i + u) 1 * x = V.inner.act _ _ s) :
    V.G.IsPolar u ((V.G.row i * x * V.G.col l) () ()) (.single i l s) := by
  have zero := V.G.isPolar_fold (p.isConvex m) pos 0
  have val (a b) : V.G.tile a b ((V.G.row i * x * V.G.col l) () ()) = V.G.tile a i 1 * x * V.G.tile l b 1 := Matrix.ext fun _ _ => by
    simp only [Inner.Folding.tile, AddMonoidHom.mk'_apply, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, one_mul]; rfl
  have unit (a b) := V.G.fold.map_one ▸ V.G.tile_fold 1 a b
  have off {a b} (n : a ≠ b) : V.G.tile a b 1 = 0 := by
    rw [unit, Subring.coe_one, Matrix.one_apply_ne n]; exact (V.G.tile_fold 0 a b).symm.trans (by rw [map_zero, map_zero])
  intro a b
  rw [val, Matrix.single_apply]; split
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    rw [unit, unit, Subring.coe_one, Matrix.one_apply_eq, Matrix.one_apply_eq, one, ← Matrix.mul_assoc]
    exact ⟨j, (congrArg (· * _) e).trans ((V.inner.mul (.one j.1) j).trans (by rw [mul_one]))⟩
  refine ⟨(zero a b).1, .trans ?_ (zero a b).2⟩
  rw [map_zero, map_zero]
  obtain n | n := not_and_or.1 ‹_›
  exacts [by rw [off (Ne.symm n), Matrix.zero_mul, Matrix.zero_mul], by rw [off n, Matrix.mul_zero]]

omit fair in
theorem exists_polar (all : ∀ {u y}, p.Mem u y → y = 1 ∧ 0 ≤ u.1) {x} : x ∈ (V.plain p).ops → ∃ u s, p.Mem u 1 ∧ V.G.IsPolar u x s := by
  rintro (⟨s, rfl⟩ | ⟨i, l, x, ⟨-, one, u, y, s, m, j, e⟩, rfl⟩)
  · exact ⟨_, _, p.one, V.G.isPolar_fold (p.isConvex p.one) le_rfl s⟩
  obtain ⟨rfl, pos⟩ := all m
  exact ⟨u, _, m, isPolar_entry m pos one j e⟩

omit fair in
theorem exists_fresh {U} : (V.tuple p).IsSub U → ∃ S : Set Site, S.Countable ∧ ∀ s ∈ Inner.Folding.fresh Y (ω.level d · • h) S, Keeps (V.cast.G.fold s) U := by
  rintro ⟨S, k⟩
  exact ⟨N.site ⁻¹' S, k.1.preimage N.site.injective, fun s m => k.keeps _ (.inl (V.range_cast ▸ ⟨s, rfl⟩)) <|
    (V.cast.G.lies_fold m).mono (Set.union_subset (Set.subset_union_left.trans k.2.subset_compl_right) (Set.image_preimage_subset _ Sᶜ))⟩

omit fair in
theorem level_cast {Ω : Type} [OpField Ω] {φ : R →ₒ Ω} (Γ : Standard Ξ φ T.reserved) : Sites.level Γ V.cast.G = Sites.level Γ V.G := by
  have {deg'} (e : ω.deg d h = deg') : Sites.level Γ (e ▸ V.G : V.inner.Folding deg') = Sites.level Γ V.G := by subst e; rfl
  exact this _

end

variable {P₀ : Type} {d₀ : ℕ} [FormsAsCovers.Graph.Meets d₀ P₀] {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i : Op (Far.Const L) →ₒ Y.C}
  {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : CoverField L} [IsCover F] {Φ : Floor H f home F} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite}
  {V : Piece (Φ.sites z count apart inf) Z ω o h n} {p : V.inner.Poles (Φ.sites z count apart inf).splits} (fair : V.HasAdmissiblePoles p) {l : ℝ}

variable (V) in
theorem settled_of_lt_mul_sq (m : p.Mem (Φ.baseComparison₃.deg 1) 1) {r t : ℝ} {w : ℕ} (le : r ≤ t) (k : ∀ i, ∀ s ≤ (1 : ℕ),
    dim V.Q (ω.level d i • h + s • Φ.baseComparison₃.deg 1 + o + Φ.baseComparison₃.deg (w, w)) < (r + Mx.rk (V.R _ (V.cast.G.isConvex i)).P) * w ^ 2) : IsBase.Settled V.G (Φ.baseComparison₃.isConvex zero_le_one) w t := fun i => by
  have (a c) (e : ω.level d i • h = a) (s : ℕ) (l : s ≤ 1) : dim V.Q (a + s • Φ.baseComparison₃.deg 1 + o + Φ.baseComparison₃.deg (w, w)) < (t + Mx.rk (V.R a c).P) * w ^ 2 := by
    subst e; exact (k i s l).trans_le (by gcongr)
  specialize this _ (V.G.isConvex i) (congrFun (ω.deg_eq h) i).symm
  exact ⟨by simpa only [zero_nsmul, add_zero] using this 0 zero_le_one, by simpa only [one_nsmul, rk_pole m (V.G.isConvex i)] using this 1 le_rfl⟩

theorem group_eq : (V.tuple p).group = (home.hosts.action z).fixing (Closed.square F home.k home.σ) := by
  have e (g) (x : Op home.Ω) : (home.hosts.banded z).act g x = x ↔ home.hosts.action z g⁻¹ x.graph = x.graph := Op.graph_inj.symm.trans (Eq.congr_left (Op.graph_map (home.hosts.action z g⁻¹).toHom x))
  refine le_antisymm (fun g (m : g ∈ home.group F z) => ?_) fun g m x k => (e g x).2 (Subgroup.inv_mem _ m k)
  have le := Counted.le_of_graphs home.k (S := Closed.square F home.k home.σ) (T := (home.hosts.action z).fixedBy (home.group F z))
    (fun a => le_sup_left (a := home.k) ((Grand.Volume.const_iff _).2 ⟨a, rfl⟩)) fun x k => (home.hosts.action z).fixedBy_apply.2 fun g m => inv_inv g ▸ (e g⁻¹ x).1 ((home.group F z).inv_mem m x k)
  exact fun _ _ _ k => (home.hosts.action z).fixedBy_apply.1 (le k) g m

def HasAdmissiblePoles.over (closed) (fixed : (home.hosts.action z).fixedBy ((home.hosts.action z).fixing (Closed.square F home.k home.σ)) = Closed.square F home.k home.σ)
    (mem : l / (d + 1) ∈ Set.Icc 0 4) : (tames home.hosts z count apart closed tripleUltrafilter).Over (V.tuple p) F where
  closed := group_eq (V := V) (p := p) ▸ (home.hosts.action z).isClosed_fixing _
  fixed := group_eq (V := V) (p := p) ▸ fixed
  mem m := by
    have inner {x} : V.HasPole p x → home.hosts.isGeneric.inner F tripleUltrafilter (OpHom.ofFEmb (IsGeneric.whole tripleUltrafilter home.hosts.isGeneric).incl x).graph := by
      rintro ⟨_, _, ⟨k, pos⟩, e⟩; exact IsBase.polar_inner V.G (p.isConvex k) pos (fun i => (p.inv k (V.G.isConvex i)).imp fun _ h => h.2.1) (size_le k) e
    obtain ⟨w, c, e, comm, a, b, k⟩ := fair.ratio m
    replace e := congrArg (OpHom.ofFEmb (IsGeneric.whole tripleUltrafilter home.hosts.isGeneric).incl) e
    replace comm := congrArg (OpHom.ofFEmb (IsGeneric.whole tripleUltrafilter home.hosts.isGeneric).incl) comm
    replace k := Class.relComp _ (Class.relComp _ (inner b) (Class.relSymm _ (inner a))) (inner k)
    simp only [map_mul] at e k comm
    rw [graph_right e comm] at k; simpa only [graph_ofFEmb] using! k
  row := V.row
  row_mem b := (V.row_spec b).imp_left .inl
  l := l / (d + 1)
  l_mem := mem

variable (V) in
structure StandardDividingLine (C : ℕ → ℕ) where
  {Ω : Type}
  [field : OpField Ω]
  {ψ : Φ.U.F →ₒ Ω}
  line : Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved
  divided (k : ℕ) : IsBase.Divided V.G line (1 / (k + 1)) (C k)
  const : IsBase.HasConstants V.G line

attribute [instance] StandardDividingLine.field

theorem HasAdmissiblePoles.excess_eq (closed fixed) (mem : l / (d + 1) ∈ Set.Icc 0 4) (U) : (fair.over closed fixed mem).frame.excess U = V.excess l U := rfl

set_option maxHeartbeats 800000 in
theorem HasAdmissiblePoles.exists_decided (closed fixed) (mem : l / (d + 1) ∈ Set.Icc 0 4) {k₀ : Lin} [Ranked k₀] {ι : Type} [Fintype ι] (hard : Emb k₀ home.k.lin) {c N w C : ℕ} {θ γ ζ ε : ℝ}
    (all : Decides F k₀ ι rows shared (Fintype.card (Finset (Fin (d + 1)) × ω.Idx)) c θ γ ζ N) (ε0 : 0 ≤ ε) (four : 4 ≤ C) (w0 : 0 < w)
    (cv : Limit.IsConvex h.1) (thin : ∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, (Φ.baseComparison₃.deg 1).1 p < U p + h.1 p)
    (settled : IsBase.Settled V.G (Φ.baseComparison₃.isConvex zero_le_one) w (522 * Fintype.card (Finset (Fin (d + 1)) × ω.Idx) ^ 2 * N + 2 : ℝ)⁻¹) (a : ι → _)
    (letters : ∀ j, a j ∈ V.letters p ∧ Lies (rows ∪ shared) (a j)) : letI O := fair.over closed fixed mem
    ∃ b ≤ N, ∃ R, Decided O.frame a (fun j => (letters j).imp_left And.left) R c θ γ ζ (1 / (b + 1)) ∧
      ∀ {Ω' : Type} [OpField Ω'] {ψ : Φ.U.F →ₒ Ω'} (line : Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved), IsBase.Divided V.G line ε C ∧ IsBase.HasConstants V.G line →
      ∀ U, IsShallow R c ζ U →
      ∃ T, FormsAsCovers.Labels.Built (Sites.level line V.cast.G (2 ^ N * C * (N + 1) * w)) c T ∧ dist (O.frame.j U) T ≤ ζ + 5 * (4 ^ N * ε) * (3 ^ c - 1) := by
  have : IsChain Y (ω.deg d h) := ω.deg_eq h ▸ Ends.isChain cv (fun c => (thin c).imp fun p => (Φ.baseComparison₃.nonneg zero_le_one p).trans_lt) _
  have fold {x} (m : x ∈ Set.range V.G.fold) : x ∈ (V.plain p).ops ∩ Sites.polar V.G :=
    ⟨.inl m, m.elim fun s e => ⟨_, e ▸ V.G.isPolar_fold (Φ.baseComparison₃.isConvex zero_le_one) (Φ.baseComparison₃.nonneg zero_le_one) s⟩⟩
  obtain ⟨b, le, R, decided, near⟩ := IsBase.exists_decided V.G hard fair.injects (size_le fair.unit) (fun i j s m => by
      rw [ω.deg_eq] at m ⊢
      obtain lt | le := lt_or_ge (ω.level d i) (ω.level d j)
      · exact Ends.seq_null cv thin lt m ▸ zero_mem _
      refine Free.seq_mem m ?_
      beta_reduce; rw [add_sub_right_comm, sub_eq_add_neg, ← sub_nsmul _ le]
      exact Divisors.add_mem (nsmul_mem (S := (convex P).Convex) cv _) (Φ.baseComparison₃.isConvex zero_le_one)) four w0 settled ε0 (fair.over closed fixed mem) a
    (fun j => (letters j).imp_left And.left) (T := (V.plain p).ops ∩ Sites.polar V.G) Set.inter_subset_left Set.inter_subset_right
    ⟨fold ⟨1, V.G.fold.map_one⟩, fun b => fold (V.row_spec b).1, fold (V.G.fold.range.mul_mem ⟨_, rfl⟩ (sub_mem (OneMemClass.one_mem _) (V.unit_mem 0 0))), fun j => (letters j).1⟩ fair.spans all
  refine ⟨b, le, R, decided, fun line div U k => k.elim fun S k => (near line div S k.1).imp fun T e => ⟨by rw [V.level_cast line, mul_assoc, mul_assoc]; exact e.1, (dist_triangle ..).trans (add_le_add ?_ e.2)⟩⟩
  simpa using k.2

end FormsAsCovers.Summit.Prime.Term.Piece
