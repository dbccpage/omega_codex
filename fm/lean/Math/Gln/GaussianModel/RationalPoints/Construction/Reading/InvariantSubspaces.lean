import Gln.GaussianModel.RationalPoints.Construction.Reading.Coordinates
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.OperatorRingPoints

noncomputable section
namespace GaussianFoundations.Points.LPoint
open Lin.Sub Module Variety
variable {k : Type} [Field k] [Ground k] {ι X Y : Type} [Finite ι] [Variety k X] [Variety k Y] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]

def Preserves (P : LPoint X L) (G : L.Sub Unit) : Prop := ∀ j, rk (P.lines j ⊓ G.pow _) = rk G

def Splits (P : LPoint X L) (R : Subalgebra k (End k L.M)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Fintype κ] (f : Matrix κ ι k) ⦃E : X → Submodule k (ι → k)⦄ ⦃F⦄, Subbundle E → Subbundle F → (∀ p, (E p).map (actₗ k f) = F p) →
    ∃ m : ι → κ → End k L.M, (∀ i a, m i a ∈ R) ∧ ∀ v : κ → L.M, (fun i => ∑ a, m i a (v a)) ∈ P E ∧ (v ∈ P F → (act f fun i => ∑ a, m i a (v a)) = v)

omit [Ranked L] in
theorem Splits.map {P : LPoint X L} {R} (h : P.Splits R) {φ : X → Y} (m : Morphism φ) : (P.map φ).Splits R := fun _ _ _ _ f _ _ a b e => by
  simpa only [P.map_apply m a, P.map_apply m b] using h f (m.pull a) (m.pull b) fun _ => e _

omit [Ranked L] in
theorem mem_keepers {P : LPoint X L} [P.Full] {r} (h : ∀ j, r ∈ (P.lines j).stabilizerSubalgebra k) (E : X → Submodule k (ι → k)) : r ∈ (P E).stabilizerSubalgebra k :=
  fun _ m => VPoint.MapsTo.of_line (P := P.toV) (Q := P.toV) (by simp) h m

omit [Ground k] [Ranked L] in
theorem sum_mem_pow {κ : Type} [Fintype κ] {G : L.Sub Unit} {m : ι → κ → End k L.M} (h : ∀ i a, m i a ∈ G.stabilizerSubalgebra k) {v} (n : v ∈ G.pow κ) :
    (fun i => ∑ a, m i a (v a)) ∈ G.pow ι := mem_pow.2 fun i => fun_sum_mem fun a _ => h i a _ (mem_pow.1 n a)

variable [Uncountable k] {P : LPoint X L} [P.Full] {G G' : L.Sub Unit} {E : X → Submodule k (ι → k)} {φ ψ : X → M k}

theorem commute_ring (m : Morphism φ) (n : Morphism ψ) {a b} (p : a ∈ (P.point φ).ring) (q : b ∈ (P.point ψ).ring) : _root_.Commute a b := by
  refine Point.commute_ring ?_ p q
  have := P.rk_tens (m.pull .line) (n.pull .line)
  rwa [← P.point_line m, ← P.point_line n, Point.rk_line, Point.rk_line, mul_one] at this

theorem ring_le_keepers (m : Morphism φ) (E : X → Submodule k (ι → k)) : (P.point φ).ring ≤ (P E).stabilizerSubalgebra k := fun _ h =>
  mem_keepers (fun j => by rw [lines, ← P.point_line (.proj j)]; exact Point.mem_keepers.2 fun _ a => commute_ring (.proj j) m a h) E

open scoped IsMulCommutative in
theorem splits {R} (h : ∀ j, (P.point (proj · j)).ring ≤ R) : P.Splits R := by
  let Q j := P.point (proj · j)
  let A := Algebra.adjoin k (⋃ j, ((Q j).ring : Set (End k L.M)))
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin k <| by
    rintro _ ⟨_, ⟨i, rfl⟩, a⟩ _ ⟨_, ⟨j, rfl⟩, b⟩; intros; exact commute_ring (.proj i) (.proj j) a b
  have l {j r} (m : r ∈ (Q j).ring) : r ∈ A := Algebra.subset_adjoin (Set.mem_iUnion_of_mem j m)
  let z : Coords (Idx X) A := ⟨fun j => ⟨_, l (Q j).s_mem⟩, fun j => ⟨_, l (Q j).t_mem⟩, fun j => ⟨_, l (Q j).y_mem⟩,
    fun j => Subtype.ext (by simpa [pow_succ, mul_assoc] using (Q j).coords.equation),
    fun j => ⟨-(Q j).coords.c • 1, 1, Subtype.ext (by simp [Point.Chart.t_eq])⟩⟩
  have e : z.point L.M = P.toV := VPoint.ext_line (by ext; simp) fun j => by
    ext v; rw [z.mem_line, mem_toV, ← P.point_line (.proj j)]
    have p := (Q j).coords.line
    refine .trans (exists_congr fun w => Eq.congr_right ?_) (show (∃ w, v = _) ↔ _ from ⟨fun ⟨w, e⟩ => e ▸ p.mem w, fun m => ⟨_, (funext (p.eq m)).symm⟩⟩)
    ext i; fin_cases i <;> rfl
  intro ι κ _ _ f E F a b c
  obtain ⟨s, r⟩ := z.exists_lift a b f c
  exact ⟨fun i a => s i a, fun i a => Algebra.adjoin_le (Set.iUnion_subset h) (s i a).2, fun v => by have := r L.M v; rwa [e] at this⟩

theorem preserves_iff : P.Preserves G ↔ ∀ j, (P.point (proj · j)).ring ≤ G.stabilizerSubalgebra k :=
  forall_congr' fun j => by rw [Point.ring_le_keepers, P.point_line (.proj j)]

theorem Preserves.splits (h : P.Preserves G) : P.Splits (G.stabilizerSubalgebra k) := LPoint.splits (preserves_iff.1 h)

theorem Preserves.image (h : P.Preserves G) {κ : Type} [Finite κ] (f : Matrix κ ι k) {F} (a : Subbundle E) (b : Subbundle F)
    (e : ∀ p, (E p).map (actₗ k f) = F p) : P F ⊓ G.pow κ = (P E ⊓ G.pow ι).scalarMap₂ f := by
  have := Fintype.ofFinite κ
  obtain ⟨m, r, s⟩ := h.splits f a b e
  exact le_antisymm (fun v n => mem_scalarMap.2 ⟨_, mem_inf.2 ⟨(s v).1, sum_mem_pow r n.2⟩, (s v).2 n.1⟩)
    (le_inf (P.image f a b e ▸ scalarMap₂_mono f inf_le_left) (scalarMap_le_iff_le_scalarComap.2 (inf_le_right.trans (pow_le_scalarComap ..))))

def restrict (P : LPoint X L) [P.Full] (h : P.Preserves G) : LPoint X L where
  base := G
  pull E := P E ⊓ G.pow _
  junk n := by simp [P.junk n]
  top := by simp
  inter f _ _ _ a b c e := by
    rw [P.inter f a b c e]; exact le_antisymm (fun _ m => ⟨⟨m.1.1, m.2⟩, m.1.2, pow_le_scalarComap (f := f) (Q := G) m.2⟩) fun _ m => ⟨⟨m.1.1, m.2.1⟩, m.1.2⟩
  image f _ _ := h.image f

@[simp] theorem restrict_apply (h : P.Preserves G) : P.restrict h E = P E ⊓ G.pow ι := rfl
@[simp] theorem restrict_base (h : P.Preserves G) : (P.restrict h).base = G := rfl

namespace Preserves

theorem rk_eq (h : P.Preserves G) (E : X → Submodule k (ι → k)) : rk (P E ⊓ G.pow ι) = rk (P E) * rk G := by
  by_cases b : Subbundle E
  · simpa [P.rk_eq b (proj.symm 0)] using (P.restrict h).rk_eq b (proj.symm 0)
  · simp [P.junk b]

theorem ring_le (h : P.Preserves G) (m : Morphism φ) : (P.point φ).ring ≤ G.stabilizerSubalgebra k := by
  rw [Point.ring_le_keepers, P.point_line m, h.rk_eq, ← P.point_line m]; simp

theorem map (h : P.Preserves G) {φ : X → Y} (m : Morphism φ) : (P.map φ).Preserves G :=
  preserves_iff.2 fun j => by rw [P.point_map m (.proj j)]; exact h.ring_le (.comp (.proj j) m)

protected theorem top : P.Preserves ⊤ := preserves_iff.2 fun _ _ _ _ _ => trivial

omit [Ground k] [Uncountable k] [P.Full] in
protected theorem bot : P.Preserves ⊥ := fun _ => by simp

protected theorem inf (h : P.Preserves G) (h' : P.Preserves G') : P.Preserves (G ⊓ G') :=
  preserves_iff.2 fun j _ r x m => ⟨preserves_iff.1 h j r x m.1, preserves_iff.1 h' j r x m.2⟩

protected theorem sup (h : P.Preserves G) (h' : P.Preserves G') : P.Preserves (G ⊔ G') := preserves_iff.2 fun j _ r x i => by
  obtain ⟨a, m, b, n, rfl⟩ := mem_sup.1 i
  exact mem_sup.2 ⟨_, preserves_iff.1 h j r a m, _, preserves_iff.1 h' j r b n, by simp [Pi.add_def]⟩

end Preserves
end GaussianFoundations.Points.LPoint
