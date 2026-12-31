import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SemistableSolutions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ParameterFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.LocalInverses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.RegularQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LengthError

noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over Yoneda CategoryTheory
open Grand.Limit (Divisors)
open Closed (IsCover)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

section
variable {P₀ : Type} {d₀ : ℕ} [FormsAsCovers.Graph.Meets d₀ P₀] {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i : Op (Far.Const L) →ₒ Y.C}

variable (H) in
structure Floor (f : A.model.Lower X pull) (M : ClosureSquareData i) (F : CoverField L) [IsCover F] where
  {𝓣 : F.Two} {S : Set (Op F.lin)}
  B : Diagonal.Base 𝓣 S
  holds : W.Holds 𝓣
  flowed : Marked F W
  base : IsBase flowed B A
  U : ConstantCompositum (toFn flowed f Y)
  Λ : (Yoneda.thin U.change B).Layout
  dom (v) : pull (poles flowed v) ∈ Deg H
  guest : M.CompositumEmbedding U.change
  same : (toFn flowed f Y).j = (toFn (marked holds) f Y).j
  line : base.Line U Λ dom holds same

namespace Floor
variable {f : A.model.Lower X pull} {M : ClosureSquareData i} {F : CoverField L} [IsCover F] (Φ : Floor H f M F) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

abbrev baseComparison₃ := Φ.base.baseComparison₂ Φ.U Φ.Λ Φ.dom

abbrev sites : Sites Φ.baseComparison₃ (M.tame z count apart) := Φ.base.sites Φ.U Φ.Λ Φ.dom Φ.guest z count apart inf

end Floor
end

structure Windows where
  (count q step : ℕ)
  start : Fin count → ℕ

namespace Windows
variable (ω : Windows) (h : Deg H)

abbrev Idx := Fin ω.count ⊕ Bool
def first : ω.Idx → ℕ := Sum.elim ω.start (cond · ω.q 0)
def stride : ω.Idx → ℕ := Sum.elim (fun _ => ω.step) 0

variable (d) in
def level (l : Finset (Fin (d + 1)) × ω.Idx) : ℕ := ω.first l.2 + l.1.card * ω.stride l.2

variable (d) in
abbrev deg (l : Finset (Fin (d + 1)) × ω.Idx) : Deg H := ω.first l.2 • h + l.1.card • ω.stride l.2 • h

theorem deg_eq : ω.deg d h = (ω.level d · • h) := funext fun _ => by rw [level, add_nsmul, mul_nsmul']

end Windows

variable {R : Type} [OpField R] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter}

structure Piece (N : Sites T A) {M : Y.Mod H} (Z : Products.GradedSubmodules M) (ω : Windows) (o h : Deg H) (n : ℕ) extends Scaled (Y := Y) (Products.GradedSubmodules.quot Z) N o (ω.deg d h) where
  axes : Ends.Scalars Y (ω.step • h)
  bed : Y.Mod H
  onto : bed ⟶ Q
  odd : Interior.Odd Q
  isBed : IsMultiple toScaled.w M bed ∧ IsTaut bed ∧ IsRegular bed ∧ ∀ a, Function.Surjective (onto.app a)
  unit : Fin (n + 2) → Fin (n + 2) → Up Y.C
  units : AreUnits 0 unit
  lies (i j) : Lies B.shared (unit i j)

namespace Piece
variable {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} {n : ℕ} (V : Piece N Z ω o h n)

abbrev inner : Inner Y H A := Sites.inner V.R

def x : ω.Idx → Fin (d + 1) → Subring.center Y.Ring := Sum.elim (fun _ => V.axes.x) 1

theorem x_mem : ∀ k j, (V.x k j).1 ∈ Y.all.sec ↑(ω.stride k • h)
  | .inl _, j => V.axes.mem j
  | .inr _, _ => Y.all.one (zero_nsmul h).ge

abbrev diff : Prime.blocks Y (ω.deg d h) := blocks.koszul (ω.first · • h) (ω.stride · • h) V.x V.x_mem

theorem lies_d : Lies B.rows (V.G.fold V.diff) := (V.G.lies_fold (S := ∅) (s := V.diff) (blocks.lies_koszul ..)).mono (by rw [Set.image_empty, Set.union_empty])

variable (p : V.inner.Poles N.splits)

abbrev plain : Tuple A := V.G.tupleAt p V.diff (blocks.koszul_sq ..) (blocks.lies_koszul ..)

theorem unit_mem (i j) : N.κ (V.unit i j) ∈ V.G.fold.range := V.G.const_mem (N.κ.lies_iff.2 ((V.lies i j).mono B.disjoint.subset_compl_left))

def termSharedConstants : (V.plain p).SharedSiteConstants n where
  e := (N.κ <| V.unit · ·)
  units := ⟨(V.units.map N.κ.toRingHom).1, (V.units.map N.κ.toRingHom).2, fun i j =>
    Apart.commute ⟨B.rows, V.lies_d, N.κ.lies_iff.2 ((V.lies i j).mono B.disjoint.subset_compl_left)⟩⟩
  mem i j := ⟨.inl (V.unit_mem i j), N.κ.lies_iff.2 ((V.lies i j).mono Set.subset_union_right)⟩
  d_mem := .inl (V.G.fold.range.mul_mem ⟨_, rfl⟩ (sub_mem (OneMemClass.one_mem _) (V.unit_mem 0 0)))

abbrev tuple : Tuple A := (V.termSharedConstants p).tuple

end FormsAsCovers.Summit.Prime.Term.Piece
