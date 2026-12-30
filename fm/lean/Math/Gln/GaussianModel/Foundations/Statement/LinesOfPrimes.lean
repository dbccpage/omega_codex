import Gln.GaussianModel.Foundations.Statement.Tripods
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Lines
open Galois

class PointFields where
  field {Ω : Lin} [Tensor Ω] [Complete Ω] (A : Flags Ω) [A.IsLine] : Field A.Point

attribute [reducible, instance] PointFields.field

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

def IsUltrapower {Ω' : Lin} [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') : Prop :=
  ∃ Λ : Ultra (Filter.hyperfilter ℕ) (fun _ => Ω) Ω', Λ.Termwise ∧ j.toEmb = Λ.diag

def Space.HasRank (Q : Space Ω) (q : ℝ) : Prop := Q.IsSpectator ∧ (⊤ : Q.Sub).rank = .ofReal q

structure IsIntervalTripod {E : Space Ω} (P : ℝ → ℝ → E.Sub) (m : ℝ → E.Sub) : Prop where
  rank {s t} : 0 ≤ s → s ≤ t → (P s t).rank = .ofReal (t - s)
  sum {r s t} : 0 ≤ r → r ≤ s → s ≤ t → Disjoint (P r s) (P s t) ∧ P r t = P r s ⊔ P s t
  isSpace {w} : 0 ≤ w → (P 0 w).IsSpace
  union : ⨆ w ≥ 0, P 0 w = ⊤
  flag : IsFlag m
  compl {s t} : 0 ≤ s → s ≤ t → IsCompl (P s t) (m (t - s))

namespace Flags
variable (A A' : Flags Ω)

def UnitTripodIffIntervalTripod : Prop := A.IsTripod ∧ A.unit = 1 ↔
  ∃ P, IsIntervalTripod P A.m ∧ (∀ w, A.deg w = P 0 (max w 0)) ∧ ∀ c, A.x c = ⨆ t ≥ max c 0, P (max c 0) t

variable {A A'} in
def Map.IsStrict (g : Map A A') : Prop := g.S.HasRank A'.unit ∧ g.S'.HasRank A.unit

def StrictlyIsomorphic : Prop := ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (g : Iso (A.map j) (A'.map j)),
  IsUltrapower j ∧ (⊤ : SubField Ω').Rich ∧ g.IsStrict

abbrev rescaleBy (Q : Space Ω) (q : ℝ) : Flags Ω := (A.times Q).rescale q

structure LineUniquenessAndRescaling : Prop where
  unique {A' : Flags Ω} [A'.IsLine] {L L'} : IsGraph A A' L → IsGraph A A' L' → L = L'
  straight {A' : Flags Ω} [A'.IsLine] {L} : IsGraph A A' L → IsStraightGraph A A' L
  hasGraph {A' : Flags Ω} [A'.IsLine] : Isomorphic A A' → HasGraph A A'
  isomorphic {A' : Flags Ω} [A'.IsLine] : (⊤ : SubField Ω).Rich → HasGraph A A' → StrictlyIsomorphic A A'
  symm {A' : Flags Ω} [A'.IsLine] : HasGraph A A' → HasGraph A' A
  trans {A' A'' : Flags Ω} [A'.IsLine] [A''.IsLine] : HasGraph A A' → HasGraph A' A'' → HasGraph A A''
  rescale {q : ℝ} : 0 < q → (A.rescale q).IsLine
  space {q : ℝ} : (⊤ : SubField Ω).Rich → 0 < q → ∃ Q : Space Ω, Q.HasRank q
  ofHasRank {Q : Space Ω} {q : ℝ} : Q.HasRank q →
    (A.rescaleBy Q q).IsLine ∧ (A.rescaleBy Q q).unit = A.unit ∧ HasGraph (A.rescaleBy Q q) (A.rescale q)

variable [PointFields] [A.IsLine] [A'.IsLine]

structure Extension where
  Ω' : Lin
  [tensor : Tensor Ω']
  [complete : Complete Ω']
  j : SitedFieldEmbedding Ω Ω'
  rich : (⊤ : SubField Ω).Rich → (⊤ : SubField Ω').Rich
  [isLine : (A.map j).IsLine]
  incl : A.Point →+* (A.map j).Point
  step_incl (a c) : (incl a).step c = (a.step c).map j

attribute [instance] Extension.tensor Extension.complete Extension.isLine

structure LinePointFieldStructure : Prop where
  zero : (0 : A.Point).step = A.x
  one : (1 : A.Point).step = A.m
  graph {b c : A.Point} (z w : A.Point) : b ≠ c → ((∃ L, IsGraph (A.about b.step c.step) A L ∧ Box L w.step z.step) ↔ w = (c - b) * z + b)
  subfield {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') :
    ∃ (_ : (A.map j).IsLine) (f : A.Point →+* (A.map j).Point), ∀ a c, (f a).step c = (a.step c).map j
  affine (g : A.Symmetry) : ∃ a b : A.Point, a ≠ 0 ∧ ∀ z : A.Point, g.Takes z.step (a * z + b).step
  symmetry (a b : A.Point) : (⊤ : SubField Ω).Rich → a ≠ 0 → ∃ (E : A.Extension) (g : (A.map E.j).Symmetry),
    IsUltrapower E.j ∧ g.IsStrict ∧ ∀ z : (A.map E.j).Point, g.Takes z.step (E.incl a * z + E.incl b).step
  root (f : Polynomial A.Point) : 0 < f.degree → ∃ (E : A.Extension) (z : (A.map E.j).Point), f.eval₂ E.incl z = 0

structure PointFieldInvariance : Prop where
  iso (g : Iso A A') : ∃ e : A.Point ≃+* A'.Point, ∀ z, g.Takes z.step (e z).step
  iso_map {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {j : SitedFieldEmbedding Ω Ω'} (g : Iso (A.map j) (A'.map j)) :
    ∃ e : A.Point ≃+* A'.Point, ∀ z, g.Takes (fun c => (z.step c).map j) fun c => ((e z).step c).map j
  rescale {q : ℝ} : 0 < q → ∃ (_ : (A.rescale q).IsLine) (e : A.Point ≃+* (A.rescale q).Point), ∀ z c, (e z).step c = z.step (c / q)
  invarianceOfHasRank {Q : Space Ω} {q : ℝ} : Q.HasRank q →
    ∃ (_ : (A.rescaleBy Q q).IsLine) (e : A.Point ≃+* (A.rescaleBy Q q).Point), ∀ z c, (e z).step c = (z.step (c / q)).tens ⊤

structure RescalingIsomorphismCriterion (q : ℝ) : Prop where
  necessary : Isomorphic A (A.rescale q) → ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n
  sufficient {p n : ℕ} : (⊤ : SubField Ω).Rich → p.Prime → CharP A.Point p → q = p ^ n → StrictlyIsomorphic A (A.rescale q)
  frobenius (g : Iso A (A.rescale q)) : ∃ n : ℕ, q = n ∧ ∀ z : A.Point, g.Takes z.step fun c => (z ^ n).step (c / q)
  fixed : Isomorphic A (A.rescale q) → ∃ E : A.Extension, Nonempty (Iso (A.map E.j) ((A.map E.j).rescale q)) ∧
    ∀ g : Iso (A.map E.j) ((A.map E.j).rescale q), Nat.card {z : (A.map E.j).Point // g.Takes z.step fun c => z.step (c / q)} = q

structure RescalingIsoCriterion (Q : Space Ω) (q : ℝ) : Prop where
  necessary : Isomorphic A (A.rescaleBy Q q) → ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n
  sufficient {p n : ℕ} : (⊤ : SubField Ω).Rich → p.Prime → CharP A.Point p → q = p ^ n → StrictlyIsomorphic A (A.rescaleBy Q q)
  frobenius (g : Iso A (A.rescaleBy Q q)) : ∃ n : ℕ, q = n ∧ ∀ z : A.Point, g.Takes z.step fun c => ((z ^ n).step (c / q)).tens ⊤
  fixed : (⊤ : SubField Ω).Rich → Isomorphic A (A.rescaleBy Q q) → ∃ E : A.Extension, letI B := A.map E.j
    (∃ g : Iso B (B.rescaleBy (Q.map E.j) q), g.IsStrict) ∧
      ∀ g : Iso B (B.rescaleBy (Q.map E.j) q), Nat.card {z : B.Point // g.Takes z.step fun c => (z.step (c / q)).tens ⊤} = q

def LinesOfPrimeCharacteristic : Prop := ∀ p : ℕ, (⊤ : SubField Ω).Rich → p.Prime → CharP A.Point p → CharP A'.Point p →
  ∃ q > 0, StrictlyIsomorphic A (A'.rescale q) ∧ ∀ Q : Space Ω, Q.HasRank q → StrictlyIsomorphic A (A'.rescaleBy Q q)

end Flags

def Flags.FieldIsUnique (A : Flags Ω) [A.IsLine] : Prop := ∀ P P' : PointFields,
  (letI := P; A.LinePointFieldStructure) → (letI := P'; A.LinePointFieldStructure) → (P.field A).toCommRing = (P'.field A).toCommRing

variable (Ω) in
def IsoClass := Quot fun A A' : {A : Flags Ω // A.IsLine} => A.1.Isomorphic A'.1

def Flags.isoClass (A : Flags Ω) [h : A.IsLine] : IsoClass Ω := Quot.mk _ ⟨A, h⟩

variable (Ω) in
structure ClosedOrbits [PointFields] [AddAction ℝ (IsoClass Ω)] : Prop where
  classes (A A' : Flags Ω) [A.IsLine] [A'.IsLine] : A.isoClass = A'.isoClass ↔ A.StrictlyIsomorphic A'
  existsLineOfIsoClass (x : IsoClass Ω) : ∃ (A : Flags Ω) (_ : A.IsLine), A.unit = 1 ∧ A.isoClass = x
  flow (A : Flags Ω) [A.IsLine] (t : ℝ) : ∃ _ : (A.rescale t.exp).IsLine, t +ᵥ A.isoClass = (A.rescale t.exp).isoClass
  closed (A : Flags Ω) [A.IsLine] : (∃ t : ℝ, 0 < t ∧ t +ᵥ A.isoClass = A.isoClass) ↔ ∃ p : ℕ, p.Prime ∧ CharP A.Point p
  orbit (A A' : Flags Ω) [A.IsLine] [A'.IsLine] {p : ℕ} : p.Prime → CharP A.Point p →
    (A'.isoClass ∈ AddAction.orbit ℝ A.isoClass ↔ CharP A'.Point p)
  length (A : Flags Ω) [A.IsLine] {p : ℕ} : p.Prime → CharP A.Point p → AddAction.stabilizer ℝ A.isoClass = .zmultiples (Real.log p)

def ModelExists [PointFields] : Prop := ∀ (k : Type) [Field k],
  ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (A : Flags Ω) (_ : A.IsLine), (⊤ : SubField Ω).Rich ∧ A.unit = 1 ∧ Nonempty (k →+* A.Point)

end GaussianFoundations.Lines
