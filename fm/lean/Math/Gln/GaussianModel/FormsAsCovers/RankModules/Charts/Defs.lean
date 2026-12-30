import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.Basic
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Defs
import Gln.GaussianModel.FormsAsCovers.RankModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β : ℝ} {size : ℝ → ℕ}
  {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type}

namespace Twists
variable (W : Twists σ J β size) {A : D} (M : D)

abbrev total : D := ⨁ fun a => (W.T a).obj M

def act {a b : J} (s : W.T a ⟶ W.T b) : W.total M ⟶ W.total M :=
  biproduct.π _ a ≫ s.app M ≫ biproduct.ι (fun a => (W.T a).obj M) b

variable {M}

def rows (f : A ⟶ M) : W.total A ⟶ W.total M := biproduct.map fun a => (W.T a).map f

inductive Made (S : Subring (End (W.total M))) (G : Set (W.Good M)) : ∀ {B : D}, (B ⟶ W.total M) → Prop
  | id : Made S G (𝟙 _)
  | given {C} : C ∈ G → Made S G (W.rows C.ι)
  | comp {A : D} {f : A ⟶ _} {u : W.total M ⟶ W.total M} : Made S G f → End.of u ∈ S → Made S G (f ≫ u)
  | sum {A B : D} {f : A ⟶ _} {g : B ⟶ _} : Made S G f → Made S G g → Made S G (biprod.desc f g)
  | pull {A B P Q : D} {f : A ⟶ _} {g : B ⟶ _} {u : W.total M ⟶ W.total M} {h : _ ⟶ Q} {p : P ⟶ A} :
    Made S G f → Made S G g → End.of u ∈ S → IsTri g h → IsTri p (f ≫ u ≫ h) → Made S G (p ≫ f)
  | closure {A : D} {θ : ℝ} {f : A ⟶ _} {C : W.Good M} : Made S G f → θ < Real.pi / 2 →
    (∀ C' : W.Good M, C ≤ C' ↔ σ.loι θ A ≫ f ≫ biproduct.π _ W.first ≫ (W.T W.first).map C'.p = 0) → Made S G (W.rows C.ι)

def made (S : Subring (End (W.total M))) (G : Set (W.Good M)) : Set (W.Good M) := {C | W.Made S G (W.rows C.ι)}

structure Fits (Φ : Chart (W.total M) L) (K : Kron k ι) (j : SitedFieldEmbedding k L) : Prop where
  p : Φ.op (W.act M (𝟙 (W.T W.first))) = up j K.p
  q : Φ.op (W.act M (𝟙 (W.T W.last))) = up j K.q
  sec {a b s} : s ∈ W.sec a b → ∃ x ∈ own K.toMod, Φ.op (W.act M s) = up j x

end Twists

structure Atlas (W : Twists σ J β size) (M : D) (j : SitedFieldEmbedding k L) (ι : Type) where
  regular : W.Regular M
  rat : Subring (End (W.total M))
  first_mem : End.of (W.act M (𝟙 (W.T W.first))) ∈ rat
  sec_mem {s} : s ∈ W.sec W.first W.last → End.of (W.act M s) ∈ rat
  tools : Subring (End (W.total M))
  le : rat ≤ tools
  K : ℕ → Kron k ι
  apart (i i') : Disjoint (K i).sites (K i').spare
  chart : ℕ → Chart (W.total M) L
  accurate : Accurate σ chart
  fits (i) : W.Fits (chart i) (K i) j
  full_rat {i x} : x ∈ off (K i).ring (K i).spare → ∃ u ∈ rat, (chart i).op u = up j x
  full {i x} : Lies (K i).sitesᶜ x → Lies (K i).spareᶜ x → ∃ u ∈ tools, (chart i).op u = x

namespace Atlas
variable {W : Twists σ J β size} {M : D} {j : SitedFieldEmbedding k L} (U : Atlas W M j ι)

def IsSheaf (A : W.Good M) : Prop :=
  ∃ (Z : Set Site) (c : Z.Countable), ∀ i, Disjoint Z (U.K i).spare ∧ ((U.K i).pad c).IsSub j ((U.chart i).sub (W.rows A.ι))

def Alike [Fintype ι] (η : ℝ) (n i : ℕ) (A A' : W.Good M) : Prop :=
  ∃ C C' : ℕ → W.Good M, (∀ l, C l ∈ W.made U.tools {A} ∧ C' l ∈ W.made U.tools {A}) ∧
    Monotone C ∧ Monotone C' ∧ IsZero (C 0).obj ∧ IsZero (C' 0).obj ∧ C n = A ∧ C' n = A' ∧
    SameGraded (fun x => up j ((U.K i).letter x)) η n (fun l => (U.chart i).sub (W.rows (C l).ι)) fun l => (U.chart i).sub (W.rows (C' l).ι)

end Atlas
end FormsAsCovers.Labels
