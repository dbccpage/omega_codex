import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter

structure Chart {D : Type*} [Category D] [Preadditive D] (N : D) (L : Lin) where
  op : End N →+* Op L
  sub {B : D} : (B ⟶ N) → L.Sub Unit
  sub_id : sub (𝟙 N) = ⊤
  sub_comp {B : D} (f : B ⟶ N) (u : N ⟶ N) : sub (f ≫ u) = img (op u) (sub f)
  sub_comp_le {A B : D} (g : A ⟶ B) (f : B ⟶ N) : sub (g ≫ f) ≤ sub f
  sub_add_le {B : D} (f g : B ⟶ N) : sub (f + g) ≤ sub f ⊔ sub g

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {N : D} {L : Lin} [Ranked L]

def Accurate (σ : Stability D) (Φ : ℕ → Chart N L) : Prop :=
  ∀ m : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ (B : D) (f : B ⟶ N), σ.mass B ≤ m → |rk ((Φ i).sub f) - (σ.rankFn 0).r f / σ.rk 0 N| ≤ ε

def Chart.Bdd {I : Type} (σ : Stability D) (B : I → D) : Prop := ∃ m, ∀ i, σ.mass (B i) ≤ m

variable (N L) in
structure LimChart (σ : Stability D) {I : Type} (𝒱 : Filter I) where
  op : (I → (N ⟶ N)) → Op L
  op_mul (u v) : op v * op u = op fun i => u i ≫ v i
  sub {B : I → D} : (∀ i, B i ⟶ N) → L.Sub Unit
  sub_id : sub (fun _ => 𝟙 N) = ⊤
  img_sub {B : I → D} (u) (f : ∀ i, B i ⟶ N) : img (op u) (sub f) = sub fun i => f i ≫ u i
  sub_le {A B : I → D} {f : ∀ i, A i ⟶ N} {g : ∀ i, B i ⟶ N} : (∀ i, ∃ v, v ≫ g i = f i) → sub f ≤ sub g
  sub_desc {A B : I → D} (f : ∀ i, A i ⟶ N) (g : ∀ i, B i ⟶ N) : sub (fun i => biprod.desc (f i) (g i)) = sub f ⊔ sub g
  tendsto {B : I → D} (b : Chart.Bdd σ B) (f : ∀ i, B i ⟶ N) : Tendsto (fun i => (σ.rankFn 0).r (f i) / σ.rk 0 N) 𝒱 (nhds (rk (sub f)))

variable (N) in
structure Formulas where
  Mem {B : D} : (B ⟶ N) → Prop
  ring : Subring (End N)
  id : Mem (𝟙 N)
  comp {A : D} {f : A ⟶ N} {u : N ⟶ N} : Mem f → End.of u ∈ ring → Mem (f ≫ u)
  sum {A B : D} {f : A ⟶ N} {g : B ⟶ N} : Mem f → Mem g → Mem (biprod.desc f g)
  pull {A B P Q : D} {f : A ⟶ N} {g : B ⟶ N} {u : N ⟶ N} {h : N ⟶ Q} {p : P ⟶ A} :
    Mem f → Mem g → End.of u ∈ ring → IsTri g h → IsTri p (f ≫ u ≫ h) → Mem (p ≫ f)

end FormsAsCovers.Labels
