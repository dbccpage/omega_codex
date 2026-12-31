import Gln.Reciprocity.FontaineMazur.Ground.Depth
import Gln.ForMathlib.ValuedLattice.Basic

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

structure Bundle (Λ : DepthSpace) where
  Sub : Type
  [subLattice : CompleteMetricLattice Sub]
  Lat : Type
  [latLattice : Lattice Lat]
  [latMetric : MetricLattice Lat]
  [twist : AddAction Λ Lat]
  o : Lat
  val_o : val o = 0
  vadd_inf' : ∀ (δ : Λ) (Y Z : Lat), δ +ᵥ (Y ⊓ Z) = (δ +ᵥ Y) ⊓ (δ +ᵥ Z)
  inf_vadd' : ∀ (δ δ' : Λ) (Y : Lat), (δ ⊓ δ') +ᵥ Y = (δ +ᵥ Y) ⊓ (δ' +ᵥ Y)
  val_vadd' : ∀ (δ : Λ) (Y : Lat), val (δ +ᵥ Y) = val Y + size δ * val (⊤ : Sub)
  bounded' : ∀ Y : Lat, ∃ δ : Λ, 0 ≤ δ ∧ -δ +ᵥ o ≤ Y ∧ Y ≤ δ +ᵥ o
  isComplete_Icc' : ∀ Y Z : Lat, IsComplete (Icc Y Z)
  cut' : Sub → Lat → Lat → Lat
  cut_eq' : ∀ S {Y Z Y₀ Z₀}, Z₀ ≤ Y → Y ≤ Y₀ → Z₀ ≤ Z → cut' S Y Z = cut' S Y₀ Z₀ ⊓ Y ⊔ Z
  vadd_cut' : ∀ (δ : Λ) S Y Z, δ +ᵥ cut' S Y Z = cut' S (δ +ᵥ Y) (δ +ᵥ Z)
  cut_mono' : ∀ Y Z, Monotone (cut' · Y Z)
  val_cut' : ∀ S {δ : Λ}, 0 ≤ δ → val (cut' S (δ +ᵥ o) o) = size δ * val S
  FinDeg' : Sub → Prop
  deg' : Sub → ℝ
  finDeg_bot' : FinDeg' ⊥
  finDeg_top' : FinDeg' ⊤
  finDeg_sup' : ∀ {S T}, FinDeg' S → FinDeg' T → FinDeg' (S ⊔ T)
  finDeg_inf' : ∀ {S T}, FinDeg' S → FinDeg' T → FinDeg' (S ⊓ T)
  deg_bot' : deg' ⊥ = 0
  dense' : Dense {S | FinDeg' S}
  isClosed' : ∀ a, IsClosed {S | FinDeg' S ∧ a ≤ deg' S}
  bddAbove' : ∃ C, ∀ S, FinDeg' S → deg' S ≤ C
  liouville' : ∀ {S T} {δ : Λ}, FinDeg' S → FinDeg' T → 0 ≤ δ →
    deg' S + deg' T + (size δ * relVal S T - relVal (cut' S o (-δ +ᵥ o)) (cut' T o (-δ +ᵥ o))) ≤
      deg' (S ⊔ T) + deg' (S ⊓ T)

namespace Bundle

attribute [instance] subLattice latLattice latMetric twist
attribute [simp] val_o

variable {Λ : DepthSpace} {E : Bundle Λ} {S T : E.Sub} {δ : Λ}

def dim (E : Bundle Λ) : ℝ := val (⊤ : E.Sub)

def Sub.cut (S : E.Sub) (Y Z : E.Lat) : E.Lat := E.cut' S Y Z

def Sub.FinDeg (S : E.Sub) : Prop := E.FinDeg' S

def Sub.deg (S : E.Sub) : ℝ := E.deg' S

structure Sub.DegGE (S : E.Sub) (a : ℝ) : Prop where
  finDeg : S.FinDeg
  le : a ≤ S.deg

def Sub.red (δ : Λ) (S : E.Sub) : E.Lat := S.cut E.o (-δ +ᵥ E.o)

def _root_.FontaineMazurTheory.lengthMod (δ : Λ) (S T : E.Sub) : ℝ := relVal (S.red δ) (T.red δ)

def _root_.FontaineMazurTheory.contact (δ : Λ) (S T : E.Sub) : ℝ := size δ * relVal S T - lengthMod δ S T

def Lat.vol (Y : E.Lat) (S : E.Sub) : ℝ := val (S.cut Y E.o) - val (S.cut E.o Y) + val Y

def Lat.deg (Y : E.Lat) (S : E.Sub) : ℝ := S.deg + Y.vol S

structure Lat.BoundedBy (Y : E.Lat) (δ : Λ) : Prop where
  nonneg : 0 ≤ δ
  ge : -δ +ᵥ E.o ≤ Y
  le : Y ≤ δ +ᵥ E.o

class IsNeutral (E : Bundle Λ) : Prop where
  deg_top : (⊤ : E.Sub).deg = 0
  deg_nonpos : ∀ {S : E.Sub}, S.FinDeg → S.deg ≤ 0

attribute [simp] IsNeutral.deg_top

structure _root_.FontaineMazurTheory.SlopesLE (f : E.Sub → ℝ) (S' S : E.Sub) (a : ℝ) : Prop where
  le : S' ≤ S
  finDeg_left : S'.FinDeg
  finDeg_right : S.FinDeg
  bound : ∀ {X : E.Sub}, X.FinDeg → S' ≤ X → X ≤ S → f X - f S' ≤ a * (val X - val S')

structure _root_.FontaineMazurTheory.SlopesGE (f : E.Sub → ℝ) (S' S : E.Sub) (a : ℝ) : Prop where
  le : S' ≤ S
  finDeg_left : S'.FinDeg
  finDeg_right : S.FinDeg
  bound : ∀ {X : E.Sub}, X.FinDeg → S' ≤ X → X ≤ S → a * (val S - val X) ≤ f S - f X

@[simp] theorem val_top (E : Bundle Λ) : val (⊤ : E.Sub) = E.dim := rfl

@[simp] theorem val_bot (E : Bundle Λ) : val (⊥ : E.Sub) = 0 := CompleteMetricLattice.val_bot

theorem dim_nonneg (E : Bundle Λ) : 0 ≤ E.dim := CompleteMetricLattice.val_nonneg _

theorem Lat.vadd_inf (δ : Λ) (Y Z : E.Lat) : δ +ᵥ (Y ⊓ Z) = (δ +ᵥ Y) ⊓ (δ +ᵥ Z) := E.vadd_inf' δ Y Z

theorem Lat.inf_vadd (δ δ' : Λ) (Y : E.Lat) : (δ ⊓ δ') +ᵥ Y = (δ +ᵥ Y) ⊓ (δ' +ᵥ Y) :=
  E.inf_vadd' δ δ' Y

@[simp] theorem Lat.val_vadd (δ : Λ) (Y : E.Lat) : val (δ +ᵥ Y) = val Y + size δ * E.dim :=
  E.val_vadd' δ Y

theorem Lat.exists_boundedBy (Y : E.Lat) : ∃ δ, Y.BoundedBy δ :=
  (E.bounded' Y).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

theorem Lat.isComplete_Icc (Y Z : E.Lat) : IsComplete (Icc Y Z) := E.isComplete_Icc' Y Z

theorem Sub.cut_eq (S : E.Sub) {Y Z Y₀ Z₀ : E.Lat} (h₁ : Z₀ ≤ Y) (h₂ : Y ≤ Y₀) (h₃ : Z₀ ≤ Z) :
    S.cut Y Z = S.cut Y₀ Z₀ ⊓ Y ⊔ Z := E.cut_eq' S h₁ h₂ h₃

theorem Sub.vadd_cut (δ : Λ) (S : E.Sub) (Y Z : E.Lat) : δ +ᵥ S.cut Y Z = S.cut (δ +ᵥ Y) (δ +ᵥ Z) :=
  E.vadd_cut' δ S Y Z

theorem Sub.cut_mono_left (h : S ≤ T) (Y Z : E.Lat) : S.cut Y Z ≤ T.cut Y Z := E.cut_mono' Y Z h

theorem Sub.val_cut_o (S : E.Sub) (h : 0 ≤ δ) : val (S.cut (δ +ᵥ E.o) E.o) = size δ * val S :=
  E.val_cut' S h

@[simp] theorem Sub.FinDeg.bot : (⊥ : E.Sub).FinDeg := E.finDeg_bot'

@[simp] theorem Sub.FinDeg.top : (⊤ : E.Sub).FinDeg := E.finDeg_top'

theorem Sub.FinDeg.sup (hS : S.FinDeg) (hT : T.FinDeg) : (S ⊔ T).FinDeg := E.finDeg_sup' hS hT

theorem Sub.FinDeg.inf (hS : S.FinDeg) (hT : T.FinDeg) : (S ⊓ T).FinDeg := E.finDeg_inf' hS hT

@[simp] theorem Sub.deg_bot : (⊥ : E.Sub).deg = 0 := E.deg_bot'

theorem dense_finDeg (E : Bundle Λ) : Dense {S : E.Sub | S.FinDeg} := E.dense'

theorem isClosed_degGE (E : Bundle Λ) (a : ℝ) : IsClosed {S : E.Sub | S.DegGE a} := by
  convert E.isClosed' a using 3
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem exists_deg_le (E : Bundle Λ) : ∃ C, ∀ S : E.Sub, S.FinDeg → S.deg ≤ C := E.bddAbove'

theorem _root_.FontaineMazurTheory.liouville (hS : S.FinDeg) (hT : T.FinDeg) (h : 0 ≤ δ) :
    S.deg + T.deg + contact δ S T ≤ (S ⊔ T).deg + (S ⊓ T).deg := E.liouville' hS hT h

end Bundle

end FontaineMazurTheory
