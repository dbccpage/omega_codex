import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.InvariantForms
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Rules
open Zeros (Spectrum)
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} (k : Type) [Field k] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

structure View {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (P : Class K) where
  B : Lin
  [world : World B]
  [module : Module k B.M]
  [scalars : Scalars k B]
  ev : PartialRankEmbedding P B
  bdl {ι : Type} [Finite ι] {X : K.Sub ι} : P X → Bdl (ev X)
  ev_scalar (a : k) : ev (scalar K a) = scalar B a

attribute [instance] View.world View.module View.scalars

structure FlatSheaf (U : Type) [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] (K : Lin) [Ranked K] [Module k K.M] [Linear k K] where
  Fin : U → Class K
  view (x) : View k (Fin x)
  fin_scalar (x) (a : k) : Fin x (scalar K a)
  fin_zero {ι : Type} [Finite ι] (Y : K.Sub ι) : Fin 0 Y
  fin_add {ι : Type} [Finite ι] {Y : K.Sub ι} {x v} : Fin x Y → Fin v Y → Fin (x + v) Y
  fin_smul {ι : Type} [Finite ι] {Y : K.Sub ι} {x} (t : ℝ) : Fin x Y → Fin (t • x) Y
  fin_shift {ι : Type} [Finite ι] {Y : K.Sub ι} {x} (z : Z) : Fin x Y → Fin (Probe.shift z x) Y
  exists_form {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ g : Form U, (∀ x, 0 ≤ g x) ∧ ∀ x, Fin x Y → g x = ht ((view x).ev Y)
  closed {ι : Type} [Finite ι] (x) (t : ℝ) : IsClosed {Y : K.Sub ι | Fin x Y ∧ ht ((view x).ev Y) ≤ t}

variable {k} {U U' U₁ U₂ : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U']
  [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule S U₁] [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule S U₂]
  {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂]

def HasDisjointDivisors (φ : S.N) (m : ℝ) : Prop := ∃ u : Bool → Z → ℝ, u false ⊓ u true = 0 ∧
  ∀ b, S.Divisor (u b) ∧ S.classOf (u b) = φ ∧ mass (u b) ≤ m ∧ comass (u b) ≤ m

def Room (φ : S.N) (m : ℝ) : Prop := HasDisjointDivisors φ (m / 8) ∧ HasDisjointDivisors (-φ) (m / 8)

namespace FlatSheaf
variable (W : FlatSheaf k U K) (x : U) (Y' Y : K.Sub ι)

instance : (W.Fin x).HasScalars k := ⟨W.fin_scalar x⟩

abbrev ev : PartialRankEmbedding (W.Fin x) (W.view x).B := (W.view x).ev

protected def ht : ℝ := ht (W.ev x Y)
protected def h0 : ℝ → ℝ := h0 (W.ev x Y') (W.ev x Y)
protected def h1 : ℝ → ℝ := h1 (W.ev x Y') (W.ev x Y)
protected def slopes : Measure ℝ := slopes (W.ev x Y') (W.ev x Y)

def form : Form U := (W.exists_form Y).choose

protected def Neutral : Class K := (W.ev x).preimage Neutral

def comap (f : ShiftEquivariantMap U' U) : FlatSheaf k U' K where
  Fin x := W.Fin (f x)
  view x := W.view (f x)
  fin_scalar _ := W.fin_scalar _
  fin_zero Y := by simpa using W.fin_zero Y
  fin_add h h' := by simpa using W.fin_add h h'
  fin_smul t h := by simpa using W.fin_smul t h
  fin_shift z h := by simpa using W.fin_shift z h
  exists_form Y := let ⟨g, p, e⟩ := W.exists_form Y; ⟨Form.comap f g, fun _ => p _, fun _ => e _⟩
  closed _ := W.closed _

structure Embeds (X : K.Sub κ) : Prop where
  fin (v) : W.Fin v Y' ∧ W.Fin v Y ∧ W.Fin v X
  out : ∃ (μ : Type) (_ : Finite μ) (E' E : K.Sub μ) (f : Matrix ι μ k) (g : Matrix κ μ k), (∀ x, W.Fin x E) ∧
    E.scalarMap₂ f ⊔ Y' = Y ∧ E ⊓ Y'.scalarComap f = E' ∧ E ⊓ X.scalarComap g = E' ∧ ∀ x, W.ht x E - W.ht x E' ≤ W.ht x Y - W.ht x Y'

structure Values (N : Submodule ℝ S.N) [IsProbeSpace N] (W : FlatSheaf k U K) where
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [module : Module k lin.M]
  [linear : Linear k lin]
  sheaf : FlatSheaf k (U × N) lin
  Φ : Emb K lin
  Γ : Lax K lin
  T : ℝ → lin.Sub Unit
  Λ : Emb K lin
  [scalars_Φ : Φ.KeepsScalars k]
  [scalars_Γ : Γ.KeepsScalars k]
  [scalars_Λ : Λ.KeepsScalars k]

namespace Values
attribute [instance] ranked complete module linear scalars_Φ scalars_Γ scalars_Λ
variable {W} {N : Submodule ℝ S.N} [IsProbeSpace N] (G : W.Values N)

def Ψ (a : ℝ) (Y : K.Sub ι) : G.lin.Sub ι := G.Γ Y ⊓ (G.T a).pow ι

def layer (a' a : ℝ) (Y : K.Sub ι) : G.lin.Sub ι := G.Λ Y ⊓ (G.T a).pow ι ⊔ (G.T a').pow ι

end Values

structure Safe (A a m : ℝ) (Y : K.Sub ι) : Prop where
  fin : W.Fin x Y
  le : m ≤ a
  le' : a + m ≤ A
  h1 : W.h1 x ⊥ Y (a - m) = 0
  h0 : W.h0 x Y ⊤ (a + m - A) = 0

structure Untwisted (N : Submodule ℝ S.N) [IsProbeSpace N] (A : ℝ) extends W.Values N where
  pos : 0 < A
  fin_Φ {ι : Type} [Finite ι] {Y : K.Sub ι} {v} (φ) : W.Fin v Y → sheaf.Fin (v, φ) (Φ Y)
  h0_Φ {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v} (φ) : W.Fin v Y' → W.Fin v Y → Y' ≤ Y → sheaf.h0 (v, φ) (Φ Y') (Φ Y) = W.h0 v Y' Y
  Γ_inf {ι : Type} [Finite ι] (X Y : K.Sub ι) : Γ (X ⊓ Y) = Γ X ⊓ Γ Y
  Sections_scalarComap {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (Y : K.Sub κ) : Γ (Y.scalarComap f) = (Γ Y).scalarComap f
  Γ_le_Φ {ι : Type} [Finite ι] (Y : K.Sub ι) : Γ Y ≤ Φ Y
  Γ_le_Λ {ι : Type} [Finite ι] (Y : K.Sub ι) : Γ Y ≤ Λ Y
  T_mono : Monotone T
  fin_T (p a) : sheaf.Fin p (T a)
  neutral_T (v a) : sheaf.Neutral (v, 0) (T a)
  rk_Ψ {ι : Type} [Finite ι] {Y : K.Sub ι} {a} : W.Fin x Y → a ≤ A → A * rk (toValues.Ψ a Y) = W.h0 x ⊥ Y a
  Ψ_eq {ι : Type} [Finite ι] {Y : K.Sub ι} {a} : W.Fin x Y → a ≤ A → W.h0 x Y ⊤ (a - A) = 0 → toValues.Ψ a Y = Φ Y ⊓ (T a).pow ι
  fin_Γ {ι : Type} [Finite ι] (φ) (Y : K.Sub ι) : sheaf.Fin (0, φ) (Γ Y)
  neutral_Γ {ι : Type} [Finite ι] {Y : K.Sub ι} {v} : W.Neutral v Y → sheaf.Neutral (v, 0) (Γ Y)
  fin_Λ {ι : Type} [Finite ι] {Y : K.Sub ι} {v} : W.Fin v Y → sheaf.Fin (v, 0) (Λ Y)
  rk_Λ {ι : Type} [Finite ι] (Y : K.Sub ι) {a} : 0 ≤ a → a ≤ A → A * rk (Λ Y ⊓ (T a).pow ι) = a * rk Y
  h0_layer {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v a' a} : W.Fin v Y' → W.Fin v Y → Y' ≤ Y → 0 ≤ a' → a' ≤ a → a ≤ A → ∀ t,
    A * sheaf.h0 (v, 0) (toValues.layer a' a Y') (toValues.layer a' a Y) t = (a - a') * W.h0 v Y' Y t
  descend {ι : Type} [Finite ι] {Y : K.Sub ι} {X : lin.Sub ι} {v a' a} {s b m : ℝ} : 0 ≤ b →
    (∀ E, W.Fin v E → s * rk E - W.ht v E - b * exc E Y ≤ m) → 0 ≤ a' → a' ≤ a → a ≤ A → sheaf.Fin (v, 0) X → (T a').pow ι ≤ X → X ≤ (T a).pow ι →
      A * (s * (rk X - rk ((T a').pow ι)) - sheaf.ht (v, 0) X - b * exc X (toValues.layer a' a Y)) ≤ (a - a') * m

structure Sections (N : Submodule ℝ S.N) [IsProbeSpace N] (A : ℝ) extends W.Untwisted x N A where
  cut {ι κ : Type} [Finite ι] [Finite κ] {Y' Y : K.Sub ι} {X : K.Sub κ} {v a} {ψ : Z → ℝ} {φ : N} : W.Embeds Y' Y X → W.Neutral x Y' →
    sheaf.Fin (v, 0) (Γ Y) → S.Divisor ψ → S.classOf ψ = φ → mass ψ < a → a ≤ A → ∀ b : ℝ,
      let Ψ := toValues.Ψ (ι := ι)
      let a' := a - mass ψ
      let bound := ∫ z, ψ z * ((rk Y - rk Y') * max (a * Z.exp z + 2 * |φ.1.eval z| + b) 0 + W.form X (Probe.shift z x + v))
      A * ((sheaf.ht (v, 0) (Ψ a Y') - sheaf.ht (v, 0) (Ψ a Y) + b * (rk (Ψ a Y) - rk (Ψ a Y'))) -
        (sheaf.ht (v, φ) (Ψ a' Y') - sheaf.ht (v, φ) (Ψ a' Y) + (b - comass ψ) * (rk (Ψ a' Y) - rk (Ψ a' Y')))) ≤ bound ∧
      A * (sheaf.h0 (v, 0) (Ψ a Y') (Ψ a Y) b - sheaf.h0 (v, φ) (Ψ a' Y') (Ψ a' Y) (b - comass ψ)) ≤ bound
  ht_twist {ι : Type} [Finite ι] {Y : K.Sub ι} {v a m} {φ : N} : Room φ.1 m → W.Safe x A a m Y → W.Fin v Y →
    A * sheaf.ht (v, φ) (toValues.Ψ a Y) = A * sheaf.ht (v, 0) (toValues.Ψ a Y) - 2 * (W.form Y).bil (Probe.mul x φ.1) v + rk Y * ‖φ.1‖ ^ 2
  ht_sup_twist {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v a m} {φ : N} : Room φ.1 m → W.Safe x A a m Y' → W.Safe x A a m Y → Y' ≤ Y →
    W.Neutral v Y' → W.Fin v Y → sheaf.ht (v, φ) (Φ Y' ⊔ toValues.Ψ a Y) = sheaf.ht (v, φ) (toValues.Ψ a Y) - sheaf.ht (v, φ) (toValues.Ψ a Y')
  h1_twist {ι : Type} [Finite ι] {Y : K.Sub ι} {v a m b} {φ : N} : Room φ.1 m → W.Safe x A a m Y → W.Fin v Y →
    (∀ a' ∈ Set.Icc (a - m) (a + m), sheaf.h1 (v, 0) ⊥ (toValues.Ψ a' Y) b = 0) → sheaf.h1 (v, φ) ⊥ (toValues.Ψ a Y) (b + m) = 0
  h0_twist {ι : Type} [Finite ι] {Y' Y : K.Sub ι} {v a m b} {φ : N} : Room φ.1 m → W.Safe x A a m Y' → W.Safe x A a m Y → Y' ≤ Y →
    W.Neutral v Y' → W.Fin v Y → (∀ a' ∈ Set.Icc (a - m) (a + m), sheaf.h0 (v, 0) (Φ Y' ⊔ toValues.Ψ a' Y) ⊤ b = 0) →
      sheaf.h0 (v, φ) (Φ Y' ⊔ toValues.Ψ a Y) ⊤ (b - m) = 0

structure AllSections (N : Submodule ℝ S.N) [IsProbeSpace N] where
  on (A : ℝ) : 0 < A → W.Sections x N A
  ht_eq {ι : Type} [Finite ι] {Y : K.Sub ι} {v a A A'} (p : 0 < A) (p' : 0 < A') : W.Fin x Y → W.Fin v Y → a ≤ A → A ≤ A' → W.h0 x Y ⊤ (a - A) = 0 →
    A' * (on A' p').sheaf.ht (v, 0) ((on A' p').Ψ a Y) = A * (on A p).sheaf.ht (v, 0) ((on A p).Ψ a Y)

structure IsSubquot (Q : Subquot K Unit) [Module k Q.lin.M] [Linear k Q.lin] (W' : FlatSheaf k U Q.lin) : Prop where
  fin {ι : Type} [Finite ι] (x) (Y : Q.lin.Sub ι) : W'.Fin x Y ↔ W.Fin x (Q.raise Y)
  h0 {ι : Type} [Finite ι] {x} {Y' Y : Q.lin.Sub ι} : W'.Fin x Y' → W'.Fin x Y → Y' ≤ Y → ∀ t, W.h0 x (Q.raise Y') (Q.raise Y) t = Q.size * W'.h0 x Y' Y t

structure IsProduct (W₁ : FlatSheaf k U₁ K₁) (W₂ : FlatSheaf k U₂ K₂) (f₁ : ShiftEquivariantMap U U₁) (f₂ : ShiftEquivariantMap U U₂) (l : Emb K₁ K) (r : Emb K₂ K) : Prop where
  scalars_left : l.KeepsScalars k
  scalars_right : r.KeepsScalars k
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] (X : K₁.Sub ι) (Y : K₂.Sub κ) : rk ((l X).tens (r Y)) = rk X * rk Y
  fin_left {ι : Type} [Finite ι] {X : K₁.Sub ι} {x} : W₁.Fin (f₁ x) X → W.Fin x (l X)
  fin_right {ι : Type} [Finite ι] {Y : K₂.Sub ι} {x} : W₂.Fin (f₂ x) Y → W.Fin x (r Y)
  slopes {ι κ : Type} [Finite ι] [Finite κ] {X' X : K₁.Sub ι} {Y' Y : K₂.Sub κ} {x} : W₁.Fin (f₁ x) X' → W₁.Fin (f₁ x) X → X' ≤ X →
    W₂.Fin (f₂ x) Y' → W₂.Fin (f₂ x) Y → Y' ≤ Y →
      W.slopes x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) ((l X).tens (r Y)) = (W₁.slopes (f₁ x) X' X).conv (W₂.slopes (f₂ x) Y' Y)

variable (k S) in
structure Theory where
  Mem {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] : FlatSheaf k U K → Prop
  sections {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} :
    Mem W → ∀ x (N : Submodule ℝ S.N) [IsProbeSpace N], Nonempty (W.AllSections x N)
  subquot {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} :
    Mem W → ∀ Q : Subquot K Unit, (∀ x, W.Neutral x Q.bot) → (∀ x, W.Neutral x Q.top) → ∃ W', W.IsSubquot Q W' ∧ Mem W'
  comap {U U' : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] [FiniteDimensional ℝ U']
    {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} : Mem W → ∀ f : ShiftEquivariantMap U' U, Function.Surjective f → Mem (W.comap f)

def IsFlat : Prop := ∃ T : Theory S k, T.Mem W

variable {W}

theorem IsFlat.sections (h : W.IsFlat) (x) (N : Submodule ℝ S.N) [IsProbeSpace N] : Nonempty (W.AllSections x N) :=
  let ⟨T, m⟩ := h; T.sections m x N

theorem IsFlat.subquot (h : W.IsFlat) (Q : Subquot K Unit) (b : ∀ x, W.Neutral x Q.bot) (t : ∀ x, W.Neutral x Q.top) : ∃ W', W.IsSubquot Q W' ∧ W'.IsFlat :=
  let ⟨T, m⟩ := h; (T.subquot m Q b t).imp fun _ h => ⟨h.1, T, h.2⟩

theorem IsFlat.comap [FiniteDimensional ℝ U'] (h : W.IsFlat) (f : ShiftEquivariantMap U' U) (onto : Function.Surjective f := by exact fun x => ⟨Function.swap x, rfl⟩) :
    (W.comap f).IsFlat := let ⟨T, m⟩ := h; ⟨T, T.comap m f onto⟩

end FlatSheaf
end GaussianFoundations.Points.Construction
