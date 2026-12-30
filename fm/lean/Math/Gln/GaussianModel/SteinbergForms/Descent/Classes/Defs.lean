import Gln.GaussianModel.SteinbergForms.Descent.Classes.Cycles
import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowsOfLegs
import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Cyc Legs

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E k K : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} (𝓜 : Model 𝔰) (e : 𝔾c → ℝ) [Tensor k] [Complete k] [Tensor K] [Complete K] {α β : Type}

def atLegs (l : Legs C.N K) : PartialFieldEmb 𝓜.v.const K := l.emb.compPartialFieldEmb ((𝔰.const.transfer 𝔰.incl).restrict 𝓜.const_eq.le)

@[simp] theorem atLegs_const (l : Legs C.N K) {ι : Type} [Finite ι] (X : E.Sub ι) : atLegs 𝓜 l (𝔰.const X) = l.emb (𝔰.incl X) :=
  show l.emb (𝔰.const.transfer 𝔰.incl (𝔰.const X)) = _ by simp

def FiniteRank : Prop := ∃ r, ∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e r

def Steady (l : ℕ → Legs C.N K) (z : ℕ → Cyc K 𝓜.v.toGround) : Prop :=
  ∃ T ψ v, ∀ n, (z n).frame = T ∧ (z n).cell = ψ ∧ (z n).IsBundle (atLegs 𝓜 (l n)) v

def OnRow (base : PartialFieldEmb (constants O.L) k) (A : α → β → ℝ) : Prop :=
  ∃ (k' : Lin) (_ : Tensor k') (_ : Complete k') (_ : IsRich k') (R : Row k' C.N base) (ι : Type) (_ : Fintype ι) (z : α → ι → ℕ → Cyc k' 𝓜.v.toGround)
    (z' : β → ι → ℕ → Cyc k' 𝓜.v.toGround) (c : α → ι → ℝ) (c' : β → ι → ℝ), (∀ a i, Steady 𝓜 R.legs (z a i)) ∧ (∀ b j, Steady 𝓜 R.legs (z' b j)) ∧
      ∀ n a b, ∑ i, ∑ j, c a i * c' b j * pair (atLegs 𝓜 (R.legs n)) e (z a i n) (z' b j n) = A a b

structure Basis extends Tower C.N where
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  r : ℕ
  size : ℝ
  y : Fin r → Cyc (FieldUltrapower 𝒰 K) 𝓜.v.toGround
  isBundle (a) : (y a).IsBundle ((udiag 𝒰 K).compPartialFieldEmb (atLegs 𝓜 toTower.legs)) size
  det_ne : (gram ((udiag 𝒰 K).compPartialFieldEmb (atLegs 𝓜 toTower.legs)) e y y).det ≠ 0
  closed : Nullstellensatz.SeparablyClosed K
  flat : FlatRankLe (atLegs 𝓜 toTower.legs) e r
  row {α β : Type} {A : α → β → ℝ} (u : Fin (r + 1) → α) (v) : OnRow 𝓜 e first.base A → ((Matrix.of A).submatrix u v).det = 0

namespace Basis
variable {𝓜 e} (B : Basis 𝓜 e) {H : Type} [Group H] [TopologicalSpace H]

abbrev base : PartialFieldEmb 𝓜.v.const (FieldUltrapower B.𝒰 B.K) := (udiag B.𝒰 B.K).compPartialFieldEmb (atLegs 𝓜 B.legs)

def matrix : Matrix (Fin B.r) (Fin B.r) ℝ := gram B.base e B.y B.y

def Extends (s : 𝔰.Sym) (σ : SitedFieldEmbedding (FieldUltrapower B.𝒰 B.K) (FieldUltrapower B.𝒰 B.K)) : Prop := σ.comp (udiag _ _) = (udiag _ _).comp (B.second.act s.1.1.2)

structure Represents (φ : H →* 𝔰.Sym) (ρ : H →* Matrix (Fin B.r) (Fin B.r) ℝ) : Prop where
  continuous : Continuous ρ
  isBundle {s σ} (a) : B.Extends (φ s) σ → ∃ v, ((B.y a).sym (𝓜.sym (φ s)) σ).IsBundle B.base v
  gram_eq {s σ} : B.Extends (φ s) σ → gram B.base e (fun a => (B.y a).sym (𝓜.sym (φ s)) σ) B.y = ρ s * B.matrix
  multiplies (s) : ρ s * B.matrix * (ρ s).transpose = 𝔾c.vol (φ s).1.scale ^ 3 • B.matrix
  eq_one {s} {g : 𝔾c} : (φ s).1.1 = 1 → 𝔰.act (φ s) = 𝔰.translate g → (∀ u, (𝔰.functions.scaling (φ s)).aut u = g⁻¹ * u * g) →
    (∀ u, e (g * u) = e u) → ρ s = 1

end Basis
end SteinbergForms.Descent
