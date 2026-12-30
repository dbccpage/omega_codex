import Gln.GaussianModel.Varieties.Contraction.TorsionTests
import Mathlib.RingTheory.Flat.TorsionFree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound TensorProduct GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen Idx)

variable {A Λ α F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] [BigLength Λ] [Fintype α] {S : Blocks}
  (X : Variety A) [e : Embedded X S] (u : S.ι → ℕ)

instance instFiniteSubtypeAMemSubmoduleDeg_gaussianModel (g) : Module.Finite A (X.deg g) := Module.Finite.iff_fg.2 (X.fg_deg g)
instance [h : Jets.Base X] (g) : Module.Free A (X.deg g) := have := h.flat; Module.free_of_finite_type_torsion_free'

variable [Jets.Base X]

abbrev Index (d : ℕ) := Fin (finrank A (X.deg (d • e.unit u)))

def basis (d : ℕ) : Basis (Index X u d) A (X.deg (d • e.unit u)) := finBasis ..

@[reducible] def Word : List ℕ → Idx
  | [] => .of Unit
  | d :: w => .of (Index X u d × Word w)

def Kills : ∀ w, (ℕ → S.Mark) → (Word X u w → Qbar) → Prop
  | [], _, _ => True
  | d :: w, m, c => ∃ φ : Dual Qbar (Qbar ⊗[A] X.A), (∀ f ∈ (m 0).ideal u, φ (e.bar f) = 0) ∧
      ∃ c', Kills w (m <| · + 1) c' ∧ ∀ p, c p = φ (1 ⊗ₜ basis X u d p.1) * c' p.2

variable {X} in
def omega {ι : Type} (d : ℕ) (E : Set (ι → X.A)) : Set (Index X u d × ι → X.A) :=
  {f | (∀ φ : Dual A X.A, (fun i => ∑ p, φ (f (p, i)) • (basis X u d p).1) ∈ E) ∧ ∀ i, ∑ p, (basis X u d p).1 ⊗ₜ[A] f (p, i) ∈ e.thick u}

structure Ord where
  word : List ℕ
  set (u : S.ι → ℕ) : Set (Word X u word → X.A)

namespace Ord
variable {X} (E : Ord X) (s : S.ι → ℕ)

@[simps word] def omega (d : ℕ) : Ord X := ⟨d :: E.word, fun u => Contract.omega u d (E.set u)⟩

variable (X) in
def ofWord (w : List ℕ) : Ord X := w.foldr (fun d E => E.omega d) ⟨[], fun _ => .univ⟩

def deg (b : ℤ) : Set (Word X u E.word → X.A) := {f ∈ E.set u | ∀ i, f i ∈ X.deg (b • e.unit u)}

def Regular (a : ℕ) : Prop := ∀ n > 0, ∀ b : ℤ, a ≤ b → letI u := n • s
  (∀ f, ∀ r ≠ (0 : A), r • f ∈ Submodule.span A (E.deg u b) → f ∈ E.deg u b) ∧ (∀ c : ℕ, ∀ x ∈ X.deg (c • e.unit u), ∀ f ∈ E.deg u b, x • f ∈ E.set u) ∧
    ∀ c : Finset _ → _, (∀ T, c T ∈ E.deg u (b + T.card)) → Koszul.d (e.axes u).val c = 0 → ∃ c' : Finset _ → _, (∀ T, c' T ∈ E.deg u (b + T.card)) ∧ Koszul.d (e.axes u).val c' = c

def Pure (a : ℕ) : Prop := ∀ n > 0, ∀ d ≥ a, ∀ b ≥ a, letI u := n • s
  letI V := {f : Index X u d × _ → X.A | ∀ i, f i ∈ X.deg (b • e.unit u)}
  letI W := Set.image2 (· + ·) {f ∈ V | ∀ φ : Dual A X.A, (fun i => ∑ p, φ (f (p, i)) • (basis X u d p).1) ∈ E.set u} {f ∈ V | ∀ i, ∑ p, (basis X u d p).1 ⊗ₜ[A] f (p, i) ∈ e.thick u}
  ∀ f ∈ V, ∀ r ≠ (0 : A), r • f ∈ W → f ∈ W

def Sound (a : ℕ) : Prop := ∀ v : List ℕ, (∀ d ∈ v, a ≤ d) → letI F := v.foldr (fun d E => E.omega d) E; F.Regular s a ∧ F.Pure s a

variable (X) in
def marked (w : List ℕ) (b : ℕ) (T : Set (S.Mark × (ℕ → S.Mark))) : Submodule Qbar (Word X u w → Qbar ⊗[A] X.A) :=
  .pi .univ (fun _ => (X.deg (b • e.unit u)).baseChange Qbar) ⊓
    ⨅ m ∈ T, ⨅ (c) (_ : Kills X u w m.2 c), (((m.1.ideal u).map e.bar).restrictScalars Qbar).comap (∑ i, c i • .proj i)

def Cut (a : ℕ) : Prop := ∀ b ≥ a, ∀ ε > 0, ∃ T : Set _, T.Finite ∧ ∀ᶠ n : ℕ in atTop, letI u := n • s
  letI V := Submodule.span Qbar ((fun f i => (1 : Qbar) ⊗ₜ[A] f i) '' E.deg u b)
  V ≤ marked X u E.word b T ∧ finrank Qbar (marked X u E.word b T) ≤ finrank Qbar V + ε * S.vol (u ·) ^ (E.word.length + 1)

def generic [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) (W : Problem S F α) (b : ℕ) : ℝ := γ.limit (fun W u =>
  letI u := s * u
  letI V : Submodule R (Word X u E.word → R ⊗[Qbar] S.Ring) := .span R
    ((fun f i => (1 : R) ⊗ₜ S.reduce (.map (algebraMap A Qbar) (f i))) '' {f : _ → S.Poly A | e.reduce ∘ f ∈ E.deg u b})
  rdim R ↥(Submodule.pi .univ (fun _ => W.sol u fun k => b * u k) ⊓ ⨅ a, V.comap ((LinearMap.proj (φ := fun _ : α => R ⊗[Qbar] S.Ring) a).compLeft _)) /
    S.vol (u ·) ^ E.word.length) W / S.vol (s ·)

def act (D : List ℕ →₀ ℝ) : End ℝ (Ord X →₀ ℝ) := D.sum fun w c => c • Finsupp.lmapDomain ℝ ℝ fun E => w.foldr (fun d E => E.omega d) E

end Ord

namespace Layout
variable {G : Local A} (L : Layout S G)

@[reducible] def power : List ℕ → G.Frame
  | [] => .one
  | _ :: w => L.frame.mul (power w)

instance has_power : ∀ w, G.Has (L.power w)
  | [] => inferInstanceAs (G.Has .one)
  | _ :: w => have := has_power w; inferInstanceAs (G.Has (.mul ..))

def meet (Q : G.Value Λ) (N : Submodule Λ (α → L.sec X Q)) (b : ℕ) (E : Ord X) : ℝ :=
  letI P i := Word X (L.u i) E.word → A
  letI V := (L.sec X Q).toValue.pi α
  rlen Λ ↥(V.sub P (L.power E.word) (.all fun _ => A) N ⊓ ⨅ (a : α) (n) (m : Fin n → (L.frame.mul (L.power E.word)).Mat fun _ => A)
    (l : Fin n → Cov (fun _ => X.A) L.frame) (l' : Fin n → Cov P (L.power E.word))
    (_ : ∀ i x, ∀ f ∈ E.deg (L.u i) b, ∑ j, ∑ y, m j i x y * l' j i y.2 (l j i y.1 ∘ f) = 0),
      (∑ j, Q.op (G.mat _ (m j)) ∘ₗ Q.eval (l j) ∘ₗ LinearMap.proj a ∘ₗ V.eval (l' j)).ker)

end Layout
end GaussianVarieties.Contract
