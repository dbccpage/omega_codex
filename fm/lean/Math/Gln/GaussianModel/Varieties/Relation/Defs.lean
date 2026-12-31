import Gln.GaussianModel.Varieties.MarkedSpace.DivisionBySection
import Gln.GaussianModel.Cohomology.Classes.Product.Sites

noncomputable section
namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent TensorProduct Marked Jets
variable {S : Blocks} {F R α β κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]

namespace Blocks
variable (S)

abbrev Index (g : S.ι → ℤ) := Fin (Module.finrank Qbar (S.sections g))

def basis (g : S.ι → ℤ) : Module.Basis (S.Index g) Qbar (S.sections g) := Module.finBasis ..

abbrev degree (n : ℕ) (a : ℤ) (i : S.ι) : ℤ := a * (S.units n i : ℕ)

def thick (n : ℕ) (δ : ℝ) : Ideal (S.Ring ⊗[Qbar] S.Ring) := (S.embedded Qbar).thick fun i => ⌈δ * (S.units n i : ℕ)⌉₊

end Blocks

namespace Omega

variable (S R) in
structure Sub where
  ι : Idx
  val : Submodule R (ι → R ⊗[Qbar] S.Ring)

variable (S R κ) in
def rows (g : S.ι → ℤ) : Submodule R (κ → R ⊗[Qbar] S.Ring) := .pi .univ fun _ => (S.sections g).baseChange R

def solutions (n : ℕ) (θ : R → R) [Fintype α] (W : Problem S R α) : Submodule R (α → R ⊗[Qbar] S.Ring) := (S.marked R (S.units n)).sol (W.map θ).conds

def cross (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) (Z : Submodule R (β → R ⊗[Qbar] S.Ring)) : Submodule R (β → κ → R ⊗[Qbar] S.Ring) :=
  .pi .univ (fun _ => A) ⊓ ⨅ k, Z.comap ((LinearMap.proj k).compLeft β)

def contract (g) (φ : S.Ring →ₗ[Qbar] Qbar) : (κ × S.Index g → R ⊗[Qbar] S.Ring) →ₗ[R] κ → R ⊗[Qbar] S.Ring :=
  .pi fun k => ∑ p, (φ.smulRight (S.basis g p).1).baseChange R ∘ₗ .proj (k, p)

def expand (g) (k : κ) : (κ × S.Index g → R ⊗[Qbar] S.Ring) →ₗ[R] R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring) :=
  ∑ p, ((TensorProduct.mk Qbar S.Ring S.Ring).flip (S.basis g p)).baseChange R ∘ₗ .proj (k, p)

def omega (g) (I : Ideal (S.Ring ⊗[Qbar] S.Ring)) (X : Submodule R (κ → R ⊗[Qbar] S.Ring)) : Submodule R (κ × S.Index g → R ⊗[Qbar] S.Ring) :=
  (⨅ φ, X.comap (contract g φ)) ⊓ ⨅ k, ((I.restrictScalars Qbar).baseChange R).comap (expand g k)

namespace Sub

abbrev of [Fintype α] [DecidableEq α] (n : ℕ) (θ : R → R) (W : Problem S R α) : Sub S R := ⟨.of α, solutions n θ W⟩

abbrev pow (X : Sub S R) (N : ℕ) : Sub S R := ⟨.of (X.ι × Fin N), ⨅ j : Fin N, X.val.comap (.funLeft R _ (·, j))⟩

abbrev Ω (n a : ℕ) (δ : ℝ) (X : Sub S R) : Sub S R := ⟨.of (X.ι × S.Index (S.degree n a)), omega _ (S.thick n δ) X.val⟩

def gap (X Z : Sub S R) (u : Matrix X.ι Z.ι R) (g : S.ι → ℤ) : ℝ :=
  rdim R ↥(rows S R _ g ⊓ X.val) + rdim R ↥(rows S R _ g ⊓ Z.val) - 2 * rdim R ↥((rows S R _ g ⊓ X.val).map ((S.marked R 1).mat u) ⊓ Z.val)

end Sub

def koszul (n : ℕ) : Module.End R (Finset (Fin (S.width + 1)) → κ → R ⊗[Qbar] S.Ring) :=
  kos fun j => (LinearMap.mulRight R (1 ⊗ₜ S.reduce (S.axes Qbar (S.units n) j))).compLeft κ

def defect (n : ℕ) (A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)) (a : ℤ) : ℝ :=
  ∑ T : Finset (Fin (S.width + 1)), rdim R (A (a + T.card)) - 2 * rdim R ((Submodule.pi .univ fun T : Finset _ => A (a + T.card)).map (koszul n))

structure IsWindow (n : ℕ) (t : ℤ) (L : ℕ) (η : ℝ) (A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)) : Prop where
  le (a) : A a ≤ rows S R κ (S.degree n (t + a))
  fg (a) : (A a).FG
  mul_mem {a b f v} : f ∈ S.sections (S.degree n b) → v ∈ A a → (v · * 1 ⊗ₜ f) ∈ A (a + b)
  defect_le (a : ℕ) : a ≤ L → defect n A a ≤ η

def problem [DecidableEq α] (m : S.Spot → S.Mark) (W : Problem S F α) (G : Option (S.Spot × α ⊕ W) → F) : Problem S F α := .range <|
  Sum.elim (fun a => (.zero, Pi.single a (G none))) fun k : S.Spot × α ⊕ W => (k.elim (m ·.1) fun _ => .zero, fun a => (k.elim (Pi.single ·.2 1) (·.1.2) : α → F) a * G k)

variable (S) in
def corner (c : ℝ) (i : S.ι) : S.Mark := Function.update Blocks.Mark.zero i [({MvPolynomial.X (S.axis 0 i)}, c)]

def needed (W : Problem S F α) (s : ℕ × ℝ) : Set S.Mark := .range (Sum.elim (Sum.elim Blocks.Spot.mark fun w : W => w.1.1) (corner S (s.1 - s.2)))

def needed.of (W : Problem S F α) (s : ℕ × ℝ) (k : S.Spot × α ⊕ W) : needed W s := ⟨k.elim (·.1.mark) (·.1.1), .inl (k.map (·.1) id), by cases k <;> rfl⟩

def extend (θ : R →ₐ[Qbar] R) (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) : Submodule R (κ → R ⊗[Qbar] S.Ring) := .span R ((θ.toLinearMap.rTensor _ ∘ ·) '' A)

def spanned {ι : Type} [Fintype ι] (θ : R →ₐ[Qbar] R) (f : Matrix ι β (R ⊗[Qbar] S.Ring)) (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) : Submodule R (β → κ → R ⊗[Qbar] S.Ring) :=
  (Submodule.pi .univ fun _ : ι => A).map (.pi fun b => ∑ p, (LinearMap.mulRight R (θ.toLinearMap.rTensor _ (f p b))).compLeft κ ∘ₗ .proj p)

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) [Fintype α]

structure Lifts (W : Problem S F α) (P : ℕ → Problem S R α) : Prop where
  finite (i) : (P i).Finite
  mem : ∀ c ∈ W, ∀ᶠ i in γ.filter, (c.1, fun a => γ.lift (c.2 a) i) ∈ P i
  tendsto (a) : Tendsto (fun i => γ.scaled (Problem.size a) (P i) i) γ.filter (𝓝 (γ.dim W a))

open Classical in
def chosenLift (W : Problem S F α) : ℕ → Problem S R α := if W = ∅ then fun _ => ∅ else Classical.epsilon (γ.Lifts W)

def Alike (θ : R → R) (a₀ : ℝ) (w : ℕ → ℝ) (X Z : ℕ → Sub S R) : Prop := ∃ u : ∀ i, Matrix (X i).ι (Z i).ι R, ∀ b : S.ι → ℝ, (∀ k, a₀ ≤ b k) →
  Tendsto (fun i => (X i).gap (Z i) ((u i).map θ) (fun k => ⌈b k * (S.units (γ.n i) k : ℕ)⌉) / w i) γ.filter (𝓝 0)

def smoothed [DecidableEq α] (W : Problem S F α) (θ : R → R) (steps : List (ℕ × ℝ)) (i : ℕ) : Sub S R :=
  steps.foldr (fun s => Sub.Ω (γ.n i) s.1 s.2) (.of (γ.n i) θ (γ.chosenLift W i))

structure RegularFrom (a₀ : ℕ) (W : Problem S F α) : Prop where
  countable : W.Countable
  defect (a : S.ι → ℝ) : (∀ k, a₀ ≤ a k) → γ.defect W a = 0

def IsOmega [DecidableEq α] (W : Problem S F α) (s : ℕ × ℝ) (N : ℕ) (W' : Problem S F α) : Prop := ∃ (G : Option (needed W s) → F) (e : GaussianFoundations.Site ↪ GaussianFoundations.Site),
  γ.IsModel (S.volume <| γ.n ·) (fun i => (S.lineSpace R (γ.un S i) (γ.round (fun _ => s.1) i)).reindex (·.1)) N G ∧
    (∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (w.2 a, γ.lift (w.2 a))) ∧
      (∀ i, (Fintype.card α + 1) * Module.finrank Qbar (S.sections (γ.round (fun _ => s.1) i)) ≤ N * S.volume (γ.n i)) ∧ W' = problem (·.dual s.2) W (RamanujanBound.copyAlong e <| G <| ·.map (needed.of W s))

def Built [DecidableEq α] (a₀ : ℕ) (W : Problem S F α) : List (ℕ × ℝ) → ℕ → Problem S F α → Prop
  | [], N, W' => N = 1 ∧ W' = W
  | s :: steps, N, W' => ∃ N₁ N₂ W₁, N = N₁ * N₂ ∧ Built a₀ W steps N₁ W₁ ∧ W₁.Countable ∧ a₀ ≤ s.1 ∧ s.2 ∈ Set.Ioc 0 1 ∧ γ.IsOmega W₁ s N₂ W'

structure IsSmoothed [DecidableEq α] (a₀ : ℕ) (W : Problem S F α) (steps : List (ℕ × ℝ)) (N : ℕ) (W' : Problem S F α) : Prop where
  regular : γ.RegularFrom a₀ W'
  alike (θ : R →ₐ[Qbar] R) : γ.Alike θ a₀ (fun i => S.volume (γ.n i) ^ (steps.length + 1))
    (fun i => (Sub.of (γ.n i) θ (γ.chosenLift W' i)).pow (N * S.volume (γ.n i) ^ steps.length)) (γ.smoothed W θ steps)
  built : γ.Built a₀ W steps N W'

variable {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (c : K → ℝ) (W : ∀ k, Problem S F (α k))

def Killed (a₀ : ℕ) : Prop := ∀ μ grid C, γ.IsTest (S := S) μ grid C → (∀ a ∈ grid, ∀ k, (a₀ : ℝ) ≤ a k) → ∑ k, c k * limUnder atTop (fun s => μ ((W k).part s)) = 0

def OnWindows (p : ∀ (_ : ℕ) {κ : Type}, (ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)) → ℝ → Prop) (l : ℕ) : Prop := ∃ L : ℕ, ∀ t, ∀ ε > 0, ∃ η > 0, ∀ᶠ i in γ.filter,
  ∀ (κ : Type) [Fintype κ] (A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)), IsWindow (γ.n i) t L (η * (Fintype.card κ * S.volume (γ.n i))) A →
    p i A (ε * (Fintype.card κ * S.volume (γ.n i) ^ (l + 1)))

def NullAfter (steps : List (ℕ × ℝ)) : Prop := ∀ᶠ b : ℕ in atTop, ∀ e e' h, letI P := Pairing.copies Qbar R e e' h
  γ.OnWindows (fun i _ A ε => |∑ k, c k * rdim R (cross (extend P.left (A b)) (γ.smoothed (W k) P.right steps i).val)| ≤ ε) steps.length

def Generated {α : Type} [Fintype α] [DecidableEq α] (W : Problem S F α) (steps : List (ℕ × ℝ)) : Prop := ∀ᶠ b : ℕ in atTop, ∀ e e' h, letI P := Pairing.copies Qbar R e e' h
  ∃ (a : ℕ) (C : ℝ), γ.OnWindows (l := steps.length) fun i _ A ε => letI Z := γ.smoothed W P.right steps i
    ∃ (ι : Idx) (f : Matrix ι Z.ι (R ⊗[Qbar] S.Ring)), Fintype.card ι ≤ C * S.volume (γ.n i) ^ steps.length ∧
      (∀ p, f p ∈ rows S R _ (S.degree (γ.n i) (b - a)) ∧ P.right.toLinearMap.rTensor _ ∘ f p ∈ Z.val) ∧
        rdim R (cross (extend P.left (A b)) Z.val) ≤ rdim R (spanned P.right f (extend P.left (A a))) + ε

def _root_.GaussianVarieties.Omega.AfterBlock (p : List (ℕ × ℝ) → Prop) : Prop := ∃ᶠ a : ℕ in atTop, ∃ᶠ l in atTop, ∃ᶠ g : ℕ in atTop, ∀ (d : ℝ) (δ : List ℝ), δ.length = l →
  (∀ x ∈ d :: δ, 0 < x ∧ x ≤ 1) → p (δ.map (a + a, ·) ++ [(g, d)])

def Negligible : Prop := AfterBlock (γ.NullAfter c W)

end Germs
end GaussianVarieties
