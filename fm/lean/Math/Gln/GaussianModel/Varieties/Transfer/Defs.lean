import Gln.GaussianModel.Varieties.Defs
noncomputable section
namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent

namespace Line
open Polynomial
variable {K L : Type} [CommRing K] [Fintype L] [DecidableEq L]

def rem (n : ℕ) (β : K) (t : ℝ) : Matrix (Fin n) (Fin n) K := .of fun p q => (X ^ p.1 %ₘ (X - C β) ^ ⌈t * n⌉₊).coeff q

def jet (n : L → ℕ) (s : L × K × ℝ) : Matrix (∀ l, Fin (n l)) (∀ l, Fin (n l)) K :=
  .of fun p q => ∏ l, (if l = s.1 then rem (n l) s.2.1 s.2.2 else 1) (p l) (q l)

end Line

def Blocks.Mark.Near {S : Blocks} (η : ℝ) (m m' : S.Mark) : Prop :=
  ∀ k, (m k).Forall₂ (fun p q => p.1 = q.1 ∧ (0 < p.2 ↔ 0 < q.2) ∧ |p.2 - q.2| ≤ if S.moving k then η else 0) (m' k)

namespace Germs
variable {F R L α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) [Fintype L] [DecidableEq L] [Fintype α] [Fintype β]

def lineRank (b : ℝ) (A : Matrix α β (L × Qbar × ℝ ⊕ F)) : ℝ := limUnder γ.filter fun i =>
  mrank (.of fun (p : α × (L → Fin ⌈b * γ.n i⌉₊)) (q : β × (L → Fin ⌈b * γ.n i⌉₊)) =>
    (A p.1 q.1).elim (fun s => algebraMap Qbar R (Line.jet _ s p.2 q.2)) fun x => if p.2 = q.2 then γ.lift x i else 0) / ⌈b * γ.n i⌉₊ ^ Fintype.card L

abbrev all : Germs (UltraPower R γ.filter) R := { γ with emb := .id _ _, const := toUltraPower Qbar R γ.filter, emb_const := rfl }

class HasLine : Prop where
  out {L κ : Type} [Fintype L] [DecidableEq L] [Fintype κ] (α β : Type) [Fintype α] [Fintype β] (s : κ → L × Qbar × ℝ) {b ε : ℝ} : 0 < b → 0 < ε →
    ∃ y : κ → F, ∀ A : Matrix α β (κ ⊕ UltraPower R γ.filter), (∀ p q x k, A p q = .inr x → y k ⫫ x) →
      |γ.all.lineRank b (A.map (Sum.map s id)) - mrank (A.map (Sum.elim (fun k => γ.emb (y k)) id))| ≤ ε

structure MovesLine (σ : Qbar ≃+* Qbar) (t : ℝ) (φ : F →ₒ[Qbar] F) : Prop where
  pos : 0 < t
  out {L α β : Type} [Fintype L] [DecidableEq L] [Fintype α] [Fintype β] (A : Matrix α β (L × Qbar × ℝ ⊕ F)) {b : ℝ} : 0 < b →
    γ.lineRank (t * b) (A.map (Sum.map (fun s => (s.1, σ s.2.1, s.2.2)) φ)) = γ.lineRank b A

class HasModels : Prop where
  out {S : Blocks} {J : Type} [Fintype J] (α : Type) [Fintype α] (m : J → S.Mark) {a : S.ι → ℝ} {ε : ℝ} : (∀ k, 0 < a k) → 0 < ε →
    ∃ y : J → F, ∀ f : J → α → UltraPower R γ.filter, (∀ j j' p, y j ⫫ f j' p) → |γ.all.dim (.range fun j => (m j, f j)) a -
      γ.dim (∅ : Problem S F Unit) a * (Fintype.card α - mrank (.of fun p j => γ.emb (y j) * f j p))| ≤ ε

end Germs
end GaussianVarieties
