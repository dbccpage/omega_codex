import Gln.GaussianModel.SteinbergForms.Lifting.Basic.MatrixRanks
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.CentralCoordinates

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees

variable {ι κ κ' : Type} [Fintype κ] [DecidableEq κ] [DecidableEq κ'] {n n' : ℕ} {A : Nets κ n} {C : Type*} [Category* C]

abbrev Sides (ι κ : Type) := (ι → Bool) → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ

variable (S : ι → A.Parts) (ν : Sides ι κ) (W : ℕ)

def Tors [Preadditive C] : ObjectProperty (A.Mod C) := fun N => ∀ i, N.Torsion (S i).ϖ

variable [Abelian C] [SemiLength C] (F : A.Mod C → ℝ)

structure Adds : Prop where
  abs_le {N : A.Mod C} : Tors S N → |F N| ≤ W * A.size W N
  ext {M N P : A.Mod C} : Tors S N → M.Ext N P → |F N - F M - F P| ≤ W * (A.defect W M + A.defect W P)

structure Valid : Prop extends Adds S W F where
  side {N : A.Mod C} {p : ι → Bool} : Tors S N → (∀ i, N.Kills ((S i).ideal (p i))) → |F N - ν p fun a => len (N.obj a)| ≤ W * A.defect W N

def Long : Prop := ∀ k (N P : ℕ → A.Mod C), Tors S (N 0) → (∀ j < k, (P j).Ext (N j) (N (j + 1))) →
  |F (N 0) - F (N k) - ∑ j ∈ range k, F (P j)| ≤ W * (A.defect W (N k) + ∑ j ∈ range k, A.defect W (P j))

structure Functional where
  toFun : (A.degrees.Block → ℝ) → ℝ
  smul (c : ℝ) (ρ) : toFun (c • ρ) = c * toFun ρ
  valid' (C : LenCat ℚ) : Valid S ν W fun N : A.Mod C => toFun N.ranks

instance : CoeFun (Functional S ν W) fun _ => (A.degrees.Block → ℝ) → ℝ := ⟨Functional.toFun⟩

variable {S ν W} in
def Functional.IsLong (F : Functional S ν W) : Prop := ∀ C : LenCat ℚ, Long S W fun N : A.Mod C => F N.ranks

structure Hom (A' : Nets κ' n') (A : Nets κ n) (d : (κ' → ℕ) →+ κ → ℕ) (m : ℕ) where
  φ : A'.B →+* A.B
  mem {a s} : s ∈ A'.sec a → φ s ∈ A.sec (d a)
  net (k : κ') : A.grid.IsNet m (fun j => d (Pi.single k j)) fun i => φ (A'.x k i)

namespace Hom
variable {A' : Nets κ' n'} {d : (κ' → ℕ) →+ κ → ℕ} {m : ℕ} (f : A'.Hom A d m)

theorem mem_hom (c) {a b s} (h : s ∈ A'.hom a b) : f.φ s ∈ A.hom (c + d a) (c + d b) := by
  obtain rfl | ⟨_, rfl, k⟩ := Forms.hom_cases h
  exacts [by simp, Forms.mem_hom (f.mem k) (by rw [map_add, add_assoc])]

@[reducible] def res {C : Type*} [Category* C] [Preadditive C] (c : κ → ℕ) : A.Mod C ⥤ A'.Mod C where
  obj N := N.comap _ f.φ (c + d ·) (f.mem_hom c)
  map u := ⟨fun _ => u.app _, fun h => u.comm (f.mem_hom c h)⟩

def block (m : A'.degrees.Block) : A.degrees.Block := ⟨fun i => 0 + d (m.src i), fun j => 0 + d (m.tgt j), fun i j => f.φ (m.entry i j), fun i j => f.mem_hom 0 (m.mem i j)⟩

structure Keeps (S' : A'.Parts) (S : A.Parts) : Prop where
  ϖ : ∃ k : ℕ, ∃ r ∈ A.sec 0, f.φ S'.ϖ ^ k = S.ϖ * r
  ideal {p a s} : s ∈ S'.ideal p a → f.φ s ∈ S.ideal p (d a)

def ofStrict {A' : Nets κ' n} (φ : A'.B →+* A.B) (mem : ∀ {a s}, s ∈ A'.sec a → φ s ∈ A.sec (d a))
    (h : ∀ k, ∃ l, d (Pi.single k 1) = Pi.single l 1 ∧ ∀ i, φ (A'.x k i) = A.x l i) : A'.Hom A d 1 :=
  ⟨φ, mem, fun k => (h k).elim fun l e => by simpa only [e.2] using A.grid_isNet l fun j _ => by rw [← e.1, ← map_add, Pi.single_add]⟩

end SteinbergForms.Lifting.Nets.Hom
