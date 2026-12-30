import Gln.GaussianModel.RankTwo.Points.Levels.AdmissibleReciprocity
import Gln.GaussianModel.RankTwo.Points.Levels.TypicalPlace

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Lin.Sub Filter
open GaussianFoundations.Motives (Qbar)

variable {K : Lin} {P α β κ : Type} [Finite α] [Finite β] [Finite κ]

def block (A : α → K.Sub Unit) (C : K.Sub κ) (E : β → K.Sub Unit) : K.Sub (α × Unit ⊕ κ ⊕ β) := (pi A).prod (C.prod (coords E))

def blocks (a b : ℕ) (A : α → K.Sub Unit) (C : K.Sub κ) (E : β → K.Sub Unit) :=
  block (fun j : Fin a × α => A j.2) ((C.right (Fin a)).prod (⊤ : K.Sub (Fin b))) fun j : Fin a × β => E j.2

variable [Tensor K] [ValuedField K] {C : K.Sub κ}

theorem joint_block {V : Functions P} {A : P → α → _} {E : P → β → _} (h : ∀ a b, V.Tests fun z => blocks a b (A z) C (E z)) :
    V.Joint fun z => block (A z) C (E z) := fun ν μ _ _ => by
  obtain ⟨⟨a, ⟨e⟩⟩, b, ⟨e'⟩⟩ := And.intro (Finite.exists_equiv_fin ν) (Finite.exists_equiv_fin μ)
  let u : (Fin a × α) × Unit ⊕ (Fin a × κ ⊕ Fin b) ⊕ Fin a × β ≃ ν × (α × Unit ⊕ κ ⊕ β) ⊕ μ :=
    ⟨Sum.elim (fun j => .inl (e.symm j.1.1, .inl (j.1.2, j.2))) <| Sum.elim (Sum.map (.map e.symm (.inr ∘ .inl)) e'.symm) (.inl ∘ .map e.symm (.inr ∘ .inr)),
      Sum.elim (fun j => j.2.map (fun k => ((e j.1, k.1), k.2)) (.map (fun k => .inl (e j.1, k)) (e j.1, ·))) fun j => .inr (.inl (.inr (e' j))),
      by simp [Function.LeftInverse], by simp [Function.RightInverse, Function.LeftInverse]⟩
  have eq (z) : (blocks a b (A z) C (E z)).map (.pull u.symm) = ((block (A z) C (E z)).right ν).prod ⊤ := by
    rw [← reindex_eq_map]; ext; simp [blocks, block, u, e.symm.surjective.forall, forall_and]
  have : V.Tests _ := @Functions.Tests.map _ _ _ _ _ _ _ _ _ _ (h a b) (.pull u.symm)
  simp only [eq] at this; exact @this

def SameBlocks (A A' : α → K.Sub Unit) (C : K.Sub κ) (E E' : β → K.Sub Unit) : Prop :=
  (Functions.equal true false).Joint fun b => block (bif b then A else A') C (bif b then E else E')

theorem sameBlocks {A A' : α → _} {E E' : β → _} (h : ∀ k : ℕ × ℕ, Alike (blocks k.1 k.2 A C E) (blocks k.1 k.2 A' C E')) : SameBlocks A A' C E E' :=
  joint_block fun a b => h (a, b)

theorem made_block (A : P → α → K.Sub Unit) (C : K.Sub κ) (E : P → β → K.Sub Unit) : letI X z := block (A z) C (E z)
    (∀ j, Made X (A · j)) ∧ Made X (fun _ => C) ∧ ∀ b, Made X (E · b) :=
  have h := (Made.self (X := fun z => block (A z) C (E z))).of_prod
  ⟨h.1.of_pi, h.2.of_prod.1, Made.of_pi ((h.2.of_prod.2.comap (.pull (·, ()))).congr fun _ => by ext; simp)⟩

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {Λ : Planes.Levels W} (D : Block Y Λ α β κ)

def Block.copies (a b : ℕ) : Block Y Λ (Fin a × α) (Fin a × β) (Fin a × κ ⊕ Fin b) :=
  ⟨(D.c ·.2), (D.C.right _).prod ⊤, (D.s ·.2), fun _ => D.disjoint _, by have := D.neutral; in_class, by have := D.off; in_class⟩

theorem Block.lim_eval [Sheaves L] [Places L] (F : Far W) (m) (l : F.I → ℝ) (P : F.I → _) (y : F.I → _) :
    (F.limit.lim fun i => D.eval m (l i) (P i) (y i)) = block (fun j => perm (D.c j) (F.member Y (P · j) (m j))) (F.limit.lim fun _ => D.C)
      fun b => F.limit.lim fun i => explicit Λ (l i) (D.s b) (y i b) := by simp [eval, block, coords, Far.member]

end RankTwoForms.Points.Levels
