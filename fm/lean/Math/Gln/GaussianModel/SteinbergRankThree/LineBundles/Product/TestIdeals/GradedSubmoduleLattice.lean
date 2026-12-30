import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.FlatModuleNumber

noncomputable section
namespace SteinbergRankThree.Bundles.Pieces
open GaussianFoundations Maass RankTwoForms Curves

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {V I : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V]

section

variable {M : Weights} {φ : M.S →+* Module.End (UnitBallSubring₆ K) V}

instance : Min (Pieces φ) := ⟨fun A B => ⟨A.obj ⊓ B.obj, fun m k => ⟨A.act_mem m k.1, B.act_mem m k.2⟩⟩⟩
instance : Max (Pieces φ) := ⟨fun A B => ⟨A.obj ⊔ B.obj, fun m k => by
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 k
  rw [map_add]; exact Submodule.add_mem_sup (A.act_mem m a) (B.act_mem m b)⟩⟩
instance : PartialOrder (Pieces φ) := .lift obj fun _ _ => Pieces.ext
instance : Lattice (Pieces φ) := Function.Injective.lattice obj (fun _ _ => Pieces.ext) .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl
instance : OrderBot (Pieces φ) where
  bot := ⟨⊥, by simp +contextual⟩
  bot_le _ _ := bot_le

variable {A B : Pieces φ}

theorem le_def : A ≤ B ↔ ∀ a, A.obj a ≤ B.obj a := .rfl
@[simp] theorem obj_inf (a) : (A ⊓ B).obj a = A.obj a ⊓ B.obj a := rfl
@[simp] theorem obj_sup (a) : (A ⊔ B).obj a = A.obj a ⊔ B.obj a := rfl
@[simp] theorem obj_bot (a) : (⊥ : Pieces φ).obj a = ⊥ := rfl

structure Saturated (N A : Pieces φ) : Prop where
  le : N ≤ A
  out (a t) : deep t (N.obj a) ⊓ A.obj a ≤ N.obj a

end

variable [TatePeriod] [Fintype I] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {e : ℕ}

def rank (ρ : State (weights I) (UnitBallSubring₆ K) e) (A : Pieces φ) : ℝ := ρ.size (A.mod.quot (uniformizerPowWeight I 1) 0)

end SteinbergRankThree.Bundles.Pieces
