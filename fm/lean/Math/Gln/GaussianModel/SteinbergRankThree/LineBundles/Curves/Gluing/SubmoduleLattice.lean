import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule
open CategoryTheory
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q N : NefGradedModule M R}

variable (P) in
@[simps] def times {a b : M.nef} {s} (h : s ∈ M.sec (b - a)) : P.shift a ⟶ P.shift b :=
  ⟨fun c => P.act (a + c) (b + c) s, fun k => P.act_comm (by simpa) (by simpa using k) (by abel)⟩

namespace Sub

theorem obj_injective : Function.Injective (obj (P := P)) := fun _ _ => Sub.ext

instance : PartialOrder P.Sub := .lift _ obj_injective

instance : Lattice P.Sub where
  sup A B := ⟨fun a => A.obj a ⊔ B.obj a, fun h m => by
    obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]; exact Submodule.add_mem_sup (A.act_mem h p) (B.act_mem h q)⟩
  inf A B := ⟨fun a => A.obj a ⊓ B.obj a, fun h m => ⟨A.act_mem h m.1, B.act_mem h m.2⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k a := sup_le (h a) (k a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k a := le_inf (h a) (k a)

instance : BoundedOrder P.Sub where
  top := ⟨fun _ => ⊤, by simp⟩
  bot := ⟨fun _ => ⊥, by simp +contextual⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

variable (u : P ⟶ Q) (A B : P.Sub) (a : M.nef)

variable {A B} in
theorem le_def : A ≤ B ↔ ∀ a, A.obj a ≤ B.obj a := .rfl

@[simp] theorem sup_obj : (A ⊔ B).obj a = A.obj a ⊔ B.obj a := rfl
@[simp] theorem inf_obj : (A ⊓ B).obj a = A.obj a ⊓ B.obj a := rfl
@[simp] theorem top_obj : (⊤ : P.Sub).obj a = ⊤ := rfl
@[simp] theorem bot_obj : (⊥ : P.Sub).obj a = ⊥ := rfl

instance instIsModularLattice : IsModularLattice P.Sub := ⟨fun _ _ h a => (sup_inf_assoc_of_le _ (h a)).le⟩

@[simps] def map : Q.Sub := ⟨fun a => (A.obj a).map (u.app a), fun h ⟨x, m, e⟩ => ⟨_, A.act_mem h m, e ▸ u.comm h x⟩⟩

@[simps] def comap (A : Q.Sub) : P.Sub := ⟨fun a => (A.obj a).comap (u.app a), fun h m => by simpa [u.comm h] using A.act_mem h m⟩

@[simps] def shift : (P.shift a).Sub := ⟨fun b => A.obj (a + b), fun h => A.act_mem (by simpa using h)⟩

theorem gc : GaloisConnection (map u) (comap u) := fun _ _ => forall_congr' fun _ => Submodule.map_le_iff_le_comap

theorem map_comp (v : Q ⟶ N) : A.map (u ≫ v) = (A.map u).map v := Sub.ext (funext fun _ => Submodule.map_comp ..)

theorem map_comap (A : Q.Sub) : (A.comap u).map u = map u ⊤ ⊓ A := by ext1; ext1; simp [Submodule.map_comap_eq]

theorem comap_map : (A.map u).comap u = A ⊔ comap u ⊥ := by ext1; ext1; simp [Submodule.comap_map_eq]

end Sub
end SteinbergRankThree.Bundles.Curves.NefGradedModule
