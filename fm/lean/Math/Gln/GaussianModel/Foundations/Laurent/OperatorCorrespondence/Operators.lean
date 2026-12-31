import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms
import Gln.GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub
open Galois (SubField turn)
variable {L L' : Lin}

variable (L) in
def operators : Subring (AddMonoid.End L.M) where
  carrier := {f | ∃ Γ : L.Sub (Unit ⊕ Unit), ∀ v w, Γ.Rel v w ↔ f ∘ v = w}
  zero_mem' := ⟨relOfMat 0, by simp [funext_iff]⟩
  one_mem' := ⟨relOfMat 1, by simp⟩
  neg_mem' := fun {f} ⟨Γ, h⟩ => ⟨(relOfMat (-1)).relComp Γ, fun v w => by simp [h]; rfl⟩
  mul_mem' := fun ⟨Γ, h⟩ ⟨Δ, k⟩ => ⟨Γ.relComp Δ, by simp [h, k, Function.comp_assoc]⟩
  add_mem' := fun {f g} ⟨Γ, h⟩ ⟨Δ, k⟩ =>
    ⟨(Γ.comap (Mat.fst.prod 1) ⊓ Δ.comap (.pair (Mat.fst.comp .fst) (Mat.snd.comp .fst - .snd)) : L.Sub (_ ⊕ Unit)).map .fst, fun v w => by
      simp only [Lin.Sub.Rel] at h k
      rw [Lin.Sub.Rel, mem_map_fst]; simp [Lin.Sub.Rel, h, k, eq_sub_iff_add_eq']; rfl⟩

def Op (L : Lin) : Type := operators L

namespace Op

instance instRing : Ring (Op L) := inferInstanceAs (Ring (operators L))
instance : FunLike (Op L) L.M L.M := ⟨fun x => x.1, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩

def graph (x : Op L) : L.Sub (Unit ⊕ Unit) := x.2.choose

@[simp] theorem rel_graph {x : Op L} {v w} : x.graph.Rel v w ↔ x (v ()) = w () :=
  (x.2.choose_spec v w).trans (funext_iff.trans Unique.forall_iff)

def range (x : Op L) : L.Sub Unit := x.graph.map .snd

instance [Ranked L] : Norm (Op L) := ⟨fun x => rk x.range⟩

theorem exists_graph {Γ : L.Sub (Unit ⊕ Unit)} : (∃ x : Op L, x.graph = Γ) ↔ Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ := by
  simp only [← relImage_bot, SetLike.ext_iff (q := (⊤ : L.Sub Unit)), SetLike.ext_iff (q := (⊥ : L.Sub Unit)), mem_map_fst, mem_relImage,
    mem_bot, mem_top, exists_eq_left, iff_true]
  refine ⟨?_, fun ⟨t, s⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun v => ⟨x ∘ v, by simp⟩, fun v => by simp [show x 0 = 0 from map_zero x.1, funext_iff, Unique.forall_iff, eq_comm]⟩
  choose f r using t
  have e v w : Γ.Rel v w ↔ f v = w := ⟨fun h => sub_eq_zero.1 ((s _).1 (by simpa using (r v).sub h)), fun h => h ▸ r v⟩
  let x : operators L := ⟨AddMonoidHom.mk' (fun a => f (fun _ => a) ()) fun _ _ => congrFun ((e _ _).1 ((r _).add (r _))) (), Γ, e⟩
  exact ⟨x, rel_ext fun v w => (x.2.choose_spec v w).trans (e v w).symm⟩

def map (φ : Hom L L') (x : Op L) : Op L' := Exists.choose <| (exists_graph (Γ := φ x.graph)).2 <| by
  simp [-Hom.map_map, -Hom.map_comap, ← φ.map_map, ← φ.map_comap, exists_graph.1 ⟨x, rfl⟩]

@[simp] theorem graph_map (φ : Hom L L') (x : Op L) : (x.map φ).graph = φ x.graph := Exists.choose_spec (p := fun y : Op L' => y.graph = _) _

instance [Sited L] : SMul (Equiv.Perm Site) (Op L) := ⟨fun g => map (perm g).toHom⟩

end Op

structure HasProducts [Sited L] (F : SubField L) : Prop where
  packings : F.HasPackings
  swaps (g : Equiv.Perm Site) (R : Set Site) {ι : ℕ → Type} [∀ n, Finite (ι n)] (X : ∀ n, L.Sub (ι n)) :
    R.Countable → (∀ s ∈ R, g s = s) → (∀ n, F (X n)) →
      ∃ Θ : L.Sub (Unit ⊕ Unit), F Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n, turn Θ (X n) = perm g (X n)

class Products (L : Lin) [Sited L] : Prop where
  out : HasProducts (⊤ : SubField L)

end GaussianFoundations.Laurent
