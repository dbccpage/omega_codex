import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.Slopes.Morphism
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Sheaf Lin.Sub
open GaussianFoundations.Reduction (Reduces Keeps)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {α : Type} [Finite α] {v : L.Place} {h a b : ℝ} {f g e : L.Map α α}

def Sends (v : L.Place) (f : L.Map α α) (a b : ℝ) : Prop := ∃ A B, HasOrder v A a ∧ HasOrder v B b ∧ f.Mor (fun _ => -A) fun _ => -B

open Classical in
def reduce (v : L.Place) (h : ℝ) (f : L.Map α α) : (Loc v h).Map α α := if e : ∃ F : (Loc v h).Map α α, Reduces (redAt v h) f F then e.choose else 0

theorem reduce_eq {F : (Loc v h).Map α α} (r : Reduces (redAt v h) f F) : reduce v h f = F := by
  have e : ∃ F : (Loc v h).Map α α, Reduces (redAt v h) f F := ⟨F, r⟩
  simp only [reduce, e, ↓reduceDIte]; exact DFunLike.coe_injective (e.choose_spec.unique r)

namespace Sends
variable (r : RegularPlace v) (p : 0 < h)
include r p

theorem rel (s : Sends v f a b) {x} (m : x ∈ (twistAt v h a).pow α) : ∃ y ∈ (twistAt v h b).pow α, (redAt v h f.graph).Rel x y := by
  obtain ⟨A, B, oa, ob, mor⟩ := s
  let F := sheaf f.graph ⊓ ideals (Sum.elim (fun _ : α => A) fun _ : α => B)
  have ht : height F = Nat.card α * ddeg A := by
    rw [height_inf_ideals (by simp [oa.1, ob.1]) mor.bundle_graph₃,
      show (fun i => -Sum.elim (fun _ : α => A) (fun _ : α => B) i) = Sum.elim (fun _ => -A) fun _ => -B by ext (_ | _) : 1 <;> rfl, mor.deg_eq]
    simp [deg]
  have fst : F.map .fst = (ideal A).pow α := by
    refine Sheaf.eq_of_le ?_ (by simp [F, mor.bundle_graph₃]) ((height_map_le ..).trans (by simp [ht, height_ideal oa.1]))
    rintro _ ⟨x, m, rfl⟩; simpa using fun i => mem_ideals.1 m.2 (.inl i)
  have snd : F.map .snd ≤ (ideal B).pow α := by rintro _ ⟨x, m, rfl⟩; simpa using fun i => mem_ideals.1 m.2 (.inr i)
  rw [← r.imAt_ideal p oa, ← Lax.map_pow, ← fst, imAt_map] at m
  obtain ⟨y, k⟩ := mem_map_fst.1 m
  refine ⟨y, ?_, imAt_le_redAt (by simp [F, mor.bundle_graph₃]) k⟩
  rw [← r.imAt_ideal p ob, ← Lax.map_pow]
  exact (imAt v h).mono snd (by rw [imAt_map]; exact mem_map_snd.2 ⟨x, k⟩)

theorem reduces (s : Sends v f 0 b) : Reduces (redAt v h) f (reduce v h f) := by
  choose u _ e using fun x => s.rel r p (x := x) (by simp [twistAt_eq_top p])
  have k : Reduces (redAt v h) f u := .of_rel (fun _ _ => Lin.Map.rel_graph) e
  rwa [reduce_eq (F := ⟨u, _, k.rel_iff fun _ _ => Lin.Map.rel_graph⟩) k]

theorem mem (s : Sends v f 0 b) (x) : reduce v h f x ∈ (twistAt v h b).pow α := by
  obtain ⟨y, m, e⟩ := s.rel r p (x := x) (by simp [twistAt_eq_top p])
  rwa [((s.reduces r p).rel_iff (fun _ _ => Lin.Map.rel_graph) ..).1 e]

theorem range_eq (s : Sends v f 0 b) (t : Sends v g b 0) (u : Sends v e 0 0) (ee : e * e = e) (ef : e * f = f) (fg : f * g = e) :
    (reduce v h f).range = redAt v h e.range ⊓ (twistAt v h b).pow α := by
  simp only [Lin.Map.ext_iff, Lin.Map.mul_apply] at ee ef fg
  have F := s.reduces r p; have E := u.reduces r p
  refine le_antisymm (fun y m => ?_) fun y m => ?_
  · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
    exact ⟨F.mapsTo (X := ⊤) (fun x _ => Lin.Map.mem_image.2 ⟨_, mem_top, ef x⟩) x (by simp), s.mem r p x⟩
  obtain ⟨x, -, k⟩ := t.rel r p m.2
  have a := (E.sub .id).mapsTo (X := e.range) (Y := ⊥) (by simp [ee]) y m.1
  have b := ((F.comp (.mat .snd)).sub (E.comp (.mat .fst))).mapsTo (X := g.graph) (Y := ⊥) (fun x m => by simp [← Lin.Map.mem_graph.1 m, fg]) _ k
  simp [sub_eq_zero] at a b
  exact Lin.Map.mem_image.2 ⟨x, mem_top, b.trans a⟩

end Sends
end RankTwoForms.Points.Rows
