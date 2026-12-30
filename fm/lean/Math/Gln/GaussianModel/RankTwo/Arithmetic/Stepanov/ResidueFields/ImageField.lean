import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.PPoint.Extends
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {k M : SubField K} {x : Maass.PPoint M Ω} {σ : PartialFieldEmb k Ω}
  {ι κ : Type} [Finite ι] [Finite κ] {A B : K.Sub ι} (e : x.Extends σ) (r : k.Rich) (o : M ≤ old k)
include e r o

omit [Complete Ω] in
theorem pointValue_over_range (a : M A) : old σ.range (x A) := r.value_mem_overfield e (fun _ _ X m => ⟨X, m, rfl⟩) a (o a)

omit o in
theorem exists_isCompl_value {Y : Ω.Sub ι} (y : old σ.range Y) : ∃ C, M C ∧ IsCompl Y (x C) := by
  obtain ⟨_, ⟨C, c, rfl⟩, h⟩ := (r.range σ).exists_isCompl y
  exact ⟨C, e.le c, e.eq c ▸ h⟩

omit e r o [Complete K] [Complete Ω] in
theorem inf_of_top (a : M A) (b : M B) (t : x A ⊔ x B = ⊤) : x (A ⊓ B) = x A ⊓ x B :=
  (x.map_inf_iff a b).2 (le_antisymm (t ▸ le_top) (x.sup_le a b))

theorem exists_inf (a : M A) (b : M B) : ∃ C, M C ∧ x C = x A ⊓ x B := by
  obtain ⟨C, c, h⟩ := e.exists_isCompl_value r (Class.sup _ (e.pointValue_over_range r o a) (e.pointValue_over_range r o b))
  have s : x (B ⊔ C) = x B ⊔ x C := (x.map_inf_iff b c).1 (le_antisymm (x.inf_le b c) ((h.1.mono_left le_sup_right).le_bot.trans bot_le))
  refine ⟨A ⊓ (B ⊔ C), M.inf a (Class.sup _ b c), ?_⟩
  rw [inf_of_top a (Class.sup _ b c) (by rw [s, ← sup_assoc, h.sup_eq_top]), s]
  calc _ = x A ⊓ ((x B ⊔ x C) ⊓ (x A ⊔ x B)) := by rw [inf_comm (_ ⊔ _), ← inf_assoc, inf_sup_self]
    _ = _ := by rw [sup_inf_assoc_of_le _ le_sup_right, h.symm.inf_eq_bot, sup_bot_eq]

theorem exists_image (f : Mat ι κ) (a : M A) : ∃ C, M C ∧ x C = (x A).map f := by
  obtain ⟨C, c, h⟩ := e.exists_isCompl_value r (Y := x A ⊓ ker f) (Class.inf _ (e.pointValue_over_range r o a) (by in_class))
  obtain ⟨D, d, i⟩ := e.exists_inf r o a c
  have s : (x D).map f = (x A).map f := by
    have : x A ⊓ ker f ⊔ x D = x A := by rw [i, inf_comm _ (x C), ← sup_inf_assoc_of_le _ inf_le_left, h.sup_eq_top, top_inf_eq]
    rw [← this, Lin.Sub.map_sup, right_eq_sup]
    exact (map_le_iff.2 inf_le_right).trans bot_le
  refine ⟨D.map f, M.toClass.map d, (x.map_map_of_rk f d ?_).trans s⟩
  have z : x D ⊓ ker f = ⊥ := by rw [i, inf_right_comm, h.inf_eq_bot]
  have := rk_exact f (x D)
  rw [z, rk_bot, x.rk_eq d] at this
  linarith [rk_map_le f D]

def values : SubField Ω :=
  have inf {ι : Type} [Finite ι] {X Y : Ω.Sub ι} : (∃ A, M A ∧ x A = X) → (∃ A, M A ∧ x A = Y) → ∃ A, M A ∧ x A = X ⊓ Y := by
    rintro ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact e.exists_inf r o a b
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι} : (∃ A, M A ∧ x A = X) → ∃ A, M A ∧ x A = X.map f := by
    rintro ⟨A, a, rfl⟩; exact e.exists_image r o f a
  let C : Class Ω := {
    Mem X := ∃ A, M A ∧ x A = X
    top := ⟨⊤, M.top, x.map_top⟩
    inf := inf
    map := map _
    comap {ι κ _ _ f _} := by
      rintro ⟨A, a, rfl⟩
      convert map .fst (inf ⟨A.comap .snd, M.toClass.comap a, x.map_comap_snd a⟩ ⟨relOfMat f, by unfold relOfMat; in_class, x.map_relOfMat f⟩) using 4
      ext y; constructor
      · exact fun m => ⟨Sum.elim y (f.app y), ⟨by simpa using m, by simp [relOfMat]⟩, by simp⟩
      · rintro ⟨z, ⟨m, n⟩, rfl⟩; simp_all [relOfMat, sub_eq_zero] }
  ⟨C.closure, C.closed_closure, fun g _ h => map_mem_closure (f := (perm g ·)) (by fun_prop) h fun _ ⟨A, a, h⟩ =>
    ⟨perm g A, M.perm_mem g a, h ▸ x.map_perm g a⟩⟩

theorem values_iff {Y : Ω.Sub ι} : e.values r o Y ↔ Y ∈ closure ((x ·) '' {X | M X}) := .rfl

theorem values_self (a : M A) : e.values r o (x A) := subset_closure ⟨A, a, rfl⟩

theorem rich_valueField : (e.values r o).Rich :=
  (r.range σ).hasPackingsAndSwaps_of_le_of_le (fun _ _ _ ⟨A, a, h⟩ => subset_closure ⟨A, e.le a, (e.eq a).trans h⟩) fun ι _ _ h =>
    closure_minimal (Set.image_subset_iff.2 fun _ => e.pointValue_over_range r o) ((old σ.range).closed ι) ((e.values_iff r o).1 h)

end Maass.PPoint.Extends
