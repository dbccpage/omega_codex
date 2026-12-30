import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.DualBundle
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {A E A' E' : Bundle Λ}

open DualBundle Bundle in
theorem Subquotient.lat_supInfLattice (e : Subquotient A E) (X : A.Sub) (Y Z : E.Lat) :
    e.lat (supInfLattice (e.sub X) Y Z) = supInfLattice X (e.lat Y) (e.lat Z) := by
  rw [supInfLattice_eq X (e.lat_mono (le_sup_left : Y ≤ Y ⊔ Z)) (e.lat_mono le_sup_right), ← e.lat_cut, inf_comm,
    e.induced.inf_eq, supInfLattice]
  congr 2
  refine (Sub.le_cut ..).antisymm <|
    (Sub.cut_mono (e.bot_le_sub X) (sup_le le_sup_right (Sub.cut_le _ le_sup_left)) (le_sup_right (a := Y))).trans ?_
  rw [← Sub.cut_sup, sup_idem]

theorem Subquotient.exists_dual (e : Subquotient A E) (a : Dual A A') (b : Dual E E') :
    ∃ e' : Subquotient A' E', e'.ratio = e.ratio ∧ e'.shift = -e.shift ∧
      ∀ X, e'.sub (a.sub X) = b.sub (e.sub X) := by
  obtain ⟨sub, hsub⟩ : ∃ sub : LatticeHom A'.Sub E'.Sub, ∀ X, sub (a.sub X) = b.sub (e.sub X) :=
    ⟨⟨⟨fun X => b.sub (e.sub (a.symm.sub X)), by simp [Dual.sub_sup, Dual.sub_inf]⟩,
      by simp [Dual.sub_sup, Dual.sub_inf]⟩, fun X => congrArg (fun X => b.sub (e.sub X)) (a.symm_sub_sub X)⟩
  have bot : sub ⊥ = b.sub (e.sub ⊤) := by simpa using hsub ⊤
  have top : sub ⊤ = b.sub (e.sub ⊥) := by simpa using hsub ⊥
  refine ⟨⟨e.ratio, -e.shift, e.ratio_pos, sub, fun S => a.sub (e.res (b.symm.sub S)),
    fun Y => a.lat (e.lat (b.symm.lat Y)), fun S => ?_, a.sub.surjective.forall.2 fun X => ?_,
    by simp [a.sub.surjective.forall, hsub], fun {X} h => ?_,
    a.lat.surjective.comp (e.lat_surjective.comp b.symm.lat.surjective), by simp, by simp,
    a.sub.surjective.forall.2 fun X => b.lat.surjective.forall₂.2 fun Y Z => ?_,
    b.lat.surjective.forall₂.2 fun Y Z => ?_⟩, rfl, rfl, hsub⟩
  · rw [hsub, sub_res, inf_comm, inf_sup_assoc_of_le _ (e.bot_le_sub _), b.sub_inf, b.sub_sup, b.sub_symm_sub, bot,
      top, sup_comm]
  · simp only [hsub, bot, Dual.val_sub, e.val_sub X, e.val_sub ⊤, Bundle.val_top]; ring
  · obtain ⟨X, rfl⟩ := a.sub.surjective X
    rw [a.finDeg_sub] at h
    rw [hsub, bot, b.deg_sub (by simpa), b.deg_sub (by simp), a.deg_sub h, e.deg_sub h, e.deg_sub .top, a.val_sub,
      Bundle.val_top]
    ring
  · simp only [hsub, Dual.cut_sub, Dual.symm_lat_lat]
    exact congrArg a.lat (e.lat_supInfLattice X Y Z)
  · rw [← mapLength, top, bot]; simp [e.induced.relVal_eq]

end FontaineMazurTheory
