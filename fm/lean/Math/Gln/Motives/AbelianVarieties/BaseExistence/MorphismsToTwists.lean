import Gln.GaussianModel.Varieties.Pascal.OperatorValues
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Relations
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.TorsionSheaves
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Divisors

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianFoundations.Large (Same)
variable {L L' : Lin} [World L] [World L'] {u : L.Map Unit Unit} {D D' U U' : L.Div}

section
open GaussianFoundations.Sheaf Lin.Sub
variable [Sheaves L] {P Q : L.Div}

theorem height_fst (b : Bdl u.graph) (p : 0 ≤ P) (q : 0 ≤ Q) :
    height ((sheaf u.graph ⊓ (ideal P).prod (ideal Q)).map .fst) = -deg (Sum.elim (fun _ => -P) fun _ => -Q) u.graph := by
  have s : sat (sheaf u.graph ⊓ (ideal P).prod (ideal Q)) = u.graph := by simp [b]
  have e : (ideal P).prod (ideal Q) = ideals (Sum.elim (fun _ : Unit => P) fun _ : Unit => Q) := by simp [ideals_elim]
  rw [GaussianVarieties.Pascal.height_map _ (s.symm ▸ GaussianVarieties.Pascal.eq_zero_of_graph), e, height_inf_ideals (by simp [p, q]) b]
  congr 2
  ext1 (_ | _) <;> rfl

theorem mor_iff_ideal (b : Bdl u.graph) (p : 0 ≤ P) (q : 0 ≤ Q) :
    (u.Mor (fun _ => -P) fun _ => -Q) ↔ ∀ s ∈ ideal P, ∃ y ∈ ideal Q, (sheaf u.graph).Rel s y := by
  have le : (sheaf u.graph ⊓ (ideal P).prod (ideal Q)).map .fst ≤ ideal P := map_le_iff.2 (inf_le_right.trans inf_le_left)
  have t : deg (fun _ : Unit => -P) ⊤ = -height (ideal P) := by simp [height_ideal p]
  have key : (u.Mor (fun _ => -P) fun _ => -Q) ↔ (sheaf u.graph ⊓ (ideal P).prod (ideal Q)).map .fst = ideal P := by
    rw [Lin.Map.mor_iff, t, neg_le, ← height_fst b p q]
    exact ⟨fun h => Sheaf.eq_of_le le (by simp [b]) h.2, fun h => ⟨b, (congrArg height h).le⟩⟩
  refine key.trans ⟨fun h s m => ?_, fun h => le.antisymm fun s m => ?_⟩
  · obtain ⟨y, r⟩ := mem_map_fst.1 (h.ge m)
    exact ⟨y, (mem_prod.1 (mem_inf.1 r).2).2, (mem_inf.1 r).1⟩
  · obtain ⟨y, k, r⟩ := h s m
    exact mem_map_fst.2 ⟨y, mem_inf.2 ⟨r, mem_prod.2 ⟨m, k⟩⟩⟩

theorem rel_unique {s y y'} (r : (sheaf u.graph).Rel s y) (r' : (sheaf u.graph).Rel s y') : y = y' := by
  have z : sheaf u.graph ⊓ ker .fst = ⊥ := sat_eq_bot.1 (bot_unique fun x m => by
    rw [Hom.map_inf, mem_inf] at m
    exact GaussianVarieties.Pascal.eq_zero_of_graph x (sat_sheaf_le _ m.1) (by simpa using m.2))
  have := mem_bot.1 (z.le (mem_inf.2 ⟨r.sub r', by simp⟩))
  exact sub_eq_zero.1 (funext fun k => congrFun this (.inr k))

theorem mor_iff_shift (P : L.Div) : (u.Mor 0 fun _ => D) ↔ u.Mor (fun _ => -P) fun _ => -(P - D) :=
  ⟨fun h => (h.add_const (-P)).mono (by simp) (by simp [sub_eq_add_neg]), fun h => (h.add_const P).mono (by simp) (by simp)⟩

end

open GaussianFoundations.Sheaf in
theorem mor_inf (h : u.Mor 0 fun _ => D) (h' : u.Mor 0 fun _ => D') : u.Mor 0 fun _ => D ⊓ D' := by
  have p : 0 ≤ D ⊔ D' ⊔ 0 := le_sup_right
  have q : 0 ≤ D ⊔ D' ⊔ 0 - D := sub_nonneg.2 (le_sup_left.trans le_sup_left)
  have q' : 0 ≤ D ⊔ D' ⊔ 0 - D' := sub_nonneg.2 (le_sup_right.trans le_sup_left)
  have b := h.bundle_graph₃
  rw [mor_iff_shift (D ⊔ D' ⊔ 0)] at h h' ⊢
  rw [sub_inf, mor_iff_ideal b p (q.trans le_sup_left), ideal_sup (_ - D)]
  intro s m
  obtain ⟨y, k, r⟩ := (mor_iff_ideal b p q).1 h s m
  obtain ⟨y', k', r'⟩ := (mor_iff_ideal b p q').1 h' s m
  exact ⟨y, Lin.Sub.mem_inf.2 ⟨k, rel_unique r r' ▸ k'⟩, r⟩

open GaussianFoundations.Sheaf in
theorem mor_sub (h : u.Mor 0 fun _ => D) (d : 0 ≤ D) (n : 0 ≤ U) (i : D ⊓ U = 0) (z : lenAt U .snd u.graph = 0) : u.Mor 0 fun _ => D - U := by
  have b := h.bundle_graph₃
  rw [lenAt_eq_len n _ b, Lin.Sub.pow_unit, len, sub_eq_zero] at z
  have le : (sheaf u.graph).map .snd ≤ ideal U := le_sup_left.trans (Sheaf.eq_of_le le_sup_right (by simp) z.le).ge
  rw [mor_iff_shift D] at h ⊢
  rw [sub_sub_cancel, mor_iff_ideal b d n]
  intro s m
  obtain ⟨y, -, r⟩ := (mor_iff_ideal b d (sub_self D).ge).1 h s m
  exact ⟨y, le (Lin.Sub.mem_map_snd.2 ⟨s, r⟩), r⟩

theorem mor_same (h : u.Mor 0 fun _ => D) (s : Same D D') : u.Mor 0 fun _ => D' := by
  rw [Lin.Map.mor_iff] at h ⊢
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [deg, deg, Same.vol_eq (D := Sum.elim 0 fun _ => D) (E := Sum.elim 0 fun _ => D') (Sum.forall.2 ⟨fun _ => .refl _, fun _ => s⟩)]

theorem mor_map (h : u.Mor 0 fun _ => D) (φ : Ext L L') : (φ.onMap u).Mor 0 fun _ => φ.div D := by
  rw [Lin.Map.mor_iff] at h ⊢
  rw [← φ.map_graph, φ.bdl_iff]
  refine ⟨h.1, le_trans (by simp) (h.2.trans_eq ((φ.deg_eq _ h.1).symm.trans ?_))⟩
  congr 1
  ext1 (_ | _) <;> simp

theorem same_iff [Sheaves L] [Places L] (n : 0 ≤ U) (n' : 0 ≤ U') : Same U U' ↔ order U =ᵐ[volume] order U' := by
  rw [Same, ← integral_order (abs_nonneg _), integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)]
  refine eventually_congr ?_
  filter_upwards [GaloisCurveConstruction.signedOrder_of_nonneg (abs_nonneg (U - U')), GaloisCurveConstruction.signedOrder_abs (U - U'), GaloisCurveConstruction.signedOrder_sub_of_nonneg n n'] with v a b c
  rw [← a, b, c, Pi.zero_apply, abs_eq_zero, sub_eq_zero]

end AbelianMotives.BaseExistence₄
