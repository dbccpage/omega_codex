import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Heights.Complete.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) {N B D : Space K P} {M Y Z J : K.Mod Unit} {θ Λ r : ℝ}

abbrev van (N : Space K P) (M : K.Mod Unit) (θ : ℝ) : P → K.Mod Unit := vanish M N.kernel fun _ => θ

theorem lenHull_le_hull (n : N.Valid) (i : Y ≤ M) (j : M ≲ N.lat) (t : 0 < θ) (l : 0 ≤ Λ) : w.lenHull Λ Y (van N M θ) ≤ θ * N.toSample₂.hull w Λ := by
  have := n.hasLim
  grw [w.lenHull_le_hullAt θ Λ i, w.hullAt_le_hull θ Λ Y _ t ((i.trans_within j).trans (lat_within_ball ..)), Space.toSample₂, Samp.hull_sampled N.source N.kernel]
  gcongr; simpa using (i.trans_within j).span_le

theorem rank_le (n : N.Valid) (j : M ≲ N.lat) (z) : exc (span M) (N.kernel z) ≤ N.rank := by
  rw [← n.rank_eq z]; gcongr; simpa using j.span_le

theorem lenShare_le [w.IsMean] (n : N.Valid) (i : Y ≤ M) (j : M ≲ N.lat) (t : 0 ≤ θ) : w.lenShare (van N M θ) Y ≤ θ * N.rank := by
  refine (w.mono (g := fun _ => θ * N.rank) (fun z => ?_) (bdd_len _ _ (.vanish (.const _) i.within))).trans (by simp)
  grw [← rank_le n j z, ← len_target M _ t (j.trans (lat_within_ball ..))]
  exact len_mono_left i (twist θ M ⊔ _)

variable (n : N.Valid) (d : D.Valid) (o : Disjoint D.sites N.sites)
include n d o

theorem mul_within (j : M ≲ N.lat) (m : Lies D.sitesᶜ M) : D.lat * M ≲ (D * N).lat := by
  have := n.lies; have := d.lies
  rw [Space.lat_mul d n o]; exact .mul .rfl j

theorem lenShare_mul (θ) (v : Y ≲ M) (m : Lies D.sitesᶜ M := by sites) (y : Lies D.sitesᶜ Y := by sites) :
    w.lenShare (van (D * N) (D.lat * M) θ) (D.lat * Y) = D.rank * w.lenShare (van N M θ) Y := by
  have := d.lies
  have e := w.lenShare_smul_vanish (S := D.sitesᶜ) (fun z => On.compl (n.kernel_on z) o) (by simpa using d.kernel_on) D.lat M Y (fun _ => θ) (lat_within_ball ..)
  simp only [pow_unit, sup_comm (N.kernel _), span_lat, d.rank_eq, w.const_mul] at e; exact e

theorem lengthDeficit_mul (i : Y ≤ M) (j : M ≲ N.lat) (t : 0 < θ) (l : 0 ≤ Λ) (m : Lies D.sitesᶜ M := by sites) (y : Lies D.sitesᶜ Y := by sites) :
    w.lengthDeficit Λ (D.lat * Y) (van (D * N) (D.lat * M) θ) ≤ N.rank * w.lengthDeficit Λ D.lat (D.vanish fun _ => θ) := by
  have := d.lies; have := d.hasLim
  have v := i.trans_within j
  have e := w.deficitAt_smul_le d.kernel_on (fun z => On.compl (n.kernel_on z) o) N.rank θ Λ Y D.lat (v.trans (lat_within_ball ..)) (lat_within_ball ..)
    (by sites) y t l n.rank_pos.le
  simp only [posPart_eq_zero.2 (sub_nonpos.2 (rank_le n v _)), zero_mul, Weight.const, mul_zero, add_zero, pow_unit, ← mul_eq_smul, mul_comm Y] at e
  grw [← w.mul_deficitAt θ Λ D.lat, mul_left_comm, ← e, w.mul_deficitAt θ]
  exact w.lengthDeficit_mono le_rfl fun z => vanish_mono (mul_le_mul_of_apart le_rfl i) (fun _ => le_rfl) fun _ => le_rfl

theorem lengthDeficit_le (b : B.Valid) (bd : Disjoint B.sites D.sites) (bn : Disjoint B.sites N.sites) (h : IsHallMin B.sites B.lat r Y J Z) (i : Y ≤ M)
    (v : M ≲ N.lat) (u : J ≤ B.lat * M) (m : Lies (B.sites ∪ D.sites)ᶜ M) (y : Lies D.sitesᶜ Y) (j : Lies D.sitesᶜ J) (t : 0 < θ) (l : 0 ≤ Λ) (r0 : 0 < r) :
    r * w.lengthDeficit (Λ * B.rank / r) (D.lat * Z) (van (D * N) (D.lat * M) θ) ≤
      Λ * D.rank * w.lenShare (van (B * N) (B.lat * M) θ) J + N.rank * w.lengthDeficit Λ (B * D).lat ((B * D).vanish fun _ => θ) := by
  have lb := b.lies; have ld := d.lies; have b0 := b.rank_pos; have y' := h.pencil.off
  have z : Lies (B.sites ∪ D.sites)ᶜ Z := h.lies (by sites) (by sites)
  have k := h.le.trans i
  have dn := d.mul n o
  have le : D.lat * Z ≤ D.lat * M := mul_le_mul_of_apart le_rfl k
  obtain ⟨V, min, off⟩ : ∃ V, w.IsLenMinimiser (Λ * B.rank / r) (D.lat * Z) (van (D * N) (D.lat * M) θ) V ∧ Lies B.sitesᶜ V := by
    obtain ⟨T, s, c, a⟩ := Lies.exists_countable (show Lies B.sitesᶜ (Z.prod M) by sites)
    refine ⟨_, w.isLenMinimiser _ _ _, Lies.mono (w.lies_lenMinimiser _ (c.union (d.countable.union n.countable)) (by sites) fun z => ?_) (by sites)⟩
    exact Lies.vanish (by sites) (On.inr (dn.kernel_on z))
  have lo := min.le; have wi := min.within
  have ratio := h.petridis (Z := D.lat) lo wi
  simp only [← mul_eq_smul] at ratio
  have apart : Disjoint B.sites (D * N).sites := Set.disjoint_union_right.2 ⟨bd, bn⟩
  have flat := lengthDeficit_mul w n (b.mul d bd) (Set.disjoint_union_left.2 ⟨bn, o⟩) k v t l m z
  have rel := lenShare_mul w (b.mul n bn) d (Set.disjoint_union_right.2 ⟨bd.symm, o⟩) θ u.within
  rw [Space.lat_mul b d bd] at flat ⊢; simp only [mul_assoc] at flat
  rw [mul_left_comm D, mul_left_comm D.lat] at rel
  have l₁ : B.lat * (D.lat * Z) ≤ B.lat * (D.lat * M) := mul_le_mul_of_apart le_rfl le
  have l₂ : B.lat * V ≤ B.lat * (D.lat * Z) := mul_le_mul_of_apart le_rfl lo
  have l₃ : D.lat * J ≤ B.lat * (D.lat * M) := mul_left_comm D.lat .. ▸ mul_le_mul_of_apart le_rfl u
  have l₄ : B.lat * (D.lat * Z) ≲ B.lat * V := .mul .rfl wi
  have hull := w.lenHull_le_inf Λ (B.lat * (D.lat * Z)) (van (B * (D * N)) (B.lat * (D.lat * M)) θ) (B.lat * V ⊔ D.lat * J)
  grw [w.lenShare_le_lenShare _ inf_le_right, w.lenShare_sup_le _ _ _, rel, ratio, lenShare_mul w dn b apart θ (lo.trans le).within] at hull
  rw [Weight.lengthDeficit, lenShare_mul w dn b apart θ le.within] at flat
  rw [Weight.lengthDeficit, ← min.eq]
  have e : r * (Λ * B.rank / r) = Λ * B.rank := by field_simp
  simp only [mul_sub, mul_add, ← mul_assoc r, e]; linarith

end RankTwoForms.Heights.Complete.Near
