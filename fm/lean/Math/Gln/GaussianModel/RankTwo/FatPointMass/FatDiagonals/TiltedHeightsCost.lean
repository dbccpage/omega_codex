import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FibreSubmodule
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A X Y Z b : Ω.Sub Unit} {S : Set Site} {ε Λ t : ℝ} {p : Pt k F} (h : Height k F)

def cost (Λ : ℝ) (X : Ω.Sub Unit) : ℝ := tiltHt Λ (h.emb X)

theorem cost_tiltedHeight_perm (x : F X) (g) : cost h Λ (perm g X) = cost h Λ X := by simp [cost, h.emb.map_perm g x]

variable (l : 0 ≤ Λ)
include l

theorem cost_tiltedHeight_nonneg (X) : 0 ≤ cost h Λ X := tiltHt_nonneg l _
theorem cost_tiltedHeight_mono (le : Λ ≤ t) (X) : cost h Λ X ≤ cost h t X := tiltHt_mono l le _
theorem cost_tiltedHeight_sup_le (x : F X) (y : F Y) : cost h Λ (X ⊔ Y) ≤ cost h Λ X + cost h Λ Y := by rw [cost, h.emb.map_sup x y]; exact tiltHt_sup_le l ..
theorem cost_tiltedHeight_const (x : k X) : cost h Λ X = 0 := tiltHt_neutral l (h.neutral x)
theorem cost_tiltedHeight_le_add_mul_dist (x : F X) (y : F Y) : cost h Λ X ≤ cost h Λ Y + Λ * dist X Y := h.emb.dist_eq x y ▸ tiltHt_le_add l ..

theorem eq_excess_mul_tilt_for_cost (n : k N) (a : F A) (le : A ≤ N) : cost h Λ A = exc N A * h.tilt (sys N A) Λ := by
  rw [h.excess_mul_tilt_eq_tiltHt n a l, ← h.emb.map_inf (h.le n) a, inf_of_le_right le, cost]

theorem cost_tiltedHeight_le_excess (n : k N) (a : F A) (le : A ≤ N) : cost h Λ A ≤ Λ * exc N A := by
  simpa [cost_tiltedHeight_const h l n, dist_of_le le, excess_of_ge₂ le] using cost_tiltedHeight_le_add_mul_dist h l a (h.le n)

theorem cost_tiltedHeight_inf_le_rk_mul (x : F X) (c : k b) (i : Indep X b) : cost h Λ (X ⊓ b) ≤ rk b * cost h Λ X := by
  simpa [cost, h.emb.map_inf x (h.le c), h.emb.rk_eq (h.le c)] using tiltHt_inf_pow_le l (h.neutral c) (h.indep x (h.le c) i)

theorem cost_rank_mul_tiltedHeight_down_le (d : Factor k F) (x : F X) (o : On d.c.newᶜ X) : rk d.g * cost h Λ (d.c.down X) ≤ cost h Λ X := by
  have m := d.mem_c.mono h.le
  have g := h.le d.mem_g
  have on {ι : Type} [Finite ι] {S} {X : Ω.Sub ι} (x : F X) (o : On S X) : On ((1 : Perm Site) '' S) (h.emb X) := by simpa using h.on x o
  let c := d.c.transport h.emb.toPHom 1 m (Class.bot _) g on rfl h.emb.map_bot rfl
  have e : c.down (h.emb X) = h.emb (d.c.down X) := d.c.transport_down h.emb.toPHom 1 m (Class.bot _) g on _ _ _ x
  have n : c.In Neutral := ⟨by simpa [c, Cancel.transport, h.emb.graph_onMap m.1] using h.neutral d.mem_c.1, h.neutral d.mem_c.2⟩
  obtain ⟨B, b, o', eq⟩ := exists_tiltHt' l (h.emb X)
  have r := d.rk_pos
  replace o : On c.newᶜ X := show On ((1 : Perm Site) '' d.c.new)ᶜ X by simpa
  rw [cost, cost, ← e, ← eq]
  grw [tiltHt_le l (c.down_mem_class n (Class.bot _) b), c.ht_down_le n (Class.bot _) b (o' _ (h.on x o)), c.dist_down_le (o' _ (h.on x o)) (h.on x o)]
  rw [rk_bot, sub_zero, h.emb.rk_eq g]
  exact le_of_eq (by field_simp)

theorem cost_tiltedHeight_sup_inf_subbundle_le (n : k N) (a : F A) (y : F Y) (le : A ≤ N) (b : Bdl (h.emb Y)) (low : ht (h.emb Y) ≤ t) (price : t ≤ Λ) (oN : On S N) (oA : On S A)
    (oY : On Sᶜ Y) : cost h Λ (A ⊔ N ⊓ Y) ≤ 2 * cost h Λ A + exc N A * t := by
  have f := h.le n
  obtain ⟨B, c, sub, o, e⟩ := exists_tiltHt l (h.neutral n) (h.emb.mono a f le)
  have m := neutral_class_le_bdl (h.neutral n)
  have s := ht_sup_add_inf c (Class.inf _ m b)
  rw [← inf_assoc, inf_of_le_left sub, (On.indep_compl (h.on f oN) (h.on y oY)).ht_inf m b,
    (On.indep_compl (o S (h.on f oN) (h.on a oA)) (h.on y oY)).ht_inf c b, (h.neutral n).2] at s
  have u := tiltHt_le l (Class.sup _ c (Class.inf _ m b)) (h.emb A ⊔ h.emb N ⊓ h.emb Y)
  grw [Degree.dist_sup_le] at u
  have r := neg_le_of_abs_le (abs_rk_sub_le B (h.emb A))
  rw [cost, cost, h.emb.map_sup a (F.inf f y), h.emb.map_inf f y, ← e, excess_of_ge₂ le, ← h.emb.rk_eq f, ← h.emb.rk_eq a]
  linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 (rk_mono sub)), mul_le_mul_of_nonneg_left r ((ht_nonneg b).trans low), ht_nonneg c,
    mul_le_mul_of_nonneg_right price (dist_nonneg (x := B) (y := h.emb A)), mul_nonneg (rk_nonneg (h.emb Y)) (ht_nonneg c)]

theorem cost_tiltedHeight_le_fatPoint_colength (x : (sys N A).Over k F) (z : p.Holds S Z) (s : p.Preserves ε S Z (sys N A)) (n : On (p.sites ∪ S)ᶜ N) (a : On (p.sites ∪ S)ᶜ A) :
    cost h Λ (p.value N A ⊔ Z ⊓ N) ≤ cost h Λ (p.value N A) + exc N A * cost h Λ (p.value ⊤ ⊥ ⊔ Z) + Λ * (ε * (p.mass * exc N A)) := by
  have ⟨u, v, _⟩ := Sys.over_sys.1 x
  have ⟨c, _, _, _⟩ := z
  obtain ⟨b, t, o⟩ := p.exists_basis u v (p.countable.union c)
  have := t.mem; have := t.le; have := p.value_one_le u v t.le
  refine (cost_tiltedHeight_le_add_mul_dist h l (Y := p.value N A ⊔ (p.value ⊤ ⊥ ⊔ Z) ⊓ b) (by member p) (by member p)).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ l))
  · grw [cost_tiltedHeight_sup_le h l (by member p) (by member p), cost_tiltedHeight_inf_le_rk_mul h l (by member p) t.mem (by apart), t.rk]
  rw [Indep.sup_inf (by apart) (by apart), dist_comm, dist_eq_excess_add_excess, excess_eq_zero₂.2 (by order), zero_add]
  exact (excess_sup_self₅ ..).le.trans (s rfl t n a o) |>.trans' (excess_mono₃ (by order) (by order))

end RankTwoForms.Diagonals
