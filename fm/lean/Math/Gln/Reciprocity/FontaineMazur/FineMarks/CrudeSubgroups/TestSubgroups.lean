import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Degeneration

noncomputable section

open CatZeroCone EuclideanCone Real
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points.Pairing

variable {P : Points} (β : P.Pairing) [β.IsLocal] {Ω A B α : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup A]
  [Finite A] [AddCommGroup B] [Finite B]

theorem noise_pair_infoSubWhole_eq_sub_mass (f : Ω → α) (x : P.Point Ω) : β.pair (P.noise f) x = β.pair (P.info f) x - P.mass x :=
  β.noise_pair_fibrePoint_eq f x

theorem subgroupPointNoise_pair (K : AddSubgroup A) (x : P.Point A) :
    β.pair (P.subgroupPointNoise K) x = β.pair (P.infoMod K) x - P.mass x := β.noise_pair_infoSubWhole_eq_sub_mass _ x

theorem shearBy_pair_le (h : Ω → B) (u x : P.Point Ω) (v y : P.Point B) :
    β.pair (P.relabel (shearBy h) (P.sum u v)) (P.sum x y) ≤
      β.pair u x + β.pair v y + ‖P.sum x y‖ * P.shearDist h (u ∔ P.whole Ω) v := by
  have a := β.pair_add_pair_le_coneAdd (y := P.relabel (shearBy h) (P.sum u v))
    (m := P.relabel (shearBy h) (P.sum (P.whole Ω) 0)) (fun R => by
      have := β.pair_coneAdd_smul_whole u 0 R
      simp only [← relabel_smul, pair_relabel, smul_sum, pair_sum]
      simpa using this.le) (P.sum x y)
  rw [← relabel_coneAdd, sum_coneAdd_sum, coneAdd_zero, dist_eq_zero.1 (P.shearDist_whole_zero h)] at a
  have b := le_of_abs_le (β.abs_pair_sub_le_left (P.relabel (shearBy h) (P.sum (u ∔ P.whole Ω) v))
    (P.sum (u ∔ P.whole Ω) v) (P.sum x y))
  simp only [pair_sum, whole_pair, zero_pair, coneAdd_whole_pair, ← shearDist_eq] at a b
  linarith

theorem subgroupPointNoise_pair_sum_le (K : AddSubgroup (A × B)) (x : P.Point A) (y : P.Point B) :
    β.pair (P.subgroupPointNoise K) (P.sum x y) ≤
      β.pair (P.subgroupPointNoise (K.map (.fst ..))) x + β.pair (P.subgroupPointNoise (K.comap (.inr ..))) y := by
  set L := K.map (.fst A B)
  have (a : A) : ∃ b, (a - (a : A ⧸ L).out, b) ∈ K := by
    simpa [L] using QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (a : A ⧸ L)).symm
  choose h mem using this
  have key (a a' b) (k : a - a' ∈ L) : (a - a', b + (h a - h a')) ∈ K ↔ (0, b) ∈ K := by
    simpa [QuotientAddGroup.eq_iff_sub_mem.2 k] using K.add_mem_cancel_right (y := (0, b)) (K.sub_mem (mem a) (mem a'))
  have e : P.relabel (shearBy h) (P.subgroupPointNoise (L.prod (K.comap (.inr ..)))) = P.subgroupPointNoise K := by
    refine P.relabel_subgroupPointNoise _ fun a b => ?_
    simp only [shearBy_apply, Prod.mk_sub_mk, add_sub_add_comm]
    exact ⟨fun k => (key _ _ _ k.1).2 k.2, fun k => ⟨⟨_, k, rfl⟩, (key _ _ _ ⟨_, k, rfl⟩).1 k⟩⟩
  have zero := P.shearDist_coneAdd_le h (P.info (QuotientAddGroup.mk' L)) 0 0
    (P.noise (QuotientAddGroup.mk' (K.comap (.inr A B))))
  simp only [shearDist_info_zero, noise_shearDist_zero_infoSubWhole, coneAdd_zero, zero_coneAdd, add_zero] at zero
  rw [← e, subgroupPointNoise_prod]
  refine (β.shearBy_pair_le ..).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (EuclideanCone.norm_nonneg _) ?_))
  rwa [subgroupPointNoise_eq, noise_infoSubWhole_coneAdd_whole]

variable (θ : A →+ B) (K : AddSubgroup A) (L : AddSubgroup B) (x : P.Point A) (y : P.Point B)

theorem shearBy_subgroupPointNoise_pair_le : β.pair (P.relabel (shearBy θ) (P.subgroupPointNoise (K.prod L))) (P.sum x y) ≤
    β.pair (P.subgroupPointNoise (K ⊓ L.comap θ)) x + β.pair (P.subgroupPointNoise (K.map θ ⊔ L)) y := by
  let M := K.comap (.snd B A) ⊓ L.comap (.fst B A - θ.comp (.snd B A))
  rw [← β.pair_relabel (.prodComm A B), relabel_prodComm, relabel_relabel, add_comm,
    P.relabel_subgroupPointNoise (L := M) _ (by simp [M, AddSubgroup.mem_prod, add_sub_add_comm])]
  convert β.subgroupPointNoise_pair_sum_le M y x using 4 <;> ext <;> simp [M, AddSubgroup.mem_sup, ← eq_sub_iff_add_eq']

omit [β.IsLocal] in
theorem pair_le_shearBy_pair (θ : A → B) (u : P.Point (A × B)) (x y) : β.pair u (P.sum x y) ≤
    β.pair (P.relabel (shearBy θ) u) (P.sum x y) + P.shearDist θ x y * ‖u‖ := by
  have := le_of_abs_le
    (β.abs_pair_sub_le_right (P.relabel (shearBy θ) u) (P.relabel (shearBy θ) (P.sum x y)) (P.sum x y))
  rw [pair_relabel, norm_relabel, ← shearDist_eq] at this
  linarith

theorem subgroupPointNoise_add_le : β.pair (P.subgroupPointNoise K) x + β.pair (P.subgroupPointNoise L) y ≤
    β.pair (P.subgroupPointNoise (K ⊓ L.comap θ)) x + β.pair (P.subgroupPointNoise (K.map θ ⊔ L)) y +
      P.shearDist θ x y * √(log (Nat.card K) + log (Nat.card L)) := by
  rw [← P.norm_subgroupPointNoise_sq, ← P.norm_subgroupPointNoise_sq, ← norm_sum_sq, sqrt_sq (EuclideanCone.norm_nonneg _), ← pair_sum,
    ← subgroupPointNoise_prod]
  linarith [β.pair_le_shearBy_pair θ (P.subgroupPointNoise (K.prod L)) x y, β.shearBy_subgroupPointNoise_pair_le θ K L x y]

theorem infoMod_add_le : β.pair (P.infoMod K) x + β.pair (P.infoMod L) y ≤
    β.pair (P.infoMod (K ⊓ L.comap θ)) x + β.pair (P.infoMod (K.map θ ⊔ L)) y +
      P.shearDist θ x y * √(logIndex K + logIndex L) := by
  rw [← P.norm_infoMod_sq, ← P.norm_infoMod_sq, ← norm_sum_sq, sqrt_sq (EuclideanCone.norm_nonneg _), ← pair_sum, sum_infoMod]
  have := β.shearBy_subgroupPointNoise_pair_le θ K L x y
  simp only [subgroupPointNoise, relabel_coneAdd, relabel_neg, coneAdd_neg_pair, mass_sum] at this
  linarith [β.pair_le_shearBy_pair θ (P.infoMod (K.prod L)) x y]

end FontaineMazurTheory.Traces.Points.Pairing
