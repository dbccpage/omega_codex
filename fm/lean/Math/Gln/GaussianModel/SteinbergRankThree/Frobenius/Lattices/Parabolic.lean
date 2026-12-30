import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPointInvariants
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

namespace RankTwoForms.ValuedField
open GaussianFoundations Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {t : ℝ}

theorem tendsto_gens_atBot (M : K.Mod ι) : Tendsto (fun T => gens M (ball T)) atBot (𝓝 0) := by
  convert ((tendsto_rkLead_atTop M (ball 0)).comp tendsto_neg_atBot_atTop).const_sub (freeRk M) using 2 with T
  · rw [← gens_twist (-T), twist_ball]; simp [rkLead]
  · simp [freeRk, exc]

theorem tendsto_gens_inf_left (Y Z : K.Mod ι) (w : Y ≲ Z) : Tendsto (fun T => gens (Y ⊓ ball T) Z) atBot (𝓝 (gens Y Z)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (tendsto_gens_atBot Y).const_sub (gens Y Z)) tendsto_const_nhds (fun T => ?_)
    fun T => gens_mono inf_le_left le_rfl
  have := gens_sup_le Y (Y ⊓ ball T) Z
  grw [sup_inf_self, gens_anti Y (le_sup_left (b := Z)), gens_inf] at this
  simpa [add_comm] using this

theorem tendsto_gens_inf_right (Y Z : K.Mod ι) (A : K.Sub ι) (w : Y ≲ ball 0) :
    Tendsto (fun T => gens Y (Z ⊓ ball T ⊔ sub A)) atBot (𝓝 (gens Y (Z ⊔ sub A))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (tendsto_gens_atBot ((Y ⊔ sub A) ⊓ Z)).const_add (gens Y (Z ⊔ sub A)))
    (fun T => gens_anti _ (by order)) fun T => ?_
  beta_reduce
  grw [gens_le_lack le_rfl, lack_triangle Y ((Y ⊔ sub A) ⊓ Z ⊔ sub A), lack_sup_of_le le_sup_right, lack_eq_gens Y _, lack_eq_gens (_ ⊓ Z) _]
  refine add_le_add ((gens_anti _ ?_).trans (gens_inf ..).le) ((gens_anti _ (by order)).trans (gens_inf ..).le)
  rw [inf_sup_assoc_of_le _ le_sup_right]; order

theorem len_eq_test (R : K.Sub (κ ⊕ ι)) (A : K.Sub ι) (p : 0 < t) :
    len ((lat R).map .snd) (sub A ⊔ ball t) = t * (test t (Mat.snd.comp .fst + Mat.comp 1 .snd) (R.prod A) - rk A) := by
  have e : test t (1 : Mat ι ι) A = rk A := by rw [test, Lin.Sub.map_one, len_lat_ball _ p.le]; field_simp
  rw [← e, ← Tests.len_eq _ _ _ _ p, ← len_inf_of_le (map_le_ball _ (lat_le_ball R)), Lin.Sub.map_one, sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm]; rfl

end RankTwoForms.ValuedField

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x) {ι : Type} [Finite ι] {s : x.unif.group} (a : s.1 0 1 = 0) (b : s.1 0 2 = 0) (A : 𝓕.Fn.Sub ι) {Y Y' : η.L.Mod ι} {t u : ℝ}

@[simp] theorem modAt_ball (g t) : η.modAt g (ball t : η.L.Mod ι) = ball (x.unif.scale g * t) := by
  have := η.modAt_lat g (⊤ : K.Sub ι)
  simp only [Lax.map_top, lat_top] at this
  simpa [this] using η.modAt_twist g (ball 0 : η.L.Mod ι) t

include a b

theorem len_ball_parabolic (l : Y ≤ ball u) (p : u < t) :
    len (η.modAt s Y) (sub (η.embAt s A) ⊔ ball (x.unif.scale s * t)) = x.unif.scale s * len (η.scales.mod Y) (sub (η.emb A) ⊔ ball t) := by
  have k : η.modAt s Y ≤ ball (x.unif.scale s * u) := by grw [l, modAt_ball]
  have k' : η.scales.mod Y ≤ ball u := by grw [l]; simp
  obtain ⟨R, e⟩ := exists_image (twist (-u) Y)
  replace e : twist (-u) Y = (lat R).map .snd := by rw [IsScalingEmbedding.lat_map_snd, e, left_eq_inf]; grw [l]; simp
  have c : x.unif.scale s = (x.p : ℝ) ^ (-x.order s) := by rw [x.scale_eq, _root_.zpow_neg]
  have row (j) (n : j ≠ 0) : s.1⁻¹ 0 j = 0 := by
    have h (j) := congr($(s.1.mul_inv) 0 j)
    simp only [Matrix.mul_apply, Fin.sum_univ_three, a, b, zero_mul, add_zero] at h
    exact (mul_eq_zero.1 ((h j).trans (Matrix.one_apply_ne n.symm))).resolve_left (left_ne_zero_of_mul_eq_one ((h 0).trans (Matrix.one_apply_eq 0)))
  have par := η.parabolic (φ := (x.pair s)⁻¹) (j := -x.order s) (g := s.1⁻¹) (by simp [x.val_pair]) (by simp [x.zpow_order]) (row 1 (by decide)) (row 2 (by decide))
    (-u + t) (by linarith) (Mat.snd.comp .fst + Mat.comp 1 .snd) R A
  rw [← len_twist (x.unif.scale s * -u) (η.modAt s Y) _, ← len_twist (-u) (η.scales.mod Y) _, ← modAt_twist,
    show twist (-u) (η.scales.mod Y) = η.scales.mod (twist (-u) Y) by simp, e]
  simp only [Hom.map_sup, twist_sub, twist_ball, modAt_apply, conj, Hom.map_map, IsScalingEmbedding.mod_lat, ← mul_add]
  rw [len_eq_test _ _ (mul_pos (Unif.scale_pos s) (by linarith)), len_eq_test _ _ (by linarith), c, embAt_apply, par]; simp [mul_assoc]

theorem len_parabolic (w : Y ≲ Y') (w' : Y' ≲ ball 0) :
    len (η.modAt s Y) (η.modAt s Y' ⊔ sub (η.embAt s A)) = x.unif.scale s * len (η.scales.mod Y) (η.scales.mod Y' ⊔ sub (η.emb A)) := by
  have k {U V : η.Ω.Mod ι} (B) (w : U ≲ V) (w' : V ≲ ball 0) :
      Tendsto (fun t => len (U ⊔ V) (sub B ⊔ ball t) - len V (sub B ⊔ ball t)) atTop (𝓝 (len U (V ⊔ sub B))) :=
    (tendsto_len_sup_ball U (V ⊔ sub B)).congr fun t => by rw [len_sup_eq U V _, sup_assoc]; ring
  obtain ⟨u, l⟩ := within_ball_iff.1 ((w.trans w').sup w')
  refine tendsto_nhds_unique_of_eventuallyEq
    ((k _ (by simpa) (by simpa using (η.modAt_within s).2 w')).comp (tendsto_id.const_mul_atTop (Unif.scale_pos s)))
    ((k _ (by simpa) (by simpa using η.scales.mod_within_iff.2 w')).const_mul _) ((eventually_gt_atTop u).mono fun t p => ?_)
  simp only [Function.comp, id, ← Hom.map_sup, η.len_ball_parabolic a b A l p, η.len_ball_parabolic a b A (le_sup_right.trans l) p, mul_sub]

theorem gens_parabolic (Y Y' : η.L.Mod ι) :
    gens (η.modAt s Y) (η.modAt s Y' ⊔ sub (η.embAt s A)) = gens (η.scales.mod Y) (η.scales.mod Y' ⊔ sub (η.emb A)) := by
  have c := Unif.scale_pos s
  have one (Y Y' : η.L.Mod ι) (w : Y ≲ ball 0) (w' : Y' ≲ ball 0) :
      gens (η.modAt s Y) (η.modAt s Y' ⊔ sub (η.embAt s A)) = gens (η.scales.mod Y) (η.scales.mod Y' ⊔ sub (η.emb A)) := by
    refine tendsto_nhds_unique (((tendsto_gens ..).comp (by simpa using TendstoNhdsWithinIoi.const_mul c (tendsto_id (x := 𝓝[>] (0 : ℝ))))).congr fun t => ?_) (tendsto_gens ..)
    have := η.len_parabolic a b A (Y := Y) (Y' := Y' ⊔ twist t Y) (by within) (by within)
    simp only [Hom.map_sup, modAt_twist, IsScalingEmbedding.mod_twist, div_one] at this
    rw [Function.comp, sup_right_comm, this, sup_right_comm, mul_div_mul_left _ _ c.ne']
  have two (Y Y' : η.L.Mod ι) (w : Y ≲ ball 0) :
      gens (η.modAt s Y) (η.modAt s Y' ⊔ sub (η.embAt s A)) = gens (η.scales.mod Y) (η.scales.mod Y' ⊔ sub (η.emb A)) :=
    tendsto_nhds_unique (((tendsto_gens_inf_right _ _ _ (by simpa using (η.modAt_within s).2 w)).comp (tendsto_id.const_mul_atBot c)).congr
      fun T => by simpa using one Y (Y' ⊓ ball T) w (by within)) (tendsto_gens_inf_right _ _ _ (by simpa using η.scales.mod_within_iff.2 w))
  rw [← gens_sup_twist _ _ c, ← gens_sup_twist (η.scales.mod Y) _ one_pos, sup_right_comm, sup_right_comm (η.scales.mod Y')]
  refine tendsto_nhds_unique (((tendsto_gens_inf_left _ _ ?_).comp (tendsto_id.const_mul_atBot c)).congr fun T => ?_) (tendsto_gens_inf_left _ _ ?_)
  · within
  · simpa using two (Y ⊓ ball T) (Y' ⊔ twist 1 Y) (by within)
  · within

end
end SteinbergRankThree.Frobenius.Valuation
