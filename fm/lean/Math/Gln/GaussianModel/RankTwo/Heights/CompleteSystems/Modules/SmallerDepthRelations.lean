import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.PresentationBasis

namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {γ : Weight P} {V M : Space K P} {Ψ : K.Sub (Unit ⊕ Unit)} {δ θ Θ Λ e : ℝ}

theorem IsRel.layer (h : IsRel γ (V * M) Ψ θ Λ e) (v : V.Valid) (m : M.Valid) (d : Disjoint V.sites M.sites) (top : V.source = ⊤) (top' : M.source = ⊤)
    (p : 0 < δ) (l : δ ≤ θ) (o : θ < Θ) (q : 0 ≤ Λ) : ∃ Z, dist ((redMod δ Ψ).relImage ⊥) Z ≤ 2 * (e / δ) ∧
      exc ⊤ Z + Λ * (γ fun z => exc Z (redMod δ (M.kernel z) ⊔ redMod δ (V.kernel z))) ≤
        Θ / (Θ - θ) * (V.toSample₂ * M.toSample₂).hullAt γ Θ Λ + e / δ * (1 + Λ * (V.rank * M.rank)) := by
  obtain ⟨Q, ⟨lo, hi⟩, a, b, cost⟩ := h
  have sum (z) : redMod δ (M.kernel z) ⊔ redMod δ (V.kernel z) = fibMod δ (sub ((V * M).kernel z)) := by
    rw [sup_comm, fibMod_sub]; exact (Descent.redMod_indep p (v.kernel_on z) (On.compl (m.kernel_on z) d)).2.symm
  rw [← Space.toSample_mul v m d, hullAt_space (v.mul m d)]
  simp only [sum, Space.vanish, show (V * M).lat = ball 0 by simp [Space.lat, top, top'], Space.mul_rank] at cost ⊢
  generalize (V * M).kernel = A at cost ⊢
  have t := sub_nonneg.2 l
  have low : ball δ ≤ twist (δ - θ) Q := by simpa using (twist (δ - θ)).mono lo
  refine ⟨fibMod δ (twist (δ - θ) Q), ?_, ?_⟩
  · have eq : (redMod δ Ψ).relImage ⊥ = fibMod δ (twist (δ - θ) ((sub Ψ).relImage (ball θ) ⊔ ball θ)) := by
      rw [relImage_bot, ← fibMod_sub, ← fibMod_sup_ball _ p, ← fibMod_comap _ le_sup_right p, ← relImage_bot, ← ball_prod, relImage_sup_prod]; simp
    rw [dist_eq_excess_add_excess, eq, excess_fibMod _ _ p, excess_fibMod _ _ p, two_mul]
    gcongr ?_ / _ + ?_ / _
    · exact (((b.twist (δ - θ)).of_le_left (by rw [Hom.map_inf, inf_comm, twist_ball]; gcongr; linarith)).trans_le le_sup_left).le
    · exact (((a.twist _).of_le_left inf_le_left).trans_le le_sup_left).le
  have len₁ : len (ball 0) (twist (δ - θ) Q) = len (ball (θ - δ)) Q := by rw [len_twist_right ..]; simp
  have share₁ : (γ fun z => len (twist (δ - θ) Q ⊓ ball 0) (sub (A z) ⊔ ball δ)) = γ.lenShare (vanish (ball 0) A fun _ => θ) (Q ⊓ ball (θ - δ)) :=
    γ.congr fun z => by rw [← len_twist (θ - δ) ..]; simp [vanish_ball, sup_comm]
  simp only [excess_fibMod _ _ p, Weight.div_const, share₁]
  rw [← Lax.map_top (fibMod δ), excess_fibMod _ _ p, top_inf_eq, sup_of_le_left low, len₁]
  have mid : (ball (θ - δ) : K.Mod Unit) ≤ ball 0 := by gcongr
  have first := γ.lenHull_le Λ (vanish (ball 0) A fun _ => θ - δ) (sup_le mid hi)
  rw [sup_comm, γ.lenShare_sup_of_le (by simp [vanish_ball]), sup_comm] at first
  have share := γ.lenShare_mono (B := vanish (ball 0) A fun _ => θ - δ) (C := fun z => vanish (ball 0) A (fun _ => θ) z ⊔ Q ⊓ ball (θ - δ))
    (fun z => sup_le (vanish_le_vanish (sub_le_self _ p.le)) (inf_le_right.trans (by simp [vanish_ball]))) (le_refl Q)
  rw [γ.lenShare_quot inf_le_left _] at share
  have convex := (γ.convexOn_lenHull Λ (ball 0) A).slope_mono_adjacent (z := Θ) t (mem_Ici.2 (by linarith)) (sub_lt_self _ p) o
  replace convex := (div_le_iff₀ (by linarith)).1 (convex.trans (div_le_div_of_nonneg_right (sub_le_self _ (γ.lenHull_nonneg ..)) (sub_pos.2 o).le))
  rw [div_mul_div_cancel₀' (by linarith : Θ ≠ 0), ← mul_div_assoc, ← add_div, div_le_iff₀ p, add_mul, mul_right_comm (e / δ), div_mul_cancel₀ _ p.ne']
  linarith [len_eq_of_le_left mid Q, mul_le_mul_of_nonneg_left share q]

end RankTwoForms.Heights.Complete
