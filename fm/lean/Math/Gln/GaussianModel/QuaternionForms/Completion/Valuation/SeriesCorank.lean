import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Puiseux.Theorems

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function PowerSeries
open scoped ENNReal
variable {k R : Type} [OpField k] [Ring R] (Q : Puiseux k) {e : k}

def series : k⟦X⟧ →ᵣ 𝒪 Q.carrier := ⟨Q.series, fun g f => (congrArg _ (by ext; simp)).trans (Q.smul_series g f).symm⟩

@[simp] theorem series_C (c : k) : (series Q (C c) : Q.carrier) = Q.const c := congrArg 𝒪.val (Q.series_C c)
theorem within_X : Within 1 1 (series Q X : Q.carrier) := Q.within_X

theorem rks_series (f : k⟦X⟧) : rks 0 (series Q f : Q.carrier) = ‖constantCoeff f‖ := by
  rw [← rank_red]
  nth_rw 1 [eq_X_mul_shift_add_const f]
  simp [red_eq_zero_of_pos ((EReal.coe_pos.2 one_pos).trans_le (within_X Q).le), rks_const]

def step (e : k) : k⟦X⟧ := C e + X * C (1 - e)

theorem exists_step (f : k⟦X⟧) : ∃ e g y h, e * e = e ∧ f = step e * g ∧ step e = f * y + X * h := by
  obtain ⟨y, r⟩ := OpField.regular (constantCoeff f)
  generalize d : constantCoeff f * y = e at r
  have i : e * e = e := by nth_rw 2 [← d]; rw [← mul_assoc, r, d]
  obtain ⟨g, p⟩ : X ∣ C (1 - e) * f := X_dvd_iff.2 (by simp [sub_mul, r])
  obtain ⟨h, q⟩ : X ∣ step e - f * C y := X_dvd_iff.2 (by simp [step, d])
  refine ⟨e, C e * f + C (1 - e) * g, C y, h, i, ?_, by simp [← q]⟩
  trans C (e * e) * f + C (e * (1 - e)) * g + X * (C ((1 - e) * e) * f) + X * (C ((1 - e) * (1 - e)) * g)
  · rw [(commute_X (C ((1 - e) * (1 - e)))).symm.left_comm, ← p, ← mul_assoc (C _) (C _), ← map_mul]
    simp only [mul_sub, sub_mul, i, mul_one, one_mul, sub_self, sub_zero]; simp [sub_mul]
  · simp only [step, map_mul]; noncomm_ring

theorem top_mul_le (G : Gauge Rᵐᵒᵖ) (d : R) {I J : RIdeal R} (h : I ≤ J.colon d) : G ⊤ J ≤ G ⊤ (img d) + G ⊤ I :=
  (G.triangle ⊤ (img d) J).trans (by rw [G.img_left]; gcongr)

theorem step_mul (i : e * e = e) : step e * step (1 - e) = X := by
  trans X * C (e * e) + C (e * (1 - e)) + X * X * C ((1 - e) * e) + X * C ((1 - e) * (1 - e))
  · simp only [step, sub_sub_cancel, map_mul, mul_add, add_mul, mul_assoc, fun c : k => (commute_X (C c)).left_comm]; abel
  · simp only [mul_sub, sub_mul, i, mul_one, one_mul, sub_self, sub_zero]; simp [mul_sub]

theorem len_step (i : e * e = e) : len (series Q (step e) : Q.carrier) = .ofReal (1 - ‖e‖) := by
  have l := len_mix (E := Q.carrier) (e := Q.const e) (a := 1) (b := series Q X) (by rw [← Const.coe_mul, ← map_mul, i]) (v_const_nonneg (by simp))
    one_apart.symm (𝒪.coe_apart ((series Q).apart Series.X_apart₁)).symm
  rw [step, ← (commute_X _).eq]
  simpa [(within_X Q).len_le.antisymm (le_len (within_X Q).le)] using l

theorem seriesRank_step (i : e * e = e) : SRk ⊤ (img (step e)) = len (series Q (step e) : Q.carrier) := by
  have := SRk.add_of_le (X := img 1) (by simp) (img_le_img.2 ⟨_, (step_mul i).symm⟩)
  rw [seriesRank_X, seriesRank_X, img_one] at this
  rw [len_step Q i, ENNReal.eq_sub_of_add_eq (by simp) this]; simp [step, ENNReal.ofReal_sub]

theorem corank_step_mul (i : e * e = e) (g : k⟦X⟧) : SRk ⊤ (img (step e * g)) = SRk ⊤ (img (step e)) + SRk ⊤ (img g) := by
  rw [← SRk.add_of_le le_top (img_le.2 (mul_mem_img (step e) g)), SRk.img_left]
  congr 2
  refine le_antisymm (fun f m => ?_) (by simp)
  obtain ⟨h, q⟩ := mem_img.1 m
  have x := step_mul (IsIdempotentElem.one_sub i)
  rw [sub_sub_cancel] at x
  exact mem_img.2 ⟨h, X_mul_cancel (by simp only [← x, mul_assoc, q])⟩

theorem level_le (G : Gauge Rᵐᵒᵖ) (φ : k⟦X⟧ →+* R) (ℓ : k⟦X⟧ → ℝ≥0∞) (h : ∀ e g, e * e = e → ℓ (step e * g) = G ⊤ (img (φ (step e))) + ℓ g) (N f) :
    G ⊤ (img (φ f) ⊔ img (φ (X ^ N))) ≤ ℓ f := by
  induction N using Nat.rec generalizing f with
  | zero => simp
  | succ N ih =>
    obtain ⟨e, g, y, u, i, p, q⟩ := exists_step f
    refine (top_mul_le G (φ (step e)) (sup_le ?_ ?_)).trans ((add_le_add le_rfl (ih g)).trans (by rw [p, h e g i]))
    · exact img_le.2 (Submodule.mem_sup_left (by simp [p]))
    · refine img_le.2 (mem_img_sup_img.2 ⟨φ (y * X ^ N), φ u, ?_⟩)
      simp only [← map_mul, ← map_add, q, add_mul, pow_succ', mul_assoc, (commute_X_pow u N).eq]

theorem corank_eq_len_series (f : k⟦X⟧) : SRk ⊤ (img f) = len (series Q f : Q.carrier) := by
  refine le_antisymm ?_ ?_
  · rw [corank_eq_iSup]
    exact iSup_le fun N => level_le SRk (.id _) (fun f => len (series Q f : Q.carrier)) (fun e g i => by simp [seriesRank_step Q i, len_mul]) N f
  · rw [len_eq_iSup]
    refine iSup_le fun N => le_trans ?_ (level_le Len (series Q).toRingHom (fun f => SRk ⊤ (img f))
      (fun e g i => by simp [corank_step_mul i, seriesRank_step Q i]) N f)
    rw [← Len_top_mulϖ_sup_img, sup_comm]
    exact Len.anti_right (sup_le_sup le_rfl (img_le.2 (Submodule.subset_span ⟨series Q (X ^ N), by simpa using ((within_X Q).pow N).le, 1, by simp⟩)))

end QuaternionForms.Global.Orders
