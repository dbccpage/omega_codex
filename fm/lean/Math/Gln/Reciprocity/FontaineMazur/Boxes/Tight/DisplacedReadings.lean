import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Grading
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.SeedDisplacement

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes.Tight

variable {t k C : ℕ} {X : ℝ}

theorem far_mono (ht : 1 ≤ t) (far : (2 * t) ^ C ≤ X) (le : (k : ℝ) ≤ C) : (2 * t) ^ k ≤ X :=
  (pow_le_pow_right₀ (by norm_cast; omega) (mod_cast le)).trans far

theorem far_add_two (ht : 1 ≤ t) (far : (2 * t) ^ C ≤ X) (le : 2 * (k : ℝ) ≤ C) : ((t : ℝ) + 2) ^ k ≤ X := by
  refine le_trans ?_ (far_mono (k := 2 * k) ht far (mod_cast le))
  rw [pow_mul]
  gcongr
  norm_cast
  nlinarith

theorem low_eq {Γ : Type} [Group Γ] {B : Base} (L : AdicRep Γ B) (P : Points) {n : ℕ} (le : t ≤ n) :
    P.relabel (B.join L.M le) (P.sum (P.neg _) 0) = L.low P t n := by
  rw [← P.noise_infoSubWhole_snd]
  exact P.noise_relabel_infoSubWhole_eq _ fun x y => by rw [B.pow_smul_join_eq_iff]

end FontaineMazurTheory.Boxes.Tight

namespace FontaineMazurTheory.Boxes.AdicRep.Reader.IsBalanced

open Tight

variable {Γ : Type} [Group Γ] {B : Base} {L : AdicRep Γ B} {R : L.Reader} (hR : R.IsBalanced) (W : FrobeniusSetting Γ)
include hR

theorem isBoxData_of_equiv : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t : ℕ}, 1 ≤ t → ∀ {X : ℝ},
    (2 * t) ^ C ≤ X → ∀ (γ : Γ) {𝒮 Ω : Type} [Finite 𝒮] [Nonempty 𝒮] [Finite Ω] [Nonempty Ω]
    (e : L.Reg t × 𝒮 ≃ Ω) (ξ : ∀ p, S.Place p → Ω → B.Torus),
    (∀ p v z, ∃ c, ∀ f, ξ p v (e (f, z)) = B.read t (R.form (γ⁻¹ * S.frob v)) f + c) →
    S.IsBoxData (fun p v => R.weight (γ⁻¹ * S.frob v) • S.reading t (ξ p v))
      (S.relabel e (S.sum (S.neg _) 0)) C (C * √t) X := by
  obtain ⟨C₁, stable⟩ := hR.dist_whole_le W
  obtain ⟨K, hK⟩ := R.exists_weight_le
  replace hK (g) : (R.weight g : ℝ) ≤ K := mod_cast hK g
  refine Filter.Eventually.exists (f := .atTop) ?_
  filter_upwards [large (2 * W.chebotarev L.coarse), large (5 * C₁), large (5 * (K * √B.carry)),
    large (5 * (K * √B.unit)), large (5 * √(L.rank * B.unit))] with C h₀ h₁ h₂ h₃ h₄
  intro S fine t ht X far γ 𝒮 Ω _ _ _ _ e ξ hξ
  rw [show (C : ℝ) = 5 * (C / 5) by ring]
  refine isBoxData_of_shifted e (a := fun _ v => R.weight (γ⁻¹ * S.frob v))
    (l := fun _ v => B.read t (R.form (γ⁻¹ * S.frob v))) (lt_of_lt_of_le (by positivity) far) (by positivity)
    (one_le_sqrt.2 (mod_cast ht)) (fun hw h => (stable S fine (far_add_two ht far h₀) hw h).trans (by linarith))
    (fun p v => ?_) (fun p v => ?_) ?_
  · choose c hc using hξ p v
    generalize γ⁻¹ * S.frob v = g at hc ⊢
    choose k hk using fun z => B.exists_read_eq (R.surjective g) (B.smul_round t (c z))
    have fills : Fills t (ξ p v) := by
      simpa [← hc] using ((fills_read (R.surjective g) (le_refl t)).add_snd c).comp_equiv e.symm
    have eq (x) : B.round t (ξ p v (e x)) = B.read t (R.form g) (x.1 + k x.2) := by
      rw [hc x.2 x.1, add_comm, B.round_add _ (B.smul_read _), map_add, hk, add_comm]
    refine ⟨k, ?_⟩
    rw [S.relabel_smul, dist_smul_smul, shifted,
      S.relabel_info_eq e (W := fun x => B.round t (ξ p v x)) fun x y => by rw [eq, eq]]
    linarith [mul_le_mul (hK g) (le_sqrt_of_sq_le (S.dist_reading_info_sq_le fills)) dist_nonneg K.cast_nonneg]
  · generalize γ⁻¹ * S.frob v = g
    have range := (fills_read (R.surjective g) (le_refl t)).logRange_round
    simp only [B.round_eq_self (B.smul_read _)] at range
    rw [EuclideanCone.norm_smul, S.norm_info (isUniform_addMonoidHom _), range, sqrt_mul t.cast_nonneg,
      mul_comm √t, ← mul_assoc]
    gcongr
    linarith [mul_le_mul_of_nonneg_right (hK g) (sqrt_nonneg B.unit)]
  · refine (le_sqrt_of_sq_le (S.norm_whole_sq _).le).trans ?_
    rw [L.log_card_reg, sqrt_mul' _ t.cast_nonneg]
    gcongr
    linarith

theorem isBoxData_of_seed : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ}, 1 ≤ t → t ≤ n →
    ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ (γ : Γ) {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮]
    (h : ∀ p, S.Place p → 𝒮 → B.Torus),
    S.IsBoxData (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v))
      (S.sum (L.low S.toPoints t n) 0) C (C * √t) X := by
  refine (hR.isBoxData_of_equiv W).imp fun C key S fine t n ht le X far γ 𝒮 _ _ h => ?_
  have := key S fine ht far γ ((Equiv.prodAssoc ..).symm.trans ((B.join L.M le).prodCongr (.refl 𝒮)))
    (fun p v x => B.read n (R.form (γ⁻¹ * S.frob v)) x.1 - h p v x.2) fun p v z =>
      ⟨B.read n (R.form (γ⁻¹ * S.frob v)) (Submodule.Quotient.mk z.1.out) - h p v z.2, fun f => by
        simp [B.join_apply, B.read_levelChange₃ le, add_sub_assoc]⟩
  rwa [← S.relabel_relabel, ← S.sum_zero (A := L.Reg (n - t)) (B := 𝒮), S.relabel_prodAssoc_symm,
    S.relabel_prodCongr, low_eq, S.relabel_zero] at this

theorem isTight_of_seed (A : ℝ) : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ},
    1 ≤ t → t ≤ n → ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ (γ : Γ) {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮]
    {h : ∀ p, S.Place p → 𝒮 → B.Torus}, (∀ b > 0, L.rank * (t * B.unit) - A * (t : ℝ) ^ (3 / 4 : ℝ) ≤
      ‖S.barycentre (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v)) 1 b X‖ ^ 2) →
    S.IsTight (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v))
      (S.sum (L.low S.toPoints t n) 0) (C * (t : ℝ) ^ (7 / 8 : ℝ)) X := by
  obtain ⟨C₀, data⟩ := hR.isBoxData_of_seed W
  obtain ⟨C, hC, key⟩ := Model.exists_isTight_of_isBoxData C₀ A
  refine ⟨C, fun S fine t n ht le X far γ 𝒮 _ _ h long =>
    key (mod_cast ht) (data S fine ht le (far_mono ht far (mod_cast hC)) γ h) fun b hb => ?_⟩
  rw [S.norm_sum_zero, L.norm_low_sq _ le]
  linarith [long b hb]

theorem norm_sq_add_le_displaced : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ}, 1 ≤ t → t ≤ n →
    ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ {γ : Γ} {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮]
    {h : ∀ p, S.Place p → 𝒮 → B.Torus} {D η},
    S.IsBarycentre (window 1 X) D (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v)) η →
    ‖η‖ ^ 2 + ‖η ∔ S.sum (L.low S.toPoints t n) 0‖ ^ 2 ≤ L.rank * (t * B.unit) + C * √t := by
  obtain ⟨C₀, data⟩ := hR.isBoxData_of_seed W
  obtain ⟨C, h₀, h₁⟩ := ((large C₀).and (large (4 * C₀ ^ 2))).exists
  refine ⟨C, fun S fine t n ht le X far γ 𝒮 _ _ h D η hη => ?_⟩
  have := (data S fine ht le (far_mono ht far h₀) γ h).norm_sq_add_le hη
  rw [S.norm_sum_zero, L.norm_low_sq _ le] at this
  linarith [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg t)]

theorem isBoxData_displaced (K : ℕ) : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ}, 1 ≤ t →
    t ≤ n → ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ (γ : Γ) {𝒮 : Type} [AddCommGroup 𝒮] [Finite 𝒮]
    {h : ∀ p, S.Place p → 𝒮 → B.Torus}, (∀ p ∈ window 1 X, ∀ v, NearlyAdditive K (h p v)) →
    S.IsBoxData (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v))
      (S.sum (L.low S.toPoints t n) 0) C (C * √t) X :=
  (hR.isBoxData_of_seed W).imp fun _ key S fine _ _ ht le _ far γ _ _ _ h _ => key S fine ht le far γ h

theorem isTight_displaced (K : ℕ) (A : ℝ) : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ},
    1 ≤ t → t ≤ n → ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ (γ : Γ) {𝒮 : Type} [AddCommGroup 𝒮] [Finite 𝒮]
    {h : ∀ p, S.Place p → 𝒮 → B.Torus}, (∀ p ∈ window 1 X, ∀ v, NearlyAdditive K (h p v)) →
    (∀ b > 0, L.rank * (t * B.unit) - A * (t : ℝ) ^ (3 / 4 : ℝ) ≤
      ‖S.barycentre (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v)) 1 b X‖ ^ 2) →
    S.IsTight (fun p v => R.displaced S.toPoints t n (γ⁻¹ * S.frob v) (h p v))
      (S.sum (L.low S.toPoints t n) 0) (C * (t : ℝ) ^ (7 / 8 : ℝ)) X :=
  (hR.isTight_of_seed W A).imp fun _ key S fine _ _ ht le _ far γ _ _ _ _ _ => key S fine ht le far γ

theorem isBoxData_mark : ∃ C : ℕ, ∀ S : W.Stage, S.level ≤ L.coarse → ∀ {t n : ℕ}, 1 ≤ t → t ≤ n →
    ∀ {X : ℝ}, (2 * t) ^ C ≤ X → ∀ γ : Γ,
    S.IsBoxData (fun _ v => R.mark S.toPoints t n (γ⁻¹ * S.frob v)) (L.low S.toPoints t n) C (C * √t) X := by
  refine (hR.isBoxData_of_equiv W).imp fun C key S fine t n ht le X far γ => ?_
  rw [← low_eq L _ le]
  exact key S fine ht far γ _ (fun p v => B.read n (R.form (γ⁻¹ * S.frob v))) fun p v z =>
    ⟨B.read n (R.form (γ⁻¹ * S.frob v)) (Submodule.Quotient.mk z.out), fun f => by
      simp [B.join_apply, B.read_levelChange₃ le]⟩

end FontaineMazurTheory.Boxes.AdicRep.Reader.IsBalanced
