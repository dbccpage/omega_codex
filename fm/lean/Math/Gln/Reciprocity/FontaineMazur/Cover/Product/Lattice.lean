import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity

open MetricLattice

namespace FontaineMazurTheory.Cover.Product

open Bundle

theorem exists_mul_le (C : ℝ) {ε r : ℝ} (pos : 0 < ε) (hr : 0 < r) : ∃ η > 0, η ≤ r ∧ C * η ≤ ε := by
  obtain ⟨η, h0, h⟩ := exists_pos_mul_lt pos |C|
  exact ⟨min η r, lt_min h0 hr, min_le_right _ _,
    (mul_le_mul (le_abs_self C) (min_le_left _ _) (lt_min h0 hr).le (abs_nonneg C)).trans h.le⟩

variable {Λ : DepthSpace} {E : Bundle Λ} {A A' B N R U : E.Sub} {e : ℝ}

theorem relVal_le_of_dist (h : dist A B ≤ e) : relVal A B ≤ e ∧ relVal B A ≤ e := by
  constructor <;> linarith [dist_eq_relVal_add_relVal A B, relVal_nonneg A B, relVal_nonneg B A]

theorem dist_eq_two_mul_relVal (A B : E.Sub) : dist A B = 2 * relVal A B + val B - val A := by
  linarith [dist_eq_relVal_add_relVal A B, val_sub_val A B]

theorem relVal_sup_le_inf (le : U ≤ N) (R A : E.Sub) : relVal N (A ⊔ U) ≤ relVal N (R ⊔ U) + relVal (N ⊓ R) A := by
  have h := relVal_triangle N (N ⊓ R ⊔ U) (A ⊔ U)
  have eq : relVal N (N ⊓ R ⊔ U) = relVal N (R ⊔ U) := by
    rw [inf_sup_assoc_of_le _ le, inf_comm, relVal_inf_eq_of_le le_rfl]
  linarith [relVal_sup_sup_le (N ⊓ R) A U]

theorem relVal_inf_le_sup (le : A ≤ R) (N U : E.Sub) : relVal (N ⊓ R) A ≤ relVal N (A ⊔ U) + val (R ⊓ U) := by
  have h := relVal_triangle (N ⊓ R) ((A ⊔ U) ⊓ R) A
  rw [relVal_inf_eq_of_le inf_le_right, sup_inf_assoc_of_le _ le, relVal_of_ge le_sup_left, inf_comm U] at h
  linarith [relVal_mono (inf_le_left : N ⊓ R ≤ N) (le_refl (A ⊔ U)), CompleteMetricLattice.val_sup_le A (R ⊓ U)]

theorem relVal_cut_red {l δ γ : Λ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) (le : l + δ ≤ γ) (R Y : E.Sub) :
    relVal (R.cut (-l +ᵥ E.o) (-γ +ᵥ E.o)) (Y.red (l + δ)) = lengthMod δ R Y := by
  rw [Sub.red, ← mapLength_eq (by gcongr) (Lat.neg_vadd_le hl _) (Lat.neg_vadd_le (add_nonneg hl hδ) _), neg_add,
    add_vadd, mapLength_vadd, mapLength_o hδ]

variable [E.IsNeutral] {s σ θ : ℝ}

theorem exists_slopesGE_inf (hR : R.DegGE (-e)) (hU : U.DegGE (-e)) (h : SlopesGE Sub.deg U N (-s)) (hs : 0 ≤ s)
    (near : relVal N (R ⊔ U) ≤ e) (θ : ℝ) :
    ∃ A ≤ N ⊓ R, SlopesGE Sub.deg ⊥ A (-s - θ) ∧ θ * dist A (N ⊓ R) ≤ (2 + s) * e := by
  have fin : FinLE ⊥ (N ⊓ R) := .bot (by fin_deg)
  have top := slopesLE_harderNarasimhanStep Sub.deg fin (-s - θ)
  refine ⟨_, top.le, slopesGE_harderNarasimhanStep _ fin _, ?_⟩
  generalize harderNarasimhanStep Sub.deg ⊥ (N ⊓ R) (-s - θ) = A at top
  have sum := top.finDeg_left.degGE.sup hU
  have le : A ⊔ U ≤ N := sup_le (top.le.trans inf_le_left) h.le
  have dim := (relVal_sup_le_inf h.le R A).trans (add_le_add near le_rfl)
  rw [relVal_of_ge le, relVal_of_ge top.le] at dim
  rw [dist_of_le top.le]
  linarith [top.deg_le, sum.le, h.bound sum.finDeg le_sup_right le, (h.finDeg_right.degGE.inf hR).le,
    mul_le_mul_of_nonneg_left dim hs]

theorem relVal_le_of_slopes (hR : R.DegGE (-e)) (hU : U.DegGE (-e)) (inf : val (R ⊓ U) ≤ e)
    (top : SlopesLE Sub.deg B R σ) (low : SlopesGE Sub.deg ⊥ A' (-s)) (high : SlopesGE Sub.deg A' A (σ + θ))
    (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) : θ * relVal A (B ⊔ U) ≤ (2 + σ) * e + (s + σ + θ) * relVal A' (B ⊔ U) := by
  have h₁ := top.finDeg_left.degGE.sup hU
  have h₂ := low.deg_sup h₁.finDeg bot_le
  have h₃ := high.deg_sup (high.finDeg_left.sup h₁.finDeg) le_sup_left
  rw [← sup_assoc A, sup_of_le_left high.le] at h₃
  have h₄ := (high.finDeg_right.sup h₁.finDeg).degGE.inf hR
  have le : B ≤ (A ⊔ (B ⊔ U)) ⊓ R := le_inf (le_sup_of_le_right le_sup_left) top.le
  have h₅ := top.bound h₄.finDeg le inf_le_right
  have dim := (relVal_inf_le_sup top.le (A ⊔ (B ⊔ U)) U).trans (add_le_add le_rfl inf)
  rw [relVal_of_ge le, relVal_sup_eq_of_le le_rfl] at dim
  have tri := relVal_triangle A (A' ⊔ (B ⊔ U)) (B ⊔ U)
  rw [relVal_sup_eq_of_le le_rfl] at tri
  linarith [h₁.le, h₄.le, mul_le_mul_of_nonneg_left dim hσ, mul_le_mul_of_nonneg_left tri (add_nonneg hσ hθ)]

end FontaineMazurTheory.Cover.Product
