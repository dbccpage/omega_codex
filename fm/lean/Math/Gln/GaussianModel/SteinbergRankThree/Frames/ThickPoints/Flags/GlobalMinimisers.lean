import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.KernelWeightsCost
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Flags

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {A B Q X Y Z : Ω.Sub Unit} {U : Set Site} {σ τ : ℝ} (v : S.Var)

theorem floor_eq (τ A) : v.floor τ A = flag v.const (exc · A) ⊤ τ := by simp [floor, flag]

theorem floor_eq_shade : v.floor = (excess v.const).shade := funext₂ v.floor_eq

theorem const_floor (τ A) : v.const (v.floor τ A) := v.floor_eq_shade ▸ Cost.mem _ trivial τ
theorem on_floor (o : On U A) (τ) : On U (v.floor τ A) := v.floor_eq_shade ▸ Cost.on _ trivial o τ

theorem floor_max (y : v.const Y) (τ A) : τ * rk Y - exc Y A ≤ τ * rk (v.floor τ A) - exc (v.floor τ A) A :=
  v.floor_eq_shade ▸ (excess v.const).max trivial y τ

theorem floor_mono (l : A ≤ B) (t : σ ≤ τ) : v.floor σ A ≤ v.floor τ B := v.floor_eq_shade ▸ Cost.shade_mono _ trivial trivial l t
theorem monotone_floor (A) : Monotone (v.floor · A) := fun _ _ => v.floor_mono le_rfl
theorem floor_of_one_le (t : 1 ≤ τ) (A) : v.floor τ A = ⊤ := v.floor_eq_shade ▸ Cost.of_one_le _ trivial t
theorem floor_of_neg (t : τ < 0) (A) : v.floor τ A = ⊥ := v.floor_eq_shade ▸ Cost.of_neg _ trivial t

theorem mul_excess_floor_le (y : v.const Y) (τ A) : τ * exc Y (v.floor τ A) ≤ exc Y (v.floor τ A ⊔ A) := by
  simpa [floor_eq, exc, sup_assoc] using (isWeight_excess v.const A).mul_excess_flag_le_sub y le_top τ

theorem excess_floor_le_mul (y : v.const Y) (τ A) : exc (v.floor τ A) (Y ⊔ A) ≤ τ * exc (v.floor τ A) Y := by
  simpa [floor_eq, exc, sup_assoc] using (isWeight_excess v.const A).sub_le_mul_excess y ⊤ τ

theorem const_le_floor (y : v.const Y) (l : Y ≤ v.floor τ A ⊔ A) (t : 0 ≤ τ) : Y ≤ v.floor τ A := by
  rw [floor_eq] at *
  exact (isWeight_excess v.const A).le_flag_of_le y le_top t (by rw [exc, exc, sup_assoc, sup_eq_right.2 l])

theorem floor_le_const (c : v.const X) (l : A ≤ X) (t : τ < 1) : v.floor τ A ≤ X := v.floor_eq_shade ▸ Cost.shade_le_const _ trivial c l t
theorem integral_rk_floor (A) : ∫ τ in 0..1, rk (v.floor τ A) = rk A := v.floor_eq_shade ▸ Cost.integral_rk _ trivial
theorem integral_excess_floor (A) : ∫ τ in 0..1, exc ⊤ (v.floor τ A) = exc ⊤ A := v.floor_eq_shade ▸ Cost.integral_excess_top_weightShade _ trivial

theorem integral_excess_floor_le (y : v.const Y) (A) : ∫ τ in 0..1, exc Y (v.floor τ A) ≤ exc Y A :=
  v.floor_eq_shade ▸ (excess v.const).integral_excess_le trivial y

theorem integral_excess_floor_floor_le (A B) : ∫ τ in 0..1, exc (v.floor τ A) (v.floor τ B) ≤ exc A B :=
  v.floor_eq_shade ▸ Cost.integral_excess_weightShade_le _ trivial trivial

theorem floor_perm (g τ A) : v.floor τ (perm g A) = perm g (v.floor τ A) := v.floor_eq_shade ▸ Cost.shade_perm _ trivial g τ

theorem floor_preimage_le {f : Ω.Map Unit Unit} (c : v.const f.graph) (τ A) : v.floor τ (f.preimage A) ≤ f.preimage (v.floor τ A) :=
  v.floor_eq_shade ▸ Cost.shade_preimage_le _ trivial c τ

theorem image_floor_le {f : Ω.Map Unit Unit} (c : v.const f.graph) (τ A) : f.image (v.floor τ A) ≤ v.floor τ (f.image A) :=
  v.floor_eq_shade ▸ Cost.image_shade_le _ trivial c τ

theorem floor_relImage {Θ : Ω.Sub (Unit ⊕ Unit)} {X' Z'} (c : v.const Θ) (i : GraphIso Θ X Z X' Z') (lo : X ≤ A) (hi : A ≤ Z) (t : τ ∈ Set.Ico 0 1) :
    v.floor τ (Θ.relImage A) = Θ.relImage (v.floor τ A) := v.floor_eq_shade ▸ Cost.shade_relImage _ trivial c i lo hi t

theorem floor_inf (c : v.const Q) (i : Indep A Q) (t : τ < 1) : v.floor τ (A ⊓ Q) = v.floor τ A ⊓ Q := by
  simpa [floor_eq_shade] using (excess v.const).shade_inf_pow trivial c i t

theorem floor_sup (c : v.const Q) (i : Indep A Q) (t : 0 ≤ τ) : v.floor τ (A ⊔ Q) = v.floor τ A ⊔ Q := by
  simpa [floor_eq_shade] using (excess v.const).shade_sup_pow trivial c i t

variable {v}

theorem RationalField.act_act_inv (R : v.RationalField Φ) {A : Ω.Sub ι} (a : R.field A) (φ) : R.act φ (R.act φ⁻¹ A) = A := by
  rw [← R.act.mul_apply _ _ a, inv_mul_cancel, R.act.one_apply a]

theorem RationalField.act_shade (R : v.RationalField Φ) {A : Ω.Sub ι} (a : R.field A) (φ τ) :
    R.act φ ((excess R.const).shade τ A) = (excess R.const).shade τ (R.act φ A) := by
  let w := excess R.const
  have m (A : Ω.Sub ι) : R.const (w.shade τ A) := w.mem trivial τ
  have h {A : Ω.Sub ι} (a : R.field A) (φ) : R.act φ (w.shade τ A) ≤ w.shade τ (R.act φ A) := w.le_shade trivial (R.act_const φ (m A)) <| by
    have y := R.act_const φ⁻¹ (m (R.act φ A))
    rw [← R.act_act_inv (R.le (m (R.act φ A))) φ]
    change _ - exc _ _ ≤ _ - exc _ _
    rw [(R.act φ).exc_apply_apply (R.le y) a, (R.act φ).exc_apply_apply (R.le (m A)) a, (R.act φ).rk_eq (R.le y), (R.act φ).rk_eq (R.le (m A))]
    exact w.max trivial y τ
  refine eq_of_le_of_rk_le (h a φ) ?_
  have r := rk_mono (h (R.act.mem φ a) φ⁻¹)
  rwa [← R.act.mul_apply _ _ a, mul_inv_cancel, R.act.one_apply a, (R.act _).rk_eq (R.le (m _)), ← (R.act φ).rk_eq (R.le (m A))] at r

variable [IsRich Ω]

theorem Setting.floor_eq (R : v.Setting Φ) (a : R.field A) (τ) : v.floor τ A = (excess R.const).shade τ A := by
  let w := excess R.const
  have h := isWeight_excess v.const A
  have m τ : v.const (w.shade τ A) := R.const_le (w.mem trivial τ)
  obtain t | t := lt_or_ge τ 0
  · rw [v.floor_of_neg t, Cost.of_neg _ trivial t]
  have max {σ} (s : τ < σ) {Y} (y : v.const Y) : σ * rk Y - exc Y A ≤ σ * rk (w.shade σ A) - exc (w.shade σ A) A := by
    have p := t.trans_lt s
    have q := inv_nonneg.2 p.le
    have c (Y Z : Ω.Sub Unit) : exc ⊤ Z + σ⁻¹ * exc Z A ≤ exc ⊤ Y + σ⁻¹ * exc Y A ↔ σ * rk Y - exc Y A ≤ σ * rk Z - exc Z A := by
      rw [← mul_le_mul_iff_right₀ p]; simp only [excess_of_ge₂ le_top, mul_add, mul_inv_cancel_left₀ p.ne']; constructor <;> intro <;> linarith
    exact (c ..).1 <| (le_rawHull fun Z z => (c ..).2 (w.max trivial z σ)).trans <|
      (R.rawHull_eq R.values (Class.top _) a q).ge.trans (rawHull_le q y)
  refine le_antisymm ((isWeight_excess R.const A).le_flag_of_forall fun σ s => ?_)
    (v.floor_eq τ A ▸ h.le_flag_of_forall fun σ s => (w.monotone trivial s.le).trans (h.le_flag (m σ) le_top (max s (h.mem ..))))
  change _ ≤ w.shade σ A
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 s)) (exc_nonneg ..))
  have i := v.excess_floor_le_mul (m σ) τ A
  have j := max s (Class.sup _ (v.const_floor τ A) (m σ))
  simp only [exc, sup_assoc] at i j ⊢; linarith

theorem Setting.const_floor (R : v.Setting Φ) (a : R.field A) (τ) : R.const (v.floor τ A) := R.floor_eq a τ ▸ Cost.mem _ trivial τ

theorem Setting.act_floor (R : v.Setting Φ) (a : R.field A) (φ τ) : R.act φ (v.floor τ A) = v.floor τ (R.act φ A) := by
  rw [R.floor_eq a, R.floor_eq (R.act.mem φ a), R.act_shade a]

end SteinbergRankThree.Surface.Var
