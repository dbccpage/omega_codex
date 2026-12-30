import Gln.GaussianModel.RankTwo.Planes.Words.Defs
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms.Planes.WordFlags
open GaussianFoundations Maass Letters Lin.Sub Set MeasureTheory
variable {K : Lin} [Tensor K] {S R : Set Site} {β β' γ : ℝ → K.Sub Unit} {X Y Z X' Y' E E' : K.Sub Unit}

structure Chain (S : Set Site) (β : ℝ → K.Sub Unit) : Prop where
  anti : Antitone β
  zero : β 0 = ⊤
  on (r) : On S (β r)

@[simp] theorem weight_bot : weight β ⊥ = 0 := by simp [weight]

def cross (γ : ℝ → K.Sub Unit) (X Y X' Y' : K.Sub Unit) : ℝ := weight γ (Y ⊓ Y') - weight γ (X ⊓ Y' ⊔ Y ⊓ X')

theorem cross_comm : cross γ X Y X' Y' = cross γ X' Y' X Y := by simp only [cross, inf_comm, sup_comm]

namespace Chain
variable (h : Chain S β)
include h

theorem subset (l : S ⊆ R) : Chain R β := ⟨h.anti, h.zero, fun r => On.mono (h.on r) l⟩

theorem integrable (E) {a b} : IntervalIntegrable (fun r => rk (β r ⊓ E)) volume a b :=
  Antitone.intervalIntegrable fun _ _ l => rk_mono (inf_le_inf_right _ (h.anti l))

theorem weight_mono (l : X ≤ Y) : weight β X ≤ weight β Y :=
  intervalIntegral.integral_mono zero_le_one (h.integrable _) (h.integrable _) fun _ => rk_mono (inf_le_inf_left _ l)

theorem weight_sub (X Y) : weight β Y - weight β X = ∫ r in 0..1, rk (β r ⊓ Y) - rk (β r ⊓ X) :=
  (intervalIntegral.integral_sub (h.integrable _) (h.integrable _)).symm

theorem weight_add_le (X Y) : weight β X - weight β (X ⊓ Y) ≤ weight β (X ⊔ Y) - weight β Y := by
  rw [h.weight_sub, h.weight_sub]
  refine intervalIntegral.integral_mono zero_le_one ((h.integrable _).sub (h.integrable _)) ((h.integrable _).sub (h.integrable _)) fun r => ?_
  have := rk_sup_add_inf (β r ⊓ X) (β r ⊓ Y)
  rw [← inf_inf_distrib_left] at this; dsimp only; linarith [rk_mono (le_inf_sup (a := β r) (b := X) (c := Y))]

theorem slope {r} (m : r ∈ Icc 0 1) (l : X ≤ Y) (k : Y ≤ X ⊔ β r) : r * (rk Y - rk X) ≤ weight β Y - weight β X := by
  rw [h.weight_sub]
  refine le_trans (ge_of_eq ?_) (intervalIntegral.integral_mono_interval le_rfl m.1 m.2
    (.of_forall fun _ => sub_nonneg.2 (rk_mono (inf_le_inf_left _ l))) ((h.integrable _).sub (h.integrable _)))
  refine (intervalIntegral.integral_congr (g := fun _ => rk Y - rk X) fun s n => ?_).trans (by simp [mul_sub])
  have e : β s ⊔ Y = β s ⊔ X := le_antisymm (sup_le le_sup_left (by grw [k, h.anti (uIcc_of_le m.1 ▸ n).2, sup_comm])) (by gcongr)
  linarith [e ▸ rk_sup_add_inf (β s) Y, rk_sup_add_inf (β s) X]

theorem le_of_slope {G : K.Sub Unit → K.Sub Unit → ℝ} {c : ℝ} (p : 0 ≤ c) (add : ∀ {X Y Z}, X ≤ Y → Y ≤ Z → G X Y + G Y Z ≤ G X Z)
    (k : ∀ r ∈ Icc 0 1, ∀ X Y, On S X → On S Y → X ≤ Y → Y ≤ X ⊔ β r → c * (r * (rk Y - rk X)) ≤ G X Y) (x : On S X) (y : On S Y) (l : X ≤ Y) :
    c * (weight β Y - weight β X) ≤ G X Y := by
  obtain ⟨Z, e⟩ : ∃ Z : ℝ → _, ∀ r, Z r = X ⊔ β r ⊓ Y := ⟨_, fun _ => rfl⟩
  have o (r) : On S (Z r) := e r ▸ Class.sup _ x (Class.inf _ (h.on r) y)
  have a : Antitone Z := fun _ _ l => by grw [e, e, h.anti l]
  have u (r) : X ≤ Z r := by simp [e]
  have v (r) : Z r ≤ X ⊔ β r := by grw [e, inf_le_left]
  have i (s t) : IntervalIntegrable (fun r => rk (Z r) - rk X) volume s t := Antitone.intervalIntegrable fun _ _ l => sub_le_sub_right (rk_mono (a l)) _
  have key := HarderNarasimhanLattice.le_of_increments (f := fun r => G X (Z r) - c * r * (rk (Z r) - rk X) + c * ∫ r in 0..r, rk (Z r) - rk X) (m := fun r => -c * rk (Z r))
    zero_le_one fun t s b l d => by
      have := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on l (i t s) intervalIntegrable_const
        fun _ m => sub_le_sub_right (rk_mono (a m.1)) _) p
      rw [← intervalIntegral.integral_interval_sub_left (i 0 s) (i 0 t), intervalIntegral.integral_const, smul_eq_mul] at this
      linarith [add (u s) (a l), k t ⟨b, l.trans d⟩ _ _ (o s) (o t) (a l) (by grw [v t, u s])]
  have r (r) : rk (β r ⊓ Y) - rk (β r ⊓ X) = rk (Z r) - rk X := by
    rw [e, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right l]
  simp only [h.weight_sub, r, intervalIntegral.integral_same, show Z 0 = Y by simp [e, h.zero, l]] at key ⊢
  linarith [k 1 (by simp) _ _ x (o 1) (u 1) (v 1)]

theorem cross_add_le (k : X' ≤ Y') (l : X ≤ Y) (m : Y ≤ Z) : cross β X Y X' Y' + cross β Y Z X' Y' ≤ cross β X Z X' Y' := by
  have a := h.weight_add_le (X ⊓ Y' ⊔ Z ⊓ X') (Y ⊓ Y')
  rw [sup_inf_assoc_of_le _ (inf_le_inf_right _ l), inf_inf_inf_comm, inf_of_le_right m, inf_of_le_left k, sup_right_comm,
    sup_of_le_right (inf_le_inf_right _ l)] at a
  unfold cross; linarith

variable (h' : Chain Sᶜ β') (g : Chain R γ) (k : ∀ r > 0, ∀ r' > 0, β r ⊓ β' r' ≤ γ (r * r'))
include h' g k

theorem le_cross (x : On S X) (y : On S Y) (l : X ≤ Y) (x' : On Sᶜ X') (y' : On Sᶜ Y') (l' : X' ≤ Y') :
    (weight β' Y' - weight β' X') * (weight β Y - weight β X) ≤ cross γ X Y X' Y' := by
  refine h.le_of_slope (G := (cross γ · · X' Y')) (sub_nonneg.2 (h'.weight_mono l')) (g.cross_add_le l') (fun r m X Y x y l u => ?_) x y l
  rw [mul_comm, cross_comm]
  refine h'.le_of_slope (G := (cross γ · · X Y)) (mul_nonneg m.1 (sub_nonneg.2 (rk_mono l))) (g.cross_add_le l)
    (fun r' m' X' Y' x' y' l' u' => ?_) x' y' l'
  have i {A B : K.Sub Unit} (b : On Sᶜ B) (a : On S A) := (On.indep_compl a b).symm
  have e {X Y B : K.Sub Unit} (l : X ≤ Y) (u : Y ≤ X ⊔ B) : Y = X ⊔ B ⊓ Y := by rw [← sup_inf_assoc_of_le _ l, inf_of_le_right u]
  refine le_trans (le_of_eq ?_) (g.slope (unitInterval.mul_mem m m') (sup_le (by gcongr) (by gcongr)) ?_)
  · rw [eq_sub_of_add_eq (rk_sup_add_inf ..), inf_inf_inf_comm, inf_of_le_left l', inf_of_le_right l, (i y' y).rk_inf, (i x' y).rk_inf,
      (i y' x).rk_inf, (i x' x).rk_inf]; ring
  have b := Class.inf _ (h.on r) y
  have : β r ⊓ β' r' ≤ γ (r * r') := by
    by_cases z : r * r' = 0
    · simp [z, g.zero]
    · exact k r (m.1.lt_of_ne' (left_ne_zero_of_mul z)) r' (m'.1.lt_of_ne' (right_ne_zero_of_mul z))
  have c := (i x' b).sup_inf (i (Class.inf _ (h'.on r') y') b)
  have d := (i y' x).inf_sup (i y' b)
  rw [← e l' u'] at c; rw [← e l u, c] at d
  refine d.trans_le (sup_le (le_sup_of_le_left le_sup_right) (sup_le_sup (le_sup_of_le_left (by gcongr; simp)) ?_))
  grw [← this, inf_comm (β r) (β' _)]; gcongr <;> simp

theorem mass_le : weight β ⊤ * weight β' ⊤ ≤ weight γ ⊤ := by
  simpa [cross, mul_comm] using h.le_cross h' g k (On _).bot (On _).top le_top (On _).bot (On _).top le_top

theorem weight_mul (m : weight γ ⊤ = weight β ⊤ * weight β' ⊤) (e : On S E) (e' : On Sᶜ E') : weight γ (E ⊓ E') = weight β E * weight β' E' ∧
    weight γ (E ⊔ E') = weight β E * weight β' ⊤ + weight β ⊤ * weight β' E' - weight β E * weight β' E' := by
  have a := h.le_cross h' g k (On _).bot e bot_le (On _).bot e' bot_le
  have b := h.le_cross h' g k (On _).bot e bot_le e' (On _).top le_top
  have c := h.le_cross h' g k e (On _).top le_top (On _).bot e' bot_le
  have d := h.le_cross h' g k e (On _).top le_top e' (On _).top le_top
  simp only [cross, bot_inf_eq, inf_bot_eq, top_inf_eq, inf_top_eq, bot_sup_eq, sup_bot_eq, weight_bot] at a b c d
  constructor <;> linarith [g.weight_add_le E E']

end Chain
end RankTwoForms.Planes.WordFlags
