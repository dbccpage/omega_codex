import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.WideSheaves
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.UntwistedLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.SaturatedSums

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Curves
open scoped NNReal FinsetFamily

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I A κ : Type} [Fintype I] [DecidableEq I] [Fintype A]
  [DecidableEq A] {τ : Twist K} [τ.Sound] {Z : τ.Stage I} {D : ThickGraphForest σ A κ} {w : A → ℝ}

namespace Twist.Stage.Row

variable (R : Z.Row A) (h : D.Wide w) (𝔉 𝔊 : Finset (Finset κ))

def sum : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp R.toOver.act) := 𝔉.sup fun F => R.toOver.pieces ((h F).isGood (I × Fin 2))

@[simp] theorem sum_empty : R.sum h ∅ = ⊥ := rfl
@[simp] theorem sum_singleton (F) : R.sum h {F} = R.toOver.pieces ((h F).isGood (I × Fin 2)) := Finset.sup_singleton

variable (D w) in
def raw (a : (weights I).nef) (n : I × Fin 2 → ℕ) : Submodule (UnitBallSubring₆ K) R.pi.Fun :=
  D.forestLattices R.pi w 𝔉 ((R.toOver.map.nef a.2.1).twist 1 * R.toOver.setup.smoothTwist n)

theorem twistedModule_singleton (F a) : R.raw D w {F} a =
    R.toOver.setup.smooth (Sheaf.cocycle _ w * (R.toOver.map.line a.1.1).cocycle 1) (Sheaf.weight _ w (D.mono F) * (R.toOver.map.line a.1.1).weight 1) :=
  funext fun _ => (D.testLattices_singleton ..).trans (congrArg₂ _ (mul_assoc ..) (mul_assoc ..)).symm

variable [DecidableEq κ]

theorem sum_union : R.sum h (𝔉 ∪ 𝔊) = R.sum h 𝔉 ⊔ R.sum h 𝔊 := Finset.sup_union
theorem twistedModule_union (a) : R.raw D w (𝔉 ∪ 𝔊) a = R.raw D w 𝔉 a ⊔ R.raw D w 𝔊 a := funext fun _ => congrFun D.testLattices_union _

include h

theorem twistedModule_sups (a) : R.raw D w (𝔉 ⊻ 𝔊) a = R.raw D w 𝔉 a ⊓ R.raw D w 𝔊 a := funext fun _ => congrFun (h.testLattices_inf ..).symm _

theorem auxElement_mem₂ {p} (x : R.toOver.setup.ExactOn p) (a) : p (R.raw D w 𝔉 a) := by
  induction 𝔉 using sums_induction with
  | empty => exact x.bot
  | single F => rw [twistedModule_singleton]; exact x.smooth (((h F).isGood _).mul ((R.toOver.map.nef a.2.1).isFair_of_nef 1))
  | union 𝔉 𝔊 u v i => rw [twistedModule_union]; exact x.sup u v (R.twistedModule_sups h .. ▸ i)

theorem sum_obj (a) : (R.sum h 𝔉).obj a = R.toOver.setup.twist (R.raw D w 𝔉 a τ.margin) (pencilDegrees a) := by
  obtain ⟨p, x⟩ := Sound.exact R.toOver.setup
  have m 𝔉 := R.auxElement_mem₂ h 𝔉 x a
  induction 𝔉 using sums_induction with
  | empty => exact (le_bot_iff.1 (R.toOver.setup.twist_le (M := ⊥) inf_le_left (by simp) _)).symm
  | single F => simp only [sum_singleton, twistedModule_singleton, Setup.smooth, Fintype.prod_prod_type]; rfl
  | union 𝔉 𝔊 u v =>
    rw [sum_union, twistedModule_union, Pieces.obj_sup, u, v]
    exact (sup_le (Setup.twist_mono _ le_sup_left) (Setup.twist_mono _ le_sup_right)).antisymm (x.twist_sup _ (m 𝔉) (m 𝔊) (R.twistedModule_sups h .. ▸ m _))

theorem sum_sups : R.sum h (𝔉 ⊻ 𝔊) = R.sum h 𝔉 ⊓ R.sum h 𝔊 := Pieces.ext <| funext fun a => by
  obtain ⟨p, x⟩ := Sound.exact R.toOver.setup
  have m 𝔉 := R.auxElement_mem₂ h 𝔉 x a
  rw [Pieces.obj_inf, sum_obj, sum_obj, sum_obj, R.twistedModule_sups h]
  exact (le_inf (Setup.twist_mono _ inf_le_left) (Setup.twist_mono _ inf_le_right)).antisymm (x.twist_inf _ (m 𝔉) (m 𝔊) (R.twistedModule_sups h .. ▸ m _))

theorem saturates : (R.sum h {∅}).Saturates (R.sum h 𝔉) where
  flat := R.sum_singleton h ∅ ▸ (R.toOver.lattices _ (R.slow w)).1
  exact := by
    induction 𝔉 using sums_induction with
    | empty => exact fun _ _ _ _ _ x m _ => ⟨0, by simp, funext fun S => by simpa [kos] using (m S).symm⟩
    | single F => rw [sum_singleton]; exact R.toOver.exact _
    | union 𝔉 𝔊 u v i => rw [sum_union]; exact u.sup v (R.sum_sups h .. ▸ i)
  le a := by rw [sum_obj, sum_obj]; exact Setup.twist_mono _ (D.testLattices_le_singleton_empty _)
  inf_le {a b δ} p e := by
    obtain ⟨_, x⟩ := Sound.exact R.toOver.setup
    replace e := eq_add_of_sub_eq e
    have l : R.toOver.map.line b.1.1 = R.toOver.map.line (vert _ δ.1) + R.toOver.map.line a.1.1 := by rw [e, ← map_add]; rfl
    have f γ z : (R.toOver.map.line b.1.1).factor γ z = (R.toOver.map.line a.1.1).factor γ z := by rw [l, R.toOver.map.line_vert δ.2, Line.factor_add, factor_vert, one_mul]
    obtain ⟨t, u⟩ := D.exists_testLattices_twist_le_deep (L := R.pi) (w := w) (R.toOver.map.nef b.2.1) (R.toOver.map.nef a.2.1) f 1
    have i : R.raw D w {∅} a ⊓ R.raw D w 𝔉 b = R.raw D w 𝔉 a := funext fun n =>
      le_antisymm (fun _ m => h.saturated _ _ _ t ⟨u _ _ m.2, m.1⟩) <| le_inf (D.testLattices_le_singleton_empty _) <| by
        refine (D.testLattices_le_deep (t := 0) (y := (R.toOver.map.nef b.2.1).twist 1 * R.toOver.setup.smoothTwist n)
          (.mul (fun _ => .of_forall fun _ => funext fun _ => congrArg (· ^ _) (f ..).symm) (.refl _)) (.of_forall fun i g z => ?_)).trans_eq
          (by rw [neg_zero, deep_zero]; rfl)
        rw [size_zero, one_mul]
        refine mul_le_mul_left (Line.weight_mono (fun g z => ?_) 1 i g z) _
        rw [l, R.toOver.map.line_vert δ.2, Line.log_add, log_vert (R.toOver.map.isVertical δ.2)]; exact le_add_of_nonneg_left (p ..)
    have c : pencilDegrees b = pencilDegrees a := by rw [pencilDegrees, show b.1.2 = a.1.2 from e ▸ zero_add _]
    rw [sum_obj, sum_obj, sum_obj, c, ← i]
    exact x.twist_inf _ (R.auxElement_mem₂ h _ x a) (R.auxElement_mem₂ h _ x b) (i ▸ R.auxElement_mem₂ h _ x a)

theorem lattices : (R.sum h 𝔉).Lattices := by
  have l F := R.toOver.lattices ((h F).isGood _) (R.slow w)
  refine ⟨(R.saturates h 𝔉).flat_sub, fun a => ?_, fun n a => ?_⟩
  · exact Finset.sup_induction (p := fun N : Pieces _ => IsLat (N.obj a)) IsLat.bot (fun _ u _ v => u.sup v) fun F _ => (l F).isLat a
  · exact Finset.sup_induction (p := fun N : Pieces _ => deep n (N.obj a) = N.obj (uniformizerPowWeight I n + a)) (deep_bot _)
      (fun _ u _ v => (deep_sup ..).trans (congrArg₂ _ u v)) fun F _ => (l F).deep n a

variable {e : ℕ} (ρ : State (weights I) (UnitBallSubring₆ K) e)

theorem rank_empty : (R.sum h ∅).rank ρ = 0 :=
  have p := (R.sum h ∅).presents_quot (constant_nonneg 1) (zero_sub_negConstWeight 1)
  have g := (R.lattices h ∅).mod.good (constant_nonneg 1) (zero_sub_negConstWeight 1)
  left_eq_add.1 (p.size_add p p le_rfl le_rfl ρ g g g)

theorem rank_union : (R.sum h (𝔉 ∪ 𝔊)).rank ρ + (R.sum h (𝔉 ⊻ 𝔊)).rank ρ = (R.sum h 𝔉).rank ρ + (R.sum h 𝔊).rank ρ := by
  have s := R.saturates h
  rw [sum_union, sum_sups]
  exact (s 𝔉).size_sup (s 𝔊) (R.sum_sups h .. ▸ s _) (R.sum_union h .. ▸ s _) ρ (constant_nonneg 1) (zero_sub_negConstWeight 1)

end Twist.Stage.Row
end SteinbergRankThree.Bundles
