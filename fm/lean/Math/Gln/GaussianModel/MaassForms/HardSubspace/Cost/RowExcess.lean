import Gln.GaussianModel.Foundations.CostComplexityMeasures.Ladders.Defs
import Gln.GaussianModel.Foundations.Cube.Volumes.MaximumOfRanks
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.MeanCostIncrements

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes Matrix
open Fintype (card)
open Real (log exp)
variable {A s α β α' β' κ : Type} [Ring A] [DecidableEq s] [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype κ] {O O' : Subring (Lam A s)} {c : MatFun (Lam A s)}

structure IsPreColengthFunction (O O' : Subring (Lam A s)) (c : MatFun (Lam A s)) : Prop extends Mono O O' c where
  shift_mem {e : ℝ} : 0 ≤ e → shift A s e ∈ O'
  one : c (1 : Matrix Unit Unit (Lam A s)) ≤ 1
  tri {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] (a : Matrix α β (Lam A s)) (x) (b : Matrix α' β' (Lam A s)) :
    c (fromBlocks a 0 0 b) ≤ c (fromBlocks a x 0 b)
  add {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] (a : Matrix α β (Lam A s)) (b : Matrix α' β' (Lam A s)) :
    c (fromBlocks a 0 0 b) ≤ c a + c b
  smul {α β : Type} [Fintype α] [Fintype β] (e) (m : Matrix α β (Lam A s)) : exp e * c (shift A s e • m) ≤ c m
  copies {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] (r : ℕ) (a : Matrix α β (Lam A s)) (z : Matrix α' β' (Lam A s)) : 0 < r →
    c (fromBlocks (blockDiagonal fun _ : Fin r => shift A s (log r) • a) 0 0 z) ≤ c (fromBlocks a 0 0 z)

def shifted (e : ℝ) : Cls (Lam A s) →+ Cls (Lam A s) where
  toFun := Quot.lift (fun a => cls (shift A s e • a.m)) fun _ _ ⟨e, f, h⟩ => cls_eq e f (by simp [h])
  map_zero' := congrArg cls (smul_zero _)
  map_add' a b := by
    induction a; induction b
    exact congrArg cls ((fromBlocks_smul ..).trans (by simp))

theorem shifted_cls (e : ℝ) (m : Matrix α β (Lam A s)) : shifted e (cls m) = cls (shift A s e • m) := rfl

theorem cls_copies [DecidableEq κ] (m : Matrix α β A) : cls (blockDiagonal fun _ : κ => m) = card κ • cls m := by simp [cls_sum]

theorem cls_one (α : Type) [Fintype α] [DecidableEq α] : cls (1 : Matrix α α A) = card α • cls (1 : Matrix Unit Unit A) := by
  rw [← cls_copies]; exact (cls_eq (.punitProd α) (.punitProd α) (by simp [blockDiagonal_apply, one_apply])).symm

namespace IsPreColengthFunction
variable (h : IsPreColengthFunction O O' c)

theorem rule_left (f : Matrix α' α (Lam A s)) (m : Matrix α β (Lam A s)) (k : ∀ i j, f i j ∈ O) : Rule h.lift (cls (f * m)) (cls m) := fun z => by
  classical
  induction z with | h z =>
  simpa [fromBlocks_multiply, ← cls_add] using h.left (fromBlocks f 0 0 (1 : Matrix z.ι z.ι (Lam A s))) (fromBlocks m 0 0 z.m) (by simp [k])

theorem rule_right (m : Matrix α β (Lam A s)) (f : Matrix β β' (Lam A s)) (k : ∀ i j, f i j ∈ O') : Rule h.lift (cls (m * f)) (cls m) := fun z => by
  classical
  induction z with | h z =>
  simpa [fromBlocks_multiply, ← cls_add] using h.right (fromBlocks m 0 0 z.m) (fromBlocks f 0 0 (1 : Matrix z.κ z.κ (Lam A s))) (by simp [k])

theorem gauge : Gauge h.lift where
  add a b := by induction a; induction b; exact h.add ..
  mono a z := by
    induction a with | h a => induction z with | h z =>
    rw [zero_add]; exact h.le (m' := fromBlocks a.m 0 0 z.m) .inr .inr fun _ _ => rfl

theorem inflate {r : ℕ} (p : 0 < r) (a) : Rule h.lift (r • shifted (log r) a) a := fun z => by
  induction a with | h a => induction z with | h z =>
  simpa only [← h.lift_cls, cls_add, cls_copies, shifted_cls, Fintype.card_fin] using h.copies r a.m z.m p

theorem deflate {r : ℕ} (p : 0 < r) (a) : Rule (mean h.lift) a (r • shifted (log r) a) := fun z => by
  have sh (a) : h.lift a ≤ r * h.lift (shifted (log r) a) := by
    induction a with | h a =>
    simpa [smul_smul, ← shift_add, shifted_cls, Real.exp_neg, Real.exp_log, p, inv_mul_le_iff₀] using h.smul (-log r) (shift A s (log r) • a.m)
  have : mean h.lift (a + z) ≤ r * mean h.lift (shifted (log r) (a + z)) :=
    le_of_tendsto_of_tendsto' (h.gauge.tendsto _) ((h.gauge.tendsto _).const_mul _) fun n => by rw [← map_nsmul, ← mul_div_assoc]; gcongr; exact sh _
  grw [this, ← h.gauge.mean.smul, map_add, nsmul_add, add_comm, h.gauge.rule (h.inflate p z) _, add_comm]

def cost (m : Cls (Lam A s)) : MatFun (Lam A s) := fun _ _ _ _ a => final h.lift m (cls (1 : Matrix Unit Unit (Lam A s))) (cls a)

theorem isWeight_matrixWeight (m) : IsComplexityMeasure O O' (h.cost m) := by
  have copies {r : ℕ} (p : 0 < r) (u a z) : final h.lift m u (r • shifted (log r) a + z) = final h.lift m u (a + z) :=
    le_antisymm (h.gauge.final_le fun _ => by simpa only [add_assoc] using h.gauge.rule (h.inflate p a) _)
      (h.gauge.final_le fun _ => by simpa only [add_assoc] using h.deflate p a _)
  have g := h.gauge
  refine ⟨fun _ => (g.final ..).nonneg _, g.final_one, fun _ _ k => g.final_le (g.rule (h.rule_left _ _ k)), fun _ _ k => g.final_le (g.rule (h.rule_right _ _ k)),
    fun a x b => g.final_le (g.rule fun z => ?_), fun a b => (g.final ..).add (cls a) (cls b), fun z p => (g.final_unit (b := cls z) p).ge, fun e a => ?_, fun r p a z => ?_⟩
  · induction z with | h z =>
    convert h.tri a (fromCols x (0 : Matrix _ z.κ _)) (fromBlocks b 0 0 z.m) using 1 <;> exact h.eq (.sumAssoc ..) (.sumAssoc ..) (by simp)
  · classical
    refine (eq_exp (φ := fun e => h.cost m (shift A s e • a)) (fun x y l => g.final_le (g.rule ?_)) (fun n e p => ?_) e).trans (by simp)
    · convert h.rule_right (shift A s x • a) (diagonal fun _ => shift A s (y - x)) fun i j => ?_ using 2
      · exact Matrix.ext fun _ _ => by rw [mul_diagonal, shift_comm]; simp [← mul_assoc, ← shift_add]
      · rw [diagonal_apply]; split_ifs; exacts [h.shift_mem (sub_nonneg.2 l), zero_mem _]
    · simpa [cost, (g.final ..).smul, shifted_cls, shift_add, mul_smul] using copies p _ (cls (shift A s e • a)) 0
  · simpa [cost, cls_add, cls_copies, shifted_cls] using copies p _ (cls a) (cls z)

theorem mean_le_matrixWeight (m : Matrix α β (Lam A s)) (k : ∀ i j, m i j ∈ O) : mean h.lift (cls m) ≤ h.cost (cls m) m := by
  classical
  exact h.gauge.le_final (n := card β) (by simpa [cls_one β] using h.rule_left m (1 : Matrix β β _) k) h.one

end IsPreColengthFunction

variable [DecidableEq α] [DecidableEq β] [DecidableEq κ] (h : IsComplexityMeasure O O' c)

theorem lift_nsmul {r : ℕ} (p : 0 < r) (a) : h.mono'.lift (r • a) = r * h.mono'.lift a := by
  induction a with | h a =>
  have := h.copies r p (shift A s (-log r) • a.m) (0 : Matrix Empty Empty _)
  simp only [← h.mono'.lift_cls, cls_add, cls_copies, show cls (0 : Matrix Empty Empty (Lam A s)) = 0 from rfl] at this
  simpa [smul_smul, ← shift_add, h.smul, Real.exp_log, p] using this

theorem lift_units (r : ℕ) {a} (p : 0 < h.mono'.lift a) : h.mono'.lift (r • cls (1 : Matrix Unit Unit (Lam A s)) + a) = r + h.mono'.lift a := by
  have one {a} (p : 0 < h.mono'.lift a) : h.mono'.lift (cls (1 : Matrix Unit Unit (Lam A s)) + a) = 1 + h.mono'.lift a := by
    induction a; exact ((h.add ..).trans (add_le_add h.one le_rfl)).antisymm (h.unit _ p)
  induction r with
  | zero => simp
  | succ r k => rw [succ_nsmul', add_assoc, one (by rw [k]; positivity), k]; push_cast; ring

include h in
theorem excess_mul (S : Matrix β α (Lam A s)) (X : Matrix α α' (Lam A s)) (k : ∀ i j, S i j ∈ O ∧ S i j ∈ O') (p : 0 < c (S * X)) :
    card α + c (S * X) ≤ card β + c (fromCols (1 : Matrix α α _) X) := by
  have p' := (p.trans_le (h.left S X fun _ _ => (k _ _).1)).trans_le (h.mono'.le (m' := fromCols (1 : Matrix α α _) X) id .inr fun _ _ => rfl)
  have a := lift_units h (card α) (a := cls (S * X)) p
  have b := lift_units h (card β) (a := cls (fromCols (1 : Matrix α α _) X)) p'
  rw [← cls_one] at a b
  refine a.ge.trans (le_trans ((h.tri 1 X (S * X)).trans ?_) b.le)
  refine le_trans ?_ <| (h.left (fromBlocks 0 (1 : Matrix α α _) (1 : Matrix β β _) S) _ (by simp [k])).trans <|
    h.right (fromBlocks (1 : Matrix β β _) 0 0 (fromCols 1 X)) (open Classical in fromBlocks (-S) 0 (fromRows 1 0) (fromRows (0 : Matrix α α' _) 1)) (by simp [k])
  simp [fromBlocks_multiply, fromCols_mul_fromRows]

variable (ψ : Matrix κ κ ℤ →+* Lam A s)

def ofIntArray (Z : Arr α κ β κ ℤ) : Matrix β α (Lam A s) := .of fun b a => ψ (.of fun i j => Z (b, i) (a, j))

omit [Fintype β] [Fintype α'] [DecidableEq α] [DecidableEq β] in
theorem ofIntArray_mul (Z : Arr α κ β κ ℤ) (Y : Arr α' κ α κ ℤ) : ofIntArray ψ Z * ofIntArray ψ Y = ofIntArray ψ (Z * Y) := Matrix.ext fun _ _ => by
  simp only [ofIntArray, mul_apply, of_apply, ← map_mul, ← map_sum]
  congr 1; ext; simp [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]

include h in
theorem excess_le [Nonempty α] [Nonempty κ] (k : ∀ g, ψ g ∈ O) (Z : Arr α κ β κ ℤ) (p : 0 < c (ofIntArray ψ Z)) :
    card κ * (c (ofIntArray ψ Z) - card β) ≤ card α * (c (fromCols (1 : Matrix κ κ _) (ofIntArray ψ (swapArray κ))) - card κ) := by
  let σ (α : Type) [DecidableEq α] : Arr (κ × α) κ (κ × α) κ ℤ := .of fun i j => if i = ((j.2, j.1.2), j.1.1) then 1 else 0
  let σ' : Arr (κ × β) κ (β × κ) κ ℤ := .of fun i j => if j = ((i.2, i.1.1), i.1.2) then 1 else 0
  let S : Arr (κ × α) κ (κ × β) κ ℤ := .of fun i j => if i.2 = j.2 then Z i.1.swap j.1.swap else 0
  have a : card κ * c (ofIntArray ψ Z) ≤ c (ofIntArray ψ S * ofIntArray ψ (σ α)) := by
    refine (lift_nsmul h Fintype.card_pos (cls (ofIntArray ψ Z))).ge.trans (le_trans ?_ (h.left (ofIntArray ψ σ') _ fun _ _ => k _))
    rw [← cls_copies, ofIntArray_mul, ofIntArray_mul]
    refine h.mono'.le id .swap fun i j => ?_
    by_cases e : i.2 = j.2 <;> simp [ofIntArray, blockDiagonal_apply, mul_apply, σ, σ', S, e]
    · congr 1; ext u; simp only [of_apply]; rw [Fintype.sum_eq_single ((u, i.1), j.2)] <;> simp +contextual
    · exact ψ.map_zero.symm.trans (congrArg ψ (Matrix.ext fun _ _ => (Finset.sum_eq_zero (by grind)).symm))
  have b : c (fromCols (1 : Matrix (κ × α) (κ × α) _) (ofIntArray ψ (σ α))) = card α * c (fromCols (1 : Matrix κ κ _) (ofIntArray ψ (swapArray κ))) := by
    refine .trans ?_ (lift_nsmul h Fintype.card_pos (cls _))
    rw [← cls_copies]
    refine h.mono'.eq (.refl _) (Equiv.sumProdDistrib ..).symm ?_
    rintro i (j | j) <;> by_cases e : i.2 = j.2 <;> simp [ofIntArray, blockDiagonal_apply, one_apply, Prod.ext_iff, σ, swapArray, e]
    exact ψ.map_zero
  have := excess_mul h (ofIntArray ψ S) (ofIntArray ψ (σ α)) (fun i j => ?_) (lt_of_lt_of_le (by positivity) a)
  · simp only [b, Fintype.card_prod, Nat.cast_mul] at this; linarith
  · rw [show ofIntArray ψ S i j = (Z i.swap j.swap : ℤ) from .trans (congrArg ψ (by ext; simp [S, Matrix.intCast_apply])) (map_intCast ψ _)]; simp

end Maass.HardSubspace₂.MatrixWeightRulesCost
