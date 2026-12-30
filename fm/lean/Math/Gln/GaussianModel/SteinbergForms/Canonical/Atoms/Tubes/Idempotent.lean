import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.DiagonalCongruence
import Gln.GaussianModel.SteinbergForms.Leaf.Period.Tube
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Filter Topology Matrix
open scoped NNReal

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem det_one_sub (a p : Fin n → R) : (1 - vecMulVec a p).det = 1 - a ⬝ᵥ p := by
  simpa [← vecMulVec_eq, sub_eq_add_neg, dotProduct_comm] using det_one_add_replicateCol_mul_replicateRow (ι := Unit) (-a) p

open Polynomial in
theorem adjugate_one_sub [IsDomain R] (a p : Fin n → R) : (1 - vecMulVec a p).adjugate = vecMulVec a p + (1 - a ⬝ᵥ p) • 1 := by
  have (a p : Fin n → R[X]) (h : 1 - a ⬝ᵥ p ≠ 0) : (1 - vecMulVec a p).adjugate = vecMulVec a p + (1 - a ⬝ᵥ p) • 1 := by
    have e : (1 - vecMulVec a p) * (vecMulVec a p + (1 - a ⬝ᵥ p) • 1) = (1 - a ⬝ᵥ p) • 1 := by
      simp only [sub_mul, mul_add, vecMulVec_mul_vecMulVec, vecMulVec_smul, one_mul, Matrix.mul_smul, mul_one, dotProduct_comm p]; module
    replace e := congr((1 - vecMulVec a p).adjugate * $e)
    rw [← mul_assoc, adjugate_mul, det_one_sub, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one] at e
    exact Matrix.ext fun i j => mul_left_cancel₀ h congr($e i j).symm
  have := congrArg (evalRingHom (1 : R)).mapMatrix (this (fun i => X * C (a i)) (C <| p ·) fun e => by simpa [dotProduct, eval_finsetSum] using congrArg (eval 0) e)
  rw [RingHom.map_adjugate] at this
  convert this using 1 <;> [congr 1; skip] <;> ext i j <;> by_cases e : i = j <;> simp [e, vecMulVec_apply, dotProduct, eval_finsetSum]

end

variable [SteinbergRankThree.Datum] {m : ℕ} {α : Type} {l : Filter α} {u : α → ℂ_[ℓ]} {y z : α → Pt (m + 1)} {b : α → Roots ℂ_[ℓ]} {t : ℝ}

def idem (u : ℂ_[ℓ]) (z : Pt (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ_[ℓ] := .of fun j k => u⁻¹ * toC (z.log j k)

theorem exists_idem (u) (z : Pt (m + 1)) : ∃ a, idem u z = vecMulVec a (toC <| z.period ·) :=
  let ⟨_, _, a, e⟩ := z.period_spec; ⟨fun j => u⁻¹ * toC (a j), by ext; simp [idem, e, vecMulVec_apply, mul_assoc]⟩

theorem idem_minor (u) (z : Pt (m + 1)) (j k) : idem u z j k * idem u z 0 0 = idem u z j 0 * idem u z 0 k := by
  obtain ⟨a, e⟩ := exists_idem u z
  simp only [e, vecMulVec_apply]; ring

def IsNearStandardTorsion (z : Pt (m + 1)) : Prop := ∀ j k, (gap z j k).height ≤ pw 3

variable (m) in
def scale (u : ℂ_[ℓ]) (k : Fin 2) : Curve := if k = 0 then teich (flat u⁻¹) else (-teich (flat u⁻¹)) ^ m

theorem leg_scale (b : Roots ℂ_[ℓ]) (u k) : b.leg (scale m u k) = ‖u‖₊⁻¹ ^ if k = 0 then 1 else m := by unfold scale; split <;> simp

def scaled (u : ℂ_[ℓ]) (k : Fin 2) (z : Pt (m + 1)) (i j : Fin (m + 1)) : Curve := scale m u k * z.column k i j

def cross (u : ℂ_[ℓ]) (k : Fin 2) (y z : Pt (m + 1)) (i j : Fin (m + 1)) : Curve := scaled u k z i j * scaled u k y 0 0 - scaled u k y i j * scaled u k z 0 0

variable (l u z) in
structure Bound : Prop where
  snug : ∀ᶠ i in l, IsNearStandardTorsion (z i)
  near : ∀ᶠ i in l, ((z i).base - unity).height ≤ pw 4
  le (j k) : Wee l 0 fun i => idem (u i) (z i) j k
  base_le : Wee l 0 fun i => (u i)⁻¹ * log (z i).base

variable (l u z) in
structure LogBaseAsymptotic : Prop extends Bound l u z where
  base : Wee l 1 fun i => (u i)⁻¹ * log (z i).base - 1

variable (l u z) in
structure Central : Prop extends LogBaseAsymptotic l u z where
  unit : Tendsto (fun i => ‖idem (u i) (z i) 0 0‖₊) l (𝓝 1)

namespace Bound
variable (h : Bound l u z)
include h

theorem side (k) : ∀ᶠ i in l, ((z i).side k - unity).height ≤ pw 4 := by unfold Shtuka.side; split; exacts [by simp, h.near]

theorem agree (near : ∀ᶠ i in l, (b i - unity).height ≤ pw 4) (o : Wee l 0 fun i => (u i)⁻¹ * log (b i)) (j k) :
    Agree l b (fun i => teich (flat (u i)⁻¹) * (z i).mat j k) fun i => idem (u i) (z i) j k - if j = k then (u i)⁻¹ * log (b i) else 0 := by
  have small := h.snug.mono fun i h => height_up.trans_le (h j k)
  obtain rfl | e := eq_or_ne j k
  · refine (Agree.of_fn (c := u⁻¹) near ((small.and near).mono fun _ h => height_sub_le h.1 (h.2.trans (negPower_anti (by norm_num))))
      (((h.le j j).sub o).congr (by simp [idem, mul_sub])) o).move (.of_le (.of_forall fun i => ?_)) (.of_le (by simp [idem, mul_sub]))
    simp [← mul_sub, gap, Shtuka.mat_apply, fn_unity, leg_self]
  exact (Agree.of_fn (c := u⁻¹) near small ((h.le j k).congr (by simp [idem])) o).congr (by simp [gap, e, Shtuka.mat_apply]) (by simp [e, idem])

theorem first (j k) : Agree l (y · |>.side 0) (fun i => scaled (u i) 0 (z i) j k) fun i => idem (u i) (z i) j k := by
  simpa [Shtuka.side, scaled, scale, Shtuka.column] using h.agree (b := fun _ => unity) (by simp) (.of_le (by simp)) j k

theorem second (k : Bound l u y) {U : α → ℂ_[ℓ]} (e : Wee l 1 fun i => (u i)⁻¹ * log (y i).base - U i) :
    Agree l (y · |>.base) (fun i => (-teich (flat (u i)⁻¹)) ^ (m + 1) * (z i).mat.det) (fun i => (U i • 1 - idem (u i) (z i)).det) ∧
      ∀ j k, Agree l (y · |>.side 1) (fun i => scaled (u i) 1 (z i) k j) fun i => (U i • 1 - idem (u i) (z i)).adjugate j k := by
  have := Agree.matrix k.near (F := fun i => (-teich (flat (u i)⁻¹)) • (z i).mat) (A := fun i => U i • 1 - idem (u i) (z i)) fun p q =>
    ((Agree.of_gauss (a := fun _ => 0) k.near .zero).sub (h.agree k.near k.base_le p q)).move (.of_le (by simp))
      (e.le (.of_forall fun i => by by_cases e : p = q <;> simp [e, -NormedField.valuation_apply, Valuation.map_sub_swap _ (U i)]))
  simpa [-neg_smul, det_smul, adjugate_smul, Shtuka.side, scaled, scale, Shtuka.column] using this

theorem faint (k p q) : Faint l (z · |>.side k |>.leg) 0 fun i => scaled (u i) k (z i) p q := by
  fin_cases k; exacts [(h.first p q).left, ((h.second h (U := fun i => (u i)⁻¹ * log (z i).base) (.of_le (by simp))).2 q p).left]

theorem factor_le (k) (o : t < 0) : ∀ᶠ i in l, ((z i).side k).leg (scale m (u i) k) * (z i).factor k 0 ≤ pw t :=
  (eventually_all.2 (h.faint k 0 · t o)).mono fun _ h => by simpa [Shtuka.factor, NNReal.mul_finset_sup, scaled] using h

theorem dual [l.NeBot] (o : ∀ᶠ i in l, log (z i).base ≠ 0) : (∀ j k, Wee l 1 fun i => toC ((z i).incidence 0) * idem (u i) (z i) j k -
    (u i)⁻¹ * log (z i).base * (toC ((z i).dual j) * toC ((z i).period k))) := by
  obtain ⟨Q, H⟩ := (o.mono fun _ => Shtuka.dual_spec).choice
  have one := h.near.mono fun _ => size_of_le
  have A (k) : Agree l (z · |>.base) (Q · k) fun i => toC ((z i).dual k) := ⟨h.near, fun i => teich ((z i).base.lead (Q i k)),
    .of_le (H.mono fun _ h => by simpa using h.1.le k), .of_le (by
      filter_upwards [H, one] with i H one using (leg_sub_lead _ H.1.ne).trans (one ▸ mul_le_of_le_one_right' (H.1.le k))),
    .of_le (by filter_upwards [H, one] with i H one; simpa [blur, one, sharp] using H.2 k)⟩
  refine fun j k => ((Faint.of_le (f := fun i => toC ((z i).period k)) (by simp [Shtuka.nnnorm_period_le])).times
    ((Agree.sum h.near fun k => (h.agree h.near h.base_le j k).mul (A k)).faint.1 (.of_le (H.mono fun i h => ?_)))).congr fun i => ?_
  · simp [mul_assoc, ← Finset.mul_sum, h.1.kills]
  obtain ⟨a, e⟩ := exists_idem (u i) (z i)
  simp [e, vecMulVec_apply, sub_mul, Shtuka.incidence, mul_assoc, ← Finset.mul_sum]; ring

end Bound

namespace LogBaseAsymptotic
variable (h : LogBaseAsymptotic l u z)
include h

theorem off : ∀ᶠ i in l, log (z i).base ≠ 0 := (h.base 2⁻¹ (by norm_num)).mono fun _ k e => (powNeg_lt_one_iff.2 (show (0 : ℝ) < 2⁻¹ by simp)).not_ge (by simpa [e] using k)

theorem trace : Wee l 1 fun i => 1 - (idem (u i) (z i)).trace :=
  ((h.second h.1 h.base).1.faint.1 (.of_le (by simp [Shtuka.det_eq, leg_self]))).congr fun i => by
    obtain ⟨a, e⟩ := exists_idem (u i) (z i)
    simp only [e, one_smul, det_one_sub, trace_vecMulVec]

theorem column (g : LogBaseAsymptotic l u y) (k p q) :
    Agree l (y · |>.side k) (fun i => scaled (u i) k (z i) p q) fun i => if k = 0 then idem (u i) (z i) p q else idem (u i) (z i) q p := by
  fin_cases k; · exact h.first p q
  refine ((h.second g.1 g.base).2 q p).move (.of_le (by simp)) (h.trace.le (.of_forall fun i => ?_))
  obtain ⟨a, e⟩ := exists_idem (u i) (z i)
  by_cases o : q = p <;> simp [e, o, adjugate_one_sub, -NormedField.valuation_apply, Valuation.map_sub_swap _ (1 : ℂ_[ℓ])]

end LogBaseAsymptotic

def Like (l : Filter α) (u : α → ℂ_[ℓ]) (t : ℝ) (y z : α → Pt (m + 1)) : Prop := ∀ j k, Wee l t fun i => idem (u i) (z i) j k - idem (u i) (y i) j k

namespace Central
variable (h : Central l u y)
include h

theorem corner (g : LogBaseAsymptotic l u z) (k) : Tendsto (fun i => ((z i).side k).leg (scaled (u i) k (y i) 0 0)) l (𝓝 1) := (h.column g k 0 0).unit.2 (by simpa using h.unit)

theorem factor (k) : Tendsto (fun i => ((y i).side k).leg (scale m (u i) k) * (y i).factor k 0) l (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a o => ((h.corner h.1 k).eventually_const_lt o).mono fun i o => o.trans_le ?_, fun a o => ?_⟩
  · rw [scaled, map_mul]; exact mul_le_mul' le_rfl (Finset.le_sup (f := fun j => ((y i).side k).leg ((y i).column k 0 j)) (Finset.mem_univ _))
  obtain ⟨q, p, o⟩ := Potential.exists_btwn o
  exact (h.factor_le k (t := q) (not_le.1 (mt negPower_le_one.2 p.not_ge))).mono fun _ k => k.trans_lt o

theorem wall (k) {f : Fin (m + 1) → ℚ_[ℓ]} (o : ‖f‖ ≤ 1) : Tendsto (y · |>.wall k f) l (𝓝 1) ↔
    Tendsto (fun i => ‖∑ j, algebraMap _ _ (f j) * if k = 0 then idem (u i) (y i) 0 j else idem (u i) (y i) j 0‖₊) l (𝓝 1) := by
  rw [← (Agree.sum (h.side k) fun j => (Agree.of_gauss (f := fun _ => algebraMap _ _ (f j)) (a := fun _ => algebraMap _ _ (f j)) (h.side k)
    (.of_le (.of_forall fun _ => by simpa [gauss_algebraMap] using! (norm_le_pi_norm f j).trans o))).mul (h.column h.1 k 0 j)).unit,
    ← tendsto_mul_iff_of_ne_zero (h.factor k) one_ne_zero, mul_one]
  refine tendsto_congr' (h.off.mono fun i o => ?_)
  simp only [scaled, mul_left_comm _ (scale ..), ← Finset.mul_sum, map_mul]
  rw [mul_left_comm, Shtuka.wall_eq o, ← Shtuka.leg_column o]; rfl

theorem coord (k) : Tendsto (y · |>.wall k (Pi.single 0 1)) l (𝓝 1) :=
  (h.wall k (by simp [Pi.norm_single])).2 (by simpa [Fin.sum_univ_succ] using h.unit)

theorem of_like (snug : ∀ᶠ i in l, IsNearStandardTorsion (z i)) (near : ∀ᶠ i in l, ((z i).base - unity).height ≤ pw 4) (base : Wee l 1 fun i => (u i)⁻¹ * log (z i).base - 1)
    (k : Like l u t y z) (p : 0 < t) : Central l u z :=
  ⟨⟨⟨snug, near, fun i j => (((k i j).mono p.le).add (h.le i j)).congr, (base.mono.add .one).congr⟩, base⟩, ((k 0 0).unit p).2 h.unit⟩

variable (g : Central l u z)
include g

theorem wall_like (e : Like l u t y z) (p : 0 < t) {k f} (o : ‖f‖ ≤ 1) (w : Tendsto (y · |>.wall k f) l (𝓝 1)) : Tendsto (z · |>.wall k f) l (𝓝 1) := by
  refine (g.wall k o).2 ((Faint.unit (v := fun _ => NormedField.valuation) ?_ p).2 ((h.wall k o).1 w))
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact .sum fun j => .times (.of_le (.of_forall fun _ => by simpa using! (norm_le_pi_norm f j).trans o)) (by split <;> exact e _ _)

theorem cross_iff (o : t ≤ 1) (k p q) : (Faint l (z · |>.side k |>.leg) t fun i => cross (u i) k (y i) (z i) p q) ↔ Wee l t fun i =>
    (if k = 0 then idem (u i) (z i) p q else idem (u i) (z i) q p) * idem (u i) (y i) 0 0 - (if k = 0 then idem (u i) (y i) p q else idem (u i) (y i) q p) * idem (u i) (z i) 0 0 := by
  simpa only [ite_self] using! (((g.column g.1 k p q).mul (h.column g.1 k 0 0)).sub ((h.column g.1 k p q).mul (g.column g.1 k 0 0))).faint o

theorem cross_like (e : Like l u t y z) (o : t ≤ 1) (k p q) : Faint l (z · |>.side k |>.leg) t fun i => cross (u i) k (y i) (z i) p q := by
  have this (p q) := ((h.le 0 0).times (e p q)).sub ((h.le p q).times (e 0 0))
  rw [h.cross_iff g o]; split; exacts [(this p q).congr, (this q p).congr]

theorem like (o : t ≤ 1) (e : (∀ k (j : Fin m), Faint l (z · |>.side k |>.leg) t fun i => cross (u i) k (y i) (z i) 0 j.succ) ∨
    ∀ k (j : Fin m), Faint l (z · |>.side k |>.leg) t fun i => cross (u i) k (y i) (z i) j.succ 0) : Like l u t y z := by
  let P (p q) := Wee l t fun i => idem (u i) (z i) p q * idem (u i) (y i) 0 0 - idem (u i) (y i) p q * idem (u i) (z i) 0 0
  simp only [h.cross_iff g o] at e
  have zero : P 0 0 := Faint.zero.congr
  replace e : ∀ j, P 0 j ∧ P j 0 := Fin.cases ⟨zero, zero⟩ fun j => e.elim (fun e => ⟨e 0 j, e 1 j⟩) fun e => ⟨e 1 j, e 0 j⟩
  have all (p q) : P p q := .cancel h.unit <| .cancel g.unit <| ((((g.le 0 q).times (h.le 0 0)).times (e p).2).add (((h.le p 0).times (g.le 0 0)).times (e q).1)).congr fun i => by
    linear_combination idem (u i) (y i) 0 0 ^ 2 * idem_minor (u i) (z i) p q - idem (u i) (z i) 0 0 ^ 2 * idem_minor (u i) (y i) p q
  have corner : Wee l t fun i => idem (u i) (y i) 0 0 - idem (u i) (z i) 0 0 :=
    (((Faint.sum fun j => all j j).add ((h.le 0 0).times (g.trace.mono o))).sub ((g.le 0 0).times (h.trace.mono o))).congr fun i => by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Matrix.trace, diag_apply]; ring
  exact fun p q => .cancel h.unit ((all p q).sub ((h.le p q).times corner)).congr

end Central
end SteinbergForms.Canonical.Graph
