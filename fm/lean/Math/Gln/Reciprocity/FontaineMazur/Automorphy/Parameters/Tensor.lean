import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Blocks

noncomputable section

open MeasureTheory FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc

namespace FontaineMazurTheory.Automorphy.Parameters

variable {p : Nat.Primes} {j : ℕ} {g : (chosen p).group} {P Q R : Parameter chosen} {φ ψ χ : TotallyRealAndCMFunctoriality.Fam rationals}

private def blockSum (P : Parameter chosen) (j : ℕ) (g : (chosen p).group) (c : ℕ → ℂ) : ℂ :=
  ((P.finite p).map fun b => (b.rep g).trace * (((p : ℕ) : ℂ) ^ (-b.shift)) ^ j * c b.power).sum

private def entrySum (φ : Multiset (WeilDeligneTheory.IrrF (pointAt p) × ℝ)) (j : ℕ) (g : (chosen p).group) (c : ℕ → ℂ) : ℂ :=
  (φ.map fun a => a.1.1.1 g.val * (((p : ℕ) : ℂ) ^ (-(a.2 : ℂ))) ^ j * c a.1.2).sum

private theorem blockSum_eq (h : Writes P φ) (deg : HasDegree j g) : blockSum P j g = entrySum (φ.fin (placeAt p)) j g :=
  funext fun c => congrArg Multiset.sum <| h.map_eq fun b a k => by
    simpa only [add_zero, k.power] using congrArg (· * c a.1.2) (k.mul_pow_eq deg 0)

private theorem blockSum_tensor (c : ℕ → ℂ) : blockSum (P.tensor Q) j g c =
    blockSum P j g fun n => blockSum Q j g fun m => ((Multiset.range (min n m + 1)).map fun i => c (n + m - 2 * i)).sum := by
  simp only [blockSum, Parameter.tensor, Block.tensor, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => congrArg _ (Multiset.map_congr rfl fun b _ => congrArg _ (Multiset.map_congr rfl fun i _ => ?_)))
  change (Matrix.kroneckerMap (· * ·) (a.rep g) (b.rep g)).trace * (((p : ℕ) : ℂ) ^ (-(a.shift + b.shift))) ^ j * c (a.power + b.power - 2 * i) = _
  rw [Matrix.trace_kronecker, neg_add, Complex.cpow_add _ _ (Block.cast_ne_zero p)]; ring

private theorem entrySum_tensor (φ ψ : Multiset (WeilDeligneTheory.IrrF (pointAt p) × ℝ)) (c : ℕ → ℂ) : entrySum (tenP (l := WeilDeligneTheory.locOf (pointAt p)) φ ψ) j g c =
    entrySum φ j g fun n => entrySum ψ j g fun m => ((Multiset.range (min n m + 1)).map fun i => c (n + m - 2 * i)).sum := by
  change entrySum (φ.bind fun a => ψ.bind fun b => ((WeilDeligneTheory.boundedConstituents (pointAt p).k (pointAt p).P (a.1.1.1 * b.1.1.1)).bind fun θ =>
    (Multiset.range (min a.1.2 b.1.2 + 1)).map fun i => (θ, a.1.2 + b.1.2 - 2 * i)).map fun e => (e, a.2 + b.2)) j g c = _
  simp only [entrySum, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
  have := congrFun (a.1.1.isB.choose_spec.2.mul b.1.1.isB.choose_spec.2).sum_boundedConstituents g.val
  simp only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def, Pi.mul_apply] at this
  simp only [Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, this]
  rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ (Block.cast_ne_zero p)]; ring

private theorem sum_traceOn (P : Parameter chosen) (k : ℕ → ℕ) : ((P.finite p).map fun b => b.traceOn (k b.power) j g).sum =
    blockSum P j g fun n => ∑ m ∈ .range (min (k n) (n + 1)), (((p : ℕ) : ℂ) ^ (m - n / 2 : ℂ)) ^ j := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ?_)
  simp only [Block.traceOn, Block.scale, sub_eq_neg_add _ b.shift, Complex.cpow_add _ _ (Block.cast_ne_zero p), mul_pow, Finset.mul_sum, mul_assoc]

theorem powerSum_eq_integral (P : Parameter chosen) (pos : 0 < j) : P.powerSum p j = ∫ g, P.traceOn p 1 j g ∂(chosen p).measure j := by
  classical
  simp only [Parameter.powerSum, Parameter.roots, Parameter.traceOn, Multiset.map_bind, Multiset.sum_bind, Block.powerSum_eq _ pos]
  simp only [Finset.sum_multiset_map_count, nsmul_eq_mul, Block.traceOn]
  rw [integral_finsetSum _ fun (b : Block (chosen p)) _ => ((b.integrable Matrix.trace j).mul_const _).const_mul _]
  exact Finset.sum_congr rfl fun b _ => by rw [integral_const_mul, integral_mul_const]; simp [mul_comm]

private theorem gamma_realBlock_tensor (a b : SymmetricPowerDeduction.RI × ℝ) :
    ((a.1.realWeilTensorDecomposition b.1).bind fun c => (realBlock (c, a.2 + b.2)).1.gamma.map (· + (realBlock (c, a.2 + b.2)).2)) =
      ((realBlock a).1.tensor (realBlock b).1).bind fun c => c.gamma.map (· + ((realBlock a).2 + (realBlock b).2)) := by
  have induced (k : ℕ) (t x : ℝ) : ((SymmetricPowerDeduction.RI.D k t).bind fun c => (realBlock (c, x)).1.gamma.map (· + (realBlock (c, x)).2)) =
      (RealType.induced k).gamma.map (· + (x + t * Complex.I)) := by
    rcases k.eq_zero_or_pos with rfl | pos <;> simp [SymmetricPowerDeduction.RI.D, realBlock, RealType.gamma, *]
  have dist (k l : ℕ) : ((k : ℤ) - l).natAbs = k.dist l := by unfold Nat.dist; omega
  have add (x y t u : ℝ) : (x + t * Complex.I + (y + u * Complex.I)) = (x + y : ℝ) + (t + u : ℝ) * Complex.I := by push_cast; ring
  rcases a with ⟨⟨k, t⟩ | ⟨k, t⟩, x⟩ <;> rcases b with ⟨⟨l, u⟩ | ⟨l, u⟩, y⟩ <;>
    simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.add_bind, induced, dist, Multiset.singleton_bind] <;>
    simp only [realBlock, RealType.tensor, add, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]

theorem Writes.tensor (hP : Writes P φ) (hQ : Writes Q ψ) (hR : Writes R χ) (fin : ∀ v, χ.fin v = tenP (φ.fin v) (ψ.fin v))
    (re : χ.re realPlace = tenP (l := WeilDeligneTheory.locR) (φ.re realPlace) (ψ.re realPlace)) :
    R.completed = (P.tensor Q).completed ∧ ∀ p j g, HasDegree j g → R.trace p j g = P.trace p j g * Q.trace p j g := by
  have traces {p j} {g : (chosen p).group} (deg : HasDegree j g) (k : ℕ → ℕ) :
      ((R.finite p).map fun b => b.traceOn (k b.power) j g).sum = (((P.tensor Q).finite p).map fun b => b.traceOn (k b.power) j g).sum := by
    rw [sum_traceOn, sum_traceOn, blockSum_tensor, blockSum_eq hP deg, blockSum_eq hQ deg, blockSum_eq hR deg, fin]
    exact entrySum_tensor ..
  have gamma : R.gamma = (P.tensor Q).gamma := by
    change _ = (φ.re realPlace).bind fun a => (ψ.re realPlace).bind fun b => (a.1.realWeilTensorDecomposition b.1).map fun c => (c, a.2 + b.2) at re
    simp only [Parameter.gamma, Parameter.tensor, hP.real, hQ.real, hR.real, re, Multiset.bind_map, Multiset.bind_assoc, gamma_realBlock_tensor]
  refine ⟨funext fun s => ?_, fun p j g deg => (traces deg (· + 1)).trans (Parameter.trace_tensor ..)⟩
  rw [Parameter.Factors.completed_eq, Parameter.Factors.completed_eq, gamma]
  exact congrArg _ (tprod_congr fun p => congrArg _ (prod_one_sub_eq (fun j pos => (powerSum_eq_integral R pos).trans
    ((PrimeAbove.integral_congr fun g deg => traces deg fun _ => 1).trans (powerSum_eq_integral _ pos).symm)) _))

end FontaineMazurTheory.Automorphy.Parameters
