import Gln.Reciprocity.FontaineMazur.Traces.Readings.Sample
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.MovingFamily

noncomputable section

open Finset Function PadicInt
open scoped Matrix

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) (n : ℕ)

private theorem cancel_pow {a b : ℤ_[R.ℓ]} (h : (R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ * a = R.ℓ ^ R.order.κ * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 R.prime.1.ne_zero)) h

theorem order_coord_basis (i j : R.Index) : R.order.coord (R.order.basis j) i = if i = j then 1 else 0 :=
  R.cancel_pow (by rw [pow_mul_coord, R.order.sum_dual]; simp)

theorem order_coord_mul (g h : R.Γ) (i : R.Index) :
    R.order.coord (g * h) i = ∑ k, R.order.coord (g * R.order.basis k) i * R.order.coord h k := by
  refine R.cancel_pow ?_
  simp only [mul_sum, ← mul_assoc, pow_mul_coord, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [R.tr_mul_comm _ h, R.order.tr_mul h, mul_sum]
  exact sum_congr rfl fun k _ => by rw [R.tr_mul_comm (R.order.basis k)]; ring

def sampleLattice : R.Γ →* Matrix (R.Copy × R.Index) (R.Copy × R.Index) ℤ_[R.ℓ] where
  toFun g := .of fun i j => if i.1 = R.copy g * j.1 then R.order.coord (g * R.order.basis j.2) i.2 else 0
  map_one' := Matrix.ext fun i j => by simp [order_coord_basis, Matrix.one_apply, Prod.ext_iff, ite_and]
  map_mul' g h := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (R.copy h * j.1) fun c ne => by simp [ne]]
    simp [mul_assoc, R.order_coord_mul g (h * _)]

theorem sampleLattice_apply (g : R.Γ) (i j) : R.sampleLattice g i j =
    if i.1 = R.copy g * j.1 then R.order.coord (g * R.order.basis j.2) i.2 else 0 := rfl

theorem isEntry_order_coord (b : R.Γ) (i : R.Index) : DeRham.Integral.IsEntry R fun g => R.order.coord (g * b) i := by
  refine ⟨R.order.κ, ∑ k, R.order.dual i k • R.ρ (b * R.order.basis k), fun g => ?_⟩
  rw [pow_mul_coord, sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, R.tr_mul_comm]
  simp [tr, mul_assoc]

theorem ker_le_ker_sampleLattice : R.ρ.ker ≤ R.sampleLattice.ker := fun g (hg : R.ρ g = 1) => by
  rw [MonoidHom.mem_ker, ← R.sampleLattice.map_one]
  refine Matrix.ext fun i j => ?_
  have same : R.copy g = R.copy 1 := R.copy_eq_copy_iff_matrixMod.2 (by simp [matrixMod, hg])
  rw [sampleLattice_apply, sampleLattice_apply, same]
  exact if_congr .rfl (R.cancel_pow (by simp [pow_mul_coord, tr, hg])) rfl

def spanning (i : R.Copy × R.Index) : R.Sample n := R.vec n i.1 (R.order.basis i.2)

theorem vec_eq_sum_spanning (c : R.Copy) (g : R.Γ) :
    R.vec n c g = ∑ i, toZModPow n (R.order.coord g i) • R.spanning n (c, i) :=
  Sample.ext fun c' g' => by simp [spanning, R.trMod_mul n g]

theorem exists_sum_spanning (v : R.Sample n) :
    ∃ a : R.Copy × R.Index → ZMod (R.ℓ ^ n), ∑ i, a i • R.spanning n i = v := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  induction v using Sample.induction with
  | add _ _ h h' => exact add_mem h h'
  | smul a _ h => exact Submodule.smul_mem _ a h
  | vec c g =>
    rw [vec_eq_sum_spanning]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, i), rfl⟩)

theorem mem_seeds {T : ℝ} (hT : (R.ℓ : ℝ) ^ n ≤ T) (v : R.Sample n) : v ∈ DeRham.Integral.seeds (R.spanning n) T := by
  obtain ⟨a, rfl⟩ := R.exists_sum_spanning n v
  refine ⟨fun i => (a i).val, fun i => le_trans ?_ hT, sum_congr rfl fun i _ => ?_⟩
  · rw [Int.cast_natCast, Nat.abs_cast]
    exact mod_cast (a i).val_le
  · rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (R.ℓ ^ n)), ZMod.natCast_zmod_val]

def toSample : (R.Copy × R.Index → ℤ_[R.ℓ]) →+ R.Sample n :=
  .mk' (fun a => ∑ i, toZModPow n (a i) • R.spanning n i) fun a b => by simp [add_smul, sum_add_distrib]

theorem toSample_apply (a) : R.toSample n a = ∑ i, toZModPow n (a i) • R.spanning n i := rfl

theorem toSample_surjective : Surjective (R.toSample n) := fun v => by
  obtain ⟨a, rfl⟩ := R.exists_sum_spanning n v
  exact ⟨fun i => (a i).val, by simp only [toSample_apply, map_natCast, ZMod.natCast_zmod_val]⟩

theorem pow_nsmul_sample (v : R.Sample n) : R.ℓ ^ n • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (R.ℓ ^ n)), ZMod.natCast_self, zero_smul]

theorem left_toSample (g : R.Γ) (a) : R.left n g (R.toSample n a) = R.toSample n (R.sampleLattice g *ᵥ a) := by
  simp only [left_apply, toSample_apply, map_sum, map_smul, Matrix.mulVec, dotProduct, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (R.copy g * j.1) fun c ne => by simp [sampleLattice_apply, ne],
    spanning, translate_vec, vec_eq_sum_spanning]
  simp [sampleLattice_apply, smul_sum, smul_smul, mul_comm]

end FontaineMazurTheory.Traces.Rep
