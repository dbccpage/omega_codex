import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Module

noncomputable section
namespace SteinbergRankThree.Special
open Polynomial Filter Topology Matrix
open scoped MatrixGroups

local notation "M₃" K:max => Matrix (Fin 3) (Fin 3) K

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {p : ℕ} [Fact p.Prime]

theorem exists_sum_eq {f : K[X]} {m a : A} (o : f.Monic) (d : f.natDegree = 3) (z : aeval m f = 0) (h : a ∈ Algebra.adjoin K {m}) :
    ∃ v : Fin 3 → K, ∑ i, v i • m ^ i.1 = a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨q, rfl⟩ := h
  refine ⟨fun i => (q %ₘ f).coeff i, .trans ?_ (aeval_modByMonic_eq_self_of_root z)⟩
  rw [aeval_eq_sum_range' (n := 3) (d ▸ natDegree_modByMonic_lt _ o (by rintro rfl; simp at d)), Finset.sum_range]

variable (p) in
theorem exists_residual : ∃ n : M₃ (ZMod p), ∀ v : Fin 3 → ZMod p, (∑ i, v i • n ^ i.1).det = 0 → v = 0 := by
  obtain ⟨x, d, b, e⟩ := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p 3)
  obtain rfl : 3 = d := by simpa [GaloisField.finrank] using Module.finrank_eq_card_basis b
  refine ⟨Algebra.leftMulMatrix b x, fun v h => funext (Fintype.linearIndependent_iff.1 b.linearIndependent v ?_)⟩
  rw [← Algebra.norm_eq_zero_iff (R := ZMod p), Algebra.norm_eq_matrix_det b]
  simpa [e] using h

variable (p) in
theorem exists_unramified : ∃ n : M₃ ℚ_[p], ∀ v : Fin 3 → ℚ_[p], ‖v‖ = 1 → ‖(∑ i, v i • n ^ i.1).det‖ = 1 := by
  obtain ⟨r, h⟩ := exists_residual p
  obtain ⟨n, rfl⟩ : ∃ n : M₃ ℤ_[p], PadicInt.toZMod.mapMatrix n = r := ⟨r.map fun a => a.val, by ext; simp⟩
  have k {R : Type} [CommRing R] (f : ℤ_[p] →+* R) (w : Fin 3 → ℤ_[p]) :
      f (∑ i, w i • n ^ i.1).det = (∑ i, f (w i) • f.mapMatrix n ^ i.1).det := by
    simp only [f.map_det, map_sum, ← map_pow]; congr 2; ext; simp [-map_pow]
  refine ⟨PadicInt.Coe.ringHom.mapMatrix n, fun v e => ?_⟩
  let w i : ℤ_[p] := ⟨v i, e ▸ norm_le_pi_norm v i⟩
  refine (congrArg norm (k PadicInt.Coe.ringHom w)).symm.trans (PadicInt.isUnit_iff.1 (by_contra fun u => ?_))
  have z (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ ¬IsUnit a := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; rfl
  have := h _ ((k _ w).symm.trans ((z _).2 u))
  exact e.not_lt ((pi_norm_lt_iff one_pos).2 fun i => PadicInt.not_isUnit_iff.1 ((z (w i)).1 (congrFun this i)))

variable (p) in
def inertSet : Set (M₃ ℚ_[p]) := interior {m | Algebra.adjoin ℚ_[p] {m} ≠ ⊥ ∧ ∀ a ∈ Algebra.adjoin ℚ_[p] {m}, 3 ∣ (det a).valuation}

theorem isOpen_inertSet : IsOpen (inertSet p) := isOpen_interior

variable (p) in
theorem nonempty_inertSet : (inertSet p).Nonempty := by
  obtain ⟨n, h⟩ := exists_unramified p
  have : ∀ᶠ m in 𝓝 n, ∀ v ∈ Metric.sphere (0 : Fin 3 → ℚ_[p]) 1, (∑ i, v i • m ^ i.1).det ∈ Metric.sphere 0 1 :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun v e =>
      ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) one_ne_zero).preimage
        (f := fun z : M₃ ℚ_[p] × (Fin 3 → ℚ_[p]) => (∑ i, z.2 i • z.1 ^ i.1).det) (by fun_prop)).mem_nhds (by simpa using h v (by simpa using e))
  refine ⟨n, mem_interior_iff_mem_nhds.2 (this.mono fun m h => ?_)⟩
  simp only [mem_sphere_zero_iff_norm] at h
  have k (v : Fin 3 → ℚ_[p]) (z : v ≠ 0) : ∃ c : ℚ_[p], c ≠ 0 ∧ ‖(∑ i, v i • m ^ i.1).det‖ = ‖c ^ 3‖ := by
    obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => ‖v i‖₊
    have e : ‖v‖ = ‖v j‖ := congrArg NNReal.toReal e
    have n : v j ≠ 0 := by rwa [← norm_ne_zero_iff, ← e, norm_ne_zero_iff]
    have := h ((v j)⁻¹ • v) (by simp [norm_smul, e, n])
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, det_smul] at this
    exact ⟨_, n, ((inv_mul_eq_one₀ (by simpa using n)).1 (by simpa using this)).symm⟩
  refine ⟨fun e => ?_, fun a i => ?_⟩
  · obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 (e ▸ Algebra.self_mem_adjoin_singleton ℚ_[p] m)
    obtain ⟨c, z, e⟩ := k ![r, -1, 0] (by simp)
    simp [Fin.sum_univ_three, Algebra.algebraMap_eq_smul_one, eq_comm (a := (0 : ℝ)), z] at e
  · obtain ⟨v, rfl⟩ := exists_sum_eq m.charpoly_monic (by simp) m.aeval_self_charpoly i
    obtain z | z := eq_or_ne (∑ i, v i • m ^ i.1).det 0
    · simp [z]
    obtain ⟨c, n, e⟩ := k v (by rintro rfl; simp at z)
    rw [Padic.norm_eq_zpow_neg_valuation z, Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 n)] at e
    exact ⟨c.valuation, by simpa using (zpow_right_strictMono₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).injective e⟩

theorem affine_mem {m} (h : m ∈ inertSet p) (c : ℚ_[p]) {r : ℚ_[p]} (n : r ≠ 0) : c • 1 + r • m ∈ inertSet p := by
  have le (m : M₃ ℚ_[p]) (c r : ℚ_[p]) : Algebra.adjoin ℚ_[p] {c • 1 + r • m} ≤ Algebra.adjoin ℚ_[p] {m} :=
    Algebra.adjoin_singleton_le (add_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ_[p] m) _))
  refine interior_mono ?_ (((isOpenMap_add_left (c • 1 : M₃ ℚ_[p])).comp (isOpenMap_smul₀ n)).image_interior_subset _ ⟨m, h, rfl⟩)
  rintro _ ⟨m, h, rfl⟩
  have := (le m c r).antisymm (by simpa [n, smul_smul] using le (c • 1 + r • m) (-(r⁻¹ * c)) r⁻¹)
  simpa only [Set.mem_ofPred_eq, Function.comp, this] using h

theorem smul_mem {m} (h : m ∈ inertSet p) {r : ℚ_[p]} (n : r ≠ 0) : r • m ∈ inertSet p := by simpa using affine_mem h 0 n

theorem one_mem_closure : 1 ∈ closure {m ∈ inertSet p | m.det = 1} := by
  obtain ⟨n, h⟩ := nonempty_inertSet p
  have d : Tendsto (fun t : ℚ_[p] => (1 + t • n).det) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have c : Tendsto (fun t : ℚ_[p] => (1 + t • n) ^ 3) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have b : Tendsto (fun t : ℚ_[p] => n + t • n ^ 2 + (t ^ 2 / 3) • n ^ 3) (𝓝 0) (𝓝 n) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine mem_closure_of_tendsto (b := 𝓝[≠] 0) (f := fun t : ℚ_[p] => (1 + t • n).det⁻¹ • (1 + t • n) ^ 3)
    (by simpa using ((d.inv₀ one_ne_zero).smul c).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [d.eventually_ne one_ne_zero, b.eventually_mem (isOpen_inertSet.mem_nhds h)] with t d b (z : t ≠ 0)
  refine ⟨smul_mem ?_ (inv_ne_zero d), by simp [d]⟩
  convert affine_mem b 1 (mul_ne_zero three_ne_zero z) using 1
  simp only [pow_succ, pow_zero, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module

theorem exists_add_mem {C : Set (M₃ ℚ_[p])} (c : IsCompact C) : ∃ m, ∀ a ∈ C, a + m ∈ inertSet p := by
  obtain ⟨n, h⟩ := nonempty_inertSet p
  have : ∀ᶠ t : ℚ_[p] in 𝓝 0, ∀ a ∈ C, t • a + n ∈ inertSet p := c.eventually_forall_of_forall_eventually fun a _ =>
    (isOpen_inertSet.preimage (f := fun z : ℚ_[p] × M₃ ℚ_[p] => z.1 • z.2 + n) (by fun_prop)).mem_nhds (by simpa)
  obtain ⟨t, h, z : t ≠ 0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact ⟨t⁻¹ • n, fun a m => by simpa [z] using smul_mem (h a m) (inv_ne_zero z)⟩

theorem commute_single_iff {m : M₃ K} : Commute m (single 0 0 1) ↔ m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 1 0 = 0 ∧ m 2 0 = 0 := by
  simp [commute_iff_eq, ← Matrix.ext_iff, Fin.forall_fin_succ, eq_comm (a := (0 : K)), and_assoc]

theorem mul_corner {m : M₃ K} (h : Commute m (single 0 0 1)) (n : M₃ K) : (m * n) 0 0 = m 0 0 * n 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, commute_single_iff.1 h]

theorem corner_mul {m : M₃ K} (h : Commute m (single 0 0 1)) (n : M₃ K) : (n * m) 0 0 = n 0 0 * m 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, commute_single_iff.1 h]

theorem mul_single_eq {m : M₃ K} (h : Commute m (single 0 0 1)) : m * single 0 0 1 = single 0 0 (m 0 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [commute_single_iff.1 h]

theorem exists_block {m : M₃ K} (d : m.det = 0) (t : m.adjugate.trace ≠ 0) : ∃ g : SL(3, K), Commute (g.1 * m * g⁻¹.1) (single 0 0 1) := by
  obtain ⟨v, w, a, b, c⟩ : ∃ v w, m *ᵥ v = 0 ∧ w ᵥ* m = 0 ∧ w ⬝ᵥ v = 1 := by
    obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero t
    have e : m.adjugate * m.adjugate = m.adjugate.trace • m.adjugate + m.det • (m - m.trace • 1) := by
      ext i j; simp only [adjugate_fin_three, det_fin_three]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring
    have e : m.adjugate i ⬝ᵥ (m.adjugate · i) ≠ 0 := (congrFun₂ e i i).trans_ne (by simpa [d, t] using h)
    refine ⟨(m.adjugate · i), (m.adjugate i ⬝ᵥ (m.adjugate · i))⁻¹ • m.adjugate i,
      funext fun j => (congrFun₂ m.mul_adjugate j i).trans (by simp [d]), ?_, by simp [e]⟩
    rw [smul_vecMul]; exact smul_eq_zero_of_right _ (funext fun j => (congrFun₂ m.adjugate_mul i j).trans (by simp [d]))
  obtain ⟨g, r, s⟩ : ∃ g : SL(3, K), g.1 0 = w ∧ g.1 *ᵥ v = Pi.single 0 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at c
    obtain z | z := eq_or_ne (v 0) 0
    · refine ⟨⟨.of ![w, ![1, 0, 0], ![0, v 2, -v 1]], by simp [det_fin_three]; grind⟩, rfl, ?_⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> grind
    · refine ⟨⟨.of ![w, ![-v 1 / v 0, 1, 0], ![-v 2, 0, v 0]], by simp [det_fin_three]; grind⟩, rfl, ?_⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> grind
  have x : (g.1 * m * g⁻¹.1) 0 = 0 := by simp [mul_apply_eq_vecMul, -vecMul_vecMul, r, b]
  have y : (g.1 * m * g⁻¹.1) *ᵥ Pi.single 0 1 = 0 := by
    rw [← s, mulVec_mulVec, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp [← mulVec_mulVec, a]
  rw [mulVec_single_one] at y
  exact ⟨g, commute_single_iff.2 ⟨congrFun x 1, congrFun x 2, congrFun y 1, congrFun y 2⟩⟩

end SteinbergRankThree.Special
