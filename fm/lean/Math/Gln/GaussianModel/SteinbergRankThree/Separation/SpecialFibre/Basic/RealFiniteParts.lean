import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

noncomputable section
namespace SteinbergRankThree.Separation
open NumberField Filter Topology

variable [Datum] {N M n : ℕ} {u f μ : Addr}

def realPart₂ : Addr →+ RealAddress := .mk' (fun u w i j => realMat u w i j) fun _ _ => by ext; simp

def addrFinitePart : Addr →+ Addr := .id _ - re.comp realPart₂

theorem size_eq (u) : size u = ‖realPart₂ u‖ := rfl
theorem realPart₂_apply (u w i j) : realPart₂ u w i j = realMat u w i j := rfl
theorem addrFinitePart_apply (u) : addrFinitePart u = u - re (realPart₂ u) := rfl
theorem realMat_re (v) : realMat (re v) = fun w => .of (v w) := realMat_realAddr _
theorem realPart₂_eq_iff : realPart₂ u = realPart₂ f ↔ realMat u = realMat f := .rfl
@[simp] theorem realPart₂_realAddress (v) : realPart₂ (re v) = v := realMat_re v
theorem realAddress_realPart₂ (u) : re (realPart₂ u) = Addr.realUnit • u := realAddr_realMat u
@[simp] theorem realAddress_add_addrFinitePart (u) : re (realPart₂ u) + addrFinitePart u = u := add_sub_cancel ..
theorem realPart₂_eq_zero : realPart₂ u = 0 ↔ u ∈ Addr.finite := realMat_eq_zero
@[simp] theorem realPart₂_addrFinitePart (u) : realPart₂ (addrFinitePart u) = 0 := by simp [addrFinitePart_apply]
@[simp] theorem addrFinitePart_realAddress (v) : addrFinitePart (re v) = 0 := by simp [addrFinitePart_apply]
theorem addrFinitePart_mem (u) : addrFinitePart u ∈ Addr.finite := realPart₂_eq_zero.1 (realPart₂_addrFinitePart u)
theorem addrFinitePart_of_mem (h : f ∈ Addr.finite) : addrFinitePart f = f := by simp [addrFinitePart_apply, realPart₂_eq_zero.2 h]
theorem exists_re_add (u) : ∃ v, ∃ f ∈ Addr.finite, re v + f = u := ⟨_, _, addrFinitePart_mem u, realAddress_add_addrFinitePart u⟩
theorem re_injective : Function.Injective re := Function.LeftInverse.injective realPart₂_realAddress

@[fun_prop] theorem continuous_re : Continuous re := continuous_realAddr
@[fun_prop] theorem continuous_realPart₂₂ : Continuous realPart₂ := continuous_realMat
@[fun_prop] theorem continuous_addrFinitePart : Continuous addrFinitePart := continuous_id.sub (continuous_re.comp continuous_realPart₂₂)
@[fun_prop] theorem continuous_size : Continuous size := continuous_realPart₂₂.norm

theorem exists_re_mem {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ r > 0, ∀ v, ‖v‖ ≤ r → re v ∈ V := by
  simpa using Metric.nhds_basis_closedBall.eventually_iff.1 ((continuous_re.tendsto' 0 0 re.map_zero).eventually_mem h)

@[simp] theorem size_re (v) : size (re v) = ‖v‖ := by simp [size_eq]
@[simp] theorem size_nonneg (u) : 0 ≤ size u := norm_nonneg _
@[simp] theorem size_zero : size 0 = 0 := by simp [size_eq]
@[simp] theorem size_neg (u) : size (-u) = size u := by simp [size_eq]
theorem size_eq_zero : size u = 0 ↔ u ∈ Addr.finite := norm_eq_zero.trans realPart₂_eq_zero
theorem size_sub_comm (u v) : size (u - v) = size (v - u) := by rw [← size_neg, neg_sub]
theorem size_add_le (u v) : size (u + v) ≤ size u + size v := by simpa [size_eq] using norm_add_le ..
theorem size_sub_le (u v) : size (u - v) ≤ size u + size v := by simpa [size_eq] using norm_sub_le ..
theorem size_le_iff {r} : size u ≤ r ↔ ∀ w i j, |realMat u w i j| ≤ r := by simp [size, pi_norm_le_iff_of_nonempty]
theorem size_one_le : size 1 ≤ 1 := size_le_iff.2 fun w i j => by by_cases h : i = j <;> simp [h]

theorem size_mul_le (u v) : size (u * v) ≤ 3 * size u * size v := size_le_iff.2 fun w i j => by
  have h k : |realMat u w i k * realMat v w k j| ≤ size u * size v := by
    rw [abs_mul]; exact mul_le_mul (size_le_iff.1 le_rfl ..) (size_le_iff.1 le_rfl ..) (abs_nonneg _) (size_nonneg _)
  grw [map_mul, Pi.mul_apply, Matrix.mul_apply, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun k _ => h k]
  simp [mul_assoc]

theorem mul_mem_finite (μ) (h : f ∈ Addr.finite) : μ * f ∈ Addr.finite := by simp_all [← realMat_eq_zero]
theorem mem_finite_mul (h : f ∈ Addr.finite) (μ) : f * μ ∈ Addr.finite := by simp_all [← realMat_eq_zero]
theorem addrFinitePart_mul_left (μ u) : addrFinitePart (μ * u) = μ * addrFinitePart u := by simp [addrFinitePart_apply, realAddress_realPart₂, mul_sub]
theorem addrFinitePart_mul_right (u μ) : addrFinitePart (u * μ) = addrFinitePart u * μ := by simp [addrFinitePart_apply, realAddress_realPart₂, sub_mul]
theorem re_mul_finite (v) (h : f ∈ Addr.finite) : re v * f = 0 := by rw [← addrFinitePart_of_mem (mul_mem_finite _ h), addrFinitePart_mul_right, addrFinitePart_realAddress, zero_mul]
theorem finite_mul_re (h : f ∈ Addr.finite) (v) : f * re v = 0 := by rw [← addrFinitePart_of_mem (mem_finite_mul h _), addrFinitePart_mul_left, addrFinitePart_realAddress, mul_zero]

def reLeft (μ : Addr) : RealAddress →L[ℝ] RealAddress := (realPart₂.comp ((AddMonoidHom.mulLeft μ).comp re)).toRealLinearMap (continuous_realPart₂₂.comp (continuous_const.mul continuous_re))

def reRight (μ : Addr) : RealAddress →L[ℝ] RealAddress := (realPart₂.comp ((AddMonoidHom.mulRight μ).comp re)).toRealLinearMap (continuous_realPart₂₂.comp (continuous_re.mul continuous_const))

theorem reLeft_apply (μ v) : reLeft μ v = realPart₂ (μ * re v) := rfl
theorem reRight_apply (μ v) : reRight μ v = realPart₂ (re v * μ) := rfl
@[simp] theorem re_reLeft (μ v) : re (reLeft μ v) = μ * re v := by simpa [addrFinitePart_mul_left, reLeft_apply] using realAddress_add_addrFinitePart (μ * re v)
@[simp] theorem re_reRight (μ v) : re (reRight μ v) = re v * μ := by simpa [addrFinitePart_mul_right, reRight_apply] using realAddress_add_addrFinitePart (re v * μ)
theorem realPart₂_mul_left (μ u) : realPart₂ (μ * u) = reLeft μ (realPart₂ u) := re_injective (by simp [realAddress_realPart₂])
theorem realPart₂_mul_right (u μ) : realPart₂ (u * μ) = reRight μ (realPart₂ u) := re_injective (by simp [realAddress_realPart₂])
@[simp] theorem reLeft_one (v) : reLeft 1 v = v := re_injective (by simp)
@[simp] theorem reRight_one (v) : reRight 1 v = v := re_injective (by simp)
@[simp] theorem reLeft_reLeft (μ ν v) : reLeft μ (reLeft ν v) = reLeft (μ * ν) v := re_injective (by simp [mul_assoc])
@[simp] theorem reRight_reRight (μ ν v) : reRight ν (reRight μ v) = reRight (μ * ν) v := re_injective (by simp [mul_assoc])
theorem norm_reLeft_le (μ v) : ‖reLeft μ v‖ ≤ 3 * size μ * ‖v‖ := size_re v ▸ size_mul_le μ (re v)
theorem norm_reRight_le (μ v) : ‖reRight μ v‖ ≤ 3 * size μ * ‖v‖ := (size_mul_le (re v) μ).trans_eq (by rw [size_re, mul_right_comm])

theorem exists_re_mul_eq (h : size (μ - 1) ≤ 1 / 6) (v) : ∃ v', ‖v'‖ ≤ 2 * ‖v‖ ∧ re v' * μ = re v := by
  have k x : ‖x‖ ≤ 2 * ‖reRight μ x‖ := by
    have a := norm_sub_le (reRight μ x) (reRight (μ - 1) x)
    rw [show reRight μ x - reRight (μ - 1) x = x from re_injective (by simp [mul_sub])] at a
    grw [norm_reRight_le (μ - 1), h] at a; linarith
  obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (f := (reRight μ).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun x (e : reRight μ x = 0) => by simpa [e] using k x) v
  exact ⟨x, k x, by simp⟩

@[simp] theorem re_mem_multiples (v N) : re v ∈ Addr.multiples N :=
  Addr.mem_multiples_iff_fin.2 fun p h => by simp [show Addr.fin p h (re v) = 0 from Addr.fin_realAddr ..]

@[simp] theorem addrFinitePart_mem_lattice : addrFinitePart u ∈ Addr.lattice N ↔ u ∈ Addr.multiples N :=
  ⟨fun h => realAddress_add_addrFinitePart u ▸ add_mem (re_mem_multiples _ _) h.2, fun h => ⟨addrFinitePart_mem u, (Addr.multiples N).sub_mem h (re_mem_multiples _ _)⟩⟩

theorem lattice_le (h : N ∣ M) : Addr.lattice M ≤ Addr.lattice N := inf_le_inf_left _ (Addr.multiples_le h)

theorem nsmul_mem_multiples_iff (h : n ≠ 0) : n • u ∈ Addr.multiples (n * N) ↔ u ∈ Addr.multiples N := forall₂_congr fun i v => by
  have p : 0 < ‖(n : v.adicCompletion E)‖ := by rw [← map_natCast (algebraMap E _), norm_pos_iff, map_ne_zero]; exact mod_cast h
  rw [map_nsmul, Pi.smul_apply, map_nsmul, map_nsmul, nsmul_eq_mul, Nat.cast_mul, norm_mul, norm_mul, mul_le_mul_iff_right₀ p]

theorem nsmul_mem_finite_iff (h : n ≠ 0) : n • u ∈ Addr.finite ↔ u ∈ Addr.finite := by
  rw [← realPart₂_eq_zero, ← realPart₂_eq_zero, map_nsmul, smul_eq_zero_iff_right h]

theorem nsmul_mem_lattice_iff (h : n ≠ 0) : n • u ∈ Addr.lattice (n * N) ↔ u ∈ Addr.lattice N := and_congr (nsmul_mem_finite_iff h) (nsmul_mem_multiples_iff h)

theorem exists_nsmul_eq (h : n ≠ 0) (u : Addr) : ∃ v, n • v = u := ⟨addr (n : D)⁻¹ * u, by
  rw [nsmul_eq_mul, ← map_natCast addr, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mod_cast h), map_one, one_mul]⟩

theorem exists_nsmul_eq_finite (h : n ≠ 0) (m : f ∈ Addr.finite) : ∃ g ∈ Addr.finite, n • g = f := by
  obtain ⟨g, rfl⟩ := exists_nsmul_eq h f
  exact ⟨g, (nsmul_mem_finite_iff h).1 m, rfl⟩

theorem exists_nsmul_mem_multiples (h : N ≠ 0) (u : Addr) : ∃ n : ℕ, n ≠ 0 ∧ n • u ∈ Addr.multiples N := by
  choose M a b using fun i => GaussianFoundations.Ideles.exists_nat_mul_integral (Away.adele (Alg.coords u i))
  refine ⟨N * ∏ i, M i, mul_ne_zero h (Finset.prod_ne_zero_iff.2 fun i _ => a i), ?_⟩
  rw [mul_smul]
  refine Addr.multiples_le (Dvd.intro 1 rfl) ((nsmul_mem_multiples_iff h).2 fun i => ?_)
  obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem M (Finset.mem_univ i)
  rw [map_nsmul, Pi.smul_apply, map_nsmul, e, mul_comm, mul_smul]
  exact nsmul_mem (by simpa using b i) _

theorem exists_nsmul_mem_lattice (h : N ≠ 0) (m : f ∈ Addr.finite) : ∃ n : ℕ, n ≠ 0 ∧ n • f ∈ Addr.lattice N :=
  (exists_nsmul_mem_multiples h f).imp fun _ k => ⟨k.1, nsmul_mem m _, k.2⟩

theorem exists_lattice_subset {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, v ∈ V :=
  (Addr.hasBasis_small.mem_iff.1 h).imp fun N k => ⟨k.1, fun v m => k.2 fun i =>
    GaussianFoundations.Ideles.small_mono dvd_rfl (by positivity) (Addr.lattice_eq_small.subset m i)⟩

theorem exists_lattice_mul (h : N ≠ 0) (μ ν : Addr) : ∃ M ≠ 0, ∀ v ∈ Addr.lattice M, μ * v * ν ∈ Addr.lattice N := by
  have o : IsOpen {v | μ * v * ν ∈ Addr.multiples N} := (Addr.isOpen_multiples h).preimage (by fun_prop)
  exact (exists_lattice_subset (o.mem_nhds (by simp))).imp fun _ k => ⟨k.1, fun v m => ⟨mem_finite_mul (mul_mem_finite _ m.1) _, k.2 v m⟩⟩

theorem exists_cosets (h : N ≠ 0) {C : Set Addr} (c : IsCompact C) : ∃ F : Finset Addr, ↑F ⊆ C ∧ ∀ u ∈ C, ∃ f ∈ F, u - f ∈ Addr.multiples N := by
  obtain ⟨F, a, b⟩ := c.elim_nhds_subcover (fun f => {u | u - f ∈ Addr.multiples N}) fun f _ =>
    ((Addr.isOpen_multiples h).preimage (continuous_sub_right f)).mem_nhds (by simp)
  exact ⟨F, a, fun u m => by simpa using b m⟩

theorem exists_cosets_lattice (h : N ≠ 0) (M) : ∃ F : Finset Addr, (∀ f ∈ F, f ∈ Addr.lattice M) ∧ ∀ u ∈ Addr.lattice M, ∃ f ∈ F, u - f ∈ Addr.lattice N :=
  (exists_cosets h Addr.isCompact_lattice).imp fun _ ⟨a, b⟩ => ⟨a, fun u m => (b u m).imp fun _ k => ⟨k.1, Addr.finite.sub_mem m.1 (a k.1).1, k.2⟩⟩

end SteinbergRankThree.Separation
