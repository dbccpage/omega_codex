import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {z : Fin 3 → F} {B B' : ℝ} {m m' k : ℕ}
  {γ a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]}

private theorem one_lt_prime : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt

private theorem norm_vecMul_le (x : Row) {r : ℝ} (h : ∀ j, ‖γ j‖ ≤ r) : ‖Matrix.vecMul x γ‖ ≤ ‖x‖ * r := by
  have := (norm_nonneg _).trans (h 0)
  rw [Matrix.vecMul_eq_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => by grw [norm_smul, h, norm_le_pi_norm x j]

theorem dot_site (z : Fin 3 → F) (γ) (x : Row) : dot (site z γ) x = dot z (Matrix.vecMul x γ) := by
  rw [Matrix.vecMul_eq_sum, map_sum, dot_apply]; simp [site_apply]

theorem site_site (z : Fin 3 → F) (γ a) : site (site z γ) a = site z (a * γ) := funext fun j => dot_site z γ (a j)

@[simp] theorem site_one (z : Fin 3 → F) : site z 1 = z := by ext j; simp [site_apply, dot_apply, Matrix.one_apply]

theorem dot_smul_left (c : F) (z : Fin 3 → F) (x) : dot (c • z) x = c * dot z x := by simp [dot_apply, Finset.mul_sum]

theorem HasBoundedDistortion.one_le (h : HasBoundedDistortion z B) : 1 ≤ B := by
  obtain ⟨a, b⟩ := h 1
  rw [norm_one] at a b
  have := norm_nonneg (dot z 1)
  by_contra! l; nlinarith

theorem HasBoundedDistortion.pos (h : HasBoundedDistortion z B) : 0 < B := one_pos.trans_le h.one_le

theorem HasBoundedDistortion.mono (h : HasBoundedDistortion z B) (l : B ≤ B') : HasBoundedDistortion z B' := fun x => ⟨(h x).1.trans (by gcongr), (h x).2.trans (by gcongr)⟩

theorem HasBoundedDistortion.injective (h : HasBoundedDistortion z B) : Function.Injective (dot z) := (injective_iff_map_eq_zero _).2 fun x e => by simpa [e] using (h x).2

theorem HasBoundedDistortion.indep (h : HasBoundedDistortion z B) : LinearIndependent ℚ_[ℓ] z := linearIndependent_iff_injective_fintypeLinearCombination.2 h.injective

theorem exists_hasBoundedDistortion (h : LinearIndependent ℚ_[ℓ] z) : ∃ B, HasBoundedDistortion z B := by
  obtain ⟨C, -, c⟩ := (dot z).injective_iff_antilipschitz.1 (linearIndependent_iff_injective_fintypeLinearCombination.1 h)
  refine ⟨max ‖(dot z).toContinuousLinearMap‖ C, fun x => ⟨((dot z).toContinuousLinearMap.le_opNorm x).trans (by gcongr; simp), ?_⟩⟩
  grw [← le_max_right]; simpa using c.le_mul_dist x 0

theorem exists_hasBoundedDistortion_region (R : ℕ) : ∃ B, ∀ z ∈ Half.region Half.Hs R, HasBoundedDistortion z.vec B := by
  refine ⟨(ℓ : ℝ) ^ R, fun z h x => ?_⟩
  constructor
  · rw [dot_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_smul, mul_comm]; gcongr
    · induction j using Fin.lastCases with
      | last => exact (congrArg norm z.vec_two).trans_le (norm_one.trans_le (one_le_pow₀ one_lt_prime.le))
      | cast j => exact_mod_cast h.1 j
    · exact norm_le_pi_norm x j
  obtain rfl | n := eq_or_ne x 0
  · simp
  obtain ⟨c, k, e⟩ := Half.exists_norm_smul n
  have l : ‖(z.form (c • x))⁻¹‖ ≤ ℓ ^ R := by have := h.2 _ ⟨_, e, rfl⟩; rw [Half.Hs.wall_coord'] at this; exact_mod_cast this
  rw [norm_inv, inv_le_iff_one_le_mul₀ (by simp [k, n]), ← e, map_smul, norm_smul, norm_smul, mul_left_comm] at l
  exact le_of_mul_le_mul_left l (norm_pos_iff.2 k)

theorem hasBoundedDistortion_map {F' : Type} [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] (φ : F →ₐ[ℚ_[ℓ]] F') (n : ∀ x, ‖φ x‖ = ‖x‖) :
    HasBoundedDistortion (fun j => φ (z j)) B ↔ HasBoundedDistortion z B := by
  have e (x) : dot (fun j => φ (z j)) x = φ (dot z x) := by simp [dot_apply]
  simp only [HasBoundedDistortion, e, n]

def stretch (γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : ℝ := 1 ⊔ ‖fun i j => γ i j‖ ⊔ ‖fun i j => γ⁻¹ i j‖

theorem HasBoundedDistortion.site (h : HasBoundedDistortion z B) (d : γ.det ≠ 0) : HasBoundedDistortion (site z γ) (stretch γ * B) := fun x => by
  have := h.pos
  have p : 0 ≤ stretch γ := by unfold stretch; positivity
  rw [dot_site]; constructor
  · grw [(h _).1, norm_vecMul_le x (r := stretch γ) fun j => (norm_le_pi_norm (fun i j => γ i j) j).trans (by simp [stretch])]
    exact le_of_eq (by ring)
  · have := norm_vecMul_le (Matrix.vecMul x γ) (γ := γ⁻¹) (r := stretch γ) fun j => (norm_le_pi_norm (fun i j => γ⁻¹ i j) j).trans le_sup_right
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ d.isUnit, Matrix.vecMul_one] at this
    grw [this, (h _).2]; exact le_of_eq (by ring)

theorem HasBoundedDistortion.smul (h : HasBoundedDistortion z B) {c : F} (n : c ≠ 0) : HasBoundedDistortion (c • z) (max ‖c‖ ‖c‖⁻¹ * B) := fun x => by
  have := h.pos
  rw [dot_smul_left, norm_mul]; constructor
  · grw [← le_max_left, (h x).1, mul_assoc]
  · grw [← le_max_right, (h x).2]; exact le_of_eq (by field_simp)

theorem rowBall_mono : Monotone levelSubgroup₈ := fun _ _ l _ h => le_trans h (pow_le_pow_right₀ one_lt_prime.le l)

theorem matricesWithRowsInSubgroup_mono : Monotone matricesWithRowsInSubgroup := fun _ _ l _ h j => rowBall_mono l (h j)

theorem eventually_mem_matricesWithRowsInSubgroup (a) : ∀ᶠ m in atTop, a ∈ matricesWithRowsInSubgroup m :=
  eventually_all.2 fun _ => (tendsto_pow_atTop_atTop_of_one_lt one_lt_prime).eventually_ge_atTop _

theorem vecMul_mem_rowBall {x : Row} (h : x ∈ levelSubgroup₈ m) (g : γ ∈ matricesWithRowsInSubgroup k) : Matrix.vecMul x γ ∈ levelSubgroup₈ (m + k) :=
  (norm_vecMul_le x g).trans (by rw [pow_add]; gcongr; exact h)

private def dealt (k j : ℕ) : ℕ := ∑ t ∈ Finset.range k, k / ℓ ^ (3 * t + j) % ℓ * ℓ ^ t

private theorem node_eq (m k j) : node m k j = dealt k j / ℓ ^ m := rfl

private theorem norm_div_pow (x : ℚ_[ℓ]) : ‖x / ℓ ^ m‖ = ℓ ^ m * ‖x‖ := by simp [mul_comm]

private theorem dealt_eq (k j : ℕ) : dealt k j = k / ℓ ^ j % ℓ + ℓ * dealt (k / ℓ ^ 3) j := by
  have e {k n} (l : k ≤ n) : dealt k j = ∑ t ∈ Finset.range n, k / ℓ ^ (3 * t + j) % ℓ * ℓ ^ t := by
    refine Finset.sum_subset (Finset.range_mono l) fun t _ n => ?_
    have := Nat.lt_pow_self (n := 3 * t + j) (Fact.out : ℓ.Prime).one_lt
    rw [Nat.div_eq_of_lt (by simp at n; omega)]; simp
  rw [e k.le_succ, e (k.div_le_self _), Finset.sum_range_succ', add_comm, Finset.mul_sum]
  simp only [Nat.div_div_eq_div_mul]; congr 1
  · simp
  · congr! 1; ring_nf

private theorem dealt_modEq {i k s : ℕ} : (∀ j : Fin 3, dealt k j ≡ dealt i j [MOD ℓ ^ s]) ↔ k ≡ i [MOD ℓ ^ (3 * s)] := by
  have p := NeZero.pos ℓ
  have e (a b n) : a ≡ b [MOD ℓ ^ (n + 1)] ↔ a % ℓ = b % ℓ ∧ a / ℓ ≡ b / ℓ [MOD ℓ ^ n] := by
    rw [pow_succ']
    refine ⟨fun h => ⟨h.of_mul_right _, ?_⟩, fun h => ?_⟩
    · simpa only [Nat.ModEq, Nat.mod_mul_right_div_self] using congrArg (· / ℓ) h
    · rw [Nat.ModEq, Nat.mod_mul, Nat.mod_mul, h.1, h.2]
  induction s generalizing i k with
  | zero => simp [Nat.modEq_one]
  | succ s ih =>
    have a (k j) : dealt k j % ℓ = k / ℓ ^ j % ℓ := by rw [dealt_eq]; simp
    have b (k j) : dealt k j / ℓ = dealt (k / ℓ ^ 3) j := by rw [dealt_eq, Nat.add_mul_div_left _ _ p]; simp
    rw [show 3 * (s + 1) = 3 * s + 1 + 1 + 1 by ring, e, e, e]
    simp only [e, a, b, forall_and, ih]
    simp [Fin.forall_fin_succ, Nat.div_div_eq_div_mul, pow_succ, and_assoc]

theorem node_mem (m k : ℕ) : node m k ∈ levelSubgroup₈ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
  rw [node_eq, norm_div_pow]; exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)

theorem norm_node_sub_le {i k s : ℕ} : ‖node m k - node m i‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s ↔ k ≡ i [MOD ℓ ^ (3 * s)] := by
  have := one_pos.trans one_lt_prime
  rw [← dealt_modEq, pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun j => ?_
  rw [Pi.sub_apply, node_eq, node_eq, ← sub_div, norm_div_pow, Nat.modEq_iff_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd,
    div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity), norm_sub_rev]; simp

theorem exists_node {x : Row} (h : x ∈ levelSubgroup₈ m) (s : ℕ) : ∃ k < ℓ ^ (3 * s), ‖x - node m k‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s := by
  have := one_pos.trans one_lt_prime
  let y (j) : ℤ_[ℓ] := ⟨x j * ℓ ^ m, by simpa [← div_eq_mul_inv, div_le_one (pow_pos this m)] using (norm_le_pi_norm x j).trans h⟩
  have b : Function.Bijective fun (k : Fin (ℓ ^ (3 * s))) (j : Fin 3) => (dealt k j : ZMod (ℓ ^ s)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => Fin.ext ?_, by simp [pow_mul']⟩
    exact (dealt_modEq.1 fun j => (ZMod.natCast_eq_natCast_iff ..).1 (congrFun e j)).eq_of_lt_of_lt a.2 b.2
  obtain ⟨k, e⟩ := b.2 fun j => (y j).toZModPow s
  refine ⟨k, k.2, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
  have l : ‖y j - dealt k j‖ ≤ ℓ ^ (-s : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]; simp [← congrFun e j]
  rw [Pi.sub_apply, node_eq, sub_div' (by simp [NeZero.ne]), norm_div_pow, div_eq_mul_inv]
  gcongr; rw [zpow_neg, zpow_natCast] at l; exact l

theorem node_injective (m : ℕ) : Function.Injective (node m) := fun a b e => by
  have := Nat.lt_pow_self (n := 3 * (a + b)) (Fact.out : ℓ.Prime).one_lt
  exact ((norm_node_sub_le (m := m) (s := a + b)).1 (by rw [e, sub_self, norm_zero]; positivity)).eq_of_lt_of_lt (by omega) (by omega)

variable {m m' : σ → ℕ}

theorem isLevel_stdLevel (σ : Scale) : IsLevel (stdLevel σ) :=
  ⟨tendsto_atTop.2 fun n => (σ.tendsto_N.eventually_ge_atTop (ℓ ^ n)).mono fun _ => Nat.le_log_of_pow_le (Fact.out : ℓ.Prime).one_lt,
    Scale.Poly.N.mono (.of_forall fun i => Nat.pow_log_le_self _ (σ.N_pos i).ne')⟩

theorem IsLevel.add (h : IsLevel m) (k : ℕ) : IsLevel fun i => m i + k :=
  ⟨(tendsto_add_atTop_nat k).comp h.tendsto, by simpa [pow_add] using h.poly.mul (.const (ℓ ^ k))⟩

theorem IsLevel.sub (h : IsLevel m) (k : ℕ) : IsLevel fun i => m i - k :=
  ⟨(tendsto_sub_atTop_nat k).comp h.tendsto, h.poly.mono (.of_forall fun _ => Nat.pow_le_pow_right (NeZero.pos _) (Nat.sub_le ..))⟩

theorem IsLevel.min (h : IsLevel m) (h' : IsLevel m') : IsLevel fun i => min (m i) (m' i) :=
  ⟨tendsto_inf_atTop _ h.tendsto h'.tendsto, h.poly.mono (.of_forall fun _ => Nat.pow_le_pow_right (NeZero.pos _) (min_le_left ..))⟩

theorem unitDeg_pos (m : σ → ℕ) (i) : 0 < unitDeg m i := mul_pos (σ.N_pos i) (NeZero.pos _)

end SteinbergRankThree.Coordinates
