import Gln.Reciprocity.FontaineMazur.Automorphy.Defs

noncomputable section

open NumberField Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n N M k : ℕ} {x y : Matrix (Fin n) (Fin n) (Adele K)} {g h u : G K n}
  {c : ℝ} {v : Place K}

theorem eventually_ge (C : ℝ) : ∀ᶠ N : ℕ in divisible, C ≤ N :=
  divisible_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)

theorem eventually_ge_nat (M : ℕ) : ∀ᶠ N : ℕ in divisible, M ≤ N := divisible_le_atTop (eventually_ge_atTop M)

@[simp] theorem val_dual {R : Type} [CommRing R] (g : GL (Fin n) R) : (dual g).val = (g⁻¹).valᵀ := rfl

@[simp] theorem dual_dual {R : Type} [CommRing R] (g : GL (Fin n) R) : dual (dual g) = g := rfl

theorem dual_rat (γ : GL (Fin n) K) : dual (rat K γ) = rat K (dual γ) := rfl

def arch : Matrix (Fin n) (Fin n) (Adele K) →+* Matrix (Fin n) (Fin n) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) := (RingHom.fst _ _).mapMatrix

theorem archNorm_eq (x : Matrix (Fin n) (Fin n) (Adele K)) : archNorm x = ‖arch x‖ := by
  rw [linfty_opNorm_def, archNorm, Pi.norm_def]
  congr 2; ext i
  rw [coe_nnnorm, Real.norm_of_nonneg (by positivity)]; push_cast; rfl

theorem archNorm_nonneg (x : Matrix (Fin n) (Fin n) (Adele K)) : 0 ≤ archNorm x := norm_nonneg _

theorem archNorm_le_iff (hc : 0 ≤ c) : archNorm x ≤ c ↔ ∀ i, ∑ j, ‖(x i j).1‖ ≤ c := by
  rw [archNorm, pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun i => by rw [Real.norm_of_nonneg (by positivity)]

theorem sum_le_archNorm (x : Matrix (Fin n) (Fin n) (Adele K)) (i : Fin n) : ∑ j, ‖(x i j).1‖ ≤ archNorm x :=
  (archNorm_le_iff (archNorm_nonneg x)).1 le_rfl i

theorem le_archNorm (x : Matrix (Fin n) (Fin n) (Adele K)) (i j : Fin n) : ‖(x i j).1‖ ≤ archNorm x :=
  (Finset.single_le_sum (fun j _ => norm_nonneg (x i j).1) (Finset.mem_univ j)).trans (sum_le_archNorm x i)

theorem archNorm_le_mul (hc : 0 ≤ c) (h : ∀ i j, ‖(x i j).1‖ ≤ c) : archNorm x ≤ n * c :=
  (archNorm_le_iff (by positivity)).2 fun i => (Finset.sum_le_sum fun j _ => h i j).trans (by simp)

@[simp] theorem archNorm_zero : archNorm (0 : Matrix (Fin n) (Fin n) (Adele K)) = 0 := by simp [archNorm_eq]

@[simp] theorem archNorm_neg (x : Matrix (Fin n) (Fin n) (Adele K)) : archNorm (-x) = archNorm x := by simp [archNorm_eq]

theorem archNorm_one_le : archNorm (1 : Matrix (Fin n) (Fin n) (Adele K)) ≤ 1 := by
  rw [archNorm_eq, map_one, ← diagonal_one, linfty_opNorm_diagonal]
  simp [pi_norm_le_iff_of_nonneg, Prod.norm_def]

theorem archNorm_add_le (x y : Matrix (Fin n) (Fin n) (Adele K)) : archNorm (x + y) ≤ archNorm x + archNorm y := by
  simp only [archNorm_eq, map_add, norm_add_le]

theorem archNorm_mul_le (x y : Matrix (Fin n) (Fin n) (Adele K)) : archNorm (x * y) ≤ archNorm x * archNorm y := by
  simp only [archNorm_eq, map_mul, linfty_opNorm_mul]

theorem archNorm_mul_le_of_le {d : ℝ} (hx : archNorm x ≤ c) (hy : archNorm y ≤ d) : archNorm (x * y) ≤ c * d :=
  (archNorm_mul_le x y).trans (mul_le_mul hx hy (archNorm_nonneg y) ((archNorm_nonneg x).trans hx))

theorem archNorm_transpose_le (x : Matrix (Fin n) (Fin n) (Adele K)) : archNorm xᵀ ≤ n * archNorm x :=
  archNorm_le_mul (archNorm_nonneg x) fun i j => le_archNorm x j i

@[fun_prop] theorem continuous_archNorm : Continuous (archNorm (K := K) (n := n)) :=
  (continuous_pi fun i => continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).fst.norm).norm

theorem displacement_nonneg (g : G K n) : 0 ≤ displacement g := archNorm_nonneg _

@[simp] theorem displacement_one : displacement (1 : G K n) = 0 := by simp [displacement]

@[fun_prop] theorem continuous_displacement : Continuous (displacement (K := K) (n := n)) :=
  continuous_archNorm.comp (Units.continuous_val.sub continuous_const)

theorem archNorm_le_displacement (g : G K n) : archNorm g.val ≤ 1 + displacement g := by
  have := archNorm_add_le 1 (g.val - 1)
  rw [add_sub_cancel] at this
  exact this.trans (add_le_add archNorm_one_le le_rfl)

theorem displacement_mul_le (g h : G K n) : 1 + displacement (g * h) ≤ (1 + displacement g) * (1 + displacement h) := by
  have : displacement (g * h) ≤ (1 + displacement g) * displacement h + displacement g := by
    rw [displacement, show (g * h).val - 1 = g.val * (h.val - 1) + (g.val - 1) by simp [mul_sub]]
    exact (archNorm_add_le ..).trans (add_le_add (archNorm_mul_le_of_le (archNorm_le_displacement g) le_rfl) le_rfl)
  linarith

theorem displacement_inv_le (hg : displacement g ≤ 1 / 2) : displacement g⁻¹ ≤ 2 * displacement g := by
  have : displacement g⁻¹ ≤ (1 + displacement g⁻¹) * displacement g := by
    refine le_of_eq_of_le ?_ (archNorm_mul_le_of_le (archNorm_le_displacement g⁻¹) le_rfl)
    rw [mul_sub, Units.inv_mul, mul_one, ← archNorm_neg, neg_sub, displacement]
  nlinarith [displacement_nonneg g⁻¹]

theorem val_conj_sub_one (h u : G K n) : (h⁻¹ * u * h).val - 1 = (h⁻¹).val * (u.val - 1) * h.val := by
  rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl

theorem displacement_conj_le (hh : h ∈ ball K n M) (u : G K n) : displacement (h⁻¹ * u * h) ≤ M * displacement u * M := by
  rw [displacement, val_conj_sub_one]
  exact archNorm_mul_le_of_le (archNorm_mul_le_of_le hh.2.2 le_rfl) hh.1.2

theorem displacement_dual_le (g : G K n) : displacement (dual g) ≤ n * displacement g⁻¹ := by
  have := archNorm_transpose_le ((g⁻¹).val - 1)
  rwa [transpose_sub, transpose_one] at this

def finNorm (v : Place K) (x : Matrix (Fin n) (Fin n) (Adele K)) : ℝ := ‖fun p : Fin n × Fin n => at_ v (x p.1 p.2)‖

theorem finNorm_nonneg (v : Place K) (x : Matrix (Fin n) (Fin n) (Adele K)) : 0 ≤ finNorm v x := norm_nonneg _

theorem finNorm_le_iff (hc : 0 ≤ c) : finNorm v x ≤ c ↔ ∀ i j, ‖at_ v (x i j)‖ ≤ c := by
  rw [finNorm, pi_norm_le_iff_of_nonneg hc, Prod.forall]

theorem le_finNorm (v : Place K) (x : Matrix (Fin n) (Fin n) (Adele K)) (i j : Fin n) : ‖at_ v (x i j)‖ ≤ finNorm v x :=
  (finNorm_le_iff (finNorm_nonneg v x)).1 le_rfl i j

theorem finNorm_add_le (hx : finNorm v x ≤ c) (hy : finNorm v y ≤ c) : finNorm v (x + y) ≤ c :=
  (finNorm_le_iff ((finNorm_nonneg ..).trans hx)).2 fun i j => by
    rw [Matrix.add_apply, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((le_finNorm ..).trans hx) ((le_finNorm ..).trans hy))

theorem finNorm_mul_le {d : ℝ} (hx : finNorm v x ≤ c) (hy : finNorm v y ≤ d) : finNorm v (x * y) ≤ c * d := by
  have hc := (finNorm_nonneg ..).trans hx
  have pos := mul_nonneg hc ((finNorm_nonneg ..).trans hy)
  refine (finNorm_le_iff pos).2 fun i j => ?_
  rw [mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun l _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul ((le_finNorm ..).trans hx) ((le_finNorm ..).trans hy) (norm_nonneg _) hc

theorem finNorm_nsmul (v : Place K) (N : ℕ) (x : Matrix (Fin n) (Fin n) (Adele K)) :
    finNorm v (N • x) = ‖(N : v.adicCompletion K)‖ * finNorm v x := by
  rw [finNorm, finNorm, ← norm_smul]
  congr 1; funext p
  rw [Matrix.smul_apply, map_nsmul, nsmul_eq_mul]; rfl

@[simp] theorem finNorm_neg (v : Place K) (x : Matrix (Fin n) (Fin n) (Adele K)) : finNorm v (-x) = finNorm v x := by
  simp [finNorm, Pi.norm_def]

theorem isIntegral_iff : IsIntegral x ↔ ∀ v, finNorm v x ≤ 1 := by simp only [finNorm_le_iff zero_le_one, IsIntegral]

namespace IsIntegral

theorem le (hx : IsIntegral x) (v : Place K) : finNorm v x ≤ 1 := isIntegral_iff.1 hx v

protected theorem one : IsIntegral (1 : Matrix (Fin n) (Fin n) (Adele K)) := fun v i j => by
  rw [one_apply]; split_ifs <;> simp

protected theorem add (hx : IsIntegral x) (hy : IsIntegral y) : IsIntegral (x + y) :=
  isIntegral_iff.2 fun v => finNorm_add_le (hx.le v) (hy.le v)

protected theorem neg (hx : IsIntegral x) : IsIntegral (-x) := by simpa [isIntegral_iff] using hx

protected theorem mul (hx : IsIntegral x) (hy : IsIntegral y) : IsIntegral (x * y) :=
  isIntegral_iff.2 fun v => (finNorm_mul_le (hx.le v) (hy.le v)).trans_eq (mul_one 1)

protected theorem nsmul (hx : IsIntegral x) (N : ℕ) : IsIntegral (N • x) := isIntegral_iff.2 fun v =>
  finNorm_nsmul v N x ▸ mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one ..) (finNorm_nonneg ..) (hx.le v)

protected theorem transpose (hx : IsIntegral x) : IsIntegral xᵀ := fun v i j => hx v j i

theorem of_sub_one (h : ∀ v, finNorm v (x - 1) ≤ ‖(N : v.adicCompletion K)‖) : IsIntegral x :=
  sub_add_cancel x 1 ▸ (isIntegral_iff.2 fun v => (h v).trans (IsUltrametricDist.norm_natCast_le_one ..)).add .one

end IsIntegral

namespace HasLevel

theorem finNorm_le (hg : HasLevel N g) (v : Place K) : finNorm v (g.val - 1) ≤ ‖(N : v.adicCompletion K)‖ :=
  (finNorm_le_iff (norm_nonneg _)).2 (hg.le v)

theorem of_finNorm (h : ∀ v, finNorm v (g.val - 1) ≤ ‖(N : v.adicCompletion K)‖) (inv : IsIntegral (g⁻¹).val) :
    HasLevel N g :=
  ⟨fun v => (finNorm_le_iff (norm_nonneg _)).1 (h v), inv⟩

theorem integral (hg : HasLevel N g) : IsIntegral g.val := .of_sub_one hg.finNorm_le

theorem one (N : ℕ) : HasLevel N (1 : G K n) := ⟨by simp, .one⟩

theorem mul (hg : HasLevel N g) (hh : HasLevel N h) : HasLevel N (g * h) := by
  refine of_finNorm (fun v => ?_) (hh.inv.mul hg.inv)
  rw [show (g * h).val - 1 = g.val * (h.val - 1) + (g.val - 1) by simp [mul_sub]]
  exact finNorm_add_le ((finNorm_mul_le (hg.integral.le v) (hh.finNorm_le v)).trans_eq (one_mul _)) (hg.finNorm_le v)

theorem symm (hg : HasLevel N g) : HasLevel N g⁻¹ := by
  refine of_finNorm (fun v => ?_) hg.integral
  have := finNorm_mul_le (hg.inv.le v) (hg.finNorm_le v)
  rwa [mul_sub, Units.inv_mul, mul_one, one_mul, ← finNorm_neg, neg_sub] at this

theorem of_dvd (hg : HasLevel M g) (d : N ∣ M) : HasLevel N g := by
  obtain ⟨k, rfl⟩ := d
  refine ⟨fun v i j => (hg.le v i j).trans ?_, hg.inv⟩
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)

theorem conj (hu : HasLevel (N * M ^ 2) u) (h₁ : IsIntegral (M • h.val)) (h₂ : IsIntegral (M • (h⁻¹).val)) :
    HasLevel N (h⁻¹ * u * h) := by
  have key {u : G K n} (hu : HasLevel (N * M ^ 2) u) (v) :
      finNorm v ((h⁻¹ * u * h).val - 1) ≤ ‖(N : v.adicCompletion K)‖ := by
    rw [val_conj_sub_one]
    refine (finNorm_mul_le (finNorm_mul_le le_rfl (hu.finNorm_le v)) le_rfl).trans (le_of_eq_of_le ?_
      (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (h₁.le v) (finNorm_nonneg ..) (h₂.le v))))
    simp only [finNorm_nsmul, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; ring
  refine of_finNorm (key hu) ?_
  rw [show (h⁻¹ * u * h)⁻¹ = h⁻¹ * u⁻¹ * h by group]
  exact .of_sub_one (key hu.symm)

protected theorem dual (hg : HasLevel N g) : HasLevel N (dual g) :=
  ⟨fun v i j => by rw [val_dual, ← transpose_one]; exact hg.symm.le v j i, hg.integral.transpose⟩

theorem mem_ball (hg : HasLevel N g) (hd : displacement g ≤ 1 / 2) (hM : 2 ≤ M) : g ∈ ball K n M := by
  have : (2 : ℝ) ≤ M := mod_cast hM
  exact ⟨⟨hg.integral.nsmul M, by linarith [archNorm_le_displacement g]⟩, hg.inv.nsmul M,
    by linarith [archNorm_le_displacement g⁻¹, displacement_inv_le hd]⟩

end HasLevel

theorem hasLevel_one_iff : HasLevel 1 g ↔ IsIntegral g.val ∧ IsIntegral (g⁻¹).val :=
  ⟨fun h => ⟨h.integral, h.inv⟩, fun h => .of_finNorm
    (fun v => by simpa [sub_eq_add_neg] using (h.1.add IsIntegral.one.neg).le v) h.2⟩

variable (K n) in
def levelGroup (N : ℕ) : Subgroup (G K n) where
  carrier := {g | HasLevel N g}
  one_mem' := .one N
  mul_mem' := .mul
  inv_mem' := .symm

theorem SizeLE.mul (hx : SizeLE N x) (hy : SizeLE M y) : SizeLE (N * M) (x * y) :=
  ⟨smul_mul_smul_comm N x M y ▸ hx.1.mul hy.1, mod_cast archNorm_mul_le_of_le hx.2 hy.2⟩

theorem SizeLE.one (hN : 0 < N) : SizeLE N (1 : Matrix (Fin n) (Fin n) (Adele K)) :=
  ⟨IsIntegral.one.nsmul N, archNorm_one_le.trans (mod_cast hN)⟩

theorem SizeLE.mono (hx : SizeLE N x) (d : N ∣ M) (hM : 0 < M) : SizeLE M x := by
  obtain ⟨k, rfl⟩ := d
  exact mul_one x ▸ hx.mul (.one (Nat.pos_of_mul_pos_left hM))

theorem SizeLE.transpose (hx : SizeLE N x) (hk : n ≤ k) : SizeLE (k * N) xᵀ :=
  ⟨mul_smul k N xᵀ ▸ hx.1.transpose.nsmul k, by grw [archNorm_transpose_le, hx.2, Nat.cast_mul]; gcongr⟩

theorem one_mem_ball (hN : 0 < N) : 1 ∈ ball K n N := ⟨.one hN, .one hN⟩

theorem inv_mem_ball (hg : g ∈ ball K n N) : g⁻¹ ∈ ball K n N := hg.symm

theorem mul_mem_ball (hg : g ∈ ball K n N) (hh : h ∈ ball K n M) : g * h ∈ ball K n (N * M) :=
  ⟨hg.1.mul hh.1, mul_comm M N ▸ hh.2.mul hg.2⟩

theorem ball_mono (d : N ∣ M) (hM : 0 < M) : ball K n N ⊆ ball K n M := fun _ h => ⟨h.1.mono d hM, h.2.mono d hM⟩

theorem ball_pow_mono (hN : 0 < N) {a b : ℕ} (h : a ≤ b) : ball K n (N ^ a) ⊆ ball K n (N ^ b) :=
  ball_mono (pow_dvd_pow N h) (pow_pos hN b)

theorem dual_mem_ball (hg : g ∈ ball K n N) (hk : n ≤ k) : dual g ∈ ball K n (k * N) :=
  ⟨hg.2.transpose hk, hg.1.transpose hk⟩

theorem one_mem_near (N : ℕ) : 1 ∈ near K n N := ⟨.one N, by simp⟩

theorem near_anti (d : N ∣ M) (hM : 0 < M) : near K n M ⊆ near K n N := fun u h =>
  ⟨h.1.of_dvd d, (mul_le_mul_of_nonneg_right (mod_cast Nat.le_of_dvd hM d) (displacement_nonneg u)).trans h.2⟩

theorem displacement_le_half (hu : u ∈ near K n N) (hN : 2 ≤ N) : displacement u ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ N := mod_cast hN
  nlinarith [hu.2, displacement_nonneg u]

theorem near_subset_ball (hN : 2 ≤ N) (hM : 2 ≤ M) : near K n N ⊆ ball K n M :=
  fun _ h => h.1.mem_ball (displacement_le_half h hN) hM

theorem inv_mem_near (hu : u ∈ near K n (N * k)) (hN : 0 < N) (hk : 2 ≤ k) : u⁻¹ ∈ near K n N := by
  refine ⟨hu.1.symm.of_dvd (dvd_mul_right ..), le_trans ?_ hu.2⟩
  have := displacement_nonneg u
  grw [displacement_inv_le (displacement_le_half hu (by nlinarith)), Nat.cast_mul, mul_assoc]
  gcongr; exact mod_cast hk

theorem mul_mem_near (hg : g ∈ near K n (N * k)) (hh : h ∈ near K n (N * k)) (hN : 0 < N) (hk : 3 ≤ k) :
    g * h ∈ near K n N := by
  have le {u} (hu : u ∈ near K n (N * k)) : N * 3 * displacement u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mod_cast Nat.mul_le_mul_left N hk) (displacement_nonneg u)).trans hu.2
  have : displacement (g * h) ≤ displacement g + 2 * displacement h := by
    nlinarith [displacement_mul_le g h, displacement_le_half hg (by nlinarith), displacement_nonneg h]
  exact ⟨(hg.1.mul hh.1).of_dvd (dvd_mul_right ..), by grw [this]; linarith [le hg, le hh]⟩

theorem conj_mem_near (hu : u ∈ near K n (N * M ^ 2)) (hh : h ∈ ball K n M) : h⁻¹ * u * h ∈ near K n N :=
  ⟨hu.1.conj hh.1.1 hh.2.1, le_trans (by grw [displacement_conj_le hh]; push_cast; linarith) hu.2⟩

end FontaineMazurTheory.Automorphy
