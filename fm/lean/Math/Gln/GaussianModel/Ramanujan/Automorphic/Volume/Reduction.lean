import Gln.GaussianModel.Ramanujan.Automorphic.Volume.NoShortVectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles Matrix Automorphic.Tate Module
open scoped Classical

namespace Volume
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {g : GA n E} {m : Fin n → ℤ}

def Fits (g : GA n E) (m : Fin n → ℤ) : Prop := ∀ i j, g i j ∈ cube E (2 ^ m i)

structure Least (g : GA n E) (m : Fin n → ℤ) : Prop where
  fits : Fits g m
  le (γ m') : Fits (global γ * g) m' → ∑ i, m i ≤ ∑ i, m' i

theorem row_global_mul (γ : GL (Fin n) E) (g : GA n E) (i) : (global γ * g) i = rat (γ i) ᵥ* g.1 := rfl

theorem exists_multiple (g : GA n E) : ∃ N k : ℕ, N ≠ 0 ∧ ∀ i j, N * g i j ∈ cube E (2 ^ k) := by
  choose N ne h using fun p : Fin n × Fin n => exists_nat_mul_integral (g p.1 p.2)
  obtain ⟨R, l⟩ := Finite.exists_le fun p : Fin n × Fin n => ‖arch (((∏ p, N p : ℕ) : Adele E) * g p.1 p.2)‖
  obtain ⟨k, b⟩ := pow_unbounded_of_one_lt R one_lt_two
  refine ⟨∏ p, N p, k, Finset.prod_ne_zero_iff.2 fun p _ => ne p, fun i j => ⟨(l (i, j)).trans b.le, ?_⟩⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem ..) (h (i, j))

theorem exists_lower (g : GA n E) : ∃ b, ∀ γ m, Fits (global γ * g) m → ∀ i, b ≤ m i := by
  obtain ⟨N, k, ne, h⟩ := exists_multiple g⁻¹
  refine ⟨-(n + k), fun γ m f i => not_lt.1 fun l => γ.det_ne_zero (det_eq_zero_of_row_eq_zero i fun j => ?_)⟩
  refine (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 ne)).1 (eq_zero_of_mem_cube (r := n * (2 ^ m i * 2 ^ k)) ?_ ?_)
  · simpa only [dotProduct, mul_left_comm _ (N : Adele E), ← Finset.mul_sum, ← mul_apply, ← Units.val_mul, mul_inv_cancel_right,
      map_mul, map_natCast, GeneralLinearGroup.map_apply] using dot_mem_cube (f i) (h · j)
  · grw [show (n : ℝ) ≤ 2 ^ n from mod_cast Nat.lt_two_pow_self.le]
    simp only [← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)]
    exact zpow_lt_one_of_neg₀ one_lt_two (by omega)

theorem exists_least (g : GA n E) : ∃ γ m, Antitone m ∧ Least (global γ * g) m := by
  obtain ⟨b, l⟩ := exists_lower g
  obtain ⟨N, k, ne, h⟩ := exists_multiple g
  obtain ⟨_, ⟨γ, m, f, rfl⟩, o⟩ := Int.exists_least_of_bdd (P := fun s => ∃ γ m, Fits (global γ * g) m ∧ ∑ i, m i = s)
    ⟨∑ _ : Fin n, b, fun s ⟨γ, m, f, e⟩ => e ▸ Finset.sum_le_sum fun i _ => l γ m f i⟩
    ⟨_, GeneralLinearGroup.scalar _ (.mk0 (N : E) (mod_cast ne)), fun _ => k, fun i j => by simpa [← diagonal_natCast] using h i j, rfl⟩
  obtain ⟨σ, a⟩ : ∃ σ : Equiv.Perm (Fin n), Antitone (m ∘ σ) := ⟨_, fun i j l => neg_le_neg_iff.1 (Tuple.monotone_sort (-m) l)⟩
  obtain ⟨β, e⟩ : ∃ β : GL (Fin n) E, ∀ i, β i = γ (σ i) :=
    ⟨.mkOfDetNeZero (γ.1.submatrix σ id) (by simp [det_permute, γ.det_ne_zero]), fun _ => rfl⟩
  refine ⟨β, _, a, fun i => by simpa only [row_global_mul, e, Function.comp] using f (σ i), fun δ m' f' => ?_⟩
  rw [← mul_assoc, ← map_mul] at f'
  exact (Equiv.sum_comp σ m).trans_le (o _ ⟨_, _, f', rfl⟩)

theorem Least.exchange (h : Least g m) (x : Fin n → E) (i) (s : ∀ j, (rat x ᵥ* g.1) j ∈ cube E (2 ^ m i * 2⁻¹)) : x i = 0 := by
  by_contra ne
  have := h.le (.mkOfDetNeZero (updateRow 1 i x) (by simpa [← cramer_transpose_apply])) (m - Pi.single i 1) fun k j => by
    obtain rfl | o := eq_or_ne k i
    · rw [row_global_mul]; simpa [zpow_sub_one₀] using s j
    · simpa [o, mul_apply, one_apply] using h.fits k j
  simp at this

theorem exists_top (m : Fin n → ℤ) {x : Fin n → E} (h : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ k, x k = 0 ∨ m k ≤ m i := by
  simpa [or_iff_not_imp_left] using Set.exists_max_image {i | x i ≠ 0} m (Set.toFinite _) (Function.ne_iff.1 h)

theorem Least.round {c : GA n E} (h : Least (torus E (fun i => m i * Real.log 2) * c) m) : Round c := by
  generalize e : torus E _ * c = g at h
  have a (i j) : arch (g i j) = (2 : ℝ) ^ m i • arch (c i j) := by
    simp [← e, coe_torus, Algebra.smul_def, ← Real.log_zpow, Real.exp_log, zpow_pos]
  have b (v i j) : ev v (g i j) = ev v (c i j) := by simp [← e, coe_torus]
  refine ⟨fun i j => ⟨?_, fun v => b v i j ▸ (h.fits i j).2 v⟩, fun x p q => ?_, fun x p q => ?_⟩
  · simpa [a, norm_smul, zpow_pos] using (h.fits i j).1
  all_goals by_contra ne; obtain ⟨i, ne, top⟩ := exists_top m ne
  · refine ne (h.exchange x i fun j => ⟨(norm_arch_sum (r := (2 * (n + 1) : ℝ)⁻¹ * 2 ^ m i) fun k => ?_).trans ?_, fun v => ?_⟩)
    · obtain z | l := top k
      · simp only [rat_apply, z, map_zero, zero_mul, norm_zero]; positivity
      · grw [map_mul, norm_mul_le, p k, (h.fits k j).1, l]; simp
    · field_simp; simp
    · simpa only [vecMul, dotProduct, map_sum, map_mul, b] using q j v
  · let y (k) := (2 ^ (m i - m k).toNat : ℕ) * x k
    have e (k) : rat y k = (2 ^ (m i - m k).toNat : ℕ) • rat x k := by simp [y, map_ofNat]
    refine absurd (h.exchange y i fun j => ⟨?_, sum_mem fun k _ => mul_mem (e k ▸ nsmul_mem (p k) _) (h.fits k j).2⟩) (by simpa [y])
    suffices arch ((rat y ᵥ* g.1) j) = (2 : ℝ) ^ m i • arch ((rat x ᵥ* c.1) j) by grw [this, norm_smul_of_nonneg (by positivity), q j]
    simp only [vecMul, dotProduct, map_sum, Finset.smul_sum, map_mul, a, e, map_nsmul]
    refine Finset.sum_congr rfl fun k _ => (top k).elim (fun z => by simp [z]) fun l => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_mul_smul_comm, Nat.cast_pow, ← zpow_natCast, Nat.cast_two, ← zpow_add₀ two_ne_zero]
    congr 2; omega

def corner {R : Type} [CommRing R] (i : Fin n) : Rˣ →* GL (Fin n) R :=
  Units.map ((diagonalRingHom _ R).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => R) i))

theorem coe_corner {R : Type} [CommRing R] (i : Fin n) (x : Rˣ) : (corner i x).1 = diagonal (Pi.mulSingle i x.1) := rfl

@[simp] theorem det_corner {R : Type} [CommRing R] (i : Fin n) (x : Rˣ) : (corner i x).det = x := Units.ext (by simp [coe_corner])

theorem continuous_corner {R : Type} [CommRing R] [TopologicalSpace R] (i : Fin n) : Continuous (corner (R := R) i) :=
  .units_map _ (.matrix_diagonal (continuous_mulSingle (A := fun _ => R) i))

theorem map_corner {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) (x : Rˣ) :
    GeneralLinearGroup.map f (corner i x) = corner i (Units.map f x) := by
  ext; simp [coe_corner, diagonal_apply, Pi.mulSingle_apply, apply_ite f]

variable (n E) in
theorem exists_shift [NeZero n] : ∃ s : GA n E → ℝ, Continuous s ∧
    ∀ (γ : GL (Fin n) E) t c, (global γ * torus E t * c).det = 1 → n * s c = ∑ i, t i := by
  refine ⟨fun c => -Real.log (inorm c.det) / (finrank ℚ E * n),
    ((continuous_inorm.comp' GeneralLinearGroup.continuous_det).log fun _ => (inorm_pos _).ne').neg.div_const _, fun γ t c d => ?_⟩
  have o : inorm (global γ).det = 1 := by rw [GeneralLinearGroup.map_det]; exact inorm_diag _
  have := congrArg (fun x => Real.log (inorm x)) d
  simp only [map_mul, o, det_torus, one_mul, inorm_dilate, map_one, Real.log_one, Real.log_mul (Real.exp_ne_zero _) (inorm_pos _).ne',
    Real.log_exp] at this
  have p := finrank_pos (R := ℚ) (M := E)
  have q := NeZero.pos n
  field_simp; linarith

end Volume

open Volume
variable (n : ℕ) (E : Type) [Field E] [NumberField E]

theorem reduction : ∃ C : Set (GA n E), IsCompact C ∧ ∀ g, ∃ γ t, Antitone t ∧ ∃ c ∈ C, g = global γ * torus E t * c := by
  obtain ⟨C, k, h⟩ := Volume.exists_round n E
  refine ⟨C, k, fun g => ?_⟩
  obtain ⟨γ, m, a, l⟩ := exists_least g
  obtain ⟨c, e⟩ := mul_left_surjective (torus E fun i => m i * Real.log 2) (global γ * g)
  exact ⟨γ⁻¹, fun i => m i * Real.log 2, fun i j l => by dsimp; grw [a l], c, h c (e ▸ l).round, by simp [mul_assoc, e]⟩

theorem reductionSL : ∃ C : Set (AdelicSpecialLinear n E), IsCompact C ∧ ∀ g, ∃ γ t h, Antitone t ∧ ∃ c ∈ C, g = globalSL γ * torusSL E t h * c := by
  obtain rfl | _ := eq_zero_or_neZero n
  · exact ⟨{1}, isCompact_singleton, fun g => ⟨1, 0, rfl, antitone_const, 1, rfl, Subsingleton.elim ..⟩⟩
  obtain ⟨C, k, h⟩ := reduction n E
  obtain ⟨s, cs, o⟩ := exists_shift n E
  have cf : Continuous fun c => torus E (fun _ => s c) * c := by fun_prop
  have cc : Continuous fun c : GA n E => corner 0 c.det⁻¹ * c := .fun_mul ((continuous_corner 0).comp' (by fun_prop)) continuous_id'
  refine ⟨_, SpecialLinearGroup.isClosedEmbedding_toGL.isCompact_preimage ((k.image cf).image cc), fun g => ?_⟩
  obtain ⟨γ, t, a, c, m, e⟩ := h g
  have d : (global γ * torus E t * c).det = 1 := by simp [← e]
  replace o := o γ t c d
  have z : ∑ i, (t i - s c) = 0 := by simp [o]
  have i : (torus E (fun _ => s c) * c).det⁻¹ = (global γ).det := inv_eq_of_mul_eq_one_left (by simpa [det_torus, o, mul_assoc] using d)
  obtain ⟨δ, u⟩ : γ * (corner 0 γ.det)⁻¹ ∈ SpecialLinearGroup.toGL.range := by simp [SpecialLinearGroup.range_toGL_eq_ker_det]
  have b : (globalSL δ).toGL = global δ.toGL := Units.ext rfl
  refine ⟨δ, _, z, fun i j l => by simpa using a l, (globalSL δ * torusSL E _ z)⁻¹ * g, ⟨_, ⟨c, m, rfl⟩, ?_⟩, (mul_inv_cancel_left ..).symm⟩
  have w (t x) : Commute (corner 0 x) (torus (n := n) E t) := Units.ext (commute_diagonal ..)
  beta_reduce
  rw [i, map_mul SpecialLinearGroup.toGL, map_inv, eq_inv_mul_iff_mul_eq, map_mul, b, u, toGL_torusSL, e]
  simp only [map_mul, map_inv, map_corner, GeneralLinearGroup.map_det, mul_assoc, ← (w _ _).left_comm, inv_mul_cancel_left]
  simp [← mul_assoc, ← torus_add, Pi.add_def]

end RamanujanBound.Cusp
