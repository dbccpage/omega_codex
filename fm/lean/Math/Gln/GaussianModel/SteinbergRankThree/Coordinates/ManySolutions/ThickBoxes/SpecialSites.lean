import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.SmallIntegers
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter Half NumberField Matrix Module GaussianFoundations.Ideles

variable [Datum]

theorem exists_multiplier : ∃ C : ℕ, ∀ m : ℕ, ∃ (B : ℕ) (t : 𝓞 E), ℓ ^ m ≤ B ^ finrank ℚ E ∧ B ^ finrank ℚ E ≤ 2 ^ finrank ℚ E * ℓ ^ m ∧
    t ≠ 0 ∧ house (t : E) ≤ C * B ∧ ‖embL t‖ ≤ ((ℓ : ℝ) ^ m)⁻¹ := by
  obtain ⟨C, h⟩ := exists_intBox E
  refine ⟨2 * C, fun m => ?_⟩
  obtain ⟨n, a, b⟩ := exists_nat_pow_near (Nat.one_le_pow m ℓ (Fact.out : ℓ.Prime).pos) (Nat.one_lt_two_pow (finrank_pos (R := ℚ) (M := E)).ne')
  rw [pow_right_comm] at b
  obtain ⟨P, c, s⟩ := h (2 ^ (n + 1))
  let f (t : 𝓞 E) : ℤ_[ℓ] := ⟨embL t, (norm_embL _).trans_le (isIntegral_iff.1 t.2 _)⟩
  obtain ⟨x, p, y, q, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := P) (t := .univ) (f := fun t => PadicInt.toZModPow m (f t))
    (by simpa [c]) (by simp)
  refine ⟨_, x - y, b.le, by grw [pow_right_comm, pow_succ', a], sub_ne_zero.2 ne, ?_, ?_⟩
  · have := (norm_sub_le ..).trans (add_le_add (s x p) (s y q))
    simpa [house, two_mul, add_mul] using this
  · have := (PadicInt.norm_le_pow_iff_mem_span_pow (f x - f y) m).2 (by rwa [← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff])
    rw [_root_.zpow_neg, zpow_natCast] at this; simp only [map_sub]; exact this

theorem exists_integral_coords {V : Set Addr} (hV : IsCompact V) : ∃ N C : ℕ, N ≠ 0 ∧ ∀ (m : ℕ) (t : 𝓞 E) (a : D), ‖embL t‖ ≤ ((ℓ : ℝ) ^ m)⁻¹ →
    matL a ∈ matricesWithRowsInSubgroup m → addr a ∈ V → ∀ i, IsIntegral ℤ (N * (t * basisD.repr a i)) ∧ house (basisD.repr a i) ≤ C := by
  classical
  let z (i) (p : Addr × M3 ℚ_[ℓ]) := scalEquiv.symm (Alg.coords p.1 i, coordsL p.2 i)
  have c := isCompact_iUnion fun i => (hV.prod (isCompact_closedBall (0 : ℚ_[ℓ]) 1).matrix).image (f := z i) (by fun_prop)
  obtain ⟨N, n, int⟩ := Automorphic.Tate.exists_denominator_compact c
  obtain ⟨C, l⟩ := c.exists_bound_of_continuousOn (f := arch) (Continuous.continuousOn (by fun_prop))
  refine ⟨N, ⌈C⌉₊, n, fun m t a s h v i => ?_⟩
  have k (j l) : (embL t • matL a) j l ∈ Metric.closedBall 0 1 := by
    grw [mem_closedBall_zero_iff, Matrix.smul_apply, norm_smul, s, norm_le_pi_norm (matL a j), mem_rowBall_iff_norm_le.1 (h j)]; exact inv_mul_le_one
  replace int := mem_integral.1 (int _ (Set.mem_iUnion.2 ⟨i, (addr a, embL t • matL a), ⟨v, k⟩, rfl⟩))
  replace l := l _ (Set.mem_iUnion.2 ⟨i, (addr a, embL t • matL a), ⟨v, k⟩, rfl⟩)
  refine ⟨isIntegral_iff.2 fun w => .trans ?_ (int w), (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_⟩
  · obtain rfl | ne := eq_or_ne w lam
    · simp only [z, map_mul, norm_mul, map_natCast, scalEquiv_symm_apply, map_add, Away.ev_adele, zero_add, ev_adeleAt, norm_completionEquiv_symm, ← norm_embL]
      simp
    · simp only [z, map_mul, norm_mul, map_natCast, scalEquiv_symm_apply, map_add, ev_adeleAt_ne ne, add_zero, ← Away.fin_apply ne, Alg.coords_apply,
        Alg.repr_of, Away.fin_algebraMap]
      gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (isIntegral_iff.1 t.2 w)
  · have e : arch (z i (addr a, embL t • matL a)) = mixedEmbedding E (basisD.repr a i) := by
      simp [z, scalEquiv_symm_apply, ← Away.inf_apply, Alg.coords_apply]
    grw [← Nat.le_ceil, ← l, e, mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (.mk φ)) (by simp)

theorem exists_rational (x : Special) : ∃ (ξ : D ≃ₗ[E] (Fin 3 → x.F)) (M : M3 Cl), M.det ≠ 0 ∧ ∀ a, M *ᵥ site x.pt.vec (matL a) = x.eig ∘ ξ a := by
  let g (b : Fin 3 → M3 ℚ_[ℓ]) : M3 Cl := .of fun i j => site x.pt.vec (b j) i
  have c : Continuous g := continuous_matrix fun i j => by simp only [g, of_apply, site_apply, dot_apply]; fun_prop
  have one : g (fun j => single j 2 1) = 1 := by ext i j; simp [g, site_apply, dot_apply, Fin.sum_univ_three, single_apply, one_apply, eq_comm]
  obtain ⟨b, n : (g fun j => matL (b j)).det ≠ 0⟩ := (DenseRange.piMap fun _ : Fin 3 => denseRange_matL).exists_mem_open
    (isOpen_ne (x := 0) |>.preimage c.matrix_det) ⟨fun j => single j 2 1, by simp [one]⟩
  let e : (Fin 3 → x.F) →ₗ[E] D := ∑ i, LinearMap.mulLeft E (b i) ∘ₗ x.incl.toLinearMap ∘ₗ .proj i
  have k (δ a i) : site x.pt.vec (matL (δ * x.incl a)) i = x.eig a * site x.pt.vec (matL δ) i := x.form_mul_incl δ a i
  have s (c) : (g fun j => matL (b j))⁻¹ *ᵥ site x.pt.vec (matL (e c)) = x.eig ∘ c := by
    rw [show site x.pt.vec (matL (e c)) = (g fun j => matL (b j)) *ᵥ (x.eig ∘ c) by funext i; simp [-map_mul, e, g, k, mulVec, dotProduct, mul_comm],
      mulVec_mulVec, nonsing_inv_mul _ n.isUnit, one_mulVec]
  have inj : Function.Injective e := fun c d h => x.eig.injective.comp_left (by dsimp only; rw [← s, h, s])
  let ξ := LinearEquiv.ofBijective e ⟨inj, (e.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, finrank_D])).1 inj⟩
  exact ⟨ξ.symm, _, (isUnit_nonsing_inv_det _ n.isUnit).ne_zero, ξ.surjective.forall.2 fun c => by rw [ξ.symm_apply_apply]; exact s c⟩

theorem exists_coords (x : Special) {V : Set Addr} (hV : IsCompact V) (b : Fin 3 → D) : ∃ C > (0 : ℝ), ∀ᶠ 𝕜 : Coef in atTop,
    (∀ y, x.eig y ∈ 𝕜) ∧ (∀ j, x.pt.vec j ∈ 𝕜) ∧ ∀ m : ℕ, ∃ (B : ℕ) (ξ : D ≃+ (Fin 3 → x.F)) (M : Matrix (Fin 3) (Fin 3) Cl),
      ℓ ^ (3 * m) ≤ B ^ finrank ℚ x.F ∧ (B : ℝ) ^ finrank ℚ x.F ≤ C * ℓ ^ (3 * m) ∧ M.det ≠ 0 ∧ (∀ i j, M i j ∈ 𝕜) ∧
      (∀ a, M *ᵥ site x.pt.vec (matL a) = x.eig ∘ ξ a) ∧
      ∀ a, matL a ∈ matricesWithRowsInSubgroup m → addr a ∈ V → ∀ β ∈ insert 1 (Set.range b), ∀ j, IsIntegral ℤ (ξ (a * β) j) ∧ house (ξ (a * β) j) ≤ B := by
  classical
  obtain ⟨ξ, M, det, pos⟩ := exists_rational x
  obtain ⟨C₁, mul⟩ := exists_multiplier
  obtain ⟨N, C₂, n, int⟩ := exists_integral_coords hV
  let y (p : ↑(insert 1 (Set.range b)) × Fin 3 × Fin 9) := ξ (basisD p.2.2 * p.1) p.2.1
  obtain ⟨k, k₀, ints⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image y)
  obtain ⟨C₃, le⟩ := Finite.exists_le fun p => ⌈house (k • y p)⌉₊
  let C := 9 * (N * C₁ * C₂ * C₃) + 1
  have dim : finrank ℚ x.F = finrank ℚ E * 3 := by rw [← finrank_mul_finrank ℚ E x.F, x.finrank]
  refine ⟨(C * 2) ^ finrank ℚ x.F, by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun j => Coef.eventually_mem (x.pt.vec j), eventually_all.2 fun i => eventually_all.2 fun j => Coef.eventually_mem (M i j)]
    with 𝕜 vec mem
  have eig (y) : x.eig y ∈ 𝕜 := show ∑ i, _ ∈ 𝕜 from sum_mem fun i _ => 𝕜.field.smul_mem (vec i)
  refine ⟨eig, vec, fun m => ?_⟩
  obtain ⟨B, t, lo, hi, t₀, small, near⟩ := mul m
  let s : x.F := k * algebraMap E x.F (N * t)
  have s₀ : s ≠ 0 := mul_ne_zero (mod_cast k₀) ((map_ne_zero _).2 (by simp [n, t₀]))
  refine ⟨C * B, ξ.toAddEquiv.trans (DistribMulAction.toAddEquiv₀ _ s s₀), x.eig s • M, ?_, ?_, by simp [s₀, det], fun i j => mul_mem (eig s) (mem i j),
    fun a => by rw [smul_mulVec, pos]; exact funext fun j => (map_mul x.eig s _).symm, fun a h v β hβ j => ?_⟩
  · grw [pow_mul', lo, dim, pow_mul]; gcongr; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · norm_cast; grw [mul_pow, mul_pow, mul_assoc, dim, pow_mul B, hi]; exact le_of_eq (by ring)
  have e : s * ξ (a * β) j = ∑ i, algebraMap E x.F (N * (t * basisD.repr a i)) * k • y (⟨β, hβ⟩, j, i) := by
    nth_rw 1 [← basisD.sum_repr a]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [s, y, zsmul_eq_mul, map_mul]; rw [Algebra.smul_def]; ring
  have up (c : E) : house (algebraMap E x.F c) ≤ house c :=
    (pi_norm_le_iff_of_nonneg (house_nonneg _)).2 fun φ => norm_embedding_le_house c (φ.comp (algebraMap E x.F))
  change IsIntegral ℤ (s * ξ (a * β) j) ∧ house (s * ξ (a * β) j) ≤ _
  specialize int m t a near h v
  rw [e]; refine ⟨.sum _ fun i _ => (int i).1.algebraMap.mul (ints _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
  refine (house_sum_le_sum_house ..).trans ((Finset.sum_le_card_nsmul _ _ (N * (C₁ * B * C₂) * C₃ : ℝ) fun i _ => ?_).trans (by simp [C]; linarith [B.cast_nonneg (α := ℝ)]))
  refine (house_mul_le ..).trans (mul_le_mul ?_ (Nat.ceil_le.1 (le _)) (house_nonneg _) (by positivity))
  grw [up, house_nat_mul, house_mul_le, mul_le_mul small (int i).2 (house_nonneg _) (by positivity)]

end SteinbergRankThree.Coordinates.Many.Thick
