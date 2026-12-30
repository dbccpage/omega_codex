import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix

variable [Datum] {σ : Scale} {α : Type} {𝕜 : Coef} {z : Fin 3 → Cl} {m : σ → ℕ} {B w : ℝ}

theorem shifted_binom₃ (z : Fin 3 → Cl) (m a k) : shifted (site z a) (binom₃ z m k) = .C (denominatorInv z m k) * monic z m a k := by
  simp only [binom₃, binom, denominatorInv, monic, map_prod, ← Finset.prod_mul_distrib, ← dot_apply]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ => ?_
  simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq, shifted_C, shifted_X, site_apply, add_sub_assoc]

open Classical in
theorem point_apply (A : α → Addr → ℝ) (a i r k) : point z m w A a i r k =
    if r ∈ jetsOf (m i) (σ.N i) (A a) then (shifted (site z (matL r.1)) (binom₃ z (m i) fun j => k j)).coeff r.2 else 0 := by
  simp only [shifted_binom₃, MvPolynomial.coeff_C_mul]; rfl

open Classical in
theorem point_mulVec (A : α → Addr → ℝ) (a i x r) : (point z m w A a i *ᵥ x) r =
    if r ∈ jetsOf (m i) (σ.N i) (A a) then (shifted (site z (matL r.1)) (poly z i x)).coeff r.2 else 0 := by
  simp only [mulVec, dotProduct, point_apply]
  split
  · simp [poly, Fintype.linearCombination_apply, MvPolynomial.coeff_sum, mul_comm]
  · simp

theorem exists_bound (B w : ℝ) : ∃ C ≥ 0, ∀ {m : σ → ℕ}, (σ.Poly fun i => ℓ ^ m i) → ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → Cl, HasBoundedDistortion z B →
    ∀ a ∈ matricesWithRowsInSubgroup (m i), ∀ (k : Idx m w i) d, ‖denominatorInv z (m i) (fun j => k j) * (monic z (m i) a fun j => k j).coeff d‖ ≤ exp (C * σ.N i) := by
  refine ⟨|3 * w * (B * 1) ^ 3| + 1, by positivity, fun {m} P => ?_⟩
  filter_upwards [eventually_size_poly_le Cl P zero_le_one ((le_abs_self (3 * w * (B * 1) ^ 3)).trans_lt (lt_add_one _))] with i h z b a c k d
  have := size_one_le_iff.1 (h z b (Pi.single k 1)) a c d
  rwa [Pi.norm_single, norm_one, mul_one (exp _), poly, Fintype.linearCombination_apply_single, one_smul, shifted_binom₃, MvPolynomial.coeff_C_mul] at this

theorem exists_atMost (B w : ℝ) : ∃ C ≥ 0, ∀ {m : σ → ℕ} {z α} (A : α → Addr → ℝ), (σ.Poly fun i => ℓ ^ m i) → HasBoundedDistortion z B →
    AtMost (point z m w A) C := by
  obtain ⟨C, p, h⟩ := exists_bound (σ := σ) B w
  refine ⟨C, p, fun A P b => (h P).mono fun i h a r k => ?_⟩
  simp only [point, jetTestFamily, of_apply]
  split_ifs with c
  · exact h _ b _ c.1 k _
  · simpa using (exp_pos _).le

theorem site_mem (k : ∀ j, z j ∈ 𝕜) (a j) : site z a j ∈ 𝕜 := by
  rw [site_apply, dot_apply]; exact sum_mem fun i _ => 𝕜.field.smul_mem (k i)

theorem exists_map_shifted (h : ∀ j, z j ∈ 𝕜) (m a k) :
    ∃ q : Pol 𝕜.field, q.map (𝕜.field.val : 𝕜.field →+* Cl) = shifted (site z a) (binom₃ z m k) := by
  refine ⟨shifted (site (fun j => ⟨z j, h j⟩) a) (binom₃ (fun j => ⟨z j, h j⟩) m k), ?_⟩
  rw [map_shifted, map_binom₃]; congr 2

theorem point_mem (A : α → Addr → ℝ) (h : ∀ j, z j ∈ 𝕜) (a i r k) : point z m w A a i r k ∈ 𝕜 := by
  obtain ⟨q, e⟩ := exists_map_shifted h (m i) (matL r.1) fun j => k j
  rw [point_apply, ← e, MvPolynomial.coeff_map]
  split
  exacts [(q.coeff r.2).2, zero_mem _]

theorem over_point (A : α → Addr → ℝ) (P : σ.Poly fun i => ℓ ^ m i) (p : 0 < w) (h : HasBoundedDistortion z B) (k : ∀ j, z j ∈ 𝕜) : Over 𝕜 (point z m w A) :=
  ⟨(hasSize_idx P p.le).poly, (hasSize_idx P p.le).nonempty (by positivity), (exists_atMost B w).imp fun _ c => c.2 A P h,
    .of_forall fun _ _ _ _ => point_mem A k ..⟩

theorem exists_coef (z : Fin 3 → Cl) : ∃ 𝕜 : Coef, ∀ j, z j ∈ 𝕜 := (eventually_all.2 fun j => Coef.eventually_mem (z j)).exists

theorem exists_ncard_sites_le {V : Set Addr} (c : IsCompact V) :
    ∃ C : ℝ, ∀ m, {a : D | matL a ∈ matricesWithRowsInSubgroup m ∧ addr a ∈ V}.ncard ≤ C * ℓ ^ (9 * m) := by
  obtain ⟨f, one, -, s, b⟩ := exists_continuous_one_zero_of_isCompact c isClosed_empty (Set.disjoint_empty _)
  obtain ⟨C, h⟩ := (tendsto_sum_sites f.continuous s).bddAbove_range
  refine ⟨C, fun m => le_trans ?_ ((div_le_iff₀ (pow_pos (mod_cast ell_pos) _)).1 (h ⟨m, rfl⟩))⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := (finite_sites s m).toFinset) fun n => by simpa using fun _ => subset_tsupport _ n,
    Set.ncard_eq_toFinset_card _ (finite_sites c m)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := (finite_sites c m).toFinset) ?_ fun _ _ _ => (b _).1)
  · rw [Finset.sum_congr rfl fun a k => one ((Set.Finite.mem_toFinset _).1 k).2]; simp
  · exact Set.Finite.toFinset_subset_toFinset.2 fun a k => ⟨k.1, subset_tsupport _ (by simp [one k.2])⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Finite α] (Y : α → K.Sub Unit)

theorem exists_length_le {V : Set Addr} (c : IsCompact V) (H B M : ℝ) (p : 0 < w) (n : 0 ≤ M) : ∃ η > 0,
    ∀ (m : ℕ) {z} {A A' : α → Addr → ℝ}, HasBoundedDistortion z B → Window V H A → (∀ a u, 0 < A a u → A a u ≤ A' a u + η) →
      length Y M (point z (fun _ : σ => m) w A) ≤ length Y M (point z (fun _ => m) w A') + 1 := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨C, C₀, most⟩ := exists_atMost (σ := σ) B w
  obtain ⟨S, sites⟩ := exists_ncard_sites_le c
  obtain ⟨h, hH⟩ := exists_nat_ge H
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt (a := (M + C + 1)⁻¹ * w ^ 3) (by positivity) (2 * Fintype.card α * S * h ^ 2)
  refine ⟨η, η₀, fun m z A A' b win l => ?_⟩
  obtain ⟨𝕜, k⟩ := exists_coef z
  have P : σ.Poly fun _ => ℓ ^ m := .const _
  refine (length_le_add Y (ε := (M + C + 1)⁻¹) (over_point A P p b k) (over_point A' P p b k) (most A P b) (by positivity) ?_).trans
    (add_le_add le_rfl (inv_mul_le_one_of_le₀ (by linarith) (by positivity)))
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp σ.tendsto_N |>.const_mul_atTop η₀).eventually_ge_atTop 1] with i (big : 1 ≤ η * σ.N i)
  let T := (Finset.univ : Finset α) ×ˢ (finite_sites c m).toFinset ×ˢ Finset.range (h * σ.N i) ×ˢ Finset.range (h * σ.N i) ×ˢ Finset.range ⌈η * σ.N i⌉₊
  refine ⟨T.image fun (a, d, s, t, e) => point z (fun _ => m) w A a i (d, Finsupp.equivFunOnFinite.symm ![s, t, ⌈A a (addr d) * σ.N i⌉₊ - 1 - e - s - t]),
    ?_, Finset.forall_mem_image.2 fun _ _ _ => point_mem A k .., fun a x _ zero le r => ?_⟩
  · have e : (⌈η * σ.N i⌉₊ : ℝ) ≤ 2 * η * σ.N i := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans big)]
    have s := sites m
    rw [Set.ncard_eq_toFinset_card _ (finite_sites c m)] at s
    have := (Nat.cast_nonneg _).trans s
    calc _ ≤ (T.card : ℝ) := mod_cast Finset.card_image_le
      _ ≤ Fintype.card α * (S * ℓ ^ (9 * m) * (h * σ.N i * (h * σ.N i * (2 * η * σ.N i)))) := by
        simp only [T, Finset.card_product, Finset.card_range, Finset.card_univ, Nat.cast_mul]; gcongr
      _ = 2 * Fintype.card α * S * h ^ 2 * η * (unitDeg (fun _ => m) i : ℝ) ^ 3 := by simp only [unitDeg]; push_cast; ring
      _ ≤ (M + C + 1)⁻¹ * (w * unitDeg (fun _ => m) i) ^ 3 := by rw [mul_pow, ← mul_assoc]; gcongr
      _ ≤ _ := by simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; gcongr; exact Nat.le_ceil _
  · by_cases j : r ∈ jetsOf m (σ.N i) (A a)
    swap; simpa [point_mulVec, j] using (exp_pos _).le
    by_cases j' : r ∈ jetsOf m (σ.N i) (A' a)
    · simpa only [point_mulVec, j, j'] using le r
    have N : (0 : ℝ) ≤ σ.N i := Nat.cast_nonneg _
    have pos : 0 < A a (addr r.1) := pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt j.2) N
    have d : r.2.degree = r.2 0 + r.2 1 + r.2 2 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    have d₁ : r.2.degree < h * σ.N i := mod_cast j.2.trans_le (mul_le_mul_of_nonneg_right ((win a _ pos).1.trans hH) N)
    obtain ⟨e, d₂⟩ := Nat.exists_eq_add_of_lt (Nat.lt_ceil.2 j.2)
    have d₃ : e < ⌈η * σ.N i⌉₊ := by
      have := Nat.lt_ceil.1 (d₂ ▸ lt_add_one _ : r.2.degree + e < ⌈A a (addr r.1) * σ.N i⌉₊)
      have k := not_lt.1 fun x => j' ⟨j.1, x⟩
      push_cast at this; rw [Nat.lt_ceil]; nlinarith [l a _ pos]
    have same : Finsupp.equivFunOnFinite.symm ![r.2 0, r.2 1, ⌈A a (addr r.1) * σ.N i⌉₊ - 1 - e - r.2 0 - r.2 1] = r.2 := by
      rw [d₂, d]; ext t; fin_cases t <;> simp; omega
    have := Finset.forall_mem_image.1 zero (x := (a, r.1, r.2 0, r.2 1, e)) (by
      simp only [T, Finset.mem_product, Finset.mem_range, Set.Finite.mem_toFinset]
      exact ⟨by simp, ⟨j.1, (win a _ pos).2⟩, by omega, by omega, d₃⟩)
    simp only [same] at this
    simpa [mulVec, this] using (exp_pos _).le

end SteinbergRankThree.Coordinates.Many
