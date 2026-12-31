import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes

noncomputable section

namespace SteinbergRankThree.Coordinates
open MvPolynomial

variable {F : Type} [NontriviallyNormedField F] {ρ ρ' : Fin 3 → ℝ} {f g : Pol F} {r t : ℝ} {v : Fin 3 → F}

def gauss (ρ : Fin 3 → ℝ) (f : Pol F) : ℝ := ⨆ n : Fin 3 →₀ ℕ, ‖f.coeff n‖ * ∏ j, |ρ j| ^ n j

theorem le_gauss (ρ : Fin 3 → ℝ) (f : Pol F) (n) : ‖f.coeff n‖ * ∏ j, |ρ j| ^ n j ≤ gauss ρ f := by
  refine le_ciSup (f := fun n : Fin 3 →₀ ℕ => ‖f.coeff n‖ * ∏ j, |ρ j| ^ n j) (Set.Finite.bddAbove ?_) n
  refine ((Set.Finite.image _ (f.support.finite_toSet.subset fun n h => ?_)).insert 0).subset (Function.range_subset_insert_image_support _)
  simpa using left_ne_zero_of_mul h

theorem gauss_le_iff_abs : gauss ρ f ≤ r ↔ ∀ n, ‖f.coeff n‖ * ∏ j, |ρ j| ^ n j ≤ r := ⟨fun h n => (le_gauss ρ f n).trans h, ciSup_le⟩

theorem gauss_monomial (ρ n) (c : F) : gauss ρ (monomial n c) = ‖c‖ * ∏ j, |ρ j| ^ n j := by
  refine le_antisymm (gauss_le_iff_abs.2 fun k => ?_) (by simpa using le_gauss ρ (monomial n c) n)
  rw [coeff_monomial]; split_ifs with e
  · rw [e]
  · rw [norm_zero, zero_mul]; positivity

theorem gauss_nonneg (ρ) (f : Pol F) : 0 ≤ gauss ρ f := le_trans (by positivity) (le_gauss ρ f 0)

theorem gauss_le_iff (p : 0 ≤ ρ) : gauss ρ f ≤ r ↔ ∀ n, ‖f.coeff n‖ * ∏ j, ρ j ^ n j ≤ r := by
  simp only [gauss_le_iff_abs, abs_of_nonneg (show 0 ≤ ρ _ from p _)]

theorem gauss_mono (p : 0 ≤ ρ) (l : ρ ≤ ρ') (f : Pol F) : gauss ρ f ≤ gauss ρ' f :=
  gauss_le_iff_abs.2 fun n => le_trans (by gcongr with j; exacts [p j, l j]) (le_gauss ρ' f n)

@[simp] theorem gauss_C (ρ) (c : F) : gauss ρ (C c) = ‖c‖ := by simpa using gauss_monomial ρ 0 c

@[simp] theorem gauss_zero (ρ) : gauss ρ (0 : Pol F) = 0 := by simpa using gauss_C ρ (0 : F)

@[simp] theorem gauss_one (ρ) : gauss ρ (1 : Pol F) = 1 := by simpa using gauss_C ρ (1 : F)

@[simp] theorem gauss_X (ρ j) : gauss ρ (X j : Pol F) = |ρ j| := by simp [X, gauss_monomial, Finsupp.single_apply]

theorem gauss_smul (ρ) (c : F) (f : Pol F) : gauss ρ (c • f) = ‖c‖ * gauss ρ f := by
  simp [gauss, Real.mul_iSup_of_nonneg, mul_assoc]

variable [IsUltrametricDist F]

theorem gauss_add_le (ρ) (f g : Pol F) : gauss ρ (f + g) ≤ max (gauss ρ f) (gauss ρ g) := gauss_le_iff_abs.2 fun n => by
  grw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ (by positivity), le_gauss, le_gauss]

theorem gauss_sum_le {ι : Type*} {s : Finset ι} {f : ι → Pol F} (p : 0 ≤ r) (h : ∀ i ∈ s, gauss ρ (f i) ≤ r) : gauss ρ (∑ i ∈ s, f i) ≤ r :=
  Finset.sum_induction _ (gauss ρ · ≤ r) (fun _ _ a b => (gauss_add_le ..).trans (max_le a b)) (by simpa) h

theorem gauss_X_add_C_le (ρ j) (c : F) : gauss ρ (X j + C c) ≤ max |ρ j| ‖c‖ := by simpa using gauss_add_le ρ (X j) (C c)

theorem gauss_mul_le (ρ) (f g : Pol F) : gauss ρ (f * g) ≤ gauss ρ f * gauss ρ g := by
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul_sum]
  have p := mul_nonneg (gauss_nonneg ρ f) (gauss_nonneg ρ g)
  refine gauss_sum_le p fun a _ => gauss_sum_le p fun b _ => le_of_eq_of_le ?_ (mul_le_mul (le_gauss ρ f a) (le_gauss ρ g b) (by positivity) (gauss_nonneg ..))
  simp only [monomial_mul_monomial, gauss_monomial, norm_mul, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem gauss_prod_le {ι : Type*} (ρ) (s : Finset ι) (f : ι → Pol F) : gauss ρ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, gauss ρ (f i) :=
  Finset.le_prod_of_submultiplicative_of_nonneg _ (gauss_nonneg ρ) (gauss_one ρ).le (gauss_mul_le ρ) _ _

theorem gauss_pow_le (ρ) (f : Pol F) (n : ℕ) : gauss ρ (f ^ n) ≤ gauss ρ f ^ n := by simpa using gauss_prod_le ρ (Finset.range n) fun _ => f

theorem gauss_aeval_le {q : Fin 3 → Pol F} (h : ∀ j, gauss ρ (q j) ≤ ρ' j) (f : Pol F) : gauss ρ (aeval q f) ≤ gauss ρ' f := by
  rw [aeval_def, eval₂_eq']
  refine gauss_sum_le (gauss_nonneg ..) fun n _ => le_trans ?_ (le_gauss ρ' f n)
  grw [← Algebra.smul_def, gauss_smul, gauss_prod_le]; gcongr with j
  · exact fun _ _ => gauss_nonneg ..
  · exact (gauss_pow_le ..).trans (pow_le_pow_left₀ (gauss_nonneg ..) ((h j).trans (le_abs_self _)) _)

theorem gauss_shifted (h : ∀ j, ‖v j‖ ≤ ρ j) (f : Pol F) : gauss ρ (shifted v f) = gauss ρ f := by
  have l {v : Fin 3 → F} (h : ∀ j, ‖v j‖ ≤ ρ j) (f) : gauss ρ (shifted v f) ≤ gauss ρ f :=
    gauss_aeval_le (fun j => (gauss_X_add_C_le ..).trans (max_le (abs_of_nonneg ((norm_nonneg _).trans (h j))).le (h j))) f
  exact (l h f).antisymm (by simpa [shifted_shifted] using l (v := -v) (by simpa using h) (shifted v f))

variable [Datum] [NormedAlgebra ℚ_[ℓ] F] {z : Fin 3 → F} {m m' : ℕ} {a γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]}

def size (z : Fin 3 → F) (m : ℕ) (ρ : Fin 3 → ℝ) (f : Pol F) : ℝ := ⨆ a : matricesWithRowsInSubgroup m, gauss ρ (shifted (site z a) f)

theorem size_nonneg : 0 ≤ size z m ρ f := Real.iSup_nonneg fun _ => gauss_nonneg ..

theorem gauss_le_size (h : a ∈ matricesWithRowsInSubgroup m) : gauss ρ (shifted (site z a) f) ≤ size z m ρ f := by
  refine le_ciSup (f := fun a : matricesWithRowsInSubgroup m => gauss ρ (shifted (site z a) f)) ⟨gauss (fun j => max |ρ j| (‖(dot z).toContinuousLinearMap‖ * ℓ ^ m)) f, ?_⟩ ⟨a, h⟩
  rintro _ ⟨a, rfl⟩
  exact gauss_aeval_le (fun j => (gauss_X_add_C_le ..).trans (max_le_max le_rfl ((dot z).toContinuousLinearMap.le_opNorm_of_le (a.2 j)))) f

theorem size_le_iff_gauss : size z m ρ f ≤ r ↔ ∀ a ∈ matricesWithRowsInSubgroup m, gauss ρ (shifted (site z a) f) ≤ r :=
  ⟨fun h _ c => (gauss_le_size c).trans h, fun h => ciSup_le fun a => h a a.2⟩

theorem size_le_iff (p : 0 ≤ ρ) : size z m ρ f ≤ r ↔ ∀ a ∈ matricesWithRowsInSubgroup m, ∀ n, ‖(shifted (site z a) f).coeff n‖ * ∏ j, ρ j ^ n j ≤ r := by
  simp only [size_le_iff_gauss, gauss_le_iff p]

theorem size_const_le_iff (p : 0 ≤ t) : size z m (fun _ => t) f ≤ r ↔ ∀ a ∈ matricesWithRowsInSubgroup m, ∀ n, ‖(shifted (site z a) f).coeff n‖ * t ^ n.degree ≤ r := by
  simp only [size_le_iff (ρ := fun _ => t) fun _ => p, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

theorem size_one_le_iff : size z m 1 f ≤ r ↔ ∀ a ∈ matricesWithRowsInSubgroup m, ∀ n, ‖(shifted (site z a) f).coeff n‖ ≤ r := by simp [size_le_iff zero_le_one]

theorem size_zero_le_iff : size z m 0 f ≤ r ↔ ∀ a ∈ matricesWithRowsInSubgroup m, ‖eval (site z a) f‖ ≤ r := by
  rw [← funext fun j : Fin 3 => (Pi.zero_apply (M := fun _ => ℝ) j).symm, size_const_le_iff le_rfl]
  refine forall₂_congr fun a _ => ⟨fun h => by simpa [coeff_zero_shifted] using h 0, fun h n => ?_⟩
  obtain rfl | e := eq_or_ne n 0
  · simpa [coeff_zero_shifted]
  · simpa [zero_pow (mt n.degree_eq_zero_iff.1 e)] using (norm_nonneg _).trans h

theorem size_mono (p : 0 ≤ ρ) (l : ρ ≤ ρ') : size z m ρ f ≤ size z m ρ' f := size_le_iff_gauss.2 fun _ c => (gauss_mono p l _).trans (gauss_le_size c)

@[simp] theorem size_C (c : F) : size z m ρ (C c) = ‖c‖ := by simp [size]

@[simp] theorem size_zero : size z m ρ 0 = 0 := by simp [size]

@[simp] theorem size_one : size z m ρ 1 = 1 := by simp [size]

theorem size_smul (c : F) : size z m ρ (c • f) = ‖c‖ * size z m ρ f := by simp [size, gauss_smul, Real.mul_iSup_of_nonneg]

@[simp] theorem size_neg : size z m ρ (-f) = size z m ρ f := by simpa using size_smul (f := f) (-1 : F)

theorem size_add_le : size z m ρ (f + g) ≤ max (size z m ρ f) (size z m ρ g) := size_le_iff_gauss.2 fun _ c => by
  grw [map_add, gauss_add_le, gauss_le_size c, gauss_le_size c]

theorem size_sub_le : size z m ρ (f - g) ≤ max (size z m ρ f) (size z m ρ g) := by simpa only [size_neg, sub_eq_add_neg] using size_add_le (g := -g)

theorem size_sum_le {ι : Type*} {s : Finset ι} {f : ι → Pol F} (p : 0 ≤ r) (h : ∀ i ∈ s, size z m ρ (f i) ≤ r) : size z m ρ (∑ i ∈ s, f i) ≤ r :=
  Finset.sum_induction _ (size z m ρ · ≤ r) (fun _ _ a b => size_add_le.trans (max_le a b)) (by simpa) h

theorem size_mul_le : size z m ρ (f * g) ≤ size z m ρ f * size z m ρ g := size_le_iff_gauss.2 fun _ c => by
  rw [map_mul]; exact (gauss_mul_le ..).trans (mul_le_mul (gauss_le_size c) (gauss_le_size c) (gauss_nonneg ..) size_nonneg)

theorem size_prod_le {ι : Type*} (s : Finset ι) (f : ι → Pol F) : size z m ρ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, size z m ρ (f i) :=
  Finset.le_prod_of_submultiplicative_of_nonneg (size z m ρ) (fun _ => size_nonneg) size_one.le (fun _ _ => size_mul_le) _ _

theorem size_pow_le (n : ℕ) : size z m ρ (f ^ n) ≤ size z m ρ f ^ n := by simpa using size_prod_le (Finset.range n) fun _ => f

theorem size_shifted_site (h : a ∈ matricesWithRowsInSubgroup m) : size z m ρ (shifted (site z a) f) = size z m ρ f := by
  simp only [size, shifted_shifted, ← map_add]
  exact (Equiv.addRight (⟨a, h⟩ : matricesWithRowsInSubgroup m)).iSup_comp (g := fun a : matricesWithRowsInSubgroup m => gauss ρ (shifted (site z a) f))

theorem size_shifted (h : ∀ j, ‖v j‖ ≤ ρ j) : size z m ρ (shifted v f) = size z m ρ f := iSup_congr fun a => by
  rw [shifted_shifted, add_comm, ← shifted_shifted, gauss_shifted h]

theorem size_hasse_le (p : 0 ≤ ρ) (e) : size z m ρ (hasse e f) * ∏ j, ρ j ^ e j ≤ size z m ρ f := by
  have q (n : Fin 3 →₀ ℕ) : 0 ≤ ∏ j, ρ j ^ n j := Finset.prod_nonneg fun j _ => pow_nonneg (p j) _
  obtain k | k := (q e).eq_or_lt
  · simp [← k, size_nonneg]
  rw [← le_div_iff₀ k, size_le_iff p]
  intro a c n
  have := q n
  grw [le_div_iff₀ k, shifted_hasse, coeff_hasse, norm_mul, IsUltrametricDist.norm_natCast_le_one]
  simpa [pow_add, Finset.prod_mul_distrib, mul_assoc] using (size_le_iff p).1 le_rfl a c (n + e)

def Inside (γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (m' m : ℕ) : Prop := ∀ x ∈ levelSubgroup₈ m', Matrix.vecMul x γ ∈ levelSubgroup₈ m

theorem Inside.of_le {k : ℕ} (g : γ ∈ matricesWithRowsInSubgroup k) (l : m' + k ≤ m) : Inside γ m' m := fun _ c => rowBall_mono l (vecMul_mem_rowBall c g)

theorem Inside.one (l : m' ≤ m) : Inside 1 m' m := fun _ c => by simpa using rowBall_mono l c

theorem Inside.mul_mem (h : Inside γ m' m) (c : a ∈ matricesWithRowsInSubgroup m') : a * γ ∈ matricesWithRowsInSubgroup m := fun j => h _ (c j)

theorem Inside.size_le (h : Inside γ m' m) : size (site z γ) m' ρ f ≤ size z m ρ f :=
  size_le_iff_gauss.2 fun _ c => site_site z .. ▸ gauss_le_size (h.mul_mem c)

theorem size_le_size (l : m' ≤ m) : size z m' ρ f ≤ size z m ρ f := by simpa using (Inside.one l).size_le (z := z)

end SteinbergRankThree.Coordinates
