import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.InitialEstimates
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k] {p₀ K q : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {g : G k n}

def realRow (b : Fin n → ℚ) (g : G k n) : Fin n → Adele k := vec (fun i => (b i : k)) g

variable (k) in
def mixVec (a b : Fin n → ℚ) (j : Fin n) : k := a j + intGen k * b j

def rowTerm (f : G k n → ℂ) (q : ℕ) (a b : Fin n → ℚ) : G k n → ℂ :=
  {g | b ≠ 0 ∧ ∀ j, IsMul q (realRow b g j)}.indicator (rowSum f (mixVec k a b))

theorem vec_mixVec (a b : Fin n → ℚ) (g : G k n) (j) :
    vec (mixVec k a b) g j = realRow a g j + realRow b g j * principal k (intGen k) := by
  rw [mul_comm, realRow, realRow, ← vec_of_smul, ← vec_of_add]
  rfl

theorem mixVec_ne_zero (a : Fin n → ℚ) {b : Fin n → ℚ} (h : b ≠ 0) : mixVec k a b ≠ 0 := fun eq => h <| funext fun j => by
  simpa [mixVec, (im_intGen_pos k).ne'] using congrArg (fun x => (emb k (x j)).im) eq

theorem realRow_mem (hg : g ∈ real k n) (b j) : realRow b g j ∈ realAdeles k :=
  Subring.sum_mem _ fun _ _ => mul_mem (ratCast_mem_realAdeles _) (mem_real_iff.1 hg _ _)

omit [IsImaginaryQuadratic k] in
theorem mul_apply_of_hasRow {γ : G k n} {v} (h : HasRow γ v) (g : G k n) {i : Fin n} (hi : i.1 + 1 = n) (j) : (γ * g) i j = vec v g j := by
  simp only [Units.val_mul, Matrix.mul_apply, vec_eq_sum, h i _ hi]

omit [IsImaginaryQuadratic k] in
theorem exists_last (hn : 0 < n) : ∃ i : Fin n, i.1 + 1 = n := ⟨⟨n - 1, by omega⟩, Nat.sub_add_cancel hn⟩

theorem realMod_iff (hq : q ≠ 0) {x y : Adele k} (hx : x ∈ realAdeles k) (hy : y ∈ realAdeles k) (int : IsInt y) :
    (∃ z ∈ realAdeles k, ∀ v : Place k, below v ∣ q →
      Valued.v ((x + y * principal k (intGen k) - z).2 v) ≤ Valued.v ((q : Adele k).2 v)) ↔ IsMul q y := by
  refine ⟨fun ⟨z, hz, h⟩ v => ?_, fun h => ⟨x, hx, fun v _ => ?_⟩⟩
  · have hi := idem_mem_realAdeles (k := k) {p | p ∣ q}
    have val (w : Adele k) (v : Place k) : (idem {v | under v ∈ {p | p ∣ q}} * w).2 v = if below v ∣ q then w.2 v else 0 := by
      classical
      by_cases hv : below v ∣ q <;> simp [under, hv]
    generalize idem (k := k) _ = i at hi val
    have := ((isMul_coords_iff hq (mul_mem hi (sub_mem hx hz)) (mul_mem hi hy)).1 fun v => by
      rw [show i * (x - z) + i * y * principal k (intGen k) = i * (x + y * principal k (intGen k) - z) by ring, val]
      split_ifs with hv
      exacts [h v hv, by simp]).2 v
    by_cases hv : below v ∣ q
    · rwa [val, ite_eq_left hv] at this
    · exact val_natCast_eq_one_iff.2 hv ▸ int v
  · rw [add_sub_cancel_left]
    exact h.mul_right (isInt_principal_iff.2 ⟨_, rfl⟩) v

theorem rowSum_cut {y : ℝ} (hf : IsTest p₀ ψ y f) (hq : q ≠ 0) (hg : g ∈ real k n) (a) {b : Fin n → ℚ} (hb : b ≠ 0) :
    rowSum (cut q f) (mixVec k a b) g = rowTerm f q a b g := by
  have key {γ : G k n} (row : HasRow γ (mixVec k a b)) (ne : f (γ * g) ≠ 0) :
      IsRealMod q (γ * g) ↔ ∀ j, IsMul q (realRow b g j) := by
    rw [IsRealMod, forall_comm]
    refine forall_congr' fun j => ?_
    obtain ⟨i, hi⟩ := exists_last j.pos
    have := (lastRow_of_mem_supp (hf.support ne) hi j).1
    rw [mul_apply_of_hasRow row g hi, vec_mixVec, ← isMul_one_iff,
      isMul_coords_iff one_ne_zero (realRow_mem hg a j) (realRow_mem hg b j)] at this
    rw [← realMod_iff hq (realRow_mem hg a j) (realRow_mem hg b j) this.2.isInt, ← vec_mixVec]
    exact ⟨fun h => mul_apply_of_hasRow row g hi j ▸ h i hi, fun h i hi => (mul_apply_of_hasRow row g hi j).symm ▸ h⟩
  by_cases h : ∀ j, IsMul q (realRow b g j)
  · rw [rowTerm, Set.indicator_of_mem (by exact ⟨hb, h⟩)]
    exact tsum_congr fun c => Set.indicator_apply_eq_self.2 fun no => by_contra fun ne => no ((key c.2 ne).2 h)
  · rw [rowTerm, Set.indicator_of_notMem (by exact fun H => h H.2)]
    exact (tsum_congr fun c => Set.indicator_apply_eq_zero.2 fun yes => by_contra fun ne => h ((key c.2 ne).1 yes)).trans tsum_zero

theorem measurable_rowTerm {y : ℝ} (hψ : IsChar p₀ ψ) (hf : IsTest p₀ ψ y f) (hq : q ≠ 0) (a b) : Measurable (rowTerm f q a b) := by
  by_cases hb : b = 0
  · simp [rowTerm, hb]
  obtain ⟨γ, hγ, row⟩ := exists_hasRow (mixVec_ne_zero (k := k) a hb)
  rw [rowTerm, funext (rowSum_eq (hf.whittaker.isPeriodic hψ) hγ row)]
  refine ((continuous_orbitSum _ hf.compactMod hf.compactWhittaker.continuous).comp (continuous_const_mul γ)).measurable.indicator ?_
  simp only [ne_eq, hb, not_false_eq_true, true_and, Set.ofPred_forall]
  refine .iInter fun j => ((isClopen_isMul hq).2.preimage (f := fun g : G k n => realRow b g j) ?_).measurableSet
  simp only [realRow, vec_eq_sum]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_entry i j)

theorem rowTerm_rationalGL_mul (hf : IsPeriodic f) (γ : GL (Fin n) ℚ) (a b) :
    rowTerm f q a b (rationalGL₂ k γ * g) = rowTerm f q (a ᵥ* γ.1) (b ᵥ* γ.1) g := by
  classical
  let γ' := GeneralLinearGroup.map (algebraMap ℚ k) γ
  have cast (a : Fin n → ℚ) : (fun i => (a i : k)) ᵥ* γ'.1 = fun i => ((a ᵥ* γ.1) i : k) :=
    funext fun i => ((algebraMap ℚ k).map_vecMul γ.1 a i).symm
  have mix (a b : Fin n → ℚ) : mixVec k a b = (fun i => (a i : k)) + (intGen k : k) • fun i => (b i : k) := rfl
  have zero : b ᵥ* γ.1 = 0 ↔ b = 0 := by
    simpa using (vecMul_injective_of_isUnit γ.isUnit).eq_iff (a := b) (b := 0)
  rw [show rationalGL₂ k γ = GeneralLinearGroup.map (principal k) γ' from rfl]
  simp only [rowTerm, Set.indicator_apply, Set.mem_ofPred_eq, realRow, vec_global_mul, rowSum_mul hf, mix, add_vecMul,
    smul_vecMul, cast, ne_eq, zero]

theorem rowTerm_mul_maximalCompact {κ : G k n} (hκ : κ ∈ Kmax k n) (hf : ∀ g, f (g * κ) = f g) (a b) :
    rowTerm f q a b (g * κ) = rowTerm f q a b g := by
  classical
  have H {κ g : G k n} (hκ : κ ∈ Kmax k n) (h : ∀ j, IsMul q (realRow b g j)) (j) : IsMul q (realRow b (g * κ) j) := by
    rw [realRow, vec, Units.val_mul, ← vecMul_vecMul]
    exact .sum fun i _ => (h i).mul_right (isInt_of_mem_maximalCompact hκ _ _)
  simp only [rowTerm, Set.indicator_apply, rowSum, ← mul_assoc, hf]
  exact if_congr (and_congr_right' ⟨fun h => by simpa using H (inv_mem hκ) h, H hκ⟩) rfl rfl

variable (k) in
theorem exists_rowTerm_support : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n} {f : G k n → ℂ} {p₀ ψ K q ℓ M X ε}, IsChar p₀ ψ → Setting p₀ ψ K f ℓ M X ε →
    ∀ g ∈ real k n, ∀ a b, rowTerm f q a b g ≠ 0 →
      (∀ j, Small C (realRow a g j) ∧ Small C (realRow b g j)) ∧ shortSpan X g = ⊤ ∧ X⁻¹ ≤ absDet g := by
  have pos := im_intGen_pos k
  refine ⟨2 + 2 / (emb k (intGen k)).im * ‖emb k (intGen k)‖ + 2 / (emb k (intGen k)).im, by positivity, ?_⟩
  intro n f p₀ ψ K q ℓ M X ε hψ S g hg a b ne
  obtain ⟨⟨hb, -⟩, ne⟩ := Set.indicator_apply_ne_zero.1 ne
  obtain ⟨y, hf⟩ := S.test
  obtain ⟨γ, hγ, row⟩ := exists_hasRow (mixVec_ne_zero (k := k) a hb)
  rw [Function.mem_support, rowSum_eq (hf.whittaker.isPeriodic hψ) hγ row] at ne
  obtain ⟨-, top, low⟩ := S.support _ ne
  refine ⟨fun j => ?_, (shortSpan_global_mul_eq_top hγ).1 top, by simpa [absDet_mul, absDet_of_mem_global hγ] using low⟩
  obtain ⟨i, hi⟩ := exists_last j.pos
  have h := ((exists_support k n).choose_spec.2 y f hf.support _ ne).1 j
  rw [vec_of_lastVec _ hi, mul_apply_of_hasRow row g hi, vec_mixVec] at h
  have hx := realRow_mem hg a j
  have hy := realRow_mem hg b j
  generalize realRow a g j = x, realRow b g j = y at h hx hy ⊢
  have int := (isMul_coords_iff one_ne_zero hx hy).1 (isMul_one_iff.2 h.1)
  have le : ‖x.1 + y.1 * emb k (intGen k)‖ ≤ 2 := h.2
  have ly : ‖y.1‖ ≤ 2 / (emb k (intGen k)).im := by
    rw [le_div_iff₀ pos, ← Complex.abs_re_eq_norm.2 (mem_realAdeles_iff.1 hy).1]
    simpa [(mem_realAdeles_iff.1 hx).1, (mem_realAdeles_iff.1 hy).1, abs_of_pos pos] using (Complex.abs_im_le_norm _).trans le
  exact ⟨⟨int.1.isInt, le_add_of_le_of_nonneg ((norm_le_add_norm_add _ _).trans (add_le_add le (norm_mul_le_of_le ly le_rfl))) (by positivity)⟩,
    int.2.isInt, le_add_of_nonneg_of_le (by positivity) ly⟩

omit [IsImaginaryQuadratic k] in
theorem small_div (hq : q ≠ 0) {x : Adele k} {C : ℝ} (h : IsMul q x) (le : ‖x.1‖ ≤ C) : Small (C / q) (principal k (q : k)⁻¹ * x) := by
  constructor
  · obtain ⟨y, hy, rfl⟩ := (isMul_iff_exists hq).1 h
    rwa [← mul_assoc, ← map_natCast (principal k), ← map_mul, inv_mul_cancel₀ (by simpa), map_one, one_mul]
  · rw [div_eq_inv_mul]
    exact norm_mul_le_of_le (by simp) le

omit [IsImaginaryQuadratic k] in
theorem eq_zero_of_long (hq : q ≠ 0) {ρ C : ℝ} (hC : 0 ≤ C) (lo : g ∈ long k n ρ) (le : √n * (C / q) ≤ ρ) {b : Fin n → ℚ}
    (h : ∀ j, IsMul q (realRow b g j) ∧ ‖(realRow b g j).1‖ ≤ C) : b = 0 := by
  have H (j) : Small (C / q) (vec (fun i => (((q : ℚ)⁻¹ • b) i : k)) g j) := by
    convert small_div hq (h j).1 (h j).2
    rw [realRow, ← vec_of_smul]
    congr 1
    ext
    simp
  refine (smul_eq_zero.1 (lo ((q : ℚ)⁻¹ • b) ⟨fun j => (H j).1, le_trans ?_ le⟩)).resolve_left (by simpa)
  rw [← Real.sqrt_sq (show 0 ≤ C / q by positivity), ← Real.sqrt_mul n.cast_nonneg]
  exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (H j).2 2).trans (by simp))

omit [IsImaginaryQuadratic k] in
theorem exists_rowSum_block (hf : IsPeriodic f) (e : r + (m + 1) = n) {v : Fin n → k}
    (hv : ∀ i, v (split e (.inr i)) = lastVec k _ i) (h : G k r) (x) :
    ∃ x', ∀ g, rowSum f v (block e h x g) = orbitSum (MirabolicSubgroup₄ k n) f (block e h x' g) := by
  let z : Matrix (Fin (m + 1)) (Fin r) (Adele k) := .of fun _ j => principal k (v (split e (.inl j)))
  refine ⟨z * h.1 + x, fun g => ?_⟩
  rw [rowSum_eq hf ((block_mem_global e 1 z 1).2 ⟨one_mem _, fun i j => ⟨_, rfl⟩, one_mem _⟩), block_mul]
  · simp
  · intro i j hi
    obtain rfl : i = split e (.inr (.last m)) := by ext; simp; omega
    revert j
    refine (forall_split e).2 ⟨fun j => by simp [z], fun j => ?_⟩
    simp [hv, lastVec, one_apply, Fin.ext_iff, eq_comm (a := m)]

end AutomorphicGLn.Family.GeometricSide₂
