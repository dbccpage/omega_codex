import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence

noncomputable section
namespace RankTwoForms.Lift.Join
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {τ r δ σ A x : ℝ} {n : ℕ} {a : Bool → ℕ}

def dir (i : Bool) : Fin 2 := bif i then 1 else 0

def grid (τ r : ℝ) (n : ℕ) (a : Bool → ℕ) : Multiset Member := blocks (τ / n) r (a false * n) (a true * n)

@[simp] theorem grid_zero : grid τ r n 0 = 0 := by simp [grid, blocks]

theorem grid_add (a b) : grid τ r n (a + b) = grid τ r n a + grid τ r n b := by
  simp only [grid, blocks, Pi.add_apply, add_mul, Multiset.replicate_add]; abel

theorem oneDirectional_eq (i k) : rod τ r n i (k + 1) = grid τ r n (Pi.single i k + 1) := by cases i <;> simp [rod, grid]

theorem plain_grid (t : 0 < τ) (o : 1 ≤ r) (p : 0 < n) (a : Bool → ℕ) :
    Plain ((a false * τ + a true * τ) * ((1 + log r) / r)) (τ / n) ![a false * τ, a true * τ] (grid τ r n a) := by
  have e (k : ℕ) : ((k * n : ℕ) : ℝ) * (τ / n) = k * τ := by push_cast; field_simp
  simpa only [add_mul _ _ (τ / n), e, grid] using plain_blocks (δ := τ / n) (by positivity) o (a false * n) (a true * n)

theorem hasSeed_grid (t : 0 < τ) (p : 0 < n) (l : σ ≤ τ) (o : ∀ i, 1 ≤ a i) : HasSeed r σ (grid τ r n a) :=
  ⟨τ / n, by positivity, n, l.trans_eq (by field_simp), add_le_add (Multiset.replicate_mono _ (Nat.le_mul_of_pos_left _ (o _)))
    (Multiset.replicate_mono _ (Nat.le_mul_of_pos_left _ (o _)))⟩

theorem across_grid (t : 0 < τ) (o : 1 ≤ r) (p : 0 < n) (a : Bool → ℕ) (i) :
    ((grid τ r n a).map (·.sizeIn (dir i).rev)).sum = a i * τ * ((1 + log r) / r) + a (!i) * τ * (1 + log r) := by
  have d : 0 < τ / n := by positivity
  have q : 0 < τ / n / r := by positivity
  have k := skew_blocks (n := 1) (n' := 1) d o
  simp [blocks] at k
  cases i <;> simp [grid, blocks, dir, Member.sizeIn, k, d, q] <;> field_simp <;> ring

theorem log_sq_le (o : 1 ≤ x) (l : x ^ 4 ≤ r) : (1 + log r) * ((1 + log r) / r) ≤ 16 / x ^ 2 ∧ (1 + log r) / r ≤ 16 / x ^ 2 := by
  have r1 := (one_le_pow₀ o).trans l
  have := log_nonneg r1
  suffices _ from ⟨this, (le_mul_of_one_le_left (by positivity) (by linarith)).trans this⟩
  obtain ⟨t, p, rfl⟩ : ∃ t > 0, t ^ 4 = r := ⟨r ^ ((4 : ℕ) : ℝ)⁻¹, by positivity, rpow_inv_natCast_pow (by positivity) (by simp)⟩
  have := le_of_pow_le_pow_left₀ (by simp) p.le l
  have : 1 + log (t ^ 4) ≤ 4 * t := by rw [log_pow]; push_cast; linarith [log_le_sub_one_of_pos p]
  calc _ ≤ 4 * t * (4 * t / t ^ 4) := by gcongr
    _ = 16 / t ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem exists_isBlock (d : 0 < δ) (p : 0 < A) : ∃ V, IsBlock 0 δ A V := by
  obtain ⟨n, n0, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat A).eventually_le_const d)).exists
  obtain ⟨x, o, k⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (((tendsto_pow_atTop two_ne_zero).const_div_atTop (16 : ℝ)).eventually_le_const (div_pos d p))).exists
  have s := (le_div_iff₀' p).1 ((log_sq_le o le_rfl).2.trans k)
  have r := one_le_pow₀ (n := 4) o
  refine ⟨grid A (x ^ 4) n (Pi.single false 1), ?_, (across_grid p r n0 _ false).trans_le (by simpa using s)⟩
  convert (plain_grid p r n0 (Pi.single false 1)).mono (ζ' := δ) (by simpa using s) l
  ext i; fin_cases i <;> simp

end RankTwoForms.Lift.Join
