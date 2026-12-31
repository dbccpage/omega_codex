import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product
import Gln.Reciprocity.FontaineMazur.WeilPairing.Fold
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

def Fits (n l : ℝ) : Prop := ∃ p : ℕ, p.Prime ∧ l ≤ log p ∧ n ≤ 1 / log p

variable {n n' l l' a b c a' b' a₀ b₀ : ℝ}

theorem Fits.mono (h : Fits n l) (hn : n' ≤ n) (hl : l' ≤ l) : Fits n' l' :=
  h.imp fun _ h => ⟨h.1, hl.trans h.2.1, hn.trans h.2.2⟩

theorem log_two_le_log {p : ℕ} (hp : p.Prime) : log 2 ≤ log p :=
  log_le_log two_pos (by exact_mod_cast hp.two_le)

theorem two_thirds_lt_log {p : ℕ} (hp : p.Prime) : 2 / 3 < log p := by
  linarith [log_two_le_log hp, log_two_gt_d9]

theorem smul_block_nonneg (h : 0 ≤ n) (a b : ℝ) : 0 ≤ n • block a b :=
  smul_nonneg h (Set.indicator_nonneg fun _ _ => zero_le_one)

theorem fold_smul_block_le {p : ℕ} (hp : p.Prime) (h : 0 ≤ n) (le : b - a ≤ log p) (u : ℝ) :
    fold p (n • block a b) u ≤ n := by
  rw [fold_smul]
  exact mul_le_of_le_one_right h (by simpa using fold_block_le (n := 1) hp.two_le (by simpa using le) u)

theorem Fits.le (h : Fits n l) : n ≤ 1 / log 2 := by
  obtain ⟨p, hp, _, le⟩ := h
  exact le.trans (one_div_le_one_div_of_le (by positivity) (log_two_le_log hp))

theorem Fits.max (h : Fits n l) : Fits n (max l (1 / 2)) := by
  obtain ⟨p, hp, hl, le⟩ := h
  exact ⟨p, hp, max_le hl (by linarith [two_thirds_lt_log hp]), le⟩

theorem fits_two (hn : n ≤ 1 / log 2) (hl : l ≤ log 2) : Fits n l := ⟨2, Nat.prime_two, hl, hn⟩

theorem fits_small (hn : n ≤ 1) (hl : l ≤ 1 / 2) : Fits n l := by
  refine fits_two (hn.trans ?_) (by linarith [log_two_gt_d9])
  rw [le_div_iff₀ (by positivity)]; linarith [log_two_lt_d9]

theorem fits_of_mul_le (hl : 0 ≤ l) (h : n * (l + 2) ≤ 1) : Fits n l := by
  obtain ⟨p, hp, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈exp l⌉₊ (Nat.ceil_pos.2 (exp_pos l)).ne'
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have pos := two_thirds_lt_log hp
  have up : log p ≤ l + 2 := by
    have h1 : (p : ℝ) ≤ 2 * ⌈exp l⌉₊ := by exact_mod_cast le
    have h2 := Nat.ceil_lt_add_one (exp_pos l).le
    have h3 := one_le_exp hl
    have h4 := quadratic_le_exp_of_nonneg (zero_le_two (α := ℝ))
    rw [log_le_iff_le_exp p0, exp_add]; nlinarith
  refine ⟨p, hp, (le_log_iff_exp_le p0).2 (Nat.ceil_le.1 lt.le), ?_⟩
  rw [le_div_iff₀ (by linarith)]
  rcases le_total n 0 with h0 | h0 <;> nlinarith

namespace Stairs

section

variable {Λ : DepthSpace} {W : Bundle Λ} {P : PrimeDepths Λ} (S : Stairs W P)

theorem jointlyGaussian {x y} (hx : x ∈ S.cone) (hy : y ∈ S.cone) : x.JointlyGaussian y := fun _ _ =>
  S.isGaussian _ (S.isSubcone.coneAdd_mem _ (S.isSubcone.smul_mem _ _ hx) _ (S.isSubcone.smul_mem _ _ hy))

theorem inner_of_fits (h : Fits (n + n') l) (hn : 0 < n) (le : n ≤ n') (lt : a < b) (lt' : a' < b')
    (hl : b - a ≤ l) (hl' : b' - a' ≤ l) : ⟪S.stairs n a b, S.stairs n' a' b'⟫ =
      max (min b b' - max a a') 0 * (n ^ 2 * (3 * n' - n) / 6) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have s1 := (IsStep.block a b).smul n
  have s2 := (IsStep.block a' b').smul n'
  refine S.inner_stairs hp (s1.add s2) (fun u => ?_) hn le lt lt'
    (le_add_of_nonneg_right (smul_block_nonneg (hn.le.trans le) _ _))
    (le_add_of_nonneg_left (smul_block_nonneg hn.le _ _))
  rw [fold_add s1.regular s2.regular hp.two_le]
  exact (add_le_add (fold_smul_block_le hp hn.le (hl.trans h1) u)
    (fold_smul_block_le hp (hn.le.trans le) (hl'.trans h1) u)).trans h2

theorem inner_of_subset (h : Fits n (b₀ - a₀)) (hn : 0 < n) (lt : a < b) (lt' : a' < b')
    (ha : a₀ ≤ a) (hb : b ≤ b₀) (ha' : a₀ ≤ a') (hb' : b' ≤ b₀) :
    ⟪S.stairs n a b, S.stairs n a' b'⟫ = max (min b b' - max a a') 0 * (n ^ 3 / 3) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  rw [S.inner_stairs hp ((IsStep.block a₀ b₀).smul n) (fun u => (fold_smul_block_le hp hn.le h1 u).trans h2)
    hn le_rfl lt lt' (smul_le_smul_of_nonneg_left (block_mono ha hb) hn.le)
    (smul_le_smul_of_nonneg_left (block_mono ha' hb') hn.le)]
  ring

theorem norm_sq (h : Fits n (b - a)) (hn : 0 < n) (lt : a < b) :
    ‖S.stairs n a b‖ ^ 2 = (b - a) * (n ^ 3 / 3) := by
  rw [← EuclideanCone.inner_self, S.inner_of_subset h hn lt lt le_rfl le_rfl le_rfl le_rfl]
  simp [lt.le]

theorem norm_le_one (h : Fits n (b - a)) (hn : 0 < n) (lt : a < b) : ‖S.stairs n a b‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [S.norm_sq h hn lt]
  obtain ⟨p, hp, h1, h2⟩ := h
  have pos := two_thirds_lt_log hp
  rw [le_div_iff₀ (by linarith)] at h2
  have h3 : n ≤ 3 / 2 := by nlinarith
  have h4 : (b - a) * n ≤ 1 := by nlinarith
  calc (b - a) * (n ^ 3 / 3) = (b - a) * n * (n ^ 2 / 3) := by ring
    _ ≤ 1 * ((3 / 2) ^ 2 / 3) := by gcongr
    _ ≤ _ := by norm_num

theorem stairs_add (h : Fits n (c - a)) (hn : 0 < n) (ab : a < b) (bc : b < c) :
    S.stairs n a b ∔ S.stairs n b c = S.stairs n a c := by
  have ac := ab.trans bc
  refine (eq_coneAdd_of_norm_sq_add_le_inner (le_of_eq ?_)).symm
  simp only [← EuclideanCone.inner_self]
  repeat rw [S.inner_of_subset h hn (by assumption) (by assumption) (by linarith) (by linarith) (by linarith)
    (by linarith)]
  simp [ab.le, bc.le, ac.le]
  ring

def thin (ι u : ℝ) : RealFiltration W.Sub := S.stairs ι u (u + ι)

theorem thin_mem (ι u : ℝ) : S.thin ι u ∈ S.cone := S.stairs_mem ..

variable {ι : ℝ}

theorem norm_thin_sq (pos : 0 < ι) (le : ι ≤ 1 / 2) (u : ℝ) : ‖S.thin ι u‖ ^ 2 = ι ^ 4 / 3 := by
  rw [thin, S.norm_sq (fits_small (by linarith) (by linarith)) pos (by linarith)]; ring

theorem inner_thin (h : Fits (n + ι) (b - a)) (pos : 0 < ι) (le : ι ≤ 1 / 2) (hn : ι ≤ n) (lt : a < b) (u : ℝ) :
    ⟪S.stairs n a b, S.thin ι u⟫ = max (min (u + ι) b - max u a) 0 * (ι ^ 2 / 2 * (n - ι / 3)) := by
  rw [EuclideanCone.inner_comm, thin, S.inner_of_fits (add_comm n ι ▸ h.max) pos hn (by linarith) lt
    (le_max_of_le_right (by linarith)) (le_max_left ..)]
  ring

theorem inner_thin_nonneg (h : Fits (n + ι) (b - a)) (pos : 0 < ι) (le : ι ≤ 1 / 2) (hn : 0 < n) (lt : a < b)
    (u : ℝ) : 0 ≤ ⟪S.stairs n a b, S.thin ι u⟫ := by
  rcases le_total ι n with hι | hι
  · rw [S.inner_thin h pos le hι lt]
    have : 0 ≤ n - ι / 3 := by linarith
    positivity
  · rw [thin, S.inner_of_fits h.max hn hι lt (by linarith) (le_max_left ..) (le_max_of_le_right (by linarith))]
    have : 0 ≤ 3 * ι - n := by linarith
    positivity

end

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)
  {F F' : Finset ℕ} {x y : ℕ → RealFiltration G.Sub}

theorem isGaussian_copySum (hx : ∀ i ∈ F, x i ∈ S.cone) : (G.copySum F x).IsGaussian :=
  G.isGaussian_copySum fun i hi => S.isGaussian _ (hx i hi)

theorem jointlyGaussian_copySum (hx : ∀ i ∈ F, x i ∈ S.cone) (hy : ∀ i ∈ F', y i ∈ S.cone) :
    (G.copySum F x).JointlyGaussian (G.copySum F' y) := by
  intro a b
  rw [G.copySum_eq_ite (Finset.subset_union_left (s₂ := F')) x,
    G.copySum_eq_ite (Finset.subset_union_right (s₁ := F)) y, G.smul_copySum, G.smul_copySum, G.copySum_coneAdd]
  refine G.isGaussian_copySum fun i _ => S.jointlyGaussian ?_ ?_ a b <;> split_ifs with h
  exacts [hx i h, S.isSubcone.zero_mem, hy i h, S.isSubcone.zero_mem]

theorem inner_copySum (hx : ∀ i ∈ F, x i ∈ S.cone) (F' : Finset ℕ) (y : ℕ → RealFiltration G.Sub) :
    ⟪G.copySum F x, G.copySum F' y⟫ = ∑ i ∈ F ∩ F', ⟪x i, y i⟫ :=
  G.inner_copySum_inter (fun i hi => (S.isGaussian _ (hx i hi)).mean_eq) F' y

theorem norm_copySum_sq (hx : ∀ i ∈ F, x i ∈ S.cone) : ‖G.copySum F x‖ ^ 2 = ∑ i ∈ F, ‖x i‖ ^ 2 :=
  G.norm_copySum_sq fun i hi => (S.isGaussian _ (hx i hi)).mean_eq

end Stairs

end FontaineMazurTheory.FirstCurve
