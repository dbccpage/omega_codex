import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DoubleCounting.LineCodimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Square
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {k : ℕ}

def piece (τ : ℍ) (d : ι → ℤ) (c : ι → ℂ) (q : Fin k × Fin k) : (ℂ → ι → K.M) →ₗ[ℂ] ℂ → ι → K.M where
  toFun φ z i := splitPiece τ (d i) (c i) (φ · i) q z
  map_add' _ _ := by ext; simp [splitPiece, fibreMean, Finset.sum_add_distrib]
  map_smul' r _ := by ext; simp [splitPiece, fibreMean, Finset.smul_sum, smul_comm r]

theorem isLocal_piece {τ} {d : ι → ℤ} {c} (q : Fin k × Fin k) : IsLocal (piece (K := K) τ d c q) :=
  .of_sum (α := Fin k × Fin k) _ (fun z _ p => (z + smallPeriod τ p) / k) (fun _ i _ => i) fun _ _ _ => Finset.sum_congr rfl fun _ _ => smul_smul ..

theorem piece_mem {τ} {d : ι → ℤ} {c : ι → ℂ} {φ} (h : φ ∈ allSections K τ (k ^ 2 * d ·) (k * c ·)) (q : Fin k × Fin k) :
    piece τ d c q φ ∈ allSections K τ d (c · - smallPeriod τ q / k) := mem_allSections.2 fun i l => by
  convert Sec.splitPiece (mem_allSections.1 h i l) q; simp [piece, splitPiece, fibreMean]

variable {τ : Bool → ℍ} {V : ι → Twist τ ν} {U : Subsheaf K ν ι}

theorem piece_mem_sections (h : Algebraic V U) (f s) (z : k ≠ 0) : ∀ᶠ x in generic (Point ν), ∀ (n : ℤ) (c : ℂ) (q : Fin k × Fin k),
    (sections V U f ((k : ℤ) • s) x (k ^ 2 * n) (k * c)).map (piece (τ f) (fun i => (V i).deg f s + n) (fun i => (V i).par f s x + c) q) ≤
      sections V U f s x n (c - smallPeriod (τ f) q / k) := by
  classical
  filter_upwards [generic_along (v := ray f s) (by fun_prop) h.periodic] with x per n c q
  obtain ⟨a, b⟩ := (le_sections_iff isSpace_sections).1 (le_refl (sections V U f ((k : ℤ) • s) x (k ^ 2 * n) (k * c)))
  refine (le_sections_iff (isSpace_sections.map (isLocal_piece q))).2 ⟨?_, ?_⟩
  · rintro _ ⟨φ, m, rfl⟩
    simp only [← add_sub_assoc]
    exact piece_mem (by simpa only [Twist.deg_smul_right, Twist.par_smul_right, mul_add, Int.cast_natCast] using a m) q
  have (p : Fin k × Fin k) : Tendsto (fun y => (y + smallPeriod (τ f) p) / k) (generic ℂ) (generic ℂ) :=
    tendsto_generic (by fun_prop) fun y => ⟨y * k - smallPeriod (τ f) p, by simp [z]⟩
  filter_upwards [per, eventually_all.2 fun p => (this p).eventually b] with y per b
  rintro _ ⟨φ, m, rfl⟩
  have (p : Fin k × Fin k) := b p m
  simp only [mem_through, ray_smul_left, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℂ).2 z), ray_add, ← add_assoc] at this
  choose v mv e using fun p : Fin k × Fin k => (mem_mapC _).1 (per f s (p.1.1, p.2.1) ▸ this p)
  rw [mem_through]
  convert sum_mem (t := .univ) fun p _ => SMulMemClass.smul_mem ((k ^ 2 * multiplier (τ f) n (c - smallPeriod (τ f) q / k) (p.1.1, p.2.1) y)⁻¹ *
    expUnit (τ f) (-smallPeriod (τ f) q) ((y + smallPeriod (τ f) p) / k)) (mv p)
  ext i; rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [← e, add_sub_assoc, multiplier_add, Twist.par_shift, ← multiplier_shift]
  simp [Matrix.diagonal_apply, smul_smul]
  congr 1; field_simp [multiplier_ne_zero]

theorem degree_smul_le (h : Algebraic V U) (f s) (z : k ≠ 0) : degree V U f ((k : ℤ) • s) ≤ k ^ 2 * degree V U f s := by
  rw [← div_le_iff₀' (by positivity)]
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨n, up⟩ := h.dim_le f s p
  obtain ⟨x, up, low, m⟩ := (up.and (h.le_dim.and (piece_mem_sections h f s z))).exists
  obtain ⟨S, -, -, d, e⟩ := cut_zero isSpace_sections isLocal_piece _ fun q =>
    ⟨_, isSpace_sections, fun φ a => m n 0 q ⟨φ, a, rfl⟩, up n le_rfl _⟩
  have : S = ⊥ := le_bot_iff.1 fun φ a => funext₂ fun y i => by
    rw [← congrFun (join_split (τ := τ f) (d := (V i).deg f s + n) (c := (V i).par f s x + 0) (Nat.pos_of_ne_zero z) (φ · i)) y]
    exact Finset.sum_eq_zero fun q _ => smul_eq_zero_of_right _ congr($(e q φ a) _ i)
  grw [← low, this] at d
  rw [div_le_iff₀' (by positivity)]; simp at d ⊢; linarith
