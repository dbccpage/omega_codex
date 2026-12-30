import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.FlagProduct
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Real

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : Sys (Fun k)} {Y G : (Fun k).Sub Unit} {η : ℝ}

theorem exists_skew (S : Surf k) (e : 0 < η) (i) :
    ∃ (Y : (Fun k).Sub Unit) (h : ℝ), S.V.Subsheaf Y ∧ 0 < h ∧ ht ((S.V.height i).emb Y) / h = 1 / 2 ∧ ∀ j ≠ i, ht ((S.V.height j).emb Y) / h ≤ η := by
  obtain ⟨X, x, near⟩ := (nef_rulings S (a := Pi.single i 1) (Pi.single_nonneg.2 zero_le_one)).exists_near (lt_min e one_half_pos)
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨-, -, p, y⟩ := fixed_sys.1 x
  have close (j) : |(S.cls (sys N A)).1 j - (Pi.single i 1 : Fin 2 → ℝ) j| < min η (1 / 2) := ((norm_le_pi_norm _ j).trans (norm_fst_le _)).trans_lt near
  have deg (j) : ht ((S.V.height j).emb (N ⊓ A)) = (S.cls (sys N A)).1 j * exc N A := by rw [x.cls_fst_sys]; field_simp
  have big : 1 / 2 < (S.cls (sys N A)).1 i := by
    have := (abs_lt.1 ((close i).trans_le (min_le_right ..))).1
    rw [Pi.single_eq_same] at this; linarith
  have pos := one_half_pos.trans big
  refine ⟨_, 2 * (S.cls (sys N A)).1 i * exc N A, y, by positivity, by rw [deg]; field_simp, fun j n => ?_⟩
  have := (abs_lt.1 ((close j).trans_le (min_le_left ..))).2
  rw [Pi.single_eq_of_ne n] at this
  rw [deg, mul_div_mul_right _ _ p.ne', div_le_iff₀ (by positivity)]; nlinarith

theorem eventually_even₃ (y : S.V.Subsheaf Y) {i} {h : ℝ} (h0 : 0 < h) (e0 : 0 < η) (e1 : η ≤ 1 / 2) (a : ht ((S.V.height i).emb Y) / h = 1 / 2)
    (b : ∀ j ≠ i, ht ((S.V.height j).emb Y) / h ≤ η ^ 2 / 3) : ∀ᶠ ρ : ℝ in atTop, ∀ᶠ m : ℕ in atTop, ∀ d > 0, ∀ G, IsGauss S.V.const (.ind Y) d (h * ρ) G →
      letI P := sys ⊤ G ^ m; letI x := m * (√d / ρ)
      (S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ S.Fixed P ∧ x / 4 ≤ (S.cls P).1 i ∧ (∀ j, (S.cls P).1 j ≤ x) ∧
        (S.V.height i).Even P ((S.cls P).1 i) (η * x) η ∧ ∀ j ≠ i, (S.V.height j).Even P 0 (η * x) η := by
  have s := isStack_ind S.V.packings Y; have sc := Nullstellensatz.Shadow.lawSupportedIn_ind Y
  have e2 : η ^ 2 ≤ η / 2 := by nlinarith
  filter_upwards [(tendsto_id.const_mul_atTop h0).eventually ((s.chern_gauss sc y (ε := h * (η ^ 2 / 3)) (by positivity)).and (eventually_ge_atTop 1000)),
    eventually_gt_atTop 0] with ρ ⟨near, large⟩ r0
  dsimp only [id] at near large
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (r := η ^ 2 / (200 * ρ)) (by positivity)).eventually
    (s.tail_gauss sc y (mul_pos h0 r0) (ε := η ^ 3 / (2400 * ρ)) (by positivity)), eventually_gt_atTop 0] with m tail m0 d d0 G g
  obtain ⟨sub, near⟩ := near d d0 G g
  replace tail := (tail d d0 G g).2 i
  obtain ⟨lo, hi⟩ := abs_le.1 (g.abs_rk_sub_le (ε := 1 / 12) sc d0 (by norm_num) (by norm_num) (by linarith))
  obtain ⟨x, x0, ex⟩ : ∃ x : ℝ, 0 < x ∧ √d = x * ρ := ⟨√d / ρ, by positivity, by field_simp⟩
  rw [ex] at near tail ⊢
  rw [mul_div_cancel_right₀ _ r0.ne']
  have rank : exc ⊤ G = 1 - rk G := by simp [exc]
  have p : 0 < 1 - rk G := by linarith
  have f : S.Fixed (sys ⊤ G) := fixed_sys.2 ⟨Class.top _, sub.1, rank ▸ p, by simpa⟩
  have deg (j) : ht ((S.V.height j).emb G) = (S.cls (sys ⊤ G)).1 j * (1 - rk G) := by rw [f.cls_fst_sys, top_inf_eq, rank]; field_simp
  have nn := (nef_cls (S := S) (sys ⊤ G)).fst_nonneg
  have close (j) : |2 * ht ((S.V.height j).emb G) - x * (ht ((S.V.height j).emb Y) / h)| ≤ x * (η ^ 2 / 3) := by
    have := (Varieties.abs_dot_le (S.V.family.ruling (j - 1)) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((S.V.family.nef_ruling (j - 1)).length_le.trans (by rw [Varieties.dot_rulings]; fin_cases j <;> simp +decide [Varieties.degree_ruling]))).trans near)
    rw [Varieties.dot_ruling, sub_add_cancel, map_sub, map_smul, (Varieties.subsheaf_family_iff.2 sub).degree_family,
      (Varieties.subsheaf_family_iff.2 y).degree_family] at this
    rw [show x * (η ^ 2 / 3) = x / h * (h * (η ^ 2 / 3)) by field_simp]
    grw [← this, ← abs_of_pos (div_pos x0 h0), ← abs_mul]
    exact (congrArg _ (by rw [smul_eq_mul]; field_simp)).le
  simp only [abs_le, deg] at close
  have main : x / 4 ≤ (S.cls (sys ⊤ G)).1 i ∧ (S.cls (sys ⊤ G)).1 i ≤ x := by
    obtain ⟨u, v⟩ := close i
    rw [a] at u v
    constructor <;> nlinarith [nn i]
  have cross (j) (n : j ≠ i) : (S.cls (sys ⊤ G)).1 j ≤ η ^ 2 * x := by nlinarith [(close j).2, b j n, nn j]
  have tilt {X} (f : S.Fixed X) (j) {Λ} (l : 0 ≤ Λ) : (S.V.height j).tilt X Λ ≤ (S.cls X).1 j := (rat_of_fixed f).2 ▸ (rat_of_fixed f).1.tilt_le j l
  have pow (j) : (S.cls (sys ⊤ G ^ m)).1 j = m * (S.cls (sys ⊤ G)).1 j := by rw [cls_pow f]; rfl
  have mx : 0 < m * x := by positivity
  simp only [pow]
  refine ⟨⟨sub, by linarith⟩, f.pow m, by linear_combination (m : ℝ) * main.1, fun j => ?_, ?_, fun j n => ?_⟩
  · gcongr; obtain rfl | n := eq_or_ne j i; exacts [main.2, (cross j n).trans (by nlinarith)]
  · have e3 : η ^ 3 ≤ 1 := pow_le_one₀ e0.le (by linarith)
    convert Height.even_pow (h := S.V.height i) (D := (S.cls (sys ⊤ G)).1 i) (Λ := η ^ 2 * (m * x) / 100) (δ := η ^ 3 * x / 800) (s := η * (m * x) / 5) (η := η) (m := m)
      f.isOver (by positivity) ((tilt f i (by positivity)).trans (le_add_of_nonneg_right (by positivity))) _ (by linarith) (le_of_eq (by ring)) (by nlinarith)
      (by grw [main.2, e3]; nlinarith [show 0 < (η * (m * x)) ^ 2 by positivity]) using 1
    · ring
    have := (S.V.height i).excess_mul_tilt_eq_tiltHt (Class.top _) sub.1 (Λ := η ^ 2 * (m * x) / 100 / 2) (by positivity)
    rw [rank, PHom.map_top, top_inf_eq] at this
    rw [show m * (η ^ 2 / (200 * ρ)) * (x * ρ) = η ^ 2 * (m * x) / 100 / 2 by field_simp; ring, ← this, deg,
      show η ^ 3 / (2400 * ρ) * (x * ρ) = η ^ 3 * x / 2400 by field_simp] at tail
    exact le_of_mul_le_mul_left (by linear_combination tail + η ^ 3 * x / 800 * hi) p
  refine (Height.block_of_tilt (m := η * (m * x) * η) (f.pow m).isOver (by positivity) ((tilt (f.pow m) j (by positivity)).trans ?_) le_rfl).even
    (mul_le_of_le_one_right (by positivity) (by linarith)) le_rfl le_rfl
  rw [pow]; linear_combination (m : ℝ) * cross j n

end RankTwoForms.Balls
