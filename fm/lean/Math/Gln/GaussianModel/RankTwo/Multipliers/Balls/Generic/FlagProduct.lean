import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.FlagClass
import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Subsheaves
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.YomdinInequality
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Real

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : Sys (Fun k)} {Y G : (Fun k).Sub Unit} {η : ℝ}

theorem rat_of_fixed (x : S.Fixed X) : Bases.Rat S.V.height X ∧ Bases.deg S.V.height X = (S.cls X).1 :=
  ⟨⟨x.isOver, fun i => by simpa only [Varieties.Sheaf.tilt_family] using x.bdd i⟩, funext fun i => by
    simp only [x.cls_fst, Bases.deg, Varieties.deg, Varieties.Sheaf.tilt_family]⟩

theorem eventually_even (y : S.V.Subsheaf Y) {i} (e0 : 0 < η) (e1 : η ≤ 1 / 2) (a : ht ((S.V.height i).emb Y) = 1 / 2)
    (b : ∀ j ≠ i, ht ((S.V.height j).emb Y) ≤ η ^ 2 / 3) : ∀ᶠ ρ : ℝ in atTop, ∀ᶠ m : ℕ in atTop, ∀ d > 0, ∀ G, IsGauss S.V.const (.ind Y) d ρ G →
      letI P := sys ⊤ G ^ m; letI x := m * (√d / ρ)
      (S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ S.Fixed P ∧ x / 4 ≤ (S.cls P).1 i ∧ (∀ j, (S.cls P).1 j ≤ x) ∧
        (S.V.height i).Even P ((S.cls P).1 i) (η * x) η ∧ ∀ j ≠ i, (S.V.height j).Even P 0 (η * x) η := by
  have s := isStack_ind S.V.packings Y; have sc := Nullstellensatz.Shadow.lawSupportedIn_ind Y
  have e2 : η ^ 2 ≤ η / 2 := by nlinarith
  filter_upwards [s.chern_gauss sc y (ε := η ^ 2 / 3) (by positivity), eventually_ge_atTop 1000] with ρ near large
  have r0 : 0 < ρ := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (r := η ^ 2 / (200 * ρ)) (by positivity)).eventually
    (s.tail_gauss sc y r0 (ε := η ^ 3 / (2400 * ρ)) (by positivity)), eventually_gt_atTop 0] with m tail m0 d d0 G g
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
  have close (j) : |2 * ht ((S.V.height j).emb G) - x * ht ((S.V.height j).emb Y)| ≤ x * (η ^ 2 / 3) := by
    have := (Varieties.abs_dot_le (S.V.family.ruling (j - 1)) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((S.V.family.nef_ruling (j - 1)).length_le.trans (by rw [Varieties.dot_rulings]; fin_cases j <;> simp +decide [Varieties.degree_ruling]))).trans near)
    rw [Varieties.dot_ruling, sub_add_cancel, map_sub, map_smul, (Varieties.subsheaf_family_iff.2 sub).degree_family,
      (Varieties.subsheaf_family_iff.2 y).degree_family] at this
    grw [← this, ← abs_of_pos x0, ← abs_mul, abs_of_pos x0]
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

variable {K : Ground} (O : Origin K)

theorem member_height (m) : K.S.V.Subsheaf (O.emb (O.G.member m)) ∧ ∀ i, ht ((K.S.V.height i).emb (O.emb (O.G.member m))) = m.scale i / 2 := by
  obtain ⟨e, h⟩ := O.change
  have y := O.G.subsheaf (O.G.formula_member m)
  have : O.emb (O.G.member m) = e.toPartialFieldEmb (O.G.toSurf.toPartialFieldEmb (O.G.member m)) := by rw [h]; rfl
  have f := O.G.toSurf.field y.1
  have b (i) := (O.G.toSurf.bdl i y.1).2 (y.2 i)
  rw [this]
  exact ⟨⟨e.field f, fun i => (e.bdl i f).2 (b i)⟩, fun i => (e.ht i f (b i)).trans ((O.G.toSurf.ht i y.1 (y.2 i)).trans (O.G.height_member ..))⟩

include O in
theorem exists_levels : ∃ (Y : Fin 2 → _) (m : ℕ) (ρ : ℝ), (∀ j, K.S.V.Subsheaf (Y j)) ∧ 0 < m ∧ 1 ≤ ρ ∧ ∀ R ≥ 3, ∀ n > 0, ∃ l : List _, l.length = 2 * m * R ∧
    (∀ G ∈ l, (K.S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ ∃ j, ∃ d ≥ n ^ 2, IsGauss K.S.V.const (.ind (Y j)) d ρ G) ∧
      letI P := (l.map (sys ⊤)).prod
      K.S.Fixed P ∧ (∀ i, (K.S.cls P).1 i ≤ m * (2 ^ 30) ^ R * (n : ℕ)) ∧ (2 ^ 34) ^ R / (8 * m) ≤ P.hull K.S.V.const ((2 ^ 34) ^ R) := by
  obtain ⟨η, eη⟩ : ∃ η : ℝ, η = 1 / 2 ^ 66 := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [eη]; positivity
  let M (i : Fin 2) : Member := ⟨1, fun j => if j = i then 1 else .real (η ^ 2 / 2)⟩
  have y (i) := member_height O (M i)
  obtain ⟨ρ, H, r1⟩ := ((eventually_all.2 fun i => eventually_even (i := i) (y i).1 e0 (by rw [eη]; norm_num) (by rw [(y i).2]; simp [M, Member.scale, -Member.coe_leg])
    fun j n => by rw [(y i).2]; simp [M, n, Member.scale, -Member.coe_leg, e0]; linarith [sq_nonneg η]).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, H, m0⟩ := ((eventually_all.2 H).and (eventually_gt_atTop 0)).exists
  refine ⟨fun i => O.emb (O.G.member (M i)), m, ρ, fun i => (y i).1, m0, r1, fun R r3 n n0 => ?_⟩
  have key (R : ℕ) : ∃ l : List _, l.length = 2 * m * R ∧
      (∀ G ∈ l, (K.S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ ∃ j, ∃ d ≥ n ^ 2, IsGauss K.S.V.const (.ind (O.emb (O.G.member (M j)))) d ρ G) ∧
      letI P := (l.map (sys ⊤)).prod
      K.S.Fixed P ∧ (∀ i, (K.S.cls P).1 i ≤ m * ((2 ^ 30) ^ R * n / ρ) / 2 ^ 28) ∧ R * (34 * log 2 + 1) ≤ Bases.ent K.S.V.const P := by
    induction R with
    | zero => exact ⟨[], rfl, by simp, .one, fun i => by simp; positivity, by simpa using Bases.ent_nonneg (F := K.S.V.field) .one⟩
    | succ R ih =>
      obtain ⟨l, len, mem, f, deg, ent⟩ := ih
      choose G g using fun i => exists_isGauss K.S.V.packings (.ind (O.emb (O.G.member (M i)))) (((2 ^ 30) ^ R * n) ^ 2) (zero_le_one.trans r1)
      have H (i) := H i _ (by positivity) _ (g i)
      rw [show √((((2 ^ 30) ^ R * n) ^ 2 : ℕ) : ℝ) = (2 ^ 30) ^ R * n by rw [Nat.cast_pow, sqrt_sq (by positivity)]; norm_num] at H
      rw [show m * ((2 ^ 30) ^ (R + 1) * n / ρ) = 2 ^ 30 * (m * ((2 ^ 30) ^ R * n / ρ)) by ring]
      have x0 : 0 < m * ((2 ^ 30) ^ R * n / ρ) := by positivity
      generalize m * ((2 ^ 30) ^ R * n / ρ) = x at H deg x0 ⊢
      choose sub v lo hi same other using H
      refine ⟨l ++ (.replicate m (G 0) ++ .replicate m (G 1)), by simp [len]; ring, fun A a => ?_, ?_⟩
      · have le : n ^ 2 ≤ ((2 ^ 30) ^ R * n) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _
        simp only [List.mem_append, List.mem_replicate] at a
        obtain a | ⟨-, rfl⟩ | ⟨-, rfl⟩ := a
        exacts [mem A a, ⟨sub 0, 0, _, le, g 0⟩, ⟨sub 1, 1, _, le, g 1⟩]
      simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      refine ⟨f.mul ((v 0).mul (v 1)), fun i => ?_, ?_⟩
      · simp only [cls_mul f ((v 0).mul (v 1)), cls_mul (v 0) (v 1), Prod.fst_add, Pi.add_apply]; linarith [deg i, hi 0 i, hi 1 i]
      subst eη
      have fine : Bases.Fine K.S.V.height (sys ⊤ (G 0) ^ m * sys ⊤ (G 1) ^ m) (fun i => (K.S.cls (sys ⊤ (G i) ^ m)).1 i) (x / 2 ^ 28) (2 ^ 28) (1 / 2) :=
        ⟨⟨fun i => sys ⊤ (G i) ^ m, ⟨fun i => (v i).isOver, fun i => (same i).mono (by linarith) (by norm_num), fun n => (other _ _ n).mono (by linarith) (by norm_num)⟩, rfl⟩,
          by positivity, by norm_num, le_rfl, fun i => by linarith [hi i i]⟩
      have := fine.ent_add_le (u := fun _ => x / 2 ^ 28) K.S.rich (rat_of_fixed f).1 (fun _ => le_rfl) (fun i => by linarith [lo i]) ((rat_of_fixed f).2 ▸ deg)
      have gain (i) : log (x / 2 ^ 28) + 26 * log 2 ≤ log ((K.S.cls (sys ⊤ (G i) ^ m)).1 i) := by
        grw [← lo i, show x / 4 = x / 2 ^ 28 * 2 ^ 26 by ring, log_mul (by positivity) (by positivity), log_pow]; rfl
      simp only [Fin.sum_univ_two] at this
      push_cast; linarith [gain 0, gain 1, log_two_gt_d9]
  obtain ⟨l, len, mem, f, deg, ent⟩ := key R
  refine ⟨l, len, mem, f, fun i => (deg i).trans ((div_le_self (by positivity) (by norm_num)).trans (by grw [← r1]; simp [mul_assoc])), le_of_not_gt fun h => ?_⟩
  have rank : (3 ^ l.length)⁻¹ ≤ (l.map (sys ⊤)).prod.rank := by
    clear len f deg ent h
    induction l with
    | nil => simp
    | cons G l ih =>
      grw [List.map_cons, List.prod_cons, Sys.rank_mul, ← ih fun A a => mem A (.tail _ a), List.length_cons, pow_succ', mul_inv]
      · gcongr; simp [exc]; linarith [(mem G (.head _)).1.2]
      exact Sys.rank_nonneg _
  generalize (l.map (sys ⊤)).prod = P at *
  have m1 : (1 : ℝ) ≤ 8 * m := by norm_cast; omega
  have u1 : (1 : ℝ) ≤ (2 ^ 34) ^ R := one_le_pow₀ (by norm_num)
  have := Bases.ent_le (c := (8 * m)⁻¹) (τ := 8 * m * 3 ^ l.length) f.isOver.1 u1 (one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ (by norm_num))) (by positivity)
    (by grw [← rank, P.size_le_one]; field_simp; rfl; exact P.rank_nonneg.trans P.rank_le_size) fun Λ z => by
      generalize ((2 : ℝ) ^ 34) ^ R = u at h u1 ⊢
      obtain a | a := le_total Λ u
      · exact (Sys.hull_mono z a).trans (h.le.trans ((div_le_self (by positivity) m1).trans (le_add_of_nonneg_left (by positivity))))
      have := (Bases.mul_min_le (X := P) (k := K.S.V.const) (ν := Λ) (Λ := u) (by linarith) (by positivity)).trans h.le
      rw [min_eq_right a, div_eq_inv_mul u, mul_le_mul_iff_left₀ (by positivity), div_le_iff₀ (by linarith)] at this
      linarith
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, len] at this
  grw [log_le_sub_one_of_pos (x := 8 * m) (by positivity), log_le_sub_one_of_pos three_pos] at this
  rw [show (8 * (m : ℝ))⁻¹ * (1 + (8 * m - 1 + (2 * m * R : ℕ) * (3 - 1))) = 1 + R / 2 by push_cast; field_simp; ring] at this
  push_cast at this
  linarith [show (3 : ℝ) ≤ R from mod_cast r3]

end RankTwoForms.Balls
