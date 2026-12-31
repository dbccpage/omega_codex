import Gln.GaussianModel.Foundations.Flag.Main
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Finset
open scoped BigOperators
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Fintype I] [Nonempty I] (g : I → Map α α)

theorem d2_sq_le_two (x y z : GaussianFoundations.Flag α) : d2 x z ^ 2 ≤ 2 * d2 x y ^ 2 + 2 * d2 z y ^ 2 := by
  nlinarith [d2_triangle x y z, d2_comm y z, d2_nonneg x z, sq_nonneg (d2 x y - d2 z y)]

def walk : Module.End ℝ (GaussianFoundations.Flag α → ℝ) where
  toFun φ y := 𝔼 i, φ (y.map (g i))
  map_add' _ _ := funext fun _ => expect_add_distrib ..
  map_smul' _ _ := funext fun _ => (mul_expect ..).symm

omit [Nonempty I] in
theorem walk_succ (n φ y) : (walk g ^ (n + 1)) φ y = 𝔼 i, (walk g ^ n) φ (y.map (g i)) := by rw [pow_succ']; rfl

variable {g} {𝒞 : Set (GaussianFoundations.Flag α)}

theorem le_walk (m : ∀ x ∈ 𝒞, ∀ i, x.map (g i) ∈ 𝒞) {φ : GaussianFoundations.Flag α → ℝ} {c} (h : ∀ x ∈ 𝒞, c ≤ φ x) : ∀ n : ℕ, ∀ y ∈ 𝒞, c ≤ (walk g ^ n) φ y
  | 0, y, k => h y k
  | n + 1, y, k => by rw [walk_succ]; exact le_expect univ_nonempty fun i _ => le_walk m h n _ (m y k i)

theorem walk_le (e : ∀ i, (g i).IsEmb) (F : GaussianFoundations.Flag α) {n r : ℕ} (l : n ≤ r) {B : (Fin r → I) → GaussianFoundations.Flag α}
    (h : ∀ w j, (B w).map (g (w j)) = B w) (y) : (walk g ^ n) (d2 · F ^ 2) y ≤ 𝔼 w, (2 * d2 y (B w) ^ 2 + 2 * d2 F (B w) ^ 2) := by
  induction n generalizing r y with
  | zero => exact le_expect univ_nonempty fun _ _ => d2_sq_le_two ..
  | succ n H =>
    obtain _ | r := r
    · omega
    rw [walk_succ, ← Fintype.expect_equiv (Fin.consEquiv fun _ => I) _ _ fun _ => rfl, ← univ_product_univ, expect_product]
    refine expect_le_expect fun i _ => (H (r := r) (by omega) (B := fun w => B (Fin.cons i w)) (fun w j => by simpa using h (Fin.cons i w) j.succ) _).trans_eq ?_
    refine expect_congr rfl fun w _ => ?_
    have k := (e i).d2 y (B (Fin.cons i w))
    rw [show (B _).map (g i) = _ from h (Fin.cons i w) 0] at k
    rw [k]; rfl

variable [CompleteSpace α]

theorem d2_sq_between (x y z : GaussianFoundations.Flag α) {s : ℝ} (a : 0 ≤ s) (b : 0 ≤ 1 - s) :
    d2 ((1 - s) • x + s • y) z ^ 2 ≤ (1 - s) * d2 x z ^ 2 + s * d2 y z ^ 2 - s * (1 - s) * d2 x y ^ 2 := by
  have h := le_pair_add_left ((1 - s) • x) (s • y) z
  simp only [d2_sq, Flag.norm_add_sq, Flag.norm_smul _ a, Flag.norm_smul _ b, pair_smul_left _ _ a, pair_smul_left _ _ b, pair_smul_right _ _ a] at h ⊢
  linarith

theorem exists_smooth (e : ∀ i, (g i).IsEmb) (inv : ∀ i a, g i (g i a) = a) (m : ∀ x ∈ 𝒞, ∀ i, x.map (g i) ∈ 𝒞)
    (convex : ∀ x ∈ 𝒞, ∀ y ∈ 𝒞, ∀ s : ℝ, 0 < s → 0 < 1 - s → (1 - s) • x + s • y ∈ 𝒞) {C E : ℝ} (bdd : ∀ x ∈ 𝒞, ∀ y ∈ 𝒞, d2 x y ^ 2 ≤ C)
    {F} (k : F ∈ 𝒞) {r : ℕ} (r0 : 0 < r) {B : (Fin r → I) → GaussianFoundations.Flag α} (fix : ∀ w j, (B w).map (g (w j)) = B w) (E0 : 0 < E)
    (near : 𝔼 w, d2 F (B w) ^ 2 ≤ E) : ∃ x ∈ 𝒞, d2 x F ^ 2 + r / 4 * 𝔼 i, d2 x (x.map (g i)) ^ 2 ≤ 20 * E := by
  let f (x : GaussianFoundations.Flag α) := d2 x F ^ 2 + r / 4 * 𝔼 i, d2 x (x.map (g i)) ^ 2
  have e0 (x : GaussianFoundations.Flag α) : 0 ≤ 𝔼 i, d2 x (x.map (g i)) ^ 2 := by positivity
  have W {n} (l : n ≤ r) : (walk g ^ n) (d2 · F ^ 2) F ≤ 4 * E := by
    have := walk_le e F l fix F
    rw [expect_add_distrib, ← mul_expect] at this; linarith
  obtain ⟨s, ⟨s1, sC⟩, s0⟩ : ∃ s : ℝ, (0 < 1 - s ∧ r * s * C < E) ∧ 0 < s :=
    (((continuousAt_const.eventually_lt (by fun_prop) (by simp)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa))).filter_mono (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have low {x} (h : x ∈ 𝒞) : sInf (f '' 𝒞) ≤ f x := csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩ ⟨x, h, rfl⟩
  obtain ⟨_, ⟨x, h, rfl⟩, l⟩ := exists_lt_of_csInf_lt ⟨_, Set.mem_image_of_mem f k⟩ (lt_add_of_pos_right _ (mul_pos s0 E0))
  refine ⟨x, h, ?_⟩
  let D (y : GaussianFoundations.Flag α) := d2 y x ^ 2
  have step (y) (u : y ∈ 𝒞) : f x - s * E - (1 - s) * d2 x F ^ 2 - r / 4 * ((1 - s) ^ 2 * 𝔼 i, d2 x (x.map (g i)) ^ 2 + s ^ 2 * C) ≤
      (s • (d2 · F ^ 2) + (r / 2 * s * (1 - s)) • (walk g D - D) : _ → ℝ) y := by
    set z := (1 - s) • x + s • y
    have one (i) : d2 z (z.map (g i)) ^ 2 ≤ (1 - s) ^ 2 * d2 x (x.map (g i)) ^ 2 + 2 * s * (1 - s) * (D (y.map (g i)) - D y) + s ^ 2 * C := by
      have swap (a b : GaussianFoundations.Flag α) : d2 a (b.map (g i)) = d2 b (a.map (g i)) := by
        rw [← (e i).d2, d2_comm]; congr 1; ext t : 1; exact inv ..
      have a := d2_sq_between x y (z.map (g i)) s0.le s1.le
      have b := d2_sq_between x y (x.map (g i)) s0.le s1.le
      have c := d2_sq_between x y (y.map (g i)) s0.le s1.le
      rw [swap x, swap y] at a; rw [swap y] at b
      simp only [D, d2_comm _ x]
      linear_combination a + (1 - s) * b + s * c + s ^ 2 * bdd y u _ (m y u i)
    have a := expect_le_expect (s := univ) fun i _ => one i
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at a
    have b : sInf _ ≤ d2 z F ^ 2 + _ := low (convex x h y u s s0 s1)
    have c : 0 ≤ s * (1 - s) * d2 x y ^ 2 := by positivity
    change _ ≤ s * d2 y F ^ 2 + _ * (𝔼 i, D (y.map (g i)) - D y)
    linear_combination l.le + b + c + r / 4 * a + d2_sq_between x y F s0.le s1.le
  have sum := sum_le_sum (s := range r) fun n _ => le_walk m step n F k
  simp only [map_add, map_smul, map_sub, ← Module.End.mul_apply, ← pow_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_const] at sum
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub fun n => (walk g ^ n) D F] at sum
  have a := sum_le_card_nsmul (range r) _ _ fun n l => W (mem_range.1 l).le
  have b := le_walk m (φ := (2 : ℝ) • (d2 · F ^ 2) - D) (c := -(2 * d2 x F ^ 2)) (fun y _ => by simp [D]; linarith [d2_sq_le_two y F x]) r F k
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, card_range, nsmul_eq_mul, pow_zero, Module.End.one_apply] at sum a b
  rw [show D F = d2 x F ^ 2 by rw [d2_comm]] at sum
  have c : 0 ≤ r * s * (r / 8 * (1 + 2 * (1 - s)) * 𝔼 i, d2 x (x.map (g i)) ^ 2 + s / 2 * d2 x F ^ 2 + 4 * s * E + 3 / 4 * E) := by positivity
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * s / 2)
  simp only [f] at sum
  linear_combination sum + s * a + (r / 2 * s * (1 - s)) * (b + 2 * W le_rfl) + (r * s / 4) * sC.le + c
