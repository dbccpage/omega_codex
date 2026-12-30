import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Centre

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open FormsAsCovers.Summit.Products.Lat (Stage Margins grid)
open scoped NNRat

theorem add_grid (q a b x y) : grid q a b 0 + grid q x y 0 = grid q (a + x) (b + y) 0 := by
  simp only [grid, Products.Lat.Dir.by, Nat.cast_add, add_div, Pi.single_add, Nat.cast_zero, zero_div, Pi.single_zero]; abel

theorem exists_even (d : ℕ) [NeZero d] : ∃ N : ℕ, ∀ r, ∃ u > 0, ∃ C : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {M : Margins} {m} {a b x y : ℕ}, S.IsSmooth M m → IsSoft S → F.r₁ ⊔ F.r₂ ≤ r → 0 < M.η * m →
    N * (u * x) ≤ a ∧ a + (N + 1) * (u * x) ≤ M.q' → N * (u * y) ≤ b ∧ b + (N + 1) * (u * y) < M.q' → IsEven S (C * (M.η * m)) N (grid M.q' (u * x) (u * y) 0) (grid M.q' a b 0) := by
  refine (exists_isRound d).imp fun N h r => ?_
  obtain ⟨i, ⟨C, h⟩, big⟩ := ((h (r + 2)).and (eventually_ge_atTop r)).exists
  replace big := big.trans_lt i.lt_two_pow_self
  refine ⟨2 ^ i, by positivity, C * 2, fun {P ι} _ X H F W S M m a b x y smooth soft few pos ⟨lo, hi⟩ ⟨lo', hi'⟩ ν ξ wide => ?_⟩
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_add_of_le lo) (exists_add_of_le lo')
  have two : (0 : ℝ) < (2 ^ i)⁻¹ := by positivity
  let J : Finset Bool := {j | cond j x y ≠ 0}
  let A (j : Bool) := cond j F.first F.second
  let θ (j : Bool) : ℚ≥0 := cond j (x / M.q') (y / (2 * M.q'))
  have sum (c : Bool → ℕ) : ∑ j : J, c j • (A j).i.by (θ j) = grid M.q' (c true * x) (c false * y) 0 := by
    rw [sum_coe_sort J fun j => c j • (A j).i.by (θ j), sum_filter_of_ne (by rintro (_ | _) - n e <;> simp only [cond_true, cond_false] at e <;> simp [θ, e] at n)]
    simp only [Fintype.sum_bool, grid, A, θ, cond, ← Pi.single_smul]; simp [mul_div_assoc]
  refine (h (J := J) (x := (A ·)) (θ := (θ ·)) (g := grid M.q' a b 0) (ν := (2 ^ i : ℝ)⁻¹ • ν.1) soft 
    (fun ε p => (ν.2.1 (2 ^ i * ε) (by positivity)).mono fun n h => 
      ⟨convex_of (convex_smul h.1 two.le) (by simp [smul_smul]), convex_of (convex_smul h.2 two.le) (by simp [smul_sub, smul_smul])⟩)
    (fun n => ⟨(wide n).smul two, fun p => mul_nonneg two.le ((ν.2.2 n).2 p)⟩) ξ.2.1 ξ.2.2 ((Fintype.card_subtype_le _).trans (by simp))
    (by rintro ⟨_ | _, _⟩ <;> simp only [A, cond] <;> omega) pos le_rfl fun c bound => ?_).mono fun n h V => ?_
  · obtain ⟨c, rfl, le⟩ : ∃ e : Bool → ℕ, (e ·.1) = c ∧ ∀ j, e j ≤ 2 * (N * 2 ^ i) := ⟨fun j => if m : j ∈ J then c ⟨j, m⟩ else 0, by simp, fun j => by dsimp; split <;> simp [bound]⟩
    have p := Nat.mul_le_mul_right x (le true); have q := Nat.mul_le_mul_right y (le false)
    rw [sum, add_grid]
    rintro ⟨_ | _, m⟩
    exacts [smooth.second _ (by nlinarith) _ _ (by simp [J] at m; positivity) (by nlinarith [show F.r₂ + 1 ≤ 2 ^ i by omega]), smooth.first _ (by nlinarith) _ _ (by simp [J] at m; positivity)
      (by nlinarith [show F.r₁ + 1 ≤ 2 ^ i by omega])]
  have step : ∑ j : J, F.deg ((A j).i.by (θ j)) n = _ := (map_sum (degree F n) ..).symm.trans (congrArg _ (by simpa only [Pi.one_apply, one_smul] using sum 1))
  convert h V.V V.pos V.sees using 1
  rotate_right; · push_cast; ring
  all_goals rw [step]; simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, Pi.add_apply, degree, term, AddMonoidHom.coe_mk, ZeroHom.coe_mk, grid, F.deg_add, F.deg_by, Pi.smul_apply]; push_cast; match_scalars <;> field_simp <;> ring

end FormsAsCovers.Summit.Prime.Interior
