import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SolutionBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LagrangeEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TameSheafPolynomials

namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Finset Transport Tests
open Products.Generic (Site)
open FormsAsCovers.Shear (tw)
open RamanujanBound RamanujanBound.Axes

theorem exists_drift (d : ℕ) [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ t : ℚ≥0, t ≤ 1 → ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {g : Deg H} (E : Y.Cx H) (a : Deg H) {b}
    (τ : (Deg H → ℝ) →ₗ[ℝ] ℝ), IsConvex g.1 → letI f (x : ℝ) := τ (Rough.shift (a + x • g) E.obj.chi); (∀ j ≤ d, |f j| ≤ b) → |f t - f 0| ≤ t * (C * b) := by
  let L := Lagrange.basis (range (d + 1)) (Nat.cast : ℕ → ℝ)
  obtain ⟨C, one, bound⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (f := fun t => ∑ j ∈ range (d + 1), |(L j).divX.eval t|) (by fun_prop)).bddAbove.exists_ge 1
  refine ⟨C, one, fun t small P _ X Y H g E a b τ cv le => ?_⟩
  have ample {g : Deg H} (a : Deg H) (am : IsAmple (Y.all.rich H) g) (t : ℚ) : E.obj.chi (a + (t : ℝ) • g) = ∑ j ∈ range (d + 1), (L j).eval (t : ℝ) * E.obj.chi (a + (j : ℝ) • g) := by
    obtain ⟨p, deg, e⟩ := am.rich.divisible.exists_poly ((switch am.axes).obj ((tw _ _ a).obj E))
    replace e (t : ℚ) : E.obj.chi (a + (t : ℝ) • g) = p.eval ↑t := by rw [← e, Rough.chi_switch, Rough.chi_twist, add_comm]; rfl
    conv_lhs => rw [e, Lagrange.eq_interpolate (f := p) (s := range (d + 1)) Nat.cast_injective.injOn (Polynomial.degree_le_natDegree.trans_lt (by rw [card_range]; norm_cast; omega))]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun j _ => by have := e j; push_cast at this; rw [this, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have eq (t : ℚ) : Rough.shift (a + (t : ℝ) • g) E.obj.chi = ∑ j ∈ range (d + 1), (L j).eval (t : ℝ) • Rough.shift (a + (j : ℝ) • g) E.obj.chi := funext fun c => by
    obtain ⟨f, e⟩ := Rough.IsPoly.chi E
    choose p val using fun x : ℝ => f.exists_line (c + a + x • g) (x • Space.polar H)
    have k : p t = ∑ j ∈ range (d + 1), .C ((L j).eval (t : ℝ)) * p j := Polynomial.eq_of_infinite_eval_eq _ _ <|
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℝ)) (Nat.cast_injective.comp Nat.succ_injective) fun k => by
        have h := ample (g := g + (k + 1) • Space.polar H) (c + a) ⟨(k + 1 : ℕ), by positivity,
          show IsConvex (g + (k + 1) • Space.polar H - ((k + 1 : ℕ) : ℝ) • Space.polar H).1 by rwa [Nat.cast_smul_eq_nsmul, add_sub_cancel_right]⟩ t
        simpa only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_C_mul, ← val, e, smul_add, add_assoc, smul_comm (k + 1) (_ : ℝ)] using h
    replace k := congrArg (Polynomial.eval ((0 : ℕ) : ℝ)) k
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_C_mul, ← val, e] at k
    simpa [Rough.shift, add_assoc] using k
  have val (j) : (L j).eval (t : ℝ) - (L j).eval 0 = t * (L j).divX.eval (t : ℝ) := by nth_rw 1 [← (L j).divX_mul_X_add]; simp [Polynomial.coeff_zero_eq_eval_zero, mul_comm]
  have b0 := (abs_nonneg _).trans (le 0 d.zero_le)
  beta_reduce
  rw [← Rat.cast_nnratCast t, ← Rat.cast_zero, eq, eq]
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, ← sub_mul, Rat.cast_nnratCast, Rat.cast_zero, val]
  grw [abs_sum_le_sum_abs, ← bound _ ⟨t, ⟨t.cast_nonneg, mod_cast small⟩, rfl⟩, sum_mul, mul_sum]
  exact sum_le_sum fun j m => by grw [abs_mul, abs_mul, le j (mem_range_succ_iff.1 m), abs_of_nonneg t.cast_nonneg, mul_assoc]

namespace Main.Choices
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

theorem exists_first_le (y : ℝ) : ∃ c ≥ 0, ∀ Q : Fin 2 → C.T.P → ℝ, (∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q 1)) →
    ∀ᶠ H in Fibres.polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) (j), ∀ q > C.dim, ∀ κ > 0, ∀ μ, ∀ ε > 0, ∀ᶠ n in F.frame.𝒰, ∀ k ≤ C.dim, ∀ ⦃E s⦄, Transport.IsThick E →
      Rough.IsTame (F.frame.deg 1 n) κ (μ * W.unit n) E → (∀ m ∈ Set.Icc 1 q, ∀ᶠ i in atTop, FormsAsCovers.Tests.Mods.row E (F.frame.deg ((S.add (Steps.tick .one q m)).far i) n) ≤ s * S.unit n i) →
        ∀ σ, |GaussianFoundations.Flow.pos _ σ| ≤ y → |F.solution a (S.add (Dir.one.by k)) (some 1) j n E σ| ≤ c * s + ε := by
  have h := @exists_solution_le G C _ a (some 1) y
  obtain ⟨d, e⟩ : ∃ d, C.dim = d := ⟨_, rfl⟩
  refine (@h (2 * (d + 1))⁻¹ (by positivity) (inv_le_one_of_one_le₀ (by norm_cast; omega)) (2 * (d + 1) * (d + 1)) (by positivity)).imp fun c => .imp_right fun h Q ex =>
    (h Q fun _ e => e ▸ ex).mono fun H h F W S j q big κ κ0 μ ε ε0 => (Set.finite_Iic C.dim).eventually_all.2 fun k (low : k ≤ _) => ?_
  replace big := e.ge.trans_lt big; replace low := low.trans e.le
  obtain ⟨u, u0, lo, hi⟩ : ∃ u > 0, (d + 1) * u ≤ q ∧ q ≤ 2 * (d + 1) * u :=
    have p := Nat.div_pos big d.succ_pos; ⟨_, p, Nat.mul_div_le .., by nlinarith only [p, Nat.lt_mul_div_succ q d.succ_pos]⟩
  have q0 := Nat.zero_lt_of_lt big
  have step : (2 * (d + 1) : ℚ≥0)⁻¹ ≤ u / q := by grw [hi]; exact le_of_eq (by push_cast; field_simp)
  refine (h F S j (e := Dir.one.by k) (o := Steps.tick .one q u) (p := Steps.tick .one q u) (fun i => ?_) (fun _ => le_mul_of_one_le_left (by positivity) (by norm_cast; nlinarith only))
    (by rintro i (rfl : 1 = i); simpa using step) κ κ0 μ ε ε0).mono fun n h E s thick tame rows => h thick tame fun m le => ?_
  · obtain rfl | n := eq_or_ne i .one
    · norm_cast; grw [show Steps.tick .one q u .one = u / q by simp, ← step, show Dir.one.by k .one = k by simp, low.trans d.le_succ]; exact le_of_eq (by push_cast; field_simp)
    simp [n]
  rw [show Steps.tick .one q u + m • Steps.tick .one q u = Steps.tick .one q ((m + 1) * u) from funext fun i => by cases i <;> simp; ring]
  exact rows _ ⟨Nat.mul_pos m.succ_pos u0, by grw [le.trans e.le, lo]⟩

end FormsAsCovers.Summit.Main.Choices
