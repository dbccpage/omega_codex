import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.CyclePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ThetaPolytopes
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand.Limit FormsAsCovers.Graph Filter Topology Finset

variable {P ι : Type} {d : ℕ} [Meets d P] {z z' A B U u : P → ℝ} {w : Graph.Cycle P} {l : Filter ι}

def volOn (w : Graph.Cycle P) (A : P → ℝ) : ℝ := deg (w * cl A ^ (d - 1)) / (d - 1).factorial

theorem volOn_smul (t : ℝ) : volOn w (t • A) = t ^ (d - 1) * volOn w A := by simp [volOn, smul_pow, mul_div_assoc]

theorem volOn_unit (h : u ∈ units P) : volOn w (A + u) = volOn w A := by simp [volOn, cl_unit h]

theorem isDivisor_excess (a : IsDivisor A) (b : IsDivisor B) : IsDivisor (A - B)⁺ := (a.sub b).max .zero

theorem volOn_sup (a : IsDivisor A) (b : IsDivisor B) : volOn w (A ⊔ B + U) = volOn w (B + U) +
    (∑ i ∈ range (d - 1), deg (cl (A - B)⁺ * (w * (cl (A + U) ^ i * cl (B + U) ^ (d - 1 - 1 - i))))) / (d - 1).factorial := by
  have e : cl (A ⊔ B + U) - cl (B + U) = cl (A - B)⁺ := by rw [← map_sub]; congr 1; ext; simp [posPart_def]; grind
  have apart : cl (A - B)⁺ * (cl (A ⊔ B + U) - cl (A + U)) = 0 := by
    rw [← map_sub, add_sub_add_right_eq_sub]
    exact cl_mul_cl (isDivisor_excess a b) (v := A ⊔ B - A) ((a.max b).sub a) fun p => by simp [posPart_def]; grind
  rw [volOn, volOn, ← add_div, ← sub_add_cancel (cl (A ⊔ B + U) ^ _) (cl (B + U) ^ (d - 1)), ← geom_sum₂_mul, e, ← map_sum, ← map_add, add_comm, mul_add, sum_mul, mul_sum]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨y, k⟩ := sub_dvd_pow_sub_pow (cl (A ⊔ B + U)) (cl (A + U)) i
  linear_combination w * cl (B + U) ^ (d - 1 - 1 - i) * (cl (A - B)⁺ * k + y * apart)

theorem tendsto_volume (pos : 0 < d) (a : cl z * cl z = 0) (b : cl z' * cl z' = 0) (A) :
    Tendsto (fun N : ℝ => FormsAsCovers.Tests.volume (A + N • (z + z')) / N ^ 2) atTop (𝓝 (volOn (cl z * cl z') A)) := by
  have expand (t : Graph.Cycle P) (m : ℕ) : (cl A + t * (cl z + cl z')) ^ (m + 2) =
      cl A ^ (m + 2) + t * (m + 2) • (cl A ^ (m + 1) * (cl z + cl z')) + t * (t * ((m + 2) * (m + 1)) • (cl z * cl z' * cl A ^ m)) := by
    simp only [nsmul_eq_mul]
    induction m with
    | zero => push_cast; linear_combination t ^ 2 * (a + b)
    | succ m i => rw [pow_succ, i]; push_cast; linear_combination t ^ 2 * (m + 2) * cl A ^ m * (cl A * (a + b) + t * (m + 1) * (cl z' * a + cl z * b))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have inv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have := ((((inv.pow 2).mul_const (deg (cl A ^ (m + 2)))).add (inv.mul_const ((m + 2) * deg (cl A ^ (m + 1) * (cl z + cl z'))))).div_const
    ((m + 2).factorial : ℝ)).add_const (volOn (cl z * cl z') A)
  simp only [zero_pow two_ne_zero, zero_mul, zero_add, zero_div] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun t pos => ?_)
  dsimp only
  rw [FormsAsCovers.Tests.volume, map_add cl, map_smul, map_add cl, Algebra.smul_def t, expand]
  simp only [← Algebra.smul_def, map_add, map_smul, map_nsmul, volOn, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.factorial_succ]; push_cast; field_simp; ring

variable (z z') in
structure AreLegs : Prop where
  dim : 0 < d
  poly : IsHull z ∧ IsHull z'
  nonneg : 0 ≤ z ∧ 0 ≤ z'
  square : cl z * cl z = 0 ∧ cl z' * cl z' = 0
  big : ∃ H, IsHull H ∧ 0 < volOn (cl z * cl z') H

namespace AreLegs
variable (h : AreLegs z z')
include h

theorem made : Made IsPoly (cl z * cl z') := .cons h.poly.1.poly (by simpa using made_pow h.poly.2.poly 1)

theorem misses_of_concave (a : IsDivisor u) (pos : 0 ≤ u) (b : IsConvex B) (le : ∀ᶠ p in along (cl z * cl z'), u p ≤ -B p) : Misses (cl z * cl z') u := by
  refine ⟨a, pos, eq_zero_of_nef (deg ∘ₗ .mulLeft ℝ (cl u)) fun x n => le_antisymm ((deg_le_deg h.made a (v := -B) b.isDivisor.neg le n).trans ?_)
    (Made.nonneg (made_mul h.made.nef n) a pos)⟩
  simpa [mul_assoc, mul_left_comm] using Made.nonneg ((n.cons h.poly.2.convex).cons b) h.poly.1.convex.isDivisor h.nonneg.1

theorem volOn_mono (a : IsConvex A) (b : IsConvex B) (le : ∀ᶠ p in along (cl z * cl z'), A p ≤ B p) : volOn (cl z * cl z') A ≤ volOn (cl z * cl z') B := by
  have x := volOn_sup (w := cl z * cl z') (U := 0) a.isDivisor b.isDivisor
  simp only [(misses_of h.made (isDivisor_excess a.isDivisor b.isDivisor) (posPart_nonneg _) (by simpa [posPart_def] using le)).eq, sum_const_zero, zero_div] at x
  rw [sup_comm, volOn_sup b.isDivisor a.isDivisor] at x
  simp only [add_zero] at x
  exact x ▸ le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => Made.nonneg (made_mul h.made.nef (made_mul (made_pow b _) (made_pow a _)))
    (isDivisor_excess b.isDivisor a.isDivisor) (posPart_nonneg (B - A))) (by simp))

variable {X : Model P (d + 1)} (vol : X.vol = FormsAsCovers.Tests.volume)
include vol

theorem excessTendstoZero_of_deg_tendsto_zero {A B : ι → P → ℝ} (a : ∀ i, IsConvex (A i)) (b : ∀ i, IsConvex (B i))
    (gap : ∀ U, IsHull U → ∀ j k : ℕ, Tendsto (fun i => deg (cl (A i - B i)⁺ * (cl z * cl z' * (cl (A i + U) ^ j * cl (B i + U) ^ k)))) l (𝓝 0)) :
    X.ExcessTendstoZero (z + z') l A B := fun W big => by
  obtain ⟨H, poly, pos⟩ := h.big
  obtain ⟨t, e, p⟩ := ((big.eventually_smul (poly.smul (t := (d + 1 + 1 : ℕ)) (by positivity)).convex).and eventually_mem_nhdsWithin).exists
  replace pos : 0 < volOn (cl z * cl z') (t • H) := volOn_smul (P := P) t ▸ mul_pos (pow_pos p _) pos
  replace poly := poly.smul p.le
  have lim := tendsto_volume h.dim h.square.1 h.square.2
  filter_upwards [((tendsto_finsetSum (range (d - 1)) fun j _ => gap _ poly j (d - 1 - 1 - j)).div_const ((d - 1).factorial : ℝ)).eventually_lt_const
    (u := volOn (cl z * cl z') (t • H)) (by simpa)] with i lt
  have lt := (lim (A i ⊔ B i + t • H)).eventually_lt ((lim (B i + t • H)).add (lim (t • H))) (by rw [volOn_sup (a i).isDivisor (b i).isDivisor]; linarith)
  obtain ⟨N, lt, q⟩ := (lt.and (eventually_gt_atTop 0)).exists
  rw [← add_div, div_lt_div_iff_of_pos_right (by positivity), add_assoc, add_assoc, ← vol] at lt
  refine (eventually_ge_atTop ((d + 1 + 1 : ℕ) * N)).mono fun M le =>
    (e.add (.of_vol (a i) (b i) (poly.add ((h.poly.1.add h.poly.2).smul q.le)).convex lt)).mono fun p => ?_
  have := mul_le_mul_of_nonneg_right le (add_nonneg (h.nonneg.1 p) (h.nonneg.2 p))
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith

theorem atMost (a : IsDivisor A) (b : IsDivisor B) (le : ∀ᶠ p in along (cl z * cl z'), A p ≤ B p) : X.AtMost (z + z') A B := by
  have miss := misses_of h.made (isDivisor_excess a b) (posPart_nonneg _) (by simpa [posPart_def] using le)
  obtain ⟨H, k⟩ := a.sub b
  refine (Model.AtMost.atMost_of_excessTendstoZero (h.excessTendstoZero_of_deg_tendsto_zero vol (l := pure ()) (A := fun _ => H + (A - B)) (fun _ => k.convex_add) (fun _ => k.convex) fun _ _ _ _ => ?_)).mono (by simp)
  rw [add_sub_cancel_left, miss.eq]; exact tendsto_const_nhds

end AreLegs
end FormsAsCovers.Summit.Robustness.Polytopes
