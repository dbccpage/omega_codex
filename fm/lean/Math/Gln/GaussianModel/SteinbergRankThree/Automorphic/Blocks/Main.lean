import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.FunctionalEquation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.Mollifier
import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.CriticalLineIntegral

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Filter Topology Real ComplexConjugate

theorem phases_near {a b : Circle} {y y₁ y₂ y₃ : ℂ} {e c : ℝ} (h : ‖y₁ - a * conj y₂‖ ≤ e) (k : ‖y - b * conj y₃‖ ≤ e)
    (l₁ : ‖y₁ - y‖ ≤ c) (l₂ : ‖y₂ - y‖ ≤ c) (l₃ : ‖y₃ - y‖ ≤ c) : ‖(a - b : ℂ)‖ * ‖y‖ ≤ 2 * e + 3 * c := by
  rw [← Complex.norm_conj y, ← norm_mul, show (a - b) * conj y = y₁ - y + (y - b * conj y₃) + b * conj (y₃ - y) - (y₁ - a * conj y₂ + a * conj (y₂ - y)) by
    simp only [map_sub]; ring]
  grw [norm_sub_le, norm_add₃_le, norm_add_le]; simp only [norm_mul, Circle.norm_coe, Complex.norm_conj]; linarith

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

theorem centre_near (A : Series S) (B) {η : ℝ} (p : 0 < η) : ∀ᶠ Q in atTop, ∀ ψ, InFamily S B Q ψ → |A.κ ψ / log Q - 3 / 2 - 3 / 2| ≤ η := by
  filter_upwards [A.κ_near B η p, eventually_gt_atTop 1] with Q h o ψ m
  have L := log_pos o
  rw [sub_sub, add_halves, div_sub' L.ne', abs_div, abs_of_pos L, div_le_iff₀ L, mul_comm]; exact h ψ m

instance [HasSieve F] [HasSecond F] [HasRankin F] [HasDetect F] : HasBlocks F := by
  refine ⟨fun {S A A'} c n => ?_⟩
  obtain ⟨f, W⟩ := exists_window (w := 1 / 100) (by simp)
  have E := (slow_cover c).energy_le (ε := 100) (by simp) (by norm_num)
  obtain ⟨M, mass⟩ := W.mass_mollifiedBlock (x := 3 / 2) (norm_sums_cover c) (17 * 100)
  obtain ⟨B, b, detect⟩ := HasDetect.out M c
  obtain ⟨C, z, proc⟩ := share_process S b.le
  have b' : 0 < B⁻¹ / 4 := by positivity
  obtain ⟨K, k, large⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop two_ne_zero).const_div_atTop (C * (17 * 100))).eventually_le_const b')).exists
  refine ⟨B, _, b', fun δ d => ?_⟩
  have small {a : ℝ} (p : 0 < a) (c : ℝ) : ∃ η > 0, η ≤ 1 / 10 ∧ c * η ≤ a := (eventually_mem_nhdsWithin (s := Set.Ioi 0).and <| nhdsWithin_le_nhds <|
    (eventually_le_nhds (a := (0 : ℝ)) (by simp)).and ((tendsto_id.const_mul c).eventually_le_const (by simpa))).exists
  obtain ⟨η, p, o, s⟩ := small (mul_pos d (inv_pos.2 b)) ((2 + 6 * bound f (K + 2)) * bound f K)
  obtain ⟨ε, e, -, s'⟩ := small b' (17 * C / η ^ 2)
  have eq := likely_iff.1 ((W.equation A (x := 3 / 2) b.le (slow_near c n) (by norm_num) p).and (W.equation A' (x := 3 / 2) b.le (slow_cover c) (by norm_num) p))
  filter_upwards [E, (slow_sub c n).energy_le e (by positivity), detect, eq.eventually_le_const b', centre_near A B p, centre_near A' B p, eventually_gt_atTop 1]
    with Q E E' detect eq κ κ' q
  have L := log_pos q
  have detect := detect _ (mass Q q E _ (by simpa using rpow_le_rpow_of_exponent_le (y := 7 / 4) (z := 2) q.le (by norm_num))) fun v l u => ⟨1, le_rfl, by
    rw [rpow_le_iff_le_log (by positivity) (Automorphic.pnorm_pos v), ← le_div_iff₀ L] at l
    rw [le_rpow_iff_log_le (Automorphic.pnorm_pos v) (by positivity), ← div_le_iff₀ L] at u
    rw [W.mollifiedBlock_prime (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)]; simp⟩
  have drop {P R : Hecke F → ℝ → Prop} {a} (h : a ≤ share S B Q P) (k : share S B Q (fun ψ t => ¬R ψ t) ≤ B⁻¹ / 4) :
      a - B⁻¹ / 4 ≤ share S B Q fun ψ t => P ψ t ∧ R ψ t := by grw [sub_le_iff_le_add, h, ← k]; exact share_le_add (by intros; tauto)
  have h := drop (drop detect eq) ((proc Q q (sums A') K k).trans (by grw [E, large]))
  have h' : _ ≤ B⁻¹ / 4 := (proc Q q (sums A - sums A') η p).trans (by grw [E', ← s']; exact le_of_eq (by ring))
  refine le_of_add_le_add_right (a := B⁻¹ / 4) (le_trans (by linarith) (h.trans ((share_le_add ?_).trans (add_le_add le_rfl h'))))
  rintro ψ m t - ⟨⟨big, a, a'⟩, D⟩
  refine or_not_of_imp fun D' => ?_
  simp only [process_sub] at D'
  have κ := κ ψ (inFamily_of_mem m); have κ' := κ' ψ (inFamily_of_mem m)
  have near {q x} := W.smear_sub (η := η) (x := 3 / 2) (x' := x) (continuous_process Q (sums A') ψ t) (continuous_process Q q ψ t) D
  have u := phases_near (a (by linarith [le_of_abs_le κ])) (a' (by linarith [le_of_abs_le κ'])) (near D' (by simpa using p.le) (by linarith))
    (near D' κ (by linarith)) (near (fun ξ => by simpa using (mul_pos p (growth_pos ξ)).le) κ' (by linarith))
  rw [W.poly_mollifiedBlock q (by norm_num) (by norm_num), W.poly_exp q (by norm_num), W.poly_exp q (by norm_num), mul_mul_mul_comm, logSum_neg,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, norm_mul] at big
  have v := W.norm_smear (D := process Q (-sums A') ψ t) (fun ξ => by rw [process, logSum_neg, logSum_neg, ← neg_sub', norm_neg]; exact D ξ) 0
  have := bound_nonneg f K
  refine le_of_mul_le_mul_right (.trans ?_ s) (inv_pos.2 b)
  dsimp only [ratio] at u
  grw [big, v, ← mul_assoc, u]; exact le_of_eq (by ring)

end SteinbergRankThree.Analysis.Blocks
