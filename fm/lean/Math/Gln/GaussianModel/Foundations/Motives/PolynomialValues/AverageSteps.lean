import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Average

noncomputable section
namespace GaussianFoundations.Motives.Background
open Filter Topology MeasureTheory Places Set Values
open Integers (PrimePlace)
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ τ H : ℝ} {l : Nat.Primes →₀ ℝ} {m : ι → PrimePlace L → L.SubspaceFlag} {Q : ℝ → L.Sub Unit}

theorem IsChain.bundle_sections_inf_chain (c : S.IsChain H δ Q) (t : τ ∈ Icc (-S.top) S.top) : Bdl (S.sections ⊓ Q τ) := Bdl.inf S.isSections.bdl (c.ht_le τ t).1

theorem IsChain.antitone_trim (c : S.IsChain H δ Q) : AntitoneOn (fun τ => trim H (S.sections ⊓ Q τ)) (Icc (-S.top) S.top) :=
  fun _ a _ b l => trim_mono (c.bundle_sections_inf_chain b) (c.bundle_sections_inf_chain a) (inf_le_inf_left _ (c.antitone a b l)) H

omit [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.Motives.Values.intervalIntegrable_dist {X Y : ℝ → L.Sub Unit} {a b : ℝ} (l : a ≤ b) (x : AntitoneOn X (Icc a b))
    (y : AntitoneOn Y (Icc a b)) : IntervalIntegrable (fun t => dist (X t) (Y t)) volume a b := by
  have i {X : ℝ → L.Sub Unit} (x : AntitoneOn X (Icc a b)) : IntervalIntegrable (fun t => rk (X t)) volume a b :=
    AntitoneOn.intervalIntegrable (uIcc_of_le l ▸ rk_strictMono.monotone.comp_antitoneOn x)
  simpa only [dist_eq_rk, Pi.sup_apply, Pi.inf_apply] using (i (x.sup y)).sub (i (x.inf y))

omit [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.Motives.Values.dist_sup_left (K X Y : L.Sub Unit) : dist (K ⊔ X) (K ⊔ Y) = 2 * exc X (K ⊔ Y) + rk (K ⊔ Y) - rk K - exc X K := by
  rw [dist_eq_two_mul_excess, exc, exc, exc, ← sup_sup_distrib_left, sup_left_comm, sup_comm X K]; ring

namespace Sees
variable [PrimeWeights] (h : S.Sees ξ δ α l m) (c : S.IsChain H δ Q) (z : ∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ))
  (far : H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ)
include h c z far

theorem ladder : Ladder D {p | l p = 0} (fun g => C.K w (α g)) S.sections Q (fun τ => trim H (S.sections ⊓ Q τ)) w (Real.exp ξ)
    ((∑ g, mass (α g)) / w) (3 * δ ^ 2) (-S.top) S.top := by
  have ⟨hw, hH⟩ := And.intro S.width_pos c.pos
  have e : H ≤ 3 * δ ^ 2 * (w * Real.exp ξ * ((∑ g, mass (α g)) / w)) := by field_simp; linarith
  refine ⟨h.probe.jets (mod_cast hw), hw, by linarith [S.two_top_lt], c.antitone, fun τ t => (c.ht_le τ t).2.trans (le_trans ?_ e), c.le_rk,
    fun τ t g => (z τ t g).mono le_rfl (by gcongr; nlinarith), fun τ t => trim_le (c.bundle_sections_inf_chain t) _, fun τ t => (trimmed_trim (c.bundle_sections_inf_chain t) _).mono e,
    fun τ t => le_of_mul_le_mul_left ?_ hH⟩
  · nlinarith [h.probe.small]
  · linarith [rk_sub_trim_le (c.bundle_sections_inf_chain t) H, ht_inf_le S.isSections.bdl (c.ht_le τ t).1, (c.ht_le τ t).2, S.isSections.ht_le, c.cost_le,
      mul_nonneg (sq_nonneg δ) hH.le]

variable [Averages L] [Averages.Quotients L]

theorem below_trim (t : τ ∈ Icc (-S.top) S.top) :
    w * ∑ g, exc (trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 18 * δ * ∑ g, mass (α g) :=
  have ⟨k, s⟩ := And.intro (trimmed_trim (c.bundle_sections_inf_chain t) H) (le_inf_iff.1 (trim_le (c.bundle_sections_inf_chain t) H))
  h.below s.1 (fun g => (z τ t g).of_le k.1 s.2) (k.mono far)

omit c z far [PrimeWeights] [Averages.Quotients L] in
theorem rk_sup (g τ) : w * (rk (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) - rk (C.K w (α g))) = mass (α g) * rk (average D l (Real.exp ξ) (m g) τ) := by
  rw [(h.indep g τ _).rk_sup, ← (eq_div_iff S.width_pos.ne').1 (h.probe.one_sub_rank_eq_mass_div h.mass_lt g)]; ring

theorem le_rk (t : τ ∈ Icc (-S.top) S.top) :
    meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ w * rk (trim H (S.sections ⊓ Q τ)) + 60 * δ * w := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have lad := h.ladder c z far
  have pw := mul_pos p hw
  have sm := mul_le_mul_of_nonneg_left h.small pw.le
  have d := lad.drop (fun τ => (∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (τ - 2 * δ * w)) / ∑ g, mass (α g)) (c := 18 * δ ^ 2) p
    (by positivity) (fun x hx y _ le near => by
      have k g := calc (y - x) * (w * exc (trim H (S.sections ⊓ Q x)) (C.K w (α g)))
        _ ≤ mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (x - 2 * δ * w) - mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (y - 2 * δ * w) +
            (y - x) * (w * exc (trim H (S.sections ⊓ Q x)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (x - δ * w))) := by
          have ⟨_, _⟩ := And.intro (sub_nonneg.2 le) (h.probe.mass_nonneg g)
          grw [excess_triangle₄ _ (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (x - δ * w)) (C.K w (α g)), excess_of_ge₂ le_sup_left, mul_add (w : ℝ), h.rk_sup,
            ← mul_sub, ← le_surplus_sub _ (by linarith), sub_sub_sub_cancel_right, rk_mono (Flag.step_le _ (by linarith : y - 2 * δ * w ≤ x - δ * w))]
          linarith
      have := Finset.sum_le_sum (s := .univ) fun g _ => k g
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
      have e := mul_le_mul near (h.below_trim c z far hx) (mul_nonneg hw.le (Finset.sum_nonneg (by simp))) pw.le
      rw [div_div_eq_mul_div, ← mul_div_assoc, ← sub_div, div_add' _ _ _ μ.ne']; gcongr ?_ / _; linarith)
    ⟨le_rfl, t.1.trans t.2⟩ t t.1
  have e : meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ (∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (τ - 2 * δ * w)) / _ :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (surplus_anti _ (by linarith)) (h.probe.mass_nonneg g)) μ.le
  simp only [h.surplus_low (τ := -S.top - 2 * δ * w) _ (by linarith)] at d
  rw [← Finset.sum_mul, mul_div_cancel_left₀ _ μ.ne', show (18 * δ ^ 2 + 6 * (3 * δ ^ 2)) * (δ⁻¹ + 1) = 36 * (δ + δ ^ 2) by field_simp; ring] at d
  linarith [lad.le_rk' ⟨le_rfl, t.1.trans t.2⟩, S.isSections.le_rk]

theorem values : ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤
    80 * δ * ∑ g, mass (α g) := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have lad := h.ladder c z far
  have pw := mul_pos p hw
  have sm := mul_le_mul_of_nonneg_left h.small pw.le
  have le : -S.top ≤ S.top := neg_le_self S.top_nonneg
  have I {f : ℝ → ℝ} {x y} (a : AntitoneOn f (Icc (-S.top) S.top)) (hx : x ∈ Icc (-S.top) S.top) (hy : y ∈ Icc (-S.top) S.top) :
    IntervalIntegrable f volume x y := (a.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ⟨m0, m1⟩ := And.intro (left_mem_Icc.2 le) (right_mem_Icc.2 le)
  let v τ := ∑ g, exc (trim H (S.sections ⊓ Q τ)) (C.K w (α g))
  have av : AntitoneOn v _ := fun _ a _ b l => Finset.sum_le_sum fun g _ => excess_mono₃ (c.antitone_trim a b l) le_rfl
  have R := lad.jets.rank_pos
  have d := lad.drop (fun τ => ((∫ x in τ..S.top, v x) + δ * w * v τ) / ((∑ g, mass (α g)) / w)) p (c := 0) le_rfl (fun x hx y hy le near => by
    have := intervalIntegral.integral_mono_on (f := fun _ => v y) le (by simp) (I av hx hy) fun _ k => av (Icc_subset_Icc hx.1 hy.2 k) hy k.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [zero_mul, add_zero, ← sub_div, ← mul_div_assoc, ← intervalIntegral.integral_add_adjacent_intervals (I av hx hy) (I av hy m1)]
    gcongr ?_ / _
    change _ * v x ≤ _
    linarith [mul_le_mul_of_nonneg_left near (sub_nonneg.2 (av hx hy le))]) m0 m1 le
  rw [← sub_div, intervalIntegral.integral_same, show (0 + 6 * (3 * δ ^ 2)) * (δ⁻¹ + 1) = 18 * (δ + δ ^ 2) by field_simp; ring] at d
  replace d := (le_div_iff₀ R).1 (le_trans (by linarith [lad.le_rk' m0, S.isSections.le_rk, lad.rk_last le]) (sub_le_iff_le_add.2 d) : S.top - 37 * δ * w ≤ _)
  have iY g (s : ℝ) : IntervalIntegrable (fun τ => rk (average D l (Real.exp ξ) (m g) (τ - s))) volume (-S.top) S.top :=
    Antitone.intervalIntegrable fun _ _ l => antitone_rk _ (by linarith)
  let f g τ := (1 - rk (C.K w (α g))) * (2 * rk (average D l (Real.exp ξ) (m g) (τ - δ * w)) - rk (average D l (Real.exp ξ) (m g) (τ - 0)))
  have iF g : IntervalIntegrable (f g) volume (-S.top) S.top := (((iY g _).const_mul 2).sub (iY g _)).const_mul _
  have iD g := intervalIntegrable_dist le ((antitoneOn_const (c := C.K w (α g))).sup c.antitone_trim)
    ((antitoneOn_const (c := C.K w (α g))).sup ((average D l (Real.exp ξ) (m g)).antitone.antitoneOn _))
  have iS := IntervalIntegrable.sum .univ fun g _ => (iD g).sub (iF g)
  rw [Finset.sum_fn] at iS
  have h1 := intervalIntegral.integral_mono_on (g := fun _ => 2 * (18 * δ * (∑ g, mass (α g)) / w)) le (iS.add (I av m0 m1)) (by simp) fun τ t => by
    grw [← (le_div_iff₀' hw).2 (h.below_trim c z far t), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 := excess_triangle₄ (trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ)
    rw [excess_of_ge₂ (sup_le_sup_left (Flag.antitone _ (sub_le_self τ pw.le)) _)] at h1
    simp only [Pi.sup_apply, f, dist_sup_left, sub_zero, (h.indep g _ _).rk_sup] at h1 ⊢
    linarith
  rw [intervalIntegral.integral_add iS (I av m0 m1), intervalIntegral.integral_finsetSum fun g _ => (iD g).sub (iF g),
    Finset.sum_congr rfl fun g _ => intervalIntegral.integral_sub (iD g) (iF g), Finset.sum_sub_distrib, intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : ∑ g, ∫ τ in -S.top..S.top, f g τ ≤ (∑ g, mass (α g)) / w * (S.top + 3 * δ * w) := by
    rw [← lad.jets.sum_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((iY g _).const_mul 2) (iY g _), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_comp_sub_right fun τ => rk (average D l (Real.exp ξ) (m g) τ), integral_rk, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (rk_le_one _))
    have n : 0 ≤ δ ^ 2 * w := by positivity
    linarith [h.surplus_low (τ := -S.top - δ * w) g (by linarith), surplus_nonneg (average D l (Real.exp ξ) (m g)) (S.top - δ * w), h.surplus_low g le_rfl,
      h.surplus_high g le_rfl, surplus_le_add (average D l (Real.exp ξ) (m g)) (sub_le_self (-S.top) n),
      surplus_le_add (average D l (Real.exp ξ) (m g)) (le_add_of_nonneg_right (a := S.top) n)]
  have v0 : 0 ≤ δ * w * v S.top := mul_nonneg pw.le (Finset.sum_nonneg (by simp))
  have v1 : δ * w * v (-S.top) ≤ _ := mul_le_mul_of_nonneg_left (lad.jets.sum_excess_kernel_le_bound _) pw.le
  rw [← div_mul_cancel₀ (∑ g, mass (α g)) hw.ne']
  simp only [Pi.sup_apply, mul_div_assoc] at h1
  linarith [mul_lt_mul_of_pos_left S.two_top_lt (mul_pos p R), mul_pos pw R]

end Sees
end GaussianFoundations.Motives.Background
