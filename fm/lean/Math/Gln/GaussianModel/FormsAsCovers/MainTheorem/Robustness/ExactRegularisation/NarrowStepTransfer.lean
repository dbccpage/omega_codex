import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BoundedSteps

namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology ZeroObject FormsAsCovers.Hall FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Ordinary renaming Action → Acts
open Products
open Spans (Seeds)
variable {r : ℕ} {𝒮 : Stock}

inductive Made (S : Seeds 𝒮) : List Datum → List (Arrow 𝒮.𝒞) → ℝ → Prop
  | nil : Made S [] [] 1
  | cons {l V N d n x} : Made S l V N → S.Fits d → S.P d n x.hom → Made S (d :: l) (x :: V) (N * n * (d.η * d.b))

variable (r) in
theorem exists_made (S : Seeds 𝒮) (l : List Datum) (ok : ∀ d ∈ l, S.Fits d) :
    ∀ φ ψ R, ψ < φ → ∃ C ≥ 0, ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), Made S l V.1 N ∧ ∀ (s : Setting r) (α : Acts 𝒮 s) X,
    (∀ z : CentralCharge r, z (s.χ (α.apply V X)) = N * fold l z (s.χ X)) ∧ ∀ σ τ, Chain l σ τ →
      (τ.above (-R) X → σ.mass (σ.lo (-φ) (α.apply V X)) ≤ N * (C * τ.mass (τ.lo (-ψ) X) + ε * τ.mass X)) ∧
      (τ.below R X → σ.mass (σ.hi φ (α.apply V X)) ≤ N * (C * τ.mass (τ.hi ψ X) + ε * τ.mass X)) := by
  induction l with intro φ ψ R lt
  | nil =>
    refine ⟨1, zero_le_one, fun ε pos => ⟨⟨[], by simp⟩, 1, one_pos, .nil, fun s α X => ⟨by simp [Action.apply, fold], ?_⟩⟩⟩
    rintro σ _ ⟨⟩; simp only [one_mul]
    have p := mul_nonneg pos.le (σ.mass_nonneg X)
    exact ⟨fun _ => le_add_of_le_of_nonneg (σ.monotone_mass_lo X (by angles)) p, fun _ => le_add_of_le_of_nonneg (σ.antitone_mass_hi X lt.le) p⟩
  | cons d l ih =>
  have := two_le_pi
  obtain ⟨η0, b0, D0⟩ := d.pos
  obtain ⟨χ, lt, lt'⟩ := exists_between lt
  obtain ⟨C, C0, ih⟩ := ih (fun _ m => ok _ (.tail _ m)) φ χ (R + π) lt'
  obtain ⟨δ, δ0, _, _⟩ : ∃ δ > 0, δ ≤ χ - ψ ∧ δ ≤ 1 := ⟨_, lt_min (sub_pos.2 lt) one_pos, min_le_left .., min_le_right ..⟩
  obtain ⟨Θ₁, c₁, p₁, k₁⟩ := exists_ranks r (-(R + π)) (-χ) (Iic (-ψ - π / 2)) fun t ⟨_, _⟩ => ⟨t + δ - π / 2, mem_Iic.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  obtain ⟨Θ₂, c₂, p₂, k₂⟩ := exists_ranks r χ (R + π) (Ici (ψ + π / 2)) fun t ⟨_, _⟩ => ⟨t - δ + π / 2, mem_Ici.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  refine ⟨C * max c₁ c₂ * ((d.a + 2 * d.b) * d.C) / (d.η * d.b), by positivity, fun ε pos => ?_⟩
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt pos ((C * max c₁ c₂ + 1) * ((d.a + 2 * d.b) * d.C) / (d.η * d.b))
  obtain ⟨V, N, N0, made, ih⟩ := ih ζ ζ0
  obtain ⟨x, basic, n, n0, hx, h⟩ := S.exists_matrix r d (ok _ (.head _)) ζ0
  refine ⟨⟨x :: V.1, List.forall_mem_cons.2 ⟨basic, V.2⟩⟩, N * n * (d.η * d.b), by positivity, made.cons (ok _ (.head _)) hx, fun s α X => ?_⟩
  obtain ⟨cl, h⟩ := h s α X
  obtain ⟨cl', ih⟩ := ih s α (α.cone X x)
  refine ⟨fun z => (cl' z).trans ?_, fun σ τ ⟨ρ, chain, is⟩ => ?_⟩
  · rw [show s.χ (α.cone X x) = (n : ℝ) • ((d.b : ℝ) • s.χ ((s.T d.η).obj X) - (d.a : ℝ) • s.χ X) from funext fun k => cl (s.χ · k) fun _ _ _ t => congrFun (s.additive t) k,
      s.χ_twist, d.eq]
    simp [fold, step_apply, move]; ring
  obtain ⟨mass, h⟩ := h ρ τ is
  have m0 := τ.mass_nonneg X
  constructor <;> intro b
  · replace b := ((h _).1 b).mono (θ := -(R + π))
    have m := k₁ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.lo (-ψ) X) + ζ * τ.mass X)) (b.between_lo (-χ)) fun θ _ => by
      have := (h (θ + π)).2.2.1; rw [add_sub_cancel_right] at this
      grw [ρ.rk_lo_le, this]; gcongr; exact τ.monotone_mass_lo X (by linarith [mem_Iic.1 θ.2])
    refine ((ih σ ρ chain).1 b).trans ?_
    have := τ.mass_nonneg (τ.lo (-ψ) X)
    grw [le_max_left c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)
  · replace b := (h _).2.1 b
    have m := k₂ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.hi ψ X) + ζ * τ.mass X)) (b.between_hi χ) fun θ _ => by
      grw [ρ.rk_hi_le, (h θ).2.2.2]; gcongr; exact τ.antitone_mass_hi X (by linarith [mem_Ici.1 θ.2])
    refine ((ih σ ρ chain).2 b).trans ?_
    have := τ.mass_nonneg (τ.hi ψ X)
    grw [le_max_right c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem exists_fixed (r : ℕ) {θ β κ : ℝ} (κ0 : 0 < κ) (m : |θ| < π / 2) (mβ : β ∈ Ioc 0 1) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ → ∀ z : CentralCharge r, dist z (charge r 1) < δ → Admissible z →
    ∀ K > 0, ∀ ξ > 0, ∃ steps : List Datum, steps.length = 4 * (r + 1) ∧ (∀ d ∈ steps, d.η < κ ∧ d.a ≠ d.b) ∧ ∀ {𝒮 : Stock} (s : Setting r) (α : Acts 𝒮 s) H σ, ∀ W ≥ 0, Good σ z K → Sees σ e W H →
    ∃ τ w, ImChain ξ σ z (4 * (r + 1)) τ w ∧ ∀ S : Seeds 𝒮, (∀ d ∈ steps, S.Fits d) → ∀ ε > 0, ∃ V, ∃ N > (0 : ℝ), Made S steps V N ∧
      ∀ X, (τ.rotate θ).Between (-(π / 2) + β) (π / 2 - β) X →
        Total (fun j => |H ((α.apply V X)⟦j⟧) - if j = 0 then s.χ (α.apply V X) 0 else 0|) (N * (ε * ‖s.χ X‖)) := by
  have := two_le_pi; have := pi_lt_four; obtain ⟨β0, _⟩ := mβ
  obtain ⟨R, a, k, ca, a0, a1, k0, hk, const⟩ := exists_turned_roots r m
  have big : r ≤ 4 * (r + 1) := by omega
  generalize 4 * (r + 1) = J at *
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨K₀, k₁, k₂⟩ : ∃ K, ‖charge r (R.poly J 0)‖ + 1 ≤ K ∧ 2 * 16 ^ J / c ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  have K0 : 0 < K₀ := lt_of_lt_of_le (by positivity) k₂
  have S0 := speed_nonneg r K₀
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp (Complex.exp (θ * .I) • ideal r)) (ideal_nondeg m) one_pos
  obtain ⟨ζ, ζ0, l₀, l₁, l₂, l₃, l₄⟩ := ((small_mul (2 * K₀) (sin_pos_of_pos_of_lt_pi (half_pos β0) (by angles))).and ((eventually_le_nhds one_pos).and
    ((eventually_le_nhds (half_pos c0)).and ((eventually_lt_nhds d0).and ((Finset.range J).eventually_all.2 fun k _ =>
      eventually_lt_nhds (abs_pos.2 fun h : (R.γ k 1).re = 0 => R.ne k 1 (Complex.ext h (R.one k)))))))).exists_gt
  obtain ⟨δ₀, δ0, path⟩ := Spans.exists_steps (r := r) R J (lt_min κ0 ζ0) ζ ζ0
  filter_upwards [eventually_lt_nhds δ0, small_mul (speed r K₀) (half_pos β0)] with δ δ1 δ2 e le z near adm K Kp ξ ξ0
  have e₁ : speed r K₀ * |(e : ℝ)| ≤ β / 2 := by grw [le, δ2]
  have e₂ : speed r K₀ * |((-e : ℚ) : ℝ)| ≤ β / 2 := by simpa
  obtain ⟨w, steps, ok, -, hw, -, K', -, C, C0, path⟩ := path (fun _ => z) (fun _ => near.trans δ1) (fun _ => adm) K Kp ξ ξ0
  refine ⟨steps, ok.1, fun d m => ⟨(lt_min_iff.1 (ok.2 d m).1).1, fun h => ?_⟩, fun s α H σ W W0 good sees => ?_⟩
  · obtain ⟨-, k, l, n⟩ := ok.2 d m
    have : d.q = 0 := by simpa [h, d.pos.1.ne', d.pos.2.1.ne'] using d.eq
    exact (l₄ k (Finset.mem_range.2 l)).not_gt (by simpa [this] using (lt_min_iff.1 n).2)
  obtain ⟨τ, path, good, chain, flat, mass, jets⟩ := path s σ true good
  refine ⟨_, _, flat, fun S fits ε pos => ?_⟩
  obtain ⟨_, -, build⟩ := exists_made r S steps fits 2 (π / 2) (π / 2) (by angles)
  have s0 := sin_pos_of_pos_of_lt_pi β0 (by angles)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (4 * W * C * C * (K₀ / sin β))
  obtain ⟨V, N, N0, made, build⟩ := build η η0
  refine ⟨V, N, N0, made, fun X b => ?_⟩
  have near (t u) (l : dist u (charge r (R.poly J t)) < ζ) (v) :
      |k t * ((Complex.exp (a t * .I) • u) v).re - (Complex.exp (θ * .I) * ideal r v).re| ≤ ζ * ‖v‖ := by
    rw [← const t, ← mul_sub, abs_mul, abs_of_pos (hk t).1, _root_.smul_apply, smul_eq_mul, ← Complex.sub_re, ← mul_sub]
    grw [(hk t).2, Complex.abs_re_le_norm]; simpa using (u - _).le_of_opNorm_le ((dist_eq_norm ..).symm.trans_le l.le) v
  have g : Good (τ 0) (w (true, 0)) K₀ := { good 0 with
    norm := by linarith [norm_le_insert' (w (true, 0)) (charge r (R.poly J 0)), dist_eq_norm (w (true, 0)) _ ▸ (hw (true, 0)).2]
    bound X := by
      obtain ⟨k, l, h⟩ := sep (s.χ X)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₂ (by simp))
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith only [h, R.poly_zero k ▸ jets k (l.trans big) X, mul_le_mul_of_nonneg_right l₂ (norm_nonneg (s.χ X))] }
  have close := close_of_path (τ := fun t => (τ t).rotate (a t)) (w := fun t => Complex.exp (a t * .I) • w (true, t)) (fun t x p => by
      filter_upwards [path t _ (half_pos p), ((by fun_prop : Continuous fun u => |a t - a u|).tendsto' t 0 (by simp)).eventually_le_const (half_pos p)] with u h l
      exact (Offset.turns (.refl _) (.refl _) h).mono) (good_rotate g _) (fun t => good_rotate (good t) _) k0 (hk · |>.1) ⟨by angles, by angles⟩ ζ0.le l₀
    (fun t => near t _ (hw (true, t)).2) fun v x y => by
      obtain ⟨b, -, l⟩ := detect v
      rw [Hall.Angles.Regular.move, quot_eq _ (by simp [x]), x, smul_zero, add_zero] at l
      exact norm_le_zero_iff.1 (by nlinarith only [l.trans y, l₃])
  simp only [a0, a1] at close
  have x : ((τ 1).comap (s.T e)).above (-(π / 2)) X := show (τ 1).above _ _ from
    above.of_shift (a := π / 2 - 0) (close.2 _ ((((good_rotate g θ).turns e e₁).above b.1).shift (-1)))
  have y : ((τ 1).comap (s.T (-e))).below (π / 2) X := show (τ 1).below _ _ from
    below.mono (a := π / 2 - 0) (close.1 _ (((good_rotate g θ).turns _ e₂).below b.2).mono)
  have m₀ : (τ 0).mass X ≤ K₀ / sin β * ‖s.χ X‖ := by
    have := (Stability.mass_mul_cos_le _ (θ := 0) (w := π / 2 - β) b.mono (by angles)).trans (Stability.proj_le ..)
    rw [Stability.mass_rotate, cos_pi_div_two_sub, (good_rotate g θ).Z] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ s0]; exact this.trans (ContinuousLinearMap.le_of_opNorm_le _ (good_rotate g θ).norm _)
  have m₁ {e : ℚ} (l : speed r K₀ * |(e : ℝ)| ≤ β / 2) : ((τ 1).comap (s.T e)).mass X ≤ C * (C * (2 * (K₀ / sin β * ‖s.χ X‖))) := by
    grw [Stability.mass_comap, (mass 1 _).1, (mass 0 _).2, g.mass_twist (l.trans (by angles)), m₀]
  obtain ⟨-, build⟩ := build s α X
  have lo := (build _ _ (chain.comap e)).1 x; have hi := (build _ _ (chain.comap (-e))).2 y
  grw [(Stability.mass_lo_eq_zero _).2 x, m₁ e₁] at lo; grw [(Stability.mass_hi_eq_zero _).2 y, m₁ e₂] at hi
  intro J; grw [sees _ J, lo, hi, ← small.le]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Exact
