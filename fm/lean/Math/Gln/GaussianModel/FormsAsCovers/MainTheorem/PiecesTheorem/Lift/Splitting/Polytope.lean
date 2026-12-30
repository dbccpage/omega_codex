import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main

namespace FormsAsCovers.Summit.Prime.Split

open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Robustness.Polytopes

variable {P : Type} {n d : ℕ} [HasField n] [NeZero n] [Meets d P] {X : Summit.Model P (d + 1)} {c : P → Chain n} {D : P → ℝ}

theorem exists_polytope (h : IsShtukas X c) (ins : X.NearlyContainsPolytopes) (Θ : Thetas n) : ∃ ρ : (P → ℝ) → ℝ, (∀ D, IsConvex D → 0 < ρ D) ∧ ∀ᶠ j in atTop, ∀ D, IsConvex D → ∀ η > (0 : ℝ), ∃ k R B,
    IsPolytope R ∧ R ∘ X.val k ∈ Set.Icc 0 majorant ∧ IsConvex (B - ρ D • D) ∧ R ∘ X.val k ≤ B ∧
      X.ExcessTendstoZero (legs c) atTop (fun _ => B - R ∘ X.val k) fun i => η • Θ.div c j i := by
  obtain ⟨C, C0, late⟩ := h.le_div Θ
  choose! M M0 le using fun (D : P → ℝ) (cv : IsConvex D) => cv.isDivisor.exists_le
  refine ⟨fun D => (4 * M D)⁻¹, fun D cv => by have := M0 D cv; positivity, late.mono fun j late D cv η pos => ?_⟩
  specialize M0 D cv; specialize le D cv; dsimp only; generalize M D = M at *
  have small (p) : |(4 * M)⁻¹ * D p| ≤ 4⁻¹ * majorant p := by
    rw [abs_mul, abs_of_pos (by positivity)]; grw [le p]; field_simp; rfl
  have convex {t : ℝ} (z : 0 ≤ t) : IsConvex ((4 * M)⁻¹ • D + t • majorant) := Divisors.add_mem (Divisors.smul_mem (by positivity) cv) (Divisors.smul_mem z Divisors.majorant_mem)
  obtain ⟨ε, ε0, l⟩ := exists_between (lt_min one_half_pos (show 0 < η / C / 2 by positivity))
  rw [lt_min_iff] at l
  obtain ⟨k, Q, q, near⟩ := ins (convex (t := 4⁻¹) (by norm_num)) ε ε0
  generalize (4 * M)⁻¹ = ρ at *
  simp only [abs_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.weak] at small near
  have under (p) : max (Q (X.val k p)) 0 ≤ ρ * D p + (4⁻¹ + ε) * majorant p :=
    max_le (by linarith [(near p).1]) (by linarith [(small p).1, mul_pos ε0 (Divisors.majorant_pos p)])
  have b := convex (t := 4⁻¹ + ε) (by positivity)
  refine ⟨k, _, _, q.sup .zero, ⟨fun _ => le_max_right .., fun p => (under p).trans (by nlinarith [(small p).2, Divisors.majorant_pos p])⟩,
    (add_sub_cancel_left (ρ • D) ((4⁻¹ + ε) • majorant)).symm ▸ Divisors.smul_mem (by positivity) Divisors.majorant_mem, under, ?_⟩
  simpa only [div_mul_cancel₀ η C0.ne'] using! late (η / C) (by positivity) _ (b.isDivisor.sub (X.isConvex (q.sup .zero)).isDivisor) fun p => by
    change ρ * D p + (4⁻¹ + ε) * majorant p - max (Q (X.val k p)) 0 ≤ η / C * Graph.weak p
    nlinarith [(near p).2, le_max_left (Q (X.val k p)) 0, weak_pos p, le_weak p]

end FormsAsCovers.Summit.Prime.Split
