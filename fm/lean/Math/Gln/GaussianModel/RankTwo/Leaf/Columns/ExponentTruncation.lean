import Gln.GaussianModel.RankTwo.Leaf.Columns.Laplacian

namespace RankTwoForms.Leaf.Column
open Lattices Finset Congruence Rows

variable {V W : G → ℝ} {p : RayPrime} {H R : ℝ} {𝒰 : Ultrafilter ℝ}

theorem exists_clipped (r : 0 < R) (h : 0 ≤ H) (a : Tame W) (j) : ∃ U, Tame U ∧ ∀ g (χ : Bool), ∃ b : Bool, (|W g| ≤ H → b = χ) ∧
    b.toNat * lap p j R W g ≤ lap p j R U g + χ.toNat * lap p j R (fun g => clip H (W g)) g := by
  have u : Tame fun g => min 0 (W g + H) := by fun_prop
  have f := a.clip H
  refine ⟨_, u, fun g χ => ?_⟩
  have h₁ := lap_le (p := p) (h := fun g => 1 * min 0 (W g + H) + 1 * clip H (W g)) (c := 0) r a.2 (Tame.bdd (by fun_prop)) (fun g => by clear * - h; grind [clip]) j g
  have h₂ := lap_le (p := p) (c := 0) r (.const 0) u.2 (by simp) j g
  have h₃ := lap_le (p := p) (c := H) r (.const 0) f.2 (fun g => by linarith [abs_le.1 (abs_clip_le h (W g))]) j g
  have h₄ := lap_le (p := p) (c := H) r f.2 (.const 0) (fun g => by linarith [abs_le.1 (abs_clip_le h (W g))]) j g
  rw [lap_linear r u.2 f.2] at h₁
  rw [lap_const] at h₂ h₃ h₄
  have e {x y z : ℝ} (h : x ≤ y + R⁻¹ * z) (e : z = 0) : x ≤ y := by simpa [e] using h
  replace h₁ (l : W g ≤ H) := e h₁ (by clear * - l h; grind [clip])
  replace h₂ (l : -H ≤ W g) := e h₂ (by clear * - l; grind)
  replace h₃ (l : H ≤ W g) := e h₃ (by clear * - l h; grind [clip])
  replace h₄ (l : W g ≤ -H) := e h₄ (by clear * - l h; grind [clip])
  generalize lap p j R = Δ at h₁ h₂ h₃ h₄ ⊢
  clear * - h h₁ h₂ h₃ h₄
  cases χ <;> simp <;> grind

theorem onColumns_truncation (a : Tame V) (b : Tame W) (e : ∀ g, avg p V g = V g) {γ} (h : 2 * (mean 𝒰 fun g => |V g - W g|) ≤ γ) :
    OnColumns p 𝒰 (fun g => clip H (W g)) γ := by
  have t := (a.sub b).abs
  refine (Weight.mono _ (fun g => ?_) ((Tame.sum _ fun _ => (((b.shift _).clip H).sub (b.clip H)).abs).div_const _).2 ((t.avg p).add t).2).trans ?_
  · rw [← avg_const (k := p) |V g - W g| g, ← avg_add, avg]
    gcongr with i
    rw [invariant_nat (f := V) (by simpa only [e] using avg_shift (k := p) a)]
    grind [clip]
  · rw [Weight.map_add, mean_avg _ t]; linarith

end RankTwoForms.Leaf.Column
