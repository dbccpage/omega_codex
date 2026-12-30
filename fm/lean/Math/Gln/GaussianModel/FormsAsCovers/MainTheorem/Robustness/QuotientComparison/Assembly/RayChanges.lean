import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.HilbertExtrapolation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.RayChanges

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open Filter Robustness.Covers
open Transport (AreSmall)
variable {P : Type} [Grand.Limit.Divisors P] {d k l J : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {h a b z : Deg H} {Φ Z f g : ℕ → Deg H} {𝓞 : AddSubmonoid (Deg H)}

variable (h Φ Z f a k) in
def Sized : Prop := IsLow h a k ∧ ∃ x ≤ k, ∃ y ≤ k, ∀ i, f i = a + (x • Φ i + y • Z i)

variable (h Φ Z 𝓞) in
def ArePoles : Prop := IsLow h h 1 ∧ ∀ i, (Cvx (Φ i) ∧ Cvx (Z i)) ∧ (0 ≤ (Φ i).1 ∧ 0 ≤ (Z i).1) ∧ ∀ x ≥ (0 : ℝ), x • Φ i ∈ 𝓞 ∧ x • Z i ∈ 𝓞

theorem ArePoles.mem (p : ArePoles h Φ Z 𝓞) (i) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (e : x • Φ i + y • Z i = b := by module) : b ∈ 𝓞 :=
  e ▸ add_mem ((p.2 i).2.2 x x0).1 ((p.2 i).2.2 y y0).2

theorem small_more (s : AreSmall X.self {z.1} ((J : ℝ)⁻¹ • a)) (c : Cvx (b - a)) : AreSmall X.self {z.1} ((J : ℝ)⁻¹ • b) :=
  have gap := c.smul (inv_nonneg.2 J.cast_nonneg); have dom := s.dom (v := z) rfl
  fun _ m => ⟨(s _ m).1, z, m.symm, show Cvx ((J : ℝ)⁻¹ • b + z) from (gap.add (show Cvx ((J : ℝ)⁻¹ • a + z) from dom.1)).congr,
    show Cvx ((J : ℝ)⁻¹ • b - z) from (gap.add (show Cvx ((J : ℝ)⁻¹ • a - z) from dom.2)).congr⟩

namespace Sized
theorem add : Sized k h a Φ Z f → Sized l h b Φ Z g → Sized (k + l) h (a + b) Φ Z (f + g)
  | ⟨p, x, _, y, _, e⟩, ⟨q, u, _, v, _, c⟩ => ⟨Nat.cast_add (R := ℝ) k l ▸ p.add q, x + u, by omega, y + v, by omega, fun i => by rw [Pi.add_apply, e, c]; module⟩

theorem nsmul (l) : Sized k h a Φ Z f → Sized (l * k) h (l • a) Φ Z (l • f)
  | ⟨p, x, _, y, _, e⟩ => ⟨Nat.cast_mul (α := ℝ) l k ▸ p.nsmul l, l * x, by gcongr, l * y, by gcongr, fun i => by rw [Pi.smul_apply, e]; module⟩

variable (p : ArePoles h Φ Z 𝓞)
include p

theorem mono (le : k ≤ l) : Sized k h a Φ Z f → Sized l h a Φ Z f | ⟨q, x, i, y, j, e⟩ => ⟨q.mono p.1 (mod_cast le), x, i.trans le, y, j.trans le, e⟩

theorem nef (i) : Sized k h a Φ Z f → Cvx (f i)
  | ⟨q, x, _, y, _, e⟩ => (q.1.1.add (((p.2 i).1.1.smul x.cast_nonneg).add ((p.2 i).1.2.smul y.cast_nonneg))).congr (by rw [e]; module)

theorem pole (i) : Sized k h a Φ Z f → f i - a ∈ 𝓞 | ⟨_, x, _, y, _, e⟩ => p.mem i x.cast_nonneg y.cast_nonneg (by rw [e]; module)

theorem isBetweenRays_of_sized (i) {Q : Prop} (big : Q → Weak.ample H a ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ a.1) : Sized k h a Φ Z f → IsBetweenRays 𝓞 (f i) h (Φ i + Z i) k Q
  | ⟨q, x, l₁, y, l₂, e⟩ => by
    replace l₁ := Nat.cast_le (α := ℝ).2 l₁; replace l₂ := Nat.cast_le (α := ℝ).2 l₂
    obtain ⟨-, ⟨p₁, p₂⟩, -⟩ := p.2 i
    have pos : 0 ≤ ((x : ℝ) • Φ i + (y : ℝ) • Z i).1 := add_nonneg (smul_nonneg x.cast_nonneg p₁) (smul_nonneg y.cast_nonneg p₂)
    rw [e, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
    refine ⟨(x : ℝ) • Φ i + (y : ℝ) • Z i, fun s z => ⟨p.mem i (mul_nonneg z x.cast_nonneg) (mul_nonneg z y.cast_nonneg), p.mem i (mul_nonneg z (sub_nonneg.2 l₁)) (mul_nonneg z (sub_nonneg.2 l₂))⟩, ?_⟩
    rw [add_sub_cancel_right]
    exact ⟨q.1, (big · |>.1), add_nonneg q.2.1 pos, ⟨pos, (add_le_add (smul_le_smul_of_nonneg_right l₁ p₁) (smul_le_smul_of_nonneg_right l₂ p₂)).trans (smul_add ..).ge⟩,
      fun z => (big z).2.imp fun _ => .imp_right (le_add_of_le_of_nonneg · pos)⟩
end Sized

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_zigzag [NeZero d] (o t : ℕ) : ∀ᶠ T : ℕ in atTop, ∀ {P : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {𝒰 : Ultrafilter ℕ} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self}
    {𝓞} {h w g : Deg H} {R A Φ Z V V' W : ℕ → Deg H} {J : ℕ} {ε ρ τ}, ArePoles h Φ Z 𝓞 → IsLow h w 1 → IsLow h g t → (Weak.ample H w ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ w.1) →
    (∀ i, (R i = h + Φ i ∧ A i = w + Z i) ∧ ((W i).1 ∈ Set.Icc 0 (V i).1 ∧ (W i).1 ∈ Set.Icc 0 (V' i).1) ∧ AreSmall X.self {(V i).1} ((J : ℝ)⁻¹ • R i) ∧
      AreSmall X.self {(V' i).1} ((J : ℝ)⁻¹ • A i)) → W = V ∨ W = V' →
    (∀ ⦃e₁ e₂ : ℕ → Deg H⦄, (∀ m, (Cvx (e₁ m) ∧ 0 ≤ (e₁ m).1) ∧ (Cvx (e₂ m) ∧ 0 ≤ (e₂ m).1) ∧ e₁ m = e₂ m + o • A m - lag d • A m + (lag d + (2 * d + 3)) • R m + 0 - g) →
      Strong.Joined (𝕋 := 𝕋) J ε 𝒰 o R A e₁ e₂ V V' ρ τ) →
    ∃ a b : ℕ → Deg H, Zigzag (𝕋 := 𝕋) 𝒰 𝓞 h (Φ + Z) W J (lag d + 1) (T + T : ℕ) ε ρ R a τ A b ∧ ∀ i, a i - T • h ∈ 𝓞 ∧ b i + (o + (2 * d + 3)) • w - (T • h + g) ∈ 𝓞 := by
  obtain ⟨B, B₁⟩ := exists_gt (o + 1 + (lag d + (2 * d + 3)) + t + t + 3)
  obtain ⟨C, C₁⟩ : ∃ C, 1 + (B + (lag d + o) * (1 + 1)) ≤ C := ⟨_, le_rfl⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop ((lag d + 1 + (2 * d + 3)) * B + (lag d + (2 * d + 3)) * C)] with T T₁ T₂ P _ X H 𝒰 𝕋 𝓞 h w g R A Φ Z V V' W J ε ρ τ p low twist big all deep joined
  replace twist := twist.mono p.1 (Nat.cast_le.2 t.le_succ)
  have r : Sized 1 h h Φ Z R := ⟨mod_cast p.1, 1, le_rfl, 0, zero_le, fun i => by simp [(all i).1.1]⟩
  have a : Sized 1 h w Φ Z A := ⟨mod_cast low, 0, zero_le, 1, le_rfl, fun i => by simp [(all i).1.2]⟩
  have f : Sized 1 h 0 Φ Z Φ := ⟨IsLow.zero.mono p.1 (by simp), 1, le_rfl, 0, zero_le, fun i => by simp⟩
  have const {b} {k : ℕ} (l : IsLow h b k) : Sized k h b Φ Z fun _ => b := ⟨l, 0, zero_le, 0, zero_le, fun i => by simp⟩
  have most := (((a.nsmul o).add (r.nsmul (lag d + (2 * d + 3)))).add (f.nsmul (t + 1))).add (const twist.rest)
  have e₁ := (a.add most).mono (l := B) p (by omega)
  have e₂ := ((a.nsmul (lag d + 1)).add (r.nsmul (t + 1))).mono (l := B) p (by omega)
  have pos {k b e} (s : Sized k h b Φ Z e) (i) : Cvx (e i) ∧ 0 ≤ (e i).1 := let ⟨_, k⟩ := s.isBetweenRays_of_sized p i (Q := False) nofun; ⟨s.nef p i, k.2.2.2.1⟩
  obtain ⟨ρ₁, ρ₂, top, -, first, second⟩ := joined fun i => ⟨pos e₁ i, pos e₂ i, by simp only [Pi.add_apply, Pi.smul_apply, (all i).1.1]; module⟩
  have e₃ := (a.add (e₂.add ((a.add r).nsmul (lag d + o)))).mono p C₁
  have e₄ := (r.add (e₁.add ((a.add r).nsmul (lag d + o)))).mono p C₁
  have u := const (((e₁.nsmul _).add (e₃.nsmul _)).mono p T₂).1.rest
  have kills {x v : Deg H} (c : Cvx x) (s : AreSmall X.self {v.1} ((J : ℝ)⁻¹ • x)) : Cvx (x + v) :=
    (Cvx.add (show Cvx ((J : ℝ)⁻¹ • x + v) from (s.dom rfl).1) (c.smul (sub_nonneg.2 J.cast_inv_le_one))).congr
  have kill (i) : Cvx (R i + A i + W i) := by
    obtain rfl | rfl := deep
    exacts [((kills (r.nef p i) (all i).2.2.1).add (a.nef p i)).congr, ((kills (a.nef p i) (all i).2.2.2).add (r.nef p i)).congr]
  have climb {b c c' v ρ σ} {R' E F U W' : ℕ → Deg H} (r : Sized 1 h b Φ Z R') (e : Sized B h c Φ Z E) (f : Sized C h c' Φ Z F) (u : Sized T h v Φ Z U)
      (k : Agrees (H := fun _ => H) (𝕋 := 𝕋) 𝒰 J (lag d + 1) R' E W' 1 ε ρ σ ∧ Agrees (H := fun _ => H) 𝒰 J (lag d) (R' + E) F W' 1 ε σ top) (more : Cvx (b - w) ∧ w.1 ≤ b.1)
      (each : ∀ i, (W i).1 ∈ Set.Icc 0 (W' i).1 ∧ AreSmall X.self {(W' i).1} ((J : ℝ)⁻¹ • R' i) ∧ Cvx (R' i - b) ∧ Cvx (R' i + E i - (R i + A i))) : ∃ σ s z,
      IsRayChangeStep 𝒰 𝓞 h (Φ + Z) W J (lag d + 1) (T + T : ℕ) ε ρ R' ((lag d + 1 + (2 * d + 3)) • E + ((lag d + (2 * d + 3)) • F + U)) σ z ∧
        IsRayChangeStep 𝒰 𝓞 h (Φ + Z) W J (lag d + 1) (T + T : ℕ) ε σ s z top U := by
    have am : Weak.ample H b := add_sub_cancel w b ▸ (Weak.ample H).add big.1 more.1
    have eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ b.1 := big.2.imp fun _ => .imp_right (·.trans more.2)
    have ray (i) : Weak.ample H (R' i) := add_sub_cancel b (R' i) ▸ (Weak.ample H).add am (each i).2.2.1
    have late := ((f.nsmul (lag d + (2 * d + 3))).add u).mono (l := T + T) p (by omega)
    exact ⟨σ, _, _, ⟨_, le_rfl, _, W', k.1, rfl, fun i => ⟨⟨ray i, e.nef p i, late.nef p i⟩,
      ⟨(r.mono p (by omega)).isBetweenRays_of_sized p i fun _ => ⟨am, eff⟩, (e.mono p (by omega)).isBetweenRays_of_sized p i nofun, late.isBetweenRays_of_sized p i nofun⟩, (each i).1⟩,
      .of_forall fun i => ⟨small_more (each i).2.1 (e.nef p i).congr, ((each i).2.2.2.add (kill i)).congr⟩⟩,
      _, le_self_add, _, W', k.2, rfl, fun i => ⟨⟨(Weak.ample H).add (ray i) (e.nef p i), f.nef p i, u.nef p i⟩,
      ⟨((r.add e).mono p (by omega)).isBetweenRays_of_sized p i fun _ => ⟨(Weak.ample H).add am e.1.1.1, eff.imp fun _ => .imp_right (le_add_of_le_of_nonneg · e.1.2.1)⟩,
        (f.mono p (by omega)).isBetweenRays_of_sized p i nofun, (u.mono p le_self_add).isBetweenRays_of_sized p i nofun⟩, (each i).1⟩,
      .of_forall fun i => ⟨small_more (b := R' i + E i + F i) (each i).2.1 ((e.nef p i).add (f.nef p i)).congr, (((each i).2.2.2.add (kill i)).add (f.nef p i)).congr (b := R' i + E i + F i + W i)⟩⟩
  refine ⟨_, _, ⟨.of_forall fun i => ⟨fun s z => p.mem i z z (smul_add ..).symm, (p.2 i).1.1.add (p.2 i).1.2,
    deep.elim (fun e => ((kills (r.nef p i) (all i).2.2.1).add (p.2 i).1.2).congr (by rw [e, (all i).1.1, Pi.add_apply]; module))
      fun e => (((kills (a.nef p i) (all i).2.2.2).add low.1.2).add (p.2 i).1.1).congr (by rw [e, (all i).1.2, Pi.add_apply]; module)⟩, top, _,
    List.forall_mem_cons.2 ⟨climb r e₁ e₃ u first ⟨low.1.2.congr, low.2.2.trans (one_smul ..).le⟩ fun i => ⟨(all i).2.1.1, (all i).2.2.1, (p.2 i).1.1.congr (eq_sub_of_add_eq' (all i).1.1.symm), ?_⟩,
      List.forall_mem_singleton.2 (climb a e₂ e₄ u second ⟨Cvx.zero.congr, le_rfl⟩ fun i => ⟨(all i).2.1.2, (all i).2.2.2, (p.2 i).1.2.congr (eq_sub_of_add_eq' (all i).1.2.symm),
        (((a.nsmul (lag d + 1)).add (r.nsmul t)).nef p i).congr (by simp only [Pi.add_apply, Pi.smul_apply]; module)⟩)⟩⟩,
    fun i => ⟨Set.mem_of_eq_of_mem ?_ (((e₁.nsmul (lag d + 1 + (2 * d + 3))).add ((e₃.nsmul (lag d + (2 * d + 3))).add u)).pole p i),
      Set.mem_of_eq_of_mem ?_ (((e₂.nsmul (lag d + 1 + (2 * d + 3))).add ((e₄.nsmul (lag d + (2 * d + 3))).add u)).pole p i)⟩⟩
  · exact (most.nef p i).congr (by simp only [Pi.add_apply]; module)
  all_goals module

end FormsAsCovers.Summit.Prime.Rays
