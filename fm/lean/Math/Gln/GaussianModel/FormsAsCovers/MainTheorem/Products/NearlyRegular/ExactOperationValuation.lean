import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SmallPolynomialLimit

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y'.Mod H} {h' c' : Deg H} {n N : ℕ} {γ : ℝ}

variable [NeZero d]

def width (d : ℕ) [NeZero d] : ℕ := d + 1 + (constants d).o

irreducible_def reach (d : ℕ) [NeZero d] : ℕ := ((exists_long d (26 * width d)).and (eventually_dim d)).exists.choose

variable (M M') in
structure Transfer (h c h' c' : Deg H) (n N : ℕ) (γ : ℝ) where
  map (o : Deg H) {ι : Type} [Fintype ι] : GradedSubmodules (power M ι) → GradedSubmodules (power M' ι)
  pow (o : Deg H) {ι : Type} [Fintype ι] (k : ℕ) (Z : GradedSubmodules (power M ι)) : map o (copies k Z) = copies k (map o Z)
  near {ι : Type} [Fintype ι] {Z : GradedSubmodules (power M ι)} {o : Deg H} {δ : ℝ} : Dom (Y.all.rich H) ((N : ℝ) • h) o → IsNear (GradedSubmodules.mod Z) h (ray h (o + c) n) δ →
    ∀ ⦃a⦄, Dom (Y.all.rich H) h (a - (o + c')) → IsNear (GradedSubmodules.mod (map o Z)) h' (ray h' a (reach d)) (γ * δ)
  step {ι ι' : Type} [Fintype ι] [Fintype ι'] {o e : Deg H} {δ : ℝ} {f : Slide (power M ι) (power M ι') e} {U Z V V'} : e = 0 ∨ e = h → Dom (Y.all.rich H) ((N : ℝ) • h) o →
    Dom (Y.all.rich H) ((N : ℝ) • h) (o + e) → IsPair U Z h (ray h (o + c) n) δ → IsPair V V' h (ray h (o + e + c) n) δ → Step f U Z V V' (ray h (o + c) n) δ →
    ∃ f' : Slide _ _ e, Step f' (map o U) (map o Z) (map (o + e) V) (map (o + e) V') (ray h' (o + c') (reach d)) (γ * δ)

variable (d n) in
theorem exists_valuation : ∃ m ≥ 2 * d + 5, ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} (𝔸)
    [Same (Y.all.axes H) 𝔸] {c h' c' N γ κ ω δ} (Φ : Transfer M M' 𝔸.h c h' c' n N γ) {Γ}, X.IsBig H → IsSheaf M → IsSheaf M' → IsConvex 𝔸.h.1 →
    IsAmple (Y'.all.rich H) h' → 0 ≤ δ → 0 ≤ γ → 0 ≤ ω →
    (∀ o ∈ Γ, Dom (Y.all.rich H) ((N : ℝ) • 𝔸.h) o ∧ ∀ (ι : Type) [Fintype ι], IsBase (power M' ι) h' (o + c') κ (Fintype.card ι * ω)) →
    ∃ v : Valuation 𝔸 (M.twist c) Γ δ m (Deg H → ℝ), (∀ x, v.Has x = IsSmall Y'.flat ∅ h' (26 * width d) κ (x * (C * (γ * δ))) (x * (C * ω))) ∧
      ∀ (ι : Type) [Fintype ι] (Z : GradedSubmodules (power M ι)) o, v.u (κ := ι) (twist Z c) o = centred h' (o + c') (Φ.map o Z) := by
  obtain ⟨C, C0, long⟩ := ((exists_long d (26 * width d)).and (eventually_dim d)).exists.choose_spec.1
  rw [← reach_def] at long
  obtain ⟨B, one, pass⟩ := ((eventually_ge_atTop 1).and (eventually_isNear d (d + 1))).exists
  refine ⟨n + B + B + (2 * d + 5), by omega, 3 * B * C, by positivity, ?_⟩
  intro P _ X Y Y' H M M' 𝔸 _ c h' c' N γ κ ω δ Φ Γ big s s' nef am δ0 γ0 ω0 base
  have := s.lengths
  have same (a) : Dom (Y.all.rich H) 𝔸.h (a - a) := (sub_self a).symm ▸ .zero nef
  have back {o a} (m : a ∈ ray 𝔸.h (o + c) (n + B + B + (2 * d + 5))) : ∃ b ∈ ray 𝔸.h o (n + B + B + (2 * d + 5)), b + c = a :=
    m.elim fun j k => ⟨_, ⟨j, k.1, rfl⟩, (add_right_comm ..).trans k.2⟩
  have near {ι : Type} [Fintype ι] {Z : GradedSubmodules (power M ι)} {o x} (p : 0 ≤ x) (l : ∀ a ∈ ray 𝔸.h o (n + B + B + (2 * d + 5)), submoduleKoszulLength 𝔸.cen 𝔸.h (twist Z c) a ≤ x) :
      IsNear (GradedSubmodules.mod Z) 𝔸.h (ray 𝔸.h (o + c) n) (B * x) := fun 𝔹 _ e a m =>
    pass (ι := Unit) (e := fun _ => 𝔸.h) (fun _ => 𝔸.cen) (fun a => Rk.ne_top (M := Z.1 a) ⊤ ⊥) (by simp) (fun _ => le_rfl) (fun _ => 𝔸.mem) nef
      (convex_of (convex_nsmul nef d) (by rw [Fintype.sum_unique]; module)) p (fun b r j k _ => by
        obtain ⟨b, i, e⟩ := back (ray_trans (n := B) (ray_trans (N := n + B) m le_rfl r) (by omega) ⟨_, k default, rfl⟩)
        rw [fault_mod 𝔸.mem, Fintype.sum_unique, ← e, ← submoduleKoszulLength_twist]; exact l b i) 𝔹 e a rfl
  refine ⟨⟨⟨fun x => IsSmall Y'.flat ∅ h' (26 * width d) κ (x * (3 * B * C * (γ * δ))) (x * (3 * B * C * ω)), ?_, by simpa only [zero_mul] using .zero,
    fun p q => by simpa only [add_mul] using p.add q, fun t p => by simpa only [mul_assoc] using p.smul t⟩,
    fun {ι} _ Z o => centred h' (o + c') (Φ.map o (untwist (M := power M ι) Z)), ?_, ?_⟩, fun _ => rfl, fun _ _ Z o => by simp only [untwist_twist]⟩
  · exact fun p l => p.mono (by gcongr) (by gcongr)
  · intro ι ι' _ _ e o f U Z V V' x he p q l l' a
    obtain ⟨U, rfl⟩ := twist_surjective (M := power M ι) U; obtain ⟨Z, rfl⟩ := twist_surjective (M := power M ι) Z
    obtain ⟨V, rfl⟩ := twist_surjective (M := power M ι') V; obtain ⟨V', rfl⟩ := twist_surjective (M := power M ι') V'
    obtain ⟨g, eq⟩ := exists_untwist (M := power M ι) (N := power M ι') f
    have x0 := (Nat.cast_nonneg _).trans l; have pos := mul_nonneg x0 δ0
    have step : Step g U Z V V' (ray 𝔸.h (o + c) n) (x * δ) := by
      refine ⟨⟨(add_right_surjective c).forall.2 a.le.1, (add_right_surjective c).forall.2 a.le.2⟩, (add_right_surjective c).forall.2 fun b => ?_, fun _ m => ?_, fun _ m => ?_⟩
      · dsimp only; rw [add_right_comm, eq]; exact a.maps b
      all_goals obtain ⟨b, i, rfl⟩ := back (ray_mono (by omega) m); rw [add_right_comm]
      exacts [eq .. ▸ a.coker b i, a.size b i]
    have u : IsPair U Z _ _ _ := ⟨step.le.1, near pos (a.src · · |>.1), near pos (a.src · · |>.2)⟩
    have far (b) (m : b ∈ ray 𝔸.h (o + e) (n + B + B + (2 * d + 5))) : submoduleKoszulLength 𝔸.cen 𝔸.h (twist V c) b ≤ x * δ ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (twist V' c) b ≤ x * δ := by
      obtain ⟨j, l, rfl⟩ := m; rw [add_right_comm]; exact a.tgt _ ⟨j, l, rfl⟩
    have v : IsPair V V' _ _ _ := ⟨step.le.2, near pos (far · · |>.1), near pos (far · · |>.2)⟩
    obtain ⟨f', step⟩ := Φ.step he (base _ p).1 (base _ q).1 u v (step.mono le_rfl (le_mul_of_one_le_left pos (mod_cast one)))
    obtain ⟨φ, small, long⟩ := long big am (((base _ q).2 ι').mono (mul_le_mul_of_nonneg_right l' ω0))
    simp only [untwist_twist]
    rw [← neg_sub, ← neg_one_smul ℝ]
    refine ((long (add_right_comm ..) (((base _ p).2 ι).mono (mul_le_mul_of_nonneg_right l ω0)) (Φ.near (base _ p).1 u.left (same _)) 
      (Φ.near (base _ p).1 u.right (same _)) step).smul _).mono ?_ ?_
      <;> rw [abs_neg, abs_one]
    · linarith only [(abs_le.1 (small (Φ.near (base _ q).1 v.left (same _)))).1, (abs_le.1 (small (Φ.near (base _ q).1 v.right (same _)))).2]
    · grw [← show (1 : ℝ) ≤ 3 * B by norm_cast; omega]; linarith only
  · intro ι _ k Z o x p l _
    have x0 := (Nat.cast_nonneg _).trans l
    obtain ⟨Z, rfl⟩ := twist_surjective (M := power M ι) Z
    change IsSmall _ _ _ _ _ _ _ (centred h' (o + c') (Φ.map o (untwist (twist (copies k Z) c))) - (k : ℝ) • centred h' (o + c') (Φ.map o (untwist (twist Z c))))
    rw [untwist_twist, untwist_twist, Φ.pow, centred, hilbert_copies s' am ((base o p).2 ι).first, map_smul, centred, sub_self]
    exact IsSmall.zero.mono (by positivity) (by positivity)

end FormsAsCovers.Summit.Products.Rough
