import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.NearlyRegularComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Generic Finset
open Robustness.Hodge (homol delta delta_apply Idx bounds cycles)
open scoped ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {G B S R R' R'' α β : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] [Ring R']
  [BigLength R'] [Ring R''] [BigLength R''] [Fintype α] [Fintype β] {r : ℕ} {V V' : GrMod 𝒜 (ModuleCat.{0} R)} {M : GrMod 𝒜 (ModuleCat.{0} R')} {N : GrMod 𝒜 (ModuleCat.{0} R'')} {Ω : Set G}
  {n ε δ : ℝ} {a c : G} {𝒮 : Set B}

theorem rank_add_ker {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module R U] [Module R W] (f : U →ₗ[R] W) : 𝔤 f.range ⊥ + 𝔤 f.ker ⊥ = 𝔤 (⊤ : Submodule R U) ⊥ := by
  rw [← Submodule.map_top, ← Submodule.map_bot f, QuaternionForms.Gauge.map_map, bot_sup_eq, QuaternionForms.Gauge.add_of_le _ le_top bot_le]

theorem gauge_rows (V : α → ModuleCat.{0} R) : 𝔤 (⊤ : Submodule R (∀ i, V i)) ⊥ = ∑ i, elen (V i) := by
  simp only [elen_eq_top_bot]; rw [← QuaternionForms.Gauge.pi, Submodule.pi_top, Submodule.pi_univ_bot]

theorem block_eq (V : GrMod 𝒜 (ModuleCat.{0} R)) (a : α → G) (b : β → G) (s) : Summit.Model.block V a b s = Generic.matrix V a b fun i j => s j i :=
  LinearMap.ext fun _ => funext fun _ => by simp [Summit.Model.block, Generic.matrix]

theorem homol_sum (𝔹 : Axes 𝒜 r) (V : GrMod 𝒜 (ModuleCat.{0} R)) (k b) :
    homol 𝔹 V k b + 𝔤 (delta 𝔹 V (k - 1) k (b - 𝔹.h) b).range ⊥ + 𝔤 (delta 𝔹 V k (k + 1) b (b + 𝔹.h)).range ⊥ = ∑ _ : Idx r k, elen (V.obj b) := by
  rw [homol, ← bounds, QuaternionForms.Gauge.add_of_le _ (show bounds 𝔹 V k b ≤ cycles 𝔹 V k b by
    rintro _ ⟨v, rfl⟩; exact Robustness.Hodge.delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl v) bot_le, add_comm, ← gauge_rows]
  exact rank_add_ker _

def rk (V : GrMod 𝒜 (ModuleCat.{0} R)) (a : α → G) (b : β → G) (s : α → β → B) : ℝ := (𝔤 (Generic.matrix V a b s).range ⊥).toReal

theorem rk_one (V : GrMod 𝒜 (ModuleCat.{0} R)) (a) : rk V (fun _ : Unit => a) (fun _ : Unit => a) 1 = (elen (V.obj a)).toReal := by
  rw [rk, LinearMap.range_eq_top.2 fun v => ⟨v, by ext; simp [Generic.matrix]⟩, gauge_rows, Fintype.sum_unique]

variable (n V M Ω ε) in
structure Tracks (𝒮 : Set B := .univ) : Prop where
  finite {a : G} : a ∈ Ω → elen (V.obj a) ≠ ∞ ∧ elen (M.obj a) ≠ ∞
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → G} {b : β → G} {s : α → β → B} : (∀ i, a i ∈ Ω) → (∀ j, b j ∈ Ω) → (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
    (∀ i j, s i j ∈ 𝒮) → |n * rk V a b s - rk M a b s| ≤ (Fintype.card α + Fintype.card β) * ε

theorem _root_.FormsAsCovers.Summit.Generic.Shadow.tracks {W} (u : Shadow V V' W) (pos : 0 ≤ ε) (k : ∀ a ∈ Ω, (elen (V.obj a) ≠ ∞ ∧ elen (V'.obj a) ≠ ∞) ∧ ∃ m, error (u.app ⟨a, m⟩) ≤ ε) :
    Tracks V V' Ω 1 ε 𝒮 := by
  choose fin mem le using k
  refine ⟨fin _, fun {α β} _ _ a b s p q m _ => ?_⟩
  have small {a} (m : a ∈ Ω) := (le_error (u.app ⟨a, mem a m⟩) (fin a m).1 (fin a m).2).imp (·.trans (ENNReal.ofReal_le_ofReal (le a m))) (·.trans (ENNReal.ofReal_le_ofReal (le a m)))
  have eq {V : GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ j, elen (V.obj (b j)) ≠ ∞) : 𝔤 (Generic.matrix V a b s).range ⊥ = .ofReal (rk V a b s) :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ((gauge_rows _).trans_ne (ENNReal.sum_ne_top.2 fun j _ => f j)) (QuaternionForms.Gauge.mono _ le_top le_rfl))).symm
  obtain ⟨x, y⟩ := u.rank_le (fun i => ⟨_, mem _ (p i)⟩) (fun j => ⟨_, mem _ (q j)⟩) m
  replace x := x.trans (add_le_add_right (sum_le_card_nsmul _ _ _ fun j _ => (small (q j)).1) _)
  replace y := y.trans (add_le_add_left (sum_le_card_nsmul _ _ _ fun i _ => (small (p i)).2) _)
  beta_reduce at x y
  have zero (V : GrMod 𝒜 (ModuleCat.{0} R)) : 0 ≤ rk V a b s := ENNReal.toReal_nonneg
  have := zero V; have := zero V'
  rw [eq fun j => (fin _ (q j)).1, eq fun j => (fin _ (q j)).2, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), card_univ] at x y
  exact abs_le.2 ⟨by linarith [mul_nonneg (Fintype.card β).cast_nonneg pos], by linarith [mul_nonneg (Fintype.card α).cast_nonneg pos]⟩

namespace Tracks

theorem trans {k m η : ℝ} (x : Tracks V M Ω k ε 𝒮) (y : Tracks M N Ω n δ 𝒮) (pos : 0 ≤ n) (e : n * k = m) (l : n * ε + δ ≤ η) : Tracks V N Ω m η 𝒮 :=
  ⟨fun m => ⟨(x.1 m).1, (y.1 m).2⟩, fun {_ _} _ _ a b s p q m t => (abs_sub_le _ (n * rk M a b s) _).trans <| by
    grw [← e, mul_assoc, ← mul_sub, abs_mul, x.2 p q m t, y.2 p q m t, abs_of_nonneg pos, ← l]; exact le_of_eq (by ring)⟩

theorem len (x : Tracks V M Ω n ε 𝒮) (unit : 1 ∈ 𝒮) (m : a ∈ Ω) : |n * (elen (V.obj a)).toReal - (elen (M.obj a)).toReal| ≤ 2 * ε := by
  simpa [rk_one, one_add_one_eq_two] using x.2 (s := 1) (fun _ : Unit => m) (fun _ : Unit => m) (fun _ _ => by simpa using SetLike.one_mem_graded 𝒜) fun _ _ => unit

theorem koszul (x : Tracks V M Ω n ε 𝒮) (one : 1 ≤ n) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ) (𝔹 : Axes 𝒜 r) (rows : ∀ k ≤ r + 1, c + k • 𝔹.h ∈ Ω) (secs : 1 ∈ 𝒮 ∧ ∀ U T, (Koszul.coef 𝔹.cen U T).1 ∈ 𝒮)
    (l : Generic.koszul 𝔹 M c ≤ .ofReal δ) :
    Generic.koszul 𝔹 V c ≤ .ofReal (δ + (r + 2) * (6 * 2 ^ (r + 1) * ε)) := by
  suffices key : ∀ k : ℕ, homol 𝔹 V k (c + k • 𝔹.h) ≤ homol 𝔹 M k (c + k • 𝔹.h) + .ofReal (6 * 2 ^ (r + 1) * ε) by
    refine (sum_le_sum fun k _ => key k).trans ?_
    rw [sum_add_distrib, ENNReal.ofReal_add δ0 (by positivity), sum_const, card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]; exact add_le_add l (by simp)
  intro k
  have mem {j : ℤ} {b} (T : Idx r j) (e : b = c + j • 𝔹.h) : b ∈ Ω := by rw [e, ← T.2, natCast_zsmul]; exact rows _ (by simpa using T.1.card_le_univ)
  have mid (T : Idx r k) : c + k • 𝔹.h ∈ Ω := mem T (by simp)
  have card (j) : (Fintype.card (Idx r j) : ℝ) ≤ 2 ^ (r + 1) := mod_cast (Fintype.card_subtype_le _).trans (by simp)
  have first := x.2 (a := fun _ : Idx r (k - 1) => c + k • 𝔹.h - 𝔹.h) (s := fun T U => (Koszul.coef 𝔹.cen U.1 T.1).1) (mem · (by module)) mid fun _ _ =>
    (sub_sub_cancel _ 𝔹.h).symm ▸ Robustness.Hodge.coef_mem ..
  have second := x.2 (b := fun _ : Idx r (k + 1) => c + k • 𝔹.h + 𝔹.h) (s := fun T U => (Koszul.coef 𝔹.cen U.1 T.1).1) mid (mem · (by module)) fun _ _ =>
    (add_sub_cancel_left _ 𝔹.h).symm ▸ Robustness.Hodge.coef_mem ..
  specialize first fun _ _ => secs.2 ..; specialize second fun _ _ => secs.2 ..
  generalize c + k • 𝔹.h = b at *
  have third := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun T _ => x.len secs.1 (mid T))
  rw [sum_const (2 * ε), nsmul_eq_mul, card_univ, sum_sub_distrib, ← mul_sum] at third
  grw [card, card] at first second; grw [card] at third
  have real {R : Type} [Ring R] [BigLength R] (V : GrMod 𝒜 (ModuleCat.{0} R)) (f : Idx r k → elen (V.obj b) ≠ ∞) : homol 𝔹 V k b ≠ ∞ ∧ (homol 𝔹 V k b).toReal +
      rk V (fun _ : Idx r (k - 1) => b - 𝔹.h) (fun _ : Idx r k => b) (fun T U => (Koszul.coef 𝔹.cen U.1 T.1).1) +
      rk V (fun _ : Idx r k => b) (fun _ : Idx r (k + 1) => b + 𝔹.h) (fun T U => (Koszul.coef 𝔹.cen U.1 T.1).1) = ∑ _ : Idx r k, (elen (V.obj b)).toReal := by
    obtain ⟨x, z⟩ := ENNReal.add_ne_top.1 ((homol_sum 𝔹 V k b).trans_ne (ENNReal.sum_ne_top.2 fun T _ => f T))
    obtain ⟨u, v⟩ := ENNReal.add_ne_top.1 x
    rw [← ENNReal.toReal_sum fun T _ => f T, ← homol_sum 𝔹, ENNReal.toReal_add x z, ENNReal.toReal_add u v, delta, delta, block_eq, block_eq]; exact ⟨u, rfl⟩
  obtain ⟨f, u⟩ := real V fun T => (x.1 (mid T)).1
  obtain ⟨g, v⟩ := real M fun T => (x.1 (mid T)).2
  rw [← ENNReal.ofReal_toReal f, ← ENNReal.ofReal_toReal g, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left ENNReal.toReal_nonneg one).trans
    (by linarith only [congrArg (n * ·) u, v, (abs_le.1 first).1, (abs_le.1 second).1, (abs_le.1 third).2]))

end Tracks

end FormsAsCovers.Summit.Prime.Lift
