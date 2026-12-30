import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.Koszul
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.ValuationContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.UniversalValuation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport Products
open Products.Rough hiding rowLen
open Grand.Limit (Divisors IsConvex)
open GenericFibreTheory.Rational (Spaces)
open Values (spaces onSpaces len_spaces rank_onSpaces)
open scoped Classical

variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝔸 : Axes (Y.all.deg H) d} {F U V W : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}
  {M M' : Y.Mod H} {δ η x : ℝ}

variable (d N) [NeZero d]

def Goes (s : ℕ) : Prop := ∃ (J : ℕ), ∃ x ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} (𝔸) [Same (Y.all.axes H) 𝔸] {F} {M : Y.Mod H} [HasLengths M]
  {Z : Products.GradedSubmodules M} {δ η}, IsSheaf M → IsAmple (Y.all.rich H) 𝔸.h → 0 < δ → 0 < η → (∀ j ≤ J, Under F 1 (own (M.twist (j • 𝔸.h)))) →
    IsNear (GradedSubmodules.mod Z) 𝔸.h ((· • 𝔸.h) '' Set.Iic J) δ → ∀ j ≤ d, Gone N 𝔸 F δ η x (ownTwist (GradedSubmodules.mod Z) ((s + j) • 𝔸.h))

set_option maxHeartbeats 1600000 in
theorem exists_goes : ∃ s, Goes d N s := by
  obtain ⟨L, L0, K, T, T0, _, -, tiny⟩ := exists_tiny d (c₀ := N + (2 * d + 5)) (by omega) (N + d)
  obtain ⟨s, le, D, D0, input⟩ := exists_input d (K + (N + (2 * d + 5)) + (d + 1))
  obtain ⟨G, G0, hG⟩ : ∃ G > 0, (1 + 2 * 2 ^ (d + 1)) * (D + 1) = G := ⟨_, by positivity, rfl⟩
  obtain ⟨w, one, big⟩ := exists_ge_ge 1 (3 * N * G)
  refine ⟨s, 3 * s + 2 * d, (T + 2) * w + 1 + T * (2 * T), by positivity, fun {P _ X Y H} 𝔸 _ {F M _ Z δ η} sheaf am δ0 η0 under reg i mi => ?_⟩
  have row {n a} (m : a ∈ ray 𝔸.h ((s + i) • 𝔸.h) n) (l : n ≤ s) : ∃ j ≤ 3 * s + 2 * d, j • 𝔸.h = a := by
    obtain ⟨k, m, rfl⟩ := m; rw [abs_le] at m
    exact ⟨(s + i + k).toNat, by omega, by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]; module⟩
  obtain ⟨𝔹, A, same, eq, nef⟩ : ∃ (𝔹 : _) (A : Language.Rich 𝔹), Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = L • 𝔸.h ∧ A.nef = (Y.all.rich H).nef :=
    have k := am.smul (Nat.cast_pos.2 L0); ⟨k.axes, k.rich, inferInstance, Nat.cast_smul_eq_nsmul .., rfl⟩
  have dom : Dom A = Dom (Y.all.rich H) := by unfold Dom; rw [nef]
  have _ : Same 𝔹 𝔸 := same_trans same.symm ‹_›
  replace reg : IsNear (GradedSubmodules.mod Z) 𝔸.h (ray 𝔸.h ((s + i) • 𝔸.h) s) δ := reg.mono fun _ m => row m le_rfl
  replace under {o} (m : o ∈ ray 𝔸.h 0 s) : Under F 1 (ownTwist M (o + (s + i) • 𝔸.h)) := by
    obtain ⟨k, m, rfl⟩ := m; obtain ⟨j, l, e⟩ := row ⟨k, m, rfl⟩ le_rfl
    rw [zero_add, add_comm, ← e]; exact under j l
  have first : IsConvex ((s + i) • 𝔸.h - s • 𝔸.h).1 := convex_of (convex_nsmul am.cv i) (by module)
  clear row
  generalize (s + i) • 𝔸.h = c at first reg under ⊢
  replace under {o} (m : o ∈ ray 𝔸.h 0 s) := (congrArg (Under F 1) (moduleClass_twist_twist (M := M) (o := o) (c := c) rfl)).mpr (under m)
  obtain ⟨U, E, Q, e, p, t, -, rows⟩ := input 𝔹 sheaf am first reg
  have less : D * δ ≤ G * δ := by rw [← hG, ← sub_nonneg]; ring_nf; positivity
  have top {a} (k : Dom (Y.all.rich H) ((s : ℝ) • 𝔸.h) a) : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (M.twist c)) a = 0 :=
    (submoduleKoszulLength_twist (Z := ⊤)).trans (sheaf.submoduleKoszulLength_top_eq_zero 𝔸 am.cv (convex_add first k.plus (by module)))
  obtain ⟨Q', -, -, -, tiny⟩ := tiny (𝔸 := 𝔸) (δ := G * δ) A e p eq (t.map (switch 𝔹)) fun a k => by
    rw [dom] at k; obtain ⟨x, y, z, -⟩ := rows a (k.of_le am.nef (by norm_cast; omega))
    simp only [irreg_switch]
    exact ⟨x.1, x.2.antisymm (ex_nonneg ..), top (k.of_le am.nef (by norm_cast; omega)), ⟨y.1.trans less, y.2.trans less⟩, z.trans less⟩
  obtain ⟨ε, ε0, ε₁, ε₂⟩ := ((eventually_le_nhds (mul_pos G0 δ0)).and (((continuous_const_mul (N : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const η0)).exists_gt
  obtain ⟨O, o, S, μ, q, tiny, main⟩ := tiny ε ⟨ε0, ε₁⟩
  have μ0 := tiny.pos
  have all := exists_valuation (𝔸 := 𝔸) (N := N) (F := F) (M := M.twist c) (Γ := ray 𝔸.h 0 K) (m := N + (2 * d + 5)) δ0 η0.le G0.le (by omega) one big
    fun _ m => under (ray_mono (by omega) m)
  rw [← hG, mul_assoc] at all main
  obtain ⟨I, v, π, has, val⟩ := all
  have close := valuation_near v (Z := twist Z c) (U := pre p ⊥) mem_ray (by positivity) fun a k => by
    obtain ⟨-, -, -, x, y⟩ := rows a ((sub_zero a ▸ dom_ray (Y := Y) am.cv k).of_le am.nef (by norm_cast; omega))
    obtain ⟨j, l, rfl⟩ := k
    exact ⟨submoduleKoszulLength_twist.trans_le ((isNear_iff.1 reg 𝔸 rfl _ ⟨j, by omega, by module⟩).trans (le_mul_of_one_le_left δ0.le (by linarith only [D0]))), x.trans (by positivity),
      y.trans (by linarith only [δ0])⟩
  have gone {x a} (f : (setting 𝔸 N F).Fit η x a) : Gone N 𝔸 F δ η x a := zero_add a ▸ gone_of δ0 η0.le ((map_zero _).trans_le (mul_nonneg f.nonneg δ0.le)) f
  have whole := gone ((under mem_ray).fit_moduleClass_twist_of_defect_le (Z := (Span.of p).top) (x := 1) (y := 0) (by exact Nat.cast_one.le) (fun n l => by
    erw [show (Span.of p).top = GradedSubmodules.pow Unit ⊤ from (Span.of_top p).trans (pow_twist ⊤ Unit).symm, koszulDefect_pow,
      top ((Dom.of_abs (x := n) am.nef (by rw [Nat.abs_cast]; norm_cast; omega)).congr rfl (by module)), mul_zero]) (by simpa using η0.le))
  have each {j} (l : j ∈ range (d + 1)) {W} (m : W ∈ [S.top, S.bot]) := gone ((under (o := j • 𝔸.h) ⟨j, by simp at l ⊢; omega, by simp⟩).fit_moduleClass_twist_of_defect_le (Z := W) (y := T * μ * ε) tiny.card
    (fun n k => tiny.near (a := n • 𝔸.h + j • 𝔸.h) (dom ▸ (Dom.of_abs (x := (n + j : ℕ)) am.nef (by rw [Nat.abs_cast]; norm_cast; simp at l; omega)).congr rfl (by push_cast; module)) _
      (by rcases List.mem_pair.1 m with rfl | rfl <;> simp)) (by grw [← ε₂]; linarith only))
  have sum (r : Finset ℕ) (l : r ⊆ range (d + 1)) : (setting 𝔸 N F).Has δ η ((∑ j ∈ r, |q j|) * (2 * (T * μ))) (π (∑ j ∈ r, q j • (v.u S.top (j • 𝔸.h) - v.u S.bot (j • 𝔸.h)))) := by
    induction r using Finset.induction with
    | empty => simpa using Setting.has_zero δ0 η0.le
    | insert j r no ih =>
      rw [insert_subset_iff] at l
      rw [sum_insert no, sum_insert no, map_add, map_smul, map_sub, val, val, sub_eq_add_neg, ← neg_one_smul ℝ]
      exact ((((each l.1 (.head _)).add ((each l.1 (by simp)).smul _)).smul _).add (ih l.2)).mono δ0 η0.le (by rw [abs_neg, abs_one]; linarith only)
  refine (congrArg ((setting 𝔸 N F).Has δ η ((T + 2) * w + 1 + T * (2 * T))) ?_).mp ((((has _ _ (v.add (v.smul (-μ⁻¹) (main v)) (v.smul (-1) close))).add whole).add ((sum _ subset_rfl).smul (-μ⁻¹))).mono δ0 η0.le ?_)
  · have e₁ := congrArg (fun W => π (v.u W 0)) (Span.of_bot p)
    have e₂ : π (v.u (GradedSubmodules.pow Unit (twist Z c)) 0) = Pi.single (ownTwist (GradedSubmodules.mod Z) c) 1 :=
      (val ..).trans (congrArg (fun a => (Pi.single a 1 : _ → ℝ)) ((moduleClass_twist_pow_unit (twist Z c) 0).trans (moduleClass_twist_zero (M := GradedSubmodules.mod (twist Z c)) rfl)))
    have last {a b b' z s : Cls (GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) → ℝ} (e : b = b') : -μ⁻¹ • (μ • (a - b) - s) + (-1 : ℝ) • (b' - z) + a + -μ⁻¹ • s = z := by
      subst e; match_scalars <;> field_simp <;> ring
    rw [← e₂, ← val]; simp only [map_add, map_smul, map_sub]; exact last e₁
  · grw [abs_neg, abs_neg, abs_one, abs_inv, abs_of_pos μ0, tiny.coeff]; exact le_of_eq (by field_simp)

theorem goes : Goes d N 0 := by
  obtain ⟨s, k⟩ := exists_goes d N
  induction s with
  | zero => exact k
  | succ s ih =>
    obtain ⟨J, y, y0, k⟩ := k
    obtain ⟨x, l, back⟩ := exists_back d N y0
    refine ih ⟨J + s + N + d + 2, x, y0.trans l, fun {P _ X Y H} 𝔸 _ {F M _ Z δ η} sheaf am δ0 η0 under reg j m => ?_⟩
    replace k := k 𝔸 sheaf am δ0 η0 (fun j l => under j (by omega)) (reg.mono (Set.image_mono (Set.Iic_subset_Iic.2 (by omega))))
    obtain _ | j := j
    swap; rw [show s + (j + 1) = s + 1 + j by omega]; exact (k j (by omega)).mono δ0 η0.le l
    refine back δ0 η0.le (fun j l => ?_) (fun n l => (submoduleKoszulLength_twist (Z := ⊤)).trans_le ?_) fun j l => ?_
    · exact (congrArg (Under F 1) (moduleClass_twist_twist (M := GradedSubmodules.mod Z) (add_nsmul 𝔸.h j (s + 0)).symm)).mpr ((under (j + (s + 0)) (by omega)).sub (onSpaces (GradedSubmodules.incl (twist Z _))))
    · rw [submoduleKoszulLength_top_mod 𝔸.mem]; exact isNear_iff.1 reg 𝔸 rfl _ ⟨_, Set.mem_Iic.2 (by omega), add_nsmul ..⟩
    · exact (congrArg (Gone N 𝔸 F δ η y) (moduleClass_twist_twist (M := GradedSubmodules.mod Z) (o := (j + 1) • 𝔸.h) (c := (s + 0) • 𝔸.h) (g := (s + 1 + j) • 𝔸.h) (by module))).mpr (k j l)

end FormsAsCovers.Summit.Robustness.Unique
