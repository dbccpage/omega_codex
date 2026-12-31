import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.NarrowAngle.BoundExtension

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} {v w : Deg H} {C : ℝ} {σ : Stability ((Y.all.axes H).Mod R)}

theorem exists_denominator (nef : IsConvex h.1) (pw : 0 ≤ w.1) (pv : 0 ≤ v.1) (dw : Dom (Y.all.rich H) h w) (dv : Dom (Y.all.rich H) h v) (c : IsConvex g.1)
    (dg : Dom (Y.all.rich H) h g) (eff : X.Effective (g.1 - (w.1 - v.1)⁺)) : ∃ x ∈ injective Y H, x ∈ Y.all.deg H g ∧
      ∀ I : (Y.all.axes H).Mod R, along h w I ≤ (1 + cost d 3) * (along h v I + cost d 1 * loss h g x I) := by
  obtain ⟨t, unit, k⟩ := eff Y
  have m : t ∈ Y.all.sec g := one_mul t ▸ k.mem (D := g.1) c (by simp [posPart_nonneg]) (Y.all.one le_rfl)
  refine ⟨_, ⟨_, _, m, unit, rfl⟩, of_mem .., fun I => (Robustness.Hodge.loss_le_of_broad (g := g + v) (K := 3) nef pw (dw.sub (dg.add dv)).congr (Y.all.mul m (Y.all.one pv))
    ((mul_one t).symm ▸ k.mono (by grw [← le_posPart]; exact le_of_eq (by push_cast; abel))) I).trans ?_⟩
  have := cost_twist_constant_pos d 3; have := cost_twist_constant_pos d 1
  gcongr
  grw [Tests.Filtration.of_mul m (Y.all.one pv) rfl, ← loss_tw nef ((one_smul ℝ h).symm ▸ dv), along, loss_eq_sum, loss_eq_sum, loss_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [lossAt_tw, add_assoc]; exact lossAt_mul (by simpa using of_mem (F := Y.all) v 1) ..

structure OnShares (h : Deg H) (E : (Y.all.axes H).Mod R) (C : ℝ) (σ) (τ : (Y.all.axes H).Mod R → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  add ⦃I J T⦄ : IsExt I J T → IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → IsShare σ E T h C (lastPiecesConstCost C) (Y.all.rich H) → τ J = τ I + τ T
  le ⦃I⦄ : IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → |τ I| ≤ c * size h I

open Finset Grand.GradedComplexes in
set_option maxHeartbeats 800000 in
theorem abs_le_of_parts (F : Turned.IsFrame (Y.all.rich H) h C σ) (nef : h ∈ (Y.all.rich H).nef) (reg : σ.Between (-(1 / 10)) (1 / 10) E) {S : ℕ → Deg H} {m K : ℕ} (pos : 0 < K)
    (zero : S 0 = 0) (mono : Monotone (S · |>.1)) (kills : EquationAnnihilates (S (m + 1)) E) (small : Dom (Y.all.rich H) ((80 * C)⁻¹ • h) (S (m + 1)))
    (tiny : ∀ i ≤ m + 1, Dom (Y.all.rich H) ((80 * C)⁻¹ • h) ((K : ℝ)⁻¹ • S i)) {δ θ a b c : ℝ} (mδ : δ ∈ Set.Icc 0 (20 * C)⁻¹) (mθ : θ ∈ Set.Icc 0 1) (v0 : 0 ≤ v.1)
    (narrow : Dom (Y.all.rich H) (δ • h) (K • v)) (dk : Dom (Y.all.rich H) (θ • h) g) {x}
    (last : ∀ I : (Y.all.axes H).Mod R, along h ((K : ℝ)⁻¹ • (S (m + 1) - S m)) I ≤ (1 + cost d 3) * (along h v I + cost d 1 * loss h g x I)) {τ} (t : OnShares h E C σ τ c)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (each : ∀ i < m, ∀ ⦃I⦄, IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → σ.Between (-(Real.pi / 4)) (1 / 4) I →
      EquationAnnihilates ((K : ℝ)⁻¹ • (S (i + 1) - S i)) I → |τ I| ≤ a * size h I + b) :
    |τ E| ≤ 290 * C ^ 4 * a * size h E + 11 * lastPiecesConstCost C * cost d 1 * C ^ 3 * (c * (1 + cost d 3)) * (along h (K • v) E + δ * size h E) +
      (K * (m + 1) : ℕ) * (b + c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost C * (loss h g x E + θ * size h E)) := by
  have C1 := F.one_le; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 3; have c0 := t.nonneg; have := loss_nonneg h g x E; have := size_nonneg h E; have := mθ.1
  have s0 : 0 < lastPiecesConstCost C := by unfold lastPiecesConstCost; positivity
  let D (j : ℕ) : Deg H := (K : ℝ)⁻¹ • ((j / (m + 1)) • S (m + 1) + S (j % (m + 1)))
  have step (j) : D (j + 1) - D j = (K : ℝ)⁻¹ • (S (j % (m + 1) + 1) - S (j % (m + 1))) := by
    obtain e | l := (Nat.le_of_lt_add_one (j.mod_lt m.add_one_pos)).eq_or_lt
    · have z : (j + 1) % (m + 1) = 0 := Nat.succ_mod_succ_eq_zero_iff.2 e
      simp only [D, z, Nat.succ_div_of_mod_eq_zero z, e, zero]; module
    have z : (j + 1) % (m + 1) = j % (m + 1) + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [D, z, Nat.succ_div_of_mod_ne_zero (z ▸ Nat.add_one_ne_zero _)]; module
  have gap (i) : 0 ≤ (S (i + 1) - S i).1 := sub_nonneg.2 (mono i.le_succ)
  have up (j) : 0 ≤ (D (j + 1) - D j).1 := step j ▸ smul_nonneg (by positivity : 0 ≤ (K : ℝ)⁻¹) (gap _)
  have prod {D : ℕ → Deg H} (z : D 0 = 0) (up : ∀ j, 0 ≤ (D (j + 1) - D j).1) (n) :
      0 ≤ (D n).1 ∧ ∏ j ∈ Finset.range n, (Y.all.cox H).form (D (j + 1) - D j) = (Y.all.cox H).form (D n) := by
    induction n with
    | zero => simp [z, Tests.Cox.form_zero]
    | succ n ih => exact ⟨ih.1.trans (sub_nonneg.1 (up n)), by rw [prod_range_succ, ih.2, ← (Y.all.cox H).form_add ih.1 (up n), add_sub_cancel]⟩
  have power : (Y.all.cox H).form v ^ K = (Y.all.cox H).form (K • v) := by simpa [add_smul] using (prod (D := (· • v)) (by simp) (by simpa [add_smul, add_mul]) K).2
  have dom {j} (l : j ≤ K * (m + 1)) : Dom (Y.all.rich H) (((80 * C)⁻¹ + (80 * C)⁻¹) • h) (D j) := by
    have := small.smul (x := (K : ℝ)⁻¹ * (j / (m + 1) : ℕ)) (by positivity)
    rw [smul_smul, mul_smul _ _ (S _), Nat.cast_smul_eq_nsmul] at this
    simp only [D, add_smul, smul_add]
    exact (this.of_le nef (mul_le_of_le_one_left (by positivity) (inv_mul_le_one_of_le₀ (mod_cast Nat.div_le_of_le_mul (by linarith)) K.cast_nonneg))).add
      (tiny _ (j.mod_lt m.add_one_pos).le)
  have one {x g} (l : 1 ≤ x) (k : Dom (Y.all.rich H) (x⁻¹ • h) g) : Dom (Y.all.rich H) h g := one_smul ℝ h ▸ k.of_le nef (inv_le_one_of_one_le₀ l)
  rw [← loss_form (W := K • v) (nsmul_nonneg v0 K), ← power]
  refine F.alternate nef reg pos mδ (by rwa [Tests.Cox.form_g]) (y := fun j => (Y.all.cox H).form (D (j + 1) - D j)) (d := D) (fun _ => Tests.Cox.form_g ..)
    (fun i j l top => ?_) ?_ (w := fun j => if j % (m + 1) = m then c * (1 + cost d 3) else 0) a0 (by positivity) (fun j => by dsimp; positivity) ?_ t.add
    (fun I s => (t.le s).trans (mul_le_mul_of_nonneg_right (by nlinarith) (size_nonneg ..))) fun j _ I s angles (k : EquationAnnihilates _ I) => ?_
  · have := (dom top).add (dom (l.trans top)).neg
    rw [← add_smul, ← sub_eq_add_neg] at this
    exact this.of_le nef (le_of_eq (by ring))
  · rwa [(prod (by simp [D, zero]) up _).2, show D (K * (m + 1)) = S (m + 1) by simp [D, zero, ← Nat.cast_smul_eq_nsmul ℝ, pos.ne']]
  · have := Nat.count_modEq_card (K * (m + 1)) m.add_one_pos m
    simp [Nat.count_eq_card_filter_range, Nat.ModEq] at this
    simp [← sum_filter, this]
  have := size_nonneg h I
  have p := up j
  rw [step] at k p
  split_ifs with e
  swap
  · grw [each _ ((Nat.le_of_lt_add_one (j.mod_lt m.add_one_pos)).lt_of_ne e) s angles k]
    simp only [zero_mul, add_zero, add_le_add_iff_left, le_add_iff_nonneg_right]; positivity
  rw [e] at k p
  grw [t.le s, ← mul_nonneg a0 this, size_le_loss k, loss_form p, loss_form v0, last, s.3 x mθ.1 mθ.2 dk]
  linarith

end FormsAsCovers.Summit.Strong
