import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Equiv Gauss

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {y : GaussianFoundations.Flag (Ω.Sub Unit)} {Y G : Ω.Sub Unit} {d : ℕ} {ρ : ℝ} {R : Set Site}

theorem IsCopySum.exists_sorted (c : IsCopySum (.ind Y) d y) : ∃ (g : ℕ → Perm Site) (T : Set Site), Copies ∅ T g ∧ T.Countable ∧ On T Y ∧
    ∀ t, y t = sorted (fun i => perm (g i) Y) d ⌈t⌉₊ := by
  obtain ⟨T, ct, o⟩ := exists_on Y
  obtain ⟨g, p, -⟩ := exists_copies ℕ countable_empty ct ct (empty_disjoint _)
  suffices ∃ y, IsCopySum (.ind Y) d y ∧ ∀ t, y t = sorted (fun i => perm (g i) Y) d ⌈t⌉₊ by
    obtain ⟨y, c', e⟩ := this
    obtain ⟨h, rfl⟩ := c'.exists_copy c
    exact ⟨fun i => h * g i, T, ⟨by simp, by simp, fun i j n => by simpa [image_image] using (disjoint_image_iff h.injective).2 (p.pairwise n)⟩, ct, o, by simp [e, perm_mul]⟩
  clear c
  induction d with
  | zero =>
    refine ⟨0, .zero, fun t => ?_⟩
    obtain l | l := le_or_gt t 0
    · simp [Nat.ceil_eq_zero.2 l, Flag.zero_apply, l]
    · simp [sorted_eq_bot _ (Nat.ceil_pos.2 l), Flag.zero_apply, l.not_ge]
  | succ d h =>
    obtain ⟨y, c, e⟩ := h
    refine ⟨_, c.succ (g d) (g d '' T)ᶜ (fun t => e t ▸ Class.sorted _ fun i l => On.compl (On.image o _) (p.pairwise l.ne')) fun t => ?_, fun t => ?_⟩
    · rw [Flag.ind_apply]; split_ifs <;> simp [o]
    have s : sorted (fun i => perm (g i) Y) (d + 1) ⌈t⌉₊ = y t ⊔ perm (g d) Y ⊓ y (t - 1) := by
      rw [e, e, Nat.ceil_sub_one, inf_comm]; cases ⌈t⌉₊ <;> simp [sorted_succ]
    obtain ⟨ε, a, b, f⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ⌈t - ε⌉₊ = ⌈t⌉₊ := by
      have := Int.le_ceil t; have := Int.ceil_lt_add_one t
      refine ⟨(t - ⌈t⌉ + 1) / 2, by linarith, by linarith, ?_⟩
      rw [← Int.ceil_toNat, ← Int.ceil_toNat, Int.ceil_eq_iff (z := ⌈t⌉).2 ⟨by linarith, by linarith⟩]
    have := RankLattice.isModular (α := Ω.Sub Unit)
    refine s ▸ le_antisymm ?_ (sup_le ?_ ?_)
    · rw [← sup_inf_assoc_of_le _ (y.antitone (by simp))]
      exact le_inf ((Flag.add_le_sup _ _ (a := t - ε) (b := ε) (by simp)).trans (by simp [Flag.ind_apply, a.not_ge, b, e, f]))
        ((Flag.add_le_sup _ _ (a := t - ε - 1) (b := 1 + ε) (by linarith)).trans (by simp [Flag.ind_apply, a.not_ge, show ¬1 + ε ≤ 0 by linarith, e, f]))
    · exact le_trans (by simp [Flag.ind_apply]) (Flag.inf_le_add _ _ (a := t) (b := 0) (by simp))
    · exact le_trans (by simp [Flag.ind_apply, one_pos.not_ge]) (Flag.inf_le_add _ _ (a := t - 1) (b := 1) (by simp))

namespace IsGauss
variable (h : IsGauss k (.ind Y) d ρ G)
include h

theorem exists_mix (r : 0 ≤ ρ) : ∃ (g : ℕ → Perm Site) (T : Set Site) (Q : Partition Ω (Fin (d + 2))), Copies ∅ T g ∧ T.Countable ∧ On T Y ∧ Q.In k.toClass ∧
    (∀ j : Fin (d + 2), Indep (sorted (fun i => perm (g i) Y) d j) (Q j)) ∧ G = Q.mix (fun j => sorted (fun i => perm (g i) Y) d j) ∧
    ∀ j : Fin (d + 2), j.1 ≠ 0 → j ≤ d → rk (Q j) * (2 * ρ * √d) ≤ 1 := by
  classical
  obtain ⟨y, c, u, uni, uk, int⟩ := h
  obtain ⟨g, T, p, ct, o, e⟩ := c.exists_sorted
  have w0 : 0 ≤ 2 * ρ * √d := by positivity
  rw [show d * (Flag.ind Y).mean + ρ * √d - (d * (Flag.ind Y).mean - ρ * √d) = 2 * ρ * √d by ring] at int
  generalize d * (Flag.ind Y).mean - ρ * √d = a, 2 * ρ * √d = w at int w0 ⊢
  let f (t : ℝ) : Fin (d + 2) := Fin.clamp ⌈a + w * t⌉₊ (d + 1)
  have m (j) : MeasurableSet (f ⁻¹' {j}) := Measurable.nat_ceil (f := fun t : ℝ => a + w * t) (by fun_prop) (t := {i | Fin.clamp i (d + 1) = j}) trivial
  have e' (t) : y (a + w * t) = sorted (fun i => perm (g i) Y) d (f t) := by
    obtain l | l := le_total ⌈a + w * t⌉₊ (d + 1)
    exacts [by simp only [e, f, Fin.coe_clamp, min_eq_left l], by simp [e, f, min_eq_right l, sorted_eq_bot _ l, sorted_eq_bot]]
  have z (j) (n : ¬∃ t, f t = j) : u (f ⁻¹' {j}) = ⊥ := by rw [← rk_eq_zero, u.rk_eq (m j), show f ⁻¹' {j} = ∅ by grind]; simp
  refine ⟨g, T, u.partition f m, p, ct, o, fun _ => uk _, fun j => ?_, ?_, fun j n l => ?_⟩
  · obtain ⟨t, rfl⟩ | n := em (∃ t, f t = j)
    exacts [e' t ▸ int.off t _, by simp [z j n]]
  · refine (int.unique (u.hasIntegral_mix f m (X := fun j => if ∃ t, f t = j then sorted (fun i => perm (g i) Y) d j else ⊥) fun j => ?_) (by simp [e'])).trans
      (Finset.sup_congr rfl fun j _ => by dsimp only; split_ifs with n <;> simp [z j, n])
    split_ifs with n
    exacts [n.elim fun t q => q ▸ e' t ▸ int.off t, Class.bot _]
  · obtain rfl | w0 := w0.eq_or_lt
    · simp
    rw [u.partition_apply, u.rk_eq (m j), uni, ← le_div_iff₀ w0, measureReal_restrict_apply (m j)]
    refine (measureReal_mono (s₂ := Icc ((j - a - 1) / w) ((j - a) / w)) (fun t h => ?_) measure_Icc_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by simp) w0.le)]; ring)
    have : ⌈a + w * t⌉₊ = j := by have : min _ _ = j.1 := congrArg Fin.val h.1; omega
    rw [Nat.ceil_eq_iff n, Nat.cast_pred (by omega)] at this
    exact ⟨(div_le_iff₀ w0).2 (by linarith), (le_div_iff₀ w0).2 (by linarith)⟩

theorem mem_ind {P : Class Ω} (r : 0 ≤ ρ) (c : ∀ X : Ω.Sub Unit, k X → P X) (y : ∀ g, P (perm g Y)) : P G := by
  obtain ⟨g, -, Q, -, -, -, q, -, rfl, -⟩ := h.exists_mix r
  exact Partition.In.mix (fun j => c _ (q j)) fun _ => P.sorted fun _ _ => y _

theorem rk_ind_le (p : 0 < d) (r : 1 ≤ ρ) : rk G ≤ 11 / 12 := by
  obtain ⟨y, c, s⟩ := h
  obtain ⟨g, T, cp, -, o, e⟩ := c.exists_sorted
  have q : 0 < √d := by positivity
  have r' : √d ≤ ρ * √d := le_mul_of_one_le_left q.le r
  have int (a b) : IntervalIntegrable (fun t => rk (y t)) volume a b := Antitone.intervalIntegrable fun _ _ l => rk_mono (y.antitone l)
  have le {a b v} (l : a ≤ b) (h : rk (y a) ≤ v) : ∫ t in a..b, rk (y t) ≤ (b - a) * v :=
    (intervalIntegral.integral_mono_on l (int a b) intervalIntegrable_const fun t m => (rk_mono (y.antitone m.1)).trans h).trans (by simp)
  have tail : rk (y (d * rk Y + ρ * √d / 2)) ≤ 2 / 3 := by
    rw [e, cp.rk_sorted o]
    have sq := Real.sq_sqrt d.cast_nonneg
    refine (binTail_hoeffding (rk_nonneg _) (rk_le_one _) (ε := 1 / (2 * √d)) (by positivity) (le_trans ?_ (Nat.le_ceil _))).trans ?_
    · linarith [show 1 / (2 * √d) * d = √d / 2 by field_simp; linarith]
    · rw [show -2 * (1 / (2 * √d)) ^ 2 * d = -(1 / 2) by field_simp; linarith, Real.exp_neg, inv_le_comm₀ (by positivity) (by simp)]
      exact le_trans (by norm_num) (Real.add_one_le_exp _)
  have := s.rk_eq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := d * rk Y + ρ * √d / 2) (int ..) (int ..), Flag.mean_ind] at this
  have := this.trans_le (add_le_add (le (by linarith) (rk_le_one _)) (le (by linarith) tail))
  nlinarith

end IsGauss
end Maass
