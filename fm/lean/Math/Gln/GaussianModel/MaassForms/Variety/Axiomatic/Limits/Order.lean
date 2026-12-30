import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.NefClasses

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

open scoped NNReal

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X Y : ∀ n, Sys (Ω n)} {J : Type} {ξ ξ' η η' ρ : NefSum 𝓕}

namespace Scale
open NefSum Sequence

def NefSumLe (U : Scale J) (ξ' ξ : NefSum 𝓕) : Prop := ∀ t : ℝ≥0, 0 < t → Dominates (U.seq 𝓕).limit (U.bundle (t • ξ)) (U.bundle (t • ξ'))

namespace NefSumLe
variable {U : Scale J}

theorem refl (ξ : NefSum 𝓕) : U.NefSumLe ξ ξ := fun _ _ => .refl _
theorem trans (h : U.NefSumLe ξ η) (k : U.NefSumLe η ρ) : U.NefSumLe ξ ρ := fun t p => (k t p).trans (h t p)
theorem zero (ξ : NefSum 𝓕) : U.NefSumLe 0 ξ := fun t _ => U.dominates .one (fun _ => (NefSum.rational _ _).over) (fun _ => (NefSum.rational _ _).over) fun k => by
  simpa [power] using covers_mul .one (NefSum.rational (t • ξ) (U.u k)).over

theorem smul (h : U.NefSumLe ξ η) {c : ℝ≥0} (p : 0 < c) : U.NefSumLe (c • ξ) (c • η) := fun t q => by simpa only [mul_smul] using h _ (mul_pos q p)

theorem add (h : U.NefSumLe ξ η) (k : U.NefSumLe ξ' η') : U.NefSumLe (ξ + ξ') (η + η') := fun t p => by
  simpa only [smul_add] using (U.bundle_add _ _).1.trans (((h t p).mul (k t p) (U.rational_bundle _) (U.rational_bundle _)).trans (U.bundle_add _ _).2)

theorem of_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : U.NefSumLe (of (x.mul y)) (of x + of y) ∧ U.NefSumLe (of x + of y) (of (x.mul y)) := by
  have e (t : ℝ≥0) : U.bundle (t • of (x.mul y)) = U.bundle (t • of x) * U.bundle (t • of y) := by simp only [bundle_of, mul_pow]; rfl
  simp only [NefSumLe, smul_add, e]
  exact ⟨fun _ _ => (U.bundle_add _ _).1, fun _ _ => (U.bundle_add _ _).2⟩

theorem of_dominates (v : V3 (U.seq 𝓕).limit) (h : Dominates 𝓕 X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : U.NefSumLe (of y) (of x) := by
  intro t _ M m Λ l
  have F : Boxes 𝓕 := Classical.ofNonempty
  obtain ⟨N, n, c, c'⟩ := exists_tame v m
  have o {X} (x : 𝓕.Rational X) := (U.even_pow x t).over
  have r := n.rational.over
  rw [bundle_of, bundle_of]
  grw [(c.mul_left (o y)).hull_le ((o y).mul r) ((o y).mul m.over) l, ← (c'.mul_left (o x)).hull_le ((o x).mul m.over) ((o x).mul r) l]
  have o {X} (x : 𝓕.Rational X) : (U.seq 𝓕).limit.Over (glue fun k => X ^ ⌊U.u k * t⌋₊ * N k) := (o x).mul r
  have t₁ {X} (x : 𝓕.Rational X) := proposition_16_2_6 (S := U.seq 𝓕) (fun _ => F) v (o x) l
  have t₂ {X} (x : 𝓕.Rational X) (η) := tendsto_hull (over_cube (S := U.seq 𝓕) (fun _ => F) (o x) η) l
  rw [glue_mul, glue_mul]
  refine le_of_tendsto_of_tendsto (t₁ y) (t₁ x) (eventually_mem_nhdsWithin.mono fun η p => le_of_tendsto_of_tendsto (t₂ y η) (t₂ x η) (n.terms.mono fun k n => ?_))
  simp only [mul_assoc]
  exact div_le_div_of_nonneg_right (h.pow x y _ _ (n.mul (F.rational_cube (mul_pos (U.pos k) p).le)) _ ((U.seq 𝓕).mul_pow_card_nonneg_for_price k l)) (pow_pos (U.pos k) _).le

theorem of_small (h : ∀ ε : ℝ≥0, 0 < ε → U.NefSumLe ξ' (ξ + ε • ρ)) : U.NefSumLe ξ' ξ := by
  refine fun t p => .of_small (U.rational_bundle _).over fun δ d => ?_
  have : ∀ᶠ ε : ℝ≥0 in 𝓝 0, ∀ i, t * (ε * degs ρ i) ≤ δ := eventually_all.2 fun i => (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const d
  obtain ⟨ε, e, le⟩ := this.exists_gt
  refine ⟨_, U.rational_bundle (t • ε • ρ), ?_, (U.bundle_add _ _).2.trans (by simpa only [smul_add] using h ε e t p)⟩
  simpa [(U.even_bundle _).deg_eq, NNReal.smul_def] using le

theorem of_mul_add (h : ∀ m : ℕ, U.NefSumLe ((m : ℝ≥0) • ξ') ((m : ℝ≥0) • ξ + ρ)) : U.NefSumLe ξ' ξ := of_small (ρ := ρ) fun ε e => by
  obtain ⟨m, lt⟩ := exists_nat_gt ε⁻¹
  have p : (0 : ℝ≥0) < m := pos_of_gt lt
  obtain ⟨c, rfl⟩ := exists_add_of_le (inv_lt_of_inv_lt₀ e lt).le
  simpa [smul_smul, p.ne', add_smul, add_assoc] using ((h m).smul (inv_pos.2 p)).add (zero (c • ρ))

theorem cancel (h : U.NefSumLe (ξ' + ρ) (ξ + ρ)) : U.NefSumLe ξ' ξ := of_mul_add (ρ := ρ) fun m => by
  refine .trans (by simpa using (refl ((m : ℝ≥0) • ξ')).add (zero (U := U) ρ)) ?_
  induction m with
  | zero => simpa using refl ρ
  | succ m ih =>
    refine .trans (η := (m : ℝ≥0) • ξ + (ξ' + ρ)) ?_ ?_
    · convert ih.add (refl ξ') using 1 <;> module
    · convert (refl ((m : ℝ≥0) • ξ)).add h using 1; module

theorem of_le (h : Order.IsCoveredByLineBundle 𝓕 Y X) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : U.NefSumLe (of y) (of x) := by
  intro t p
  have o {X} (x : 𝓕.Rational X) := (U.even_pow x t).over
  rw [bundle_of, bundle_of]
  refine .of_errors (o x) fun ε e => ?_
  obtain ⟨Z, h⟩ := skolem.1 ((tendsto_nat_floor_atTop.comp (U.tendsto.atTop_mul_const (NNReal.coe_pos.2 p))).eventually (h (min ε (ε / t)) (by positivity)))
  obtain ⟨z, d⟩ := rational_limit (S := U.seq 𝓕) (a := fun _ => ε) (h.mono fun _ h => h.1) fun i δ d => h.mono fun k h => by
    have := U.pos k
    refine (h.2.1 i).trans ?_
    dsimp
    grw [Nat.floor_le (by positivity), min_le_right, ← d.le]
    exact le_of_eq (by field)
  refine ⟨_, z, d, fun M m Λ => hull_le_of_covers ?_ (((o x).mul z.over).mul m.over) ((o y).mul m.over)⟩
  refine (U.seq 𝓕).eventually_limit.2 ((h.and ((U.seq 𝓕).eventually_limit.1 m.over)).mono fun k h => (h.1.2.2.and h.2).mono fun n h => ?_)
  exact (h.1.mono (min_le_left ..)).mul_right h.2

theorem of_cls (h : toCl ξ' ≤ toCl ξ) : U.NefSumLe ξ' ξ := by
  obtain ⟨R, r, up⟩ := ξ.exists_up
  obtain ⟨R', r', up'⟩ := ξ'.exists_up
  refine of_mul_add (ρ := of (r.mul r')) fun m => ?_
  have x := ξ.rational m
  have y := (ξ'.rational m).mul r'
  have p := m.cast_nonneg (α := ℝ)
  refine .trans (fun t _ => ?_) ((of_le (Order.le_of_cls_le y (x.mul (r.mul r')) ?_) _ y).trans ((of_mul x (r.mul r')).1.trans (.add (fun t _ => ?_) (refl _))))
  · rw [bundle_of]
    exact U.dominates y (fun _ => y.over.pow _) (fun _ => (NefSum.rational _ _).over) fun k => by
      simpa only [power_smul, pow_succ, NNReal.coe_natCast] using (up' m p).2 (U.u k * t) _ (Nat.lt_succ_floor _).le
  · rw [← mul_assoc, cls_mul (x.mul r) r', cls_mul (ξ'.rational m) r']
    grw [ξ'.cls_power_le p, h, (up m p).1]
  · rw [bundle_of]
    exact U.dominates .one (fun _ => (NefSum.rational _ _).over) (fun _ => x.over.pow _) fun k => by
      simpa only [power_smul, mul_one, NNReal.coe_natCast] using ξ.power_pow p (Nat.floor_le (mul_nonneg (U.pos k).le t.coe_nonneg))

theorem of_deg (x : 𝓕.Rational X) (h : ∀ i, 𝓕.deg X i = 0) : U.NefSumLe (of x) 0 := of_cls (by simp [cls_eq_zero h])

theorem mixture {α : Type} [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {p : I → α → ℝ} {q : α → ℝ≥0} (x : 𝓕.Rational X) (y : ∀ j, 𝓕.Rational (Y j))
    (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (p n) (Y · n)) (t : Tendsto p 𝓕.𝒰 (𝓝 (q ·))) :
    U.NefSumLe (of x) (∑ j, q j • of (y j)) ∧ U.NefSumLe (∑ j, q j • of (y j)) (of x) := by
  constructor <;> exact of_cls (by simp [cls_mix y h t])

theorem pieces {C : ℕ → ∀ n, (Ω n).Sub Unit} {A : ∀ n, (Ω n).Sub Unit} {m : ℕ} {q : Fin m → ℝ≥0} (x : 𝓕.Rational fun n => sys (C 0 n) (A n))
    (y : ∀ j : {j // q j ≠ 0}, 𝓕.Rational fun n => sys (C j n) (A n ⊔ C (j + 1) n))
    (c : ∀ᶠ n in 𝓕.𝒰, ∀ j, 𝓕.const n (C j n) ∧ C (j + 1) n ≤ C j n)
    (t : ∀ j : Fin m, Tendsto (fun n => exc (C j n) (A n ⊔ C (j + 1) n) / exc (C 0 n) (A n)) 𝓕.𝒰 (𝓝 (q j))) (one : ∑ j, (q j : ℝ) = 1) :
    U.NefSumLe (∑ j : {j // q j ≠ 0}, q j • of (y j)) (of x) := by
  have := sum_cls_nonneg (𝓕 := 𝓕) (α := Option (Fin m)) (X := fun j => j.elim (fun n => sys (C 0 n) (A n)) fun j n => sys (C j n) (A n ⊔ C (j + 1) n))
    (p := fun j => j.elim 1 fun j n => -(exc (C j n) (A n ⊔ C (j + 1) n) / exc (C 0 n) (A n))) (q := fun j => j.elim 1 (-q ·)) (by simp [one])
    (Option.rec (fun _ => x) fun j h => y ⟨j, by simpa using h⟩) (Option.rec tendsto_const_nhds fun j => (t j).neg) ?_
    (c.mono fun n c => Option.rec (by simp [c]) (by simp [c]))
  · refine of_cls ?_
    rw [Fintype.sum_option, ← Fintype.sum_subtype_add_sum_subtype (q · ≠ 0), Finset.sum_eq_zero (ι := {j // ¬q j ≠ 0}) fun j _ => by simp [not_not.1 j.2]] at this
    simpa using this
  filter_upwards [c, x.over] with n c x M o Λ l
  have p := (Sys.over_sys.1 x).2.2
  have h := (Sys.sum_raw_sys_mul_le_sub (C := (C · n)) (j := m) (fun _ _ => (c _).1) l (fun _ _ => (c _).2) (A n) M).trans (sub_le_self _ (Sys.unnormalised_nonneg l))
  have h := div_le_div_of_nonneg_right h o.pos.le
  simp only [Finset.sum_div, ← Sys.excess_mul_hull_mul (c _).1 o l, Finset.sum_range] at h
  simpa [div_mul_eq_mul_div, ← Finset.sum_div, div_le_iff₀' p] using h

end NefSumLe
end Scale

end
end Maass.Varieties.Printed.Limits
