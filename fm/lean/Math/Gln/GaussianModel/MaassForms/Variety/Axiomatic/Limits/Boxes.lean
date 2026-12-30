import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X Y Z : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {t u : ℝ}

variable (𝓕) in
structure Boxes where
  sys : (ι → ℝ) → ∀ n, Sys (Ω n)
  «over» (a : _) : 𝓕.Over (sys a)
  even {a : _} : 0 ≤ a → 𝓕.Even (sys a) a
  add {a b : _} : 0 ≤ a → 0 ≤ b → ∀ᶠ n in 𝓕.𝒰, sys a n * sys b n = sys (a + b) n

theorem covers_of_eq (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Covers X Y := covers_of_zero (h.mono fun _ h => h ▸ .refl _ _)

namespace Boxes
variable (F : Boxes 𝓕)

open Classical in
theorem box (p : 0 ≤ a) : 𝓕.Box (F.sys a) a := by
  have q (i) : (0 : ι → ℝ) ≤ Pi.single i (a i) := Pi.single_nonneg.2 (p i)
  rw [← Finset.univ_sum_single a]
  refine (Finset.sum_induction_nonempty _ (fun a => 0 ≤ a ∧ 𝓕.Box (F.sys a) a) (fun a b x y => ?_) Finset.univ_nonempty fun i _ => ?_).2
  exacts [⟨add_nonneg x.1 y.1, (x.2.mul y.2).congr (F.add x.1 y.1)⟩, ⟨q i, (F.even (q i)).box (i := i) fun j n => by simp [n]⟩]

theorem covers (p : 0 ≤ a) (l : a ≤ b) : 𝓕.Covers (F.sys b) (F.sys a) :=
  .trans (covers_of_eq ((F.add p (sub_nonneg.2 l)).mono fun n h => by simp [h])) (covers_mul (F.over a) (F.over (b - a)))

abbrev cube (t : ℝ) := F.sys fun _ => t

theorem box_cube (p : 0 ≤ t) : 𝓕.Box (F.cube t) fun _ => t := F.box fun _ => p
theorem rational_cube (p : 0 ≤ t) : 𝓕.Rational (F.cube t) := (F.box_cube p).even.rational
theorem deg_cube (p : 0 ≤ t) (i) : 𝓕.deg (F.cube t) i = t := congrFun (F.box_cube p).even.deg_eq i
theorem cube_add (p : 0 ≤ t) (q : 0 ≤ u) : ∀ᶠ n in 𝓕.𝒰, F.cube t n * F.cube u n = F.cube (t + u) n := F.add (fun _ => p) fun _ => q

theorem cube_pow (p : 0 ≤ t) {m : ℕ} (l : 1 ≤ m) : ∀ᶠ n in 𝓕.𝒰, F.cube t n ^ m = F.cube (m * t) n := by
  induction m, l using Nat.le_induction with
  | base => simp
  | succ m _ h => filter_upwards [h, F.cube_add (mul_nonneg m.cast_nonneg p) p] with n h e; simp [pow_succ, h, e, add_mul]

theorem exists_covers (p : 0 ≤ a) : ∃ m : ℕ, 𝓕.Covers (F.cube 1 ^ m) (F.sys a) := by
  obtain ⟨m, l, h⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a i))).exists
  exact ⟨m, (covers_of_eq (F.cube_pow zero_le_one l)).trans (F.covers p fun i => by simp [h])⟩

end Boxes

theorem exists_round : ∃ (M : ℕ → ℕ) (e : ℝ → ℕ → ℕ), (∀ m > 0, 0 < M m) ∧ (∀ a, 0 ≤ a → Tendsto (fun m => (e a m / M m : ℝ)) atTop (𝓝 a)) ∧
    ∀ a b, 0 ≤ a → 0 ≤ b → ∀ᶠ m in atTop, e a m + e b m = e (a + b) m := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let φ (m : ℕ) : ℝ →ₗ[ℚ] ℝ := B.constr ℚ fun b => ⌊B b * m⌋ * m.factorial
  have h (a : ℝ) : Tendsto (fun m => φ m a / (m * m.factorial)) atTop (𝓝 a) ∧ ∀ q : ℚ, ∀ᶠ m in atTop, ∃ z : ℤ, q * φ m a = z := by
    induction B.mem_span a using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, rfl⟩ := h
      simp only [φ, B.constr_basis]
      refine ⟨Tendsto.squeeze' (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (B b)) tendsto_const_nhds ?_ ?_, fun q => ?_⟩
      iterate 2
        filter_upwards [eventually_gt_atTop 0] with m p
        have := Int.floor_le (B b * m); have := Int.lt_floor_add_one (B b * m)
        generalize ⌊B b * m⌋ = z at *
        field_simp; linarith
      filter_upwards [eventually_ge_atTop q.den] with m l
      obtain ⟨r, e⟩ := Nat.dvd_factorial q.pos l
      exact ⟨q.num * ⌊B b * m⌋ * r, by rw [e, Rat.cast_def]; push_cast; field⟩
    | zero => exact ⟨by simp, fun _ => .of_forall fun _ => ⟨0, by simp⟩⟩
    | add x y _ _ h k =>
      refine ⟨by simpa [add_div] using h.1.add k.1, fun q => ?_⟩
      filter_upwards [h.2 q, k.2 q] with m ⟨z, h⟩ ⟨w, k⟩ using ⟨z + w, by simp [mul_add, h, k]⟩
    | smul r x _ h =>
      simp only [map_smul]
      exact ⟨by simpa [Rat.smul_def, mul_div_assoc] using h.1.const_mul (r : ℝ), fun q => by simpa only [Rat.smul_def, Rat.cast_mul, mul_assoc] using h.2 (q * r)⟩
  have e (a : ℝ) (p : 0 ≤ a) : ∀ᶠ m in atTop, ⌊φ m a⌋₊ = φ m a := by
    obtain rfl | p := p.eq_or_lt
    · simp
    filter_upwards [(h a).1.eventually_const_lt p, (h a).2 1] with m l ⟨z, e⟩
    rw [natCast_floor_eq_intCast_floor (pos_of_mul_pos_left l (by positivity)).le]
    simp_all
  refine ⟨fun m => m * m.factorial, fun a m => ⌊φ m a⌋₊, fun _ _ => by positivity, fun a p => (h a).1.congr' ((e a p).mono fun m e => by simp [e]), fun a b p q => ?_⟩
  filter_upwards [e a p, e b q, e _ (add_nonneg p q)] with m x y z
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, x, y, z, map_add]

instance : Nonempty (Boxes 𝓕) := by
  classical
  obtain ⟨M, e, pos, t, add⟩ := exists_round
  choose W w using fun (m : ℕ) (i : ι) => 𝓕.exists_box (a := Pi.single i (M m : ℝ)⁻¹) fun j => by
    rw [Pi.single_apply]; positivity
  have b (m i) (r : ℕ) := ((w m i).even.pow r).even
  obtain ⟨k, tk, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun m => eventually_all.2 fun i => Eventually.and (w m i).even.over
    ((Set.finite_Iic (m * M m)).eventually_all.2 fun r _ => eventually_all.2 fun j => b m i r j (1 / (m + 1)) (by positivity))))).exists
  have o (i) (r : I → ℕ) : 𝓕.Over fun n => W (k n) i n ^ r n := h.mono fun n h => (h i).1.pow _
  refine ⟨fun a => ∏ i, fun n => W (k n) i n ^ e (a i) (k n), fun a => .prod fun i _ => o i _, fun {a} p => ?_, fun {a b} p q => ?_⟩
  · conv => arg 3; rw [← Finset.univ_sum_single a]
    refine .prod fun i _ => (o i _).even_of_tendsto (d := fun n => e (a i) (k n) • Pi.single i (M (k n) : ℝ)⁻¹) (fun j => ?_) fun j ε e0 => ?_
    · obtain rfl | n := eq_or_ne j i
      · simpa [Function.comp_def, div_eq_mul_inv] using (t _ (p j)).comp tk
      · simp [n]
    filter_upwards [h, (Stable.tendsto_inv tk).eventually_le_const e0, tk.eventually_gt_atTop 0, tk.eventually ((t _ (p i)).eventually_le_const (lt_add_one _)),
      tk.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (a i + 1))] with n h l k0 x y
    exact ((h i).2 _ (Set.mem_Iic.2 (mod_cast (div_le_iff₀ (Nat.cast_pos.2 (pos _ k0))).1 (x.trans y))) j).mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l
  · filter_upwards [tk.eventually (eventually_all.2 fun i => add _ _ (p i) (q i))] with n h
    simp [← Finset.prod_mul_distrib, ← pow_add, h]

end
end Maass.Varieties.Printed.Limits
