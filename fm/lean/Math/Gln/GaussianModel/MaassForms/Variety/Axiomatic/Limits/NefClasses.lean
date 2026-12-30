import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.LimitVariety

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

open scoped NNReal

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X Y X' Y' Z : ∀ n, Sys (Ω n)} {ε Λ t t' : ℝ} {J : Type}

variable (𝓕) in
def Dominates (X Y : ∀ n, Sys (Ω n)) : Prop := ∀ M, 𝓕.Rational M → ∀ Λ, 0 ≤ Λ → 𝓕.hull (Y * M) Λ ≤ 𝓕.hull (X * M) Λ

namespace Dominates

theorem refl (X) : Dominates 𝓕 X X := fun _ _ _ _ => le_rfl
theorem trans (h : Dominates 𝓕 X Y) (k : Dominates 𝓕 Y Z) : Dominates 𝓕 X Z := fun M m Λ l => (k M m Λ l).trans (h M m Λ l)
theorem hull_le (h : Dominates 𝓕 X Y) (l : 0 ≤ Λ) : 𝓕.hull Y Λ ≤ 𝓕.hull X Λ := by simpa using h 1 .one Λ l
theorem mul_right (h : Dominates 𝓕 X Y) (z : 𝓕.Rational Z) : Dominates 𝓕 (X * Z) (Y * Z) := fun M m => by simpa only [mul_assoc] using h _ (z.mul m)

theorem mul (h : Dominates 𝓕 X Y) (k : Dominates 𝓕 X' Y') (x : 𝓕.Rational X') (y : 𝓕.Rational Y) : Dominates 𝓕 (X * X') (Y * Y') :=
  (h.mul_right x).trans (by simpa only [mul_comm Y] using k.mul_right y)

theorem pow (h : Dominates 𝓕 X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : ∀ m : ℕ, Dominates 𝓕 (X ^ m) (Y ^ m)
  | 0 => by simpa using refl 1
  | m + 1 => by simpa only [pow_succ] using (h.pow x y m).mul h x (y.pow m)

theorem of_covers (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : Dominates 𝓕 X Y := fun _ m _ => (h.mul_right m.over).hull_le (x.mul m.over) (y.mul m.over)

theorem of_errors (x : 𝓕.Over X) (h : ∀ ε > 0, ∃ Z, 𝓕.Rational Z ∧ (∀ i, 𝓕.deg Z i ≤ ε) ∧
    ∀ M, 𝓕.Rational M → ∀ Λ, 0 ≤ Λ → 𝓕.hull (Y * M) Λ ≤ 𝓕.hull (X * Z * M) Λ + ε * Λ) : Dominates 𝓕 X Y := by
  refine fun M m Λ l => Degree.le_of_small (fun ε => 𝓕.hull (X * M) Λ + ε + ε * Λ) fun ε e => ?_
  obtain ⟨δ, d, le⟩ := hull_mul_le (x.mul m.over) l e
  obtain ⟨Z, z, small, h⟩ := h _ (lt_min d e)
  grw [h M m Λ l, mul_right_comm, le Z z fun i => (small i).trans (min_le_left ..), min_le_right]

theorem of_small (x : 𝓕.Over X) (h : ∀ ε > 0, ∃ Z, 𝓕.Rational Z ∧ (∀ i, 𝓕.deg Z i ≤ ε) ∧ Dominates 𝓕 (X * Z) Y) : Dominates 𝓕 X Y :=
  of_errors x fun ε e => (h ε e).imp fun _ h => ⟨h.1, h.2.1, fun M m Λ l => le_add_of_le_of_nonneg (h.2.2 M m Λ l) (mul_nonneg e.le l)⟩

theorem hullOver_le [DecidableEq ι] (h : Dominates 𝓕 X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (s) (l : 0 ≤ Λ) : 𝓕.hullOver s Y Λ ≤ 𝓕.hullOver s X Λ := by
  obtain ⟨s, rfl⟩ := compl_surjective s
  induction s using Finset.induction generalizing X Y Λ with
  | empty => simpa only [Finset.compl_empty, hullOver_univ x l, hullOver_univ y l] using h.hull_le l
  | insert i s n ih =>
    refine le_of_forall_pos_le_add fun ε e => ?_
    rw [← Finset.mem_compl] at n
    obtain ⟨D, d, le⟩ := ((eventually_gt_atTop 0).and (eventually_hullOver_le n x l e)).exists
    obtain ⟨V, v⟩ := 𝓕.exists_axis i d.le
    rw [Finset.compl_insert]
    exact le_of_mul_le_mul_left ((mul_hullOver_erase_le n y v l).trans
      ((ih (h.mul_right v.even.rational) (x.mul v.even.over) (y.mul v.even.over) (by positivity)).trans (le V v))) d

end Dominates

open Classical in
theorem hull_le_of_covers (h : ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (X n) (Y n)) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) :
    𝓕.hull Y Λ ≤ 𝓕.hull X Λ + ε * Λ := by
  rw [← hullOver_univ x l, ← hullOver_univ y l]
  have t {X} (x : 𝓕.Over X) := tendsto_curry_hullOver .univ x (.of_forall fun _ => l) tendsto_const_nhds
  refine le_of_tendsto_of_tendsto (t y) ((t x).add_const _) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [h, T.over] with n h o
  have p := T.unit_pos .univ n
  grw [(h.mul_left o).hull_le (mul_nonneg l p.le)]
  exact le_of_eq (by field)

variable (𝓕) in
abbrev NefSum := {X // 𝓕.Rational X} →₀ ℝ≥0

theorem rational_prod (s : Finset {X // 𝓕.Rational X}) (e : _ → ℕ) : 𝓕.Rational (∏ X ∈ s, X.1 ^ e X) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) .one fun X _ => X.2.pow _

theorem cls_prod (s : Finset {X // 𝓕.Rational X}) (e : _ → ℕ) : 𝓕.cls (∏ X ∈ s, X.1 ^ e X) = ∑ X ∈ s, (e X : ℝ) • 𝓕.cls X.1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons X s _ h => simp [cls_mul (X.2.pow _) (rational_prod s e), cls_pow X.2, h]

theorem covers_prod {s : Finset {X // 𝓕.Rational X}} {e e' : _ → ℕ} (h : ∀ X, e' X ≤ e X) : 𝓕.Covers (∏ X ∈ s, X.1 ^ e X) (∏ X ∈ s, X.1 ^ e' X) := by
  simpa [← Finset.prod_mul_distrib, ← pow_add, h] using covers_mul (rational_prod s e').over (rational_prod s fun X => e X - e' X).over

namespace NefSum
variable (ξ ξ' : NefSum 𝓕)

abbrev of (x : 𝓕.Rational X) : NefSum 𝓕 := .single ⟨X, x⟩ 1

def power (t : ℝ) : ∀ n, Sys (Ω n) := ∏ X ∈ ξ.support, X.1 ^ ⌊t * ξ X⌋₊

def degs : NefSum 𝓕 →ₗ[ℝ≥0] ι → ℝ := Finsupp.linearCombination _ fun X => 𝓕.deg X.1

def toCl : NefSum 𝓕 →ₗ[ℝ≥0] 𝓕.Cl := Finsupp.linearCombination _ fun X => 𝓕.cls X.1

theorem toCl_eq : toCl ξ = ∑ X ∈ ξ.support, (ξ X : ℝ) • 𝓕.cls X.1 := rfl
@[simp] theorem toCl_single (X : {X // 𝓕.Rational X}) (c) : toCl (.single X c) = (c : ℝ) • 𝓕.cls X.1 := Finsupp.linearCombination_single ..
theorem nef : Nef (toCl ξ) := Nef.sum fun X _ => .smul (ξ X).2 (.cls _)
theorem rational (t) : 𝓕.Rational (ξ.power t) := rational_prod ..

theorem power_eq {s} (h : ξ.support ⊆ s) (t) : ξ.power t = ∏ X ∈ s, X.1 ^ ⌊t * ξ X⌋₊ := Finset.prod_subset h (by simp +contextual)

@[simp] theorem power_single (X : {X // 𝓕.Rational X}) (c t) : power (.single X c) t = X.1 ^ ⌊t * c⌋₊ := by simp [power_eq _ Finsupp.support_single_subset]
theorem power_smul (c : ℝ≥0) (t) : power (c • ξ) t = ξ.power (t * c) := by rw [power_eq _ Finsupp.support_smul]; simp [power, mul_assoc]
theorem power_mono (l : t ≤ t') : 𝓕.Covers (ξ.power t') (ξ.power t) := covers_prod fun _ => by gcongr

open Classical in
theorem power_add : ∃ R, 𝓕.Rational R ∧ ∀ t, 0 ≤ t →
    𝓕.Covers (power (ξ + ξ') t) (ξ.power t * ξ'.power t) ∧ 𝓕.Covers (ξ.power t * ξ'.power t * R) (power (ξ + ξ') t) := by
  refine ⟨_, rational_prod (ξ.support ∪ ξ'.support) fun _ => 1, fun t p => ?_⟩
  rw [power_eq _ Finsupp.support_add, ξ.power_eq (Finset.subset_union_left (s₂ := ξ'.support)), ξ'.power_eq (Finset.subset_union_right (s₁ := ξ.support))]
  simp only [← Finset.prod_mul_distrib, ← pow_add, Finsupp.add_apply, NNReal.coe_add, mul_add]
  refine ⟨covers_prod fun X => Nat.le_floor ?_, covers_prod fun X => Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).2 ?_)⟩ <;> push_cast
  · gcongr <;> exact Nat.floor_le (by positivity)
  · linarith [Nat.lt_floor_add_one (t * ξ X), Nat.lt_floor_add_one (t * ξ' X)]

theorem cls_power_le (p : 0 ≤ t) : 𝓕.cls (ξ.power t) ≤ t • toCl ξ := by
  rw [power, cls_prod, toCl_eq, Finset.smul_sum]
  exact Finset.sum_le_sum fun X _ => (smul_le_smul_of_nonneg_right (Nat.floor_le (by positivity)) (Nef.cls _).nonneg).trans_eq (mul_smul ..)

theorem power_pow (p : 0 ≤ t) {m : ℕ} (l : m ≤ t') : 𝓕.Covers (ξ.power (t' * t)) (ξ.power t ^ m) := by
  simp only [power, ← Finset.prod_pow, ← pow_mul]
  exact covers_prod fun X => Nat.le_floor (by grw [Nat.cast_mul, Nat.floor_le (by positivity), l]; exact le_of_eq (by ring))

theorem exists_up : ∃ R, 𝓕.Rational R ∧ ∀ t, 0 ≤ t → t • toCl ξ ≤ 𝓕.cls (ξ.power t * R) ∧
    ∀ (t' : ℝ) (m : ℕ), t' ≤ m → 𝓕.Covers ((ξ.power t * R) ^ m) (ξ.power (t' * t)) := by
  refine ⟨_, rational_prod ξ.support fun _ => 1, fun t p => ?_⟩
  simp only [power, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow, ← pow_mul, cls_prod, toCl_eq, Finset.smul_sum, ← mul_smul]
  refine ⟨Finset.sum_le_sum fun X _ => smul_le_smul_of_nonneg_right (Nat.lt_succ_floor _).le (Nef.cls _).nonneg, fun t' m l => covers_prod fun X => Nat.floor_le_of_le ?_⟩
  push_cast
  grw [l, ← (Nat.lt_floor_add_one _).le]
  exact le_of_eq (by ring)

end NefSum

structure Scale (J : Type) where
  𝒱 : Ultrafilter J
  u : J → ℝ
  pos (k) : 0 < u k
  tendsto : Tendsto u 𝒱 atTop

def standard (𝒱 : Ultrafilter ℕ) (h : (𝒱 : Filter ℕ) ≤ atTop) : Scale ℕ :=
  ⟨𝒱, fun k => k + 1, Nat.cast_add_one_pos, tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left h)⟩

namespace Scale
open NefSum Sequence
variable (U : Scale J) (ξ ξ' : NefSum 𝓕)

abbrev seq (𝓕 : Varieties Ω ι) := refinement 𝓕 U.𝒱 U.u U.pos

def bundle : ∀ p : Σ _ : J, I, Sys (Ω p.2) := glue (Ω := fun _ => Ω) fun k => ξ.power (U.u k)

theorem even_pow (x : 𝓕.Rational X) (c : ℝ≥0) : (U.seq 𝓕).limit.Even (glue fun k => X ^ ⌊U.u k * c⌋₊) (c • 𝓕.deg X) := by
  refine Over.even_of_tendsto (d := fun p i => ⌊c * U.u p.1⌋₊ / U.u p.1 * 𝓕.deg X i) (over_limit.2 (.of_forall fun _ => x.over.pow _))
    (fun i => ((tendsto_nat_floor_mul_div_atTop c.2).comp (U.tendsto.comp (U.seq 𝓕).tendsto_fst)).mul_const _) fun i ε e => (U.seq 𝓕).eventually_limit.2 ?_
  have t := tendsto_nat_floor_atTop.comp U.tendsto
  filter_upwards [t.eventually (x.eventually_even i (C := 2 * c + 1) (by positivity) e), t.eventually_ge_atTop 1] with k h l
  have p := U.pos k
  have l : (1 : ℝ) ≤ ⌊U.u k⌋₊ := mod_cast l
  filter_upwards [h] with n h
  have q := 𝓕.unit_pos n
  have h := (h ⌊U.u k * c⌋₊ ((Nat.floor_le (by positivity)).trans (by dsimp; nlinarith [Nat.lt_floor_add_one (U.u k), c.coe_nonneg]))).mono
    (t' := ε * (U.u k * 𝓕.unit n)) (by dsimp; grw [Nat.floor_le p.le, mul_comm (U.u k)]) le_rfl
  rwa [show ⌊c * U.u k⌋₊ / U.u k * 𝓕.deg X i * (U.seq 𝓕).limit.unit ⟨k, n⟩ = ⌊U.u k * c⌋₊ * (𝓕.deg X i * 𝓕.unit n) by rw [limit_unit, mul_comm (c : ℝ)]; dsimp; field]

theorem even_bundle : (U.seq 𝓕).limit.Even (U.bundle ξ) (degs ξ) :=
  (Even.prod (s := ξ.support) fun X _ => U.even_pow X.2 (ξ X)).congr (.of_forall fun _ => by simp [bundle, power, glue])

theorem rational_bundle : (U.seq 𝓕).limit.Rational (U.bundle ξ) := (U.even_bundle ξ).rational

theorem dominates {X Y : J → ∀ n, Sys (Ω n)} (z : 𝓕.Rational Z) (x : ∀ k, 𝓕.Over (X k)) (y : ∀ k, 𝓕.Over (Y k)) (h : ∀ k, 𝓕.Covers (X k * Z) (Y k)) :
    Dominates (U.seq 𝓕).limit (glue X) (glue Y) := by
  have x := (over_limit (S := U.seq 𝓕)).2 (.of_forall x)
  obtain ⟨r, d⟩ := rational_limit (S := U.seq 𝓕) (X := fun _ => Z) (a := 0) (.of_forall fun _ => z) fun i ε e => by
    simpa using (U.tendsto.const_mul_atTop e).eventually_ge_atTop (𝓕.deg Z i)
  have c := covers_limit (S := U.seq 𝓕) (X := fun k => X k * Z) (Y := Y) (.of_forall h)
  exact .of_small x fun ε e => ⟨_, r, fun i => (d i).trans e.le, .of_covers c (x.mul r.over) ((over_limit (S := U.seq 𝓕)).2 (.of_forall y))⟩

theorem bundle_add : Dominates (U.seq 𝓕).limit (U.bundle (ξ + ξ')) (U.bundle ξ * U.bundle ξ') ∧
    Dominates (U.seq 𝓕).limit (U.bundle ξ * U.bundle ξ') (U.bundle (ξ + ξ')) := by
  obtain ⟨R, r, h⟩ := ξ.power_add ξ'
  have x k := ((ξ.rational (U.u k)).mul (ξ'.rational (U.u k))).over
  have y k := (NefSum.rational (ξ + ξ') (U.u k)).over
  have a := U.dominates .one y x fun k => by simpa using (h _ (U.pos k).le).1
  have b := U.dominates r x y fun k => (h _ (U.pos k).le).2
  exact ⟨a, b⟩

theorem bundle_of (x : 𝓕.Rational X) (c : ℝ≥0) : U.bundle (c • of x) = glue (Ω := fun _ => Ω) fun k => X ^ ⌊U.u k * c⌋₊ := by simp [bundle]

end Scale

end
end Maass.Varieties.Printed.Limits
