import Gln.GaussianModel.Foundations.Laurent.TwoVariables.DoubleSeries
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.PartialHomomorphisms

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology

variable {R F F' F'' : Type} [OpField R] [OpField F] [OpField F'] [OpField F'']

theorem _root_.GaussianFoundations.Laurent.PartialHom.contracts_of_rk (φ : PartialHom R (Ser F)) (K : ℝ) (h : ∀ n, ∀ X ∈ φ.dom n, Ser.rk n (φ X) ≤ (K * n) ^ 4 * ‖X‖) : φ.Contracts := by
  refine fun n X m => le_of_tendsto ((tendsto_rk_atTop _).comp tendsto_natCast_atTop_atTop) (eventually_atTop.2 ⟨n, fun N l => not_lt.1 fun q => ?_⟩)
  change ‖X‖ < Ser.rk N (φ X) at q
  replace m := φ.mono m l
  have p := (norm_nonneg _).trans_lt q
  have power (k) (l : 1 ≤ k) : ∃ Y ∈ φ.dom (k * N), ‖Y‖ = ‖X‖ ^ k ∧ Ser.rk N (φ X) ^ k ≤ Ser.rk (k * N : ℕ) (φ Y) := by
    induction k, l using Nat.le_induction with
    | base => exact ⟨X, by simpa⟩
    | succ k _ q =>
      obtain ⟨Y, d, e, l⟩ := q
      obtain ⟨g, a⟩ := exists_apart_copy X Y
      refine ⟨Y * g • X, Nat.succ_mul .. ▸ φ.mul_mem d (φ.copy_mem g m), by simp [a.symm.rank_mul, e, pow_succ], ?_⟩
      grw [pow_succ, l, Nat.succ_mul, Nat.cast_add, φ.map_mul d (φ.copy_mem g m), ← rk_mul_rk_le (φ.apart d (φ.apart (φ.copy_mem g m) a).symm), φ.map_smul g m, rk_copy]
  obtain ⟨k, s, l⟩ := ((((tendsto_pow_const_mul_const_pow_of_lt_one 4 (by positivity) ((div_lt_one p).2 q)).const_mul ((K * N) ^ 4)).eventually_lt_const
    (u := 1) (by simp)).and (eventually_ge_atTop 1)).exists
  obtain ⟨Y, d, e, l⟩ := power k l
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at s
  exact s.not_ge ((l.trans (h _ _ d)).trans_eq (by push_cast [e]; ring))

variable {φ : F →ₒ F'} {s u : Scalar (Ser F')} {X Y : Ser (Ser F)} {Z : Ser F} {x : F} {a b a' b' c : ℝ} {i j m : ℤ} {n : ℕ}

namespace Eval

def place (s : Scalar (Ser F')) : Scalar (Ser F') := if 0 < ord s then s else 0
def depth (s : Scalar (Ser F')) : ℕ := max 1 (ord s).toNat
def pole (s : Scalar (Ser F')) (n : ℕ) : ℝ := if 0 < ord s then -n else 0

@[simp] theorem place_eq (p : 0 < ord s) : place s = s := by simp [place, p]
@[simp] theorem place_zero : place (0 : Scalar (Ser F')) = 0 := by simp [place]
@[simp] theorem depth_eq (p : 0 < ord s) : (depth s : ℝ) = ord s := by exact_mod_cast show (depth s : ℤ) = ord s by unfold depth; omega
theorem one_le_depth (s : Scalar (Ser F')) : (1 : ℝ) ≤ depth s := by simp [depth]
theorem depth_pos (s : Scalar (Ser F')) : (0 : ℝ) < depth s := by simp [depth]
theorem le_pole : -n ≤ pole s n := by unfold pole; split_ifs <;> simp
theorem pole_cases (s : Scalar (Ser F')) (n) : 0 < ord s ∨ 0 ≤ pole s n := by grind [pole]

theorem place_add (h : 0 < ord s ∨ 0 ≤ a) (k : 0 < ord s ∨ 0 ≤ b) (l : a ≤ i) (m : b ≤ j) : place s ^ (i + j) = place s ^ i * place s ^ j := by
  by_cases p : 0 < ord s
  · simp [p, zpow_add₀ (ne_zero_of_ord p)]
  have : 0 ≤ i := mod_cast (h.resolve_left p).trans l
  have : 0 ≤ j := mod_cast (k.resolve_left p).trans m
  exact zpow_add' (.inr (by omega))

variable (φ s u) in
def term (X : Ser (Ser F)) (p : ℤ × ℤ) : Ser F' := (place s ^ p.1 * place u ^ p.2) • C (φ (coeff p.1 (coeff p.2 X)))

theorem term_val (p) : term φ s u X p ∈ Val (depth s * p.1 + depth u * p.2) := by
  have (s : Scalar (Ser F')) (i : ℤ) {a} {Z : Ser F'} (h : Z ∈ Val a) : place s ^ i • Z ∈ Val (depth s * i + a) := by
    by_cases p : 0 < ord s
    · simpa [p, mul_comm] using Val.smul (s := s ^ i) h
    · by_cases z : i = 0 <;> simp [place, p, z, h, zero_zpow]
  simpa [term, mul_smul] using this s p.1 (this u p.2 Val.C)

theorem term_mem (h : X ∈ Val₂ a b) {p : ℤ × ℤ} (l : a ≤ p.1 → b ≤ p.2 → c ≤ depth s * p.1 + depth u * p.2) : term φ s u X p ∈ Val c := by
  by_cases q : p.1 < a ∨ p.2 < b
  · simp [term, Val₂.coeff_eq_zero h q]
  · exact Val.mono (term_val p) (by grind)

theorem term_small (h : X ∈ Val₂ m m) (l : c ≤ (depth s + depth u) * m + n) (p) (o : p ∉ Finset.Ico m (m + n) ×ˢ Finset.Ico m (m + n)) :
    term φ s u X p ∈ Val c := term_mem h fun a b => by
  have : (m + n : ℝ) ≤ p.1 ∨ (m + n : ℝ) ≤ p.2 := by norm_cast at a b ⊢; grind
  obtain k | k := this <;> nlinarith [one_le_depth s, one_le_depth u]

theorem converges (h : X ∈ plane F) : Converges (term φ s u X) := .of_finset (fun p => Val.series (term_val p)) fun c =>
  let ⟨m, v⟩ := exists_val₂ h; let ⟨n, l⟩ := exists_nat_ge (c - (depth s + depth u) * m); ⟨_, term_small (n := n) v (by linarith)⟩

variable (φ s u) in
theorem exists_sum : ∃ f : Ser (Ser F) →+ Ser F', ∀ X ∈ plane F, f X = adicSum (term φ s u X) :=
  exists_additive_plane _ fun X h Y k => by rw [← adicSum_add (converges h) (converges k)]; congr 1; ext1; simp [term]

variable (φ s u) in
def sum : Ser (Ser F) →+ Ser F' := (exists_sum φ s u).choose

theorem sum_eq (h : X ∈ plane F) : sum φ s u X = adicSum (term φ s u X) := (exists_sum φ s u).choose_spec X h

theorem sum_mem (h : X ∈ Val₂ a b) : sum φ s u X ∈ Val (depth s * a + depth u * b) := by
  rw [sum_eq (Val₂.plane h)]; exact Val.adicSum fun _ => term_mem h fun _ _ => by gcongr

@[simp] theorem sum_monomial : sum φ s u (monomial₂ i j x) = (place s ^ i * place u ^ j) • C (φ x) := by
  rw [sum_eq monomial₂_mem_plane, adicSum_eq_single (i, j) (Val.series (term_val _)) fun p z => by simp [term, mt Prod.ext_iff.2 z]]; simp [term]

theorem adic_sum {P Q} (h : P ∈ plane F) (k : Q ∈ plane F) {A B} (p : A ∈ series F') (q : B ∈ series F') : Adic₂ fun X => A * sum φ s u (P * X * Q) * B := by
  obtain ⟨⟨m, h⟩, ⟨n, k⟩, ⟨i, p⟩, j, q⟩ := And.intro (exists_val₂ h) (And.intro (exists_val₂ k) (And.intro (exists_val p) (exists_val q)))
  refine .of_linear (i + j + (depth s + depth u) * (m + n)) (depth_pos s) (depth_pos u) fun a b X v => ?_
  exact Val.mul_le (Val.mul p (sum_mem (Val₂.mul (Val₂.mul h v) k))) q

theorem sum_mul {k} (h : X ∈ Val₂ (pole s k) (pole u k)) (v : Y ∈ Val₂ (pole s n) (pole u n)) : sum φ s u (X * Y) = sum φ s u X * sum φ s u Y := by
  have A := @adic_sum _ _ _ _ φ s u
  refine Adic₂.eq_of_val (f := fun X => sum φ s u (X * Y)) (f' := fun X => sum φ s u X * sum φ s u Y)
    (by simpa using A (one_mem _) (Val₂.plane v) (one_mem _) (one_mem _)) (by simpa using A (one_mem _) (one_mem _) (one_mem _) (Val.series (sum_mem v))) h
    fun i j x a b => ?_
  refine Adic₂.eq_of_val (f := fun Y => sum φ s u (monomial₂ i j x * Y)) (f' := fun Y => sum φ s u (monomial₂ i j x) * sum φ s u Y)
    (by simpa using A monomial₂_mem_plane (one_mem _) (one_mem _) (one_mem _))
    (by simpa only [mul_one, one_mul] using A (one_mem _) (one_mem _) (Val.series (sum_mem Val₂.monomial₂)) (one_mem _)) v fun i' j' y a' b' => ?_
  simp only [monomial₂_mul, sum_monomial, map_mul, smul_mul_smul, place_add (pole_cases s k) (pole_cases s n) a a', place_add (pole_cases u k) (pole_cases u n) b b']
  rw [mul_mul_mul_comm]

theorem rk_sum (h : X ∈ Val₂ m m) (l : c ≤ (depth s + depth u) * m + n) :
    rk c (sum φ s u X) ≤ ∑ p ∈ Finset.Ico m (m + n) ×ˢ Finset.Ico m (m + n), ‖coeff p.1 (coeff p.2 X)‖ := by
  rw [sum_eq (Val₂.plane h)]
  refine (rk_le_of_sub ((converges (Val₂.plane h)).sub_sum _ (term_small h l))).trans (norm_sum_le_of_le _ fun p _ => ?_)
  grw [term, Algebra.smul_def, rank_mul_le_right]; simp

theorem rk_sum_le (h : X ∈ Val₂ (pole s n) (pole u n)) : rk n (sum φ s u X) ≤ ((depth s + depth u + 1) * n) ^ 4 * ‖X‖ := by
  have v : X ∈ Val₂ (-n : ℤ) (-n : ℤ) := by simpa using Val₂.mono h le_pole le_pole
  obtain ⟨k, e⟩ : ∃ k : ℕ, (k : ℝ) = (depth s + depth u + 1) * n := ⟨(depth s + depth u + 1) * n, by simp⟩
  refine (rk_sum (n := k) v (by push_cast; linarith)).trans ((Finset.sum_le_card_nsmul _ _ (k * (k * ‖X‖)) fun p o => ?_).trans_eq (by simp [← e]; ring))
  grw [rank_coeff₂_le v]; gcongr <;> grind

end Eval

open Eval

variable (φ s u) in
def eval : PartialHom (Ser (Ser F)) (Ser F') where
  toAddMonoidHom := sum φ s u
  dom n := Val₂ (pole s n) (pole u n)
  closed _ := isClosed_val₂ ..
  one_mem n := by apply Val₂.mono Val₂.one _ _ <;> unfold pole <;> split_ifs <;> simp
  mul_mem h k := by apply Val₂.mono (Val₂.mul h k) _ _ <;> unfold pole <;> split_ifs <;> simp
  copy_mem _ _ _ := Val₂.copy
  map_one' := by simpa [monomial₂] using sum_monomial (φ := φ) (s := s) (u := u) (i := 0) (j := 0) (x := 1)
  map_mul' := sum_mul
  map_smul' g _ _ h := by
    have p := Val₂.plane h
    rw [sum_eq p, sum_eq (copy_mem_plane p), copy_adicSum]; congr 1; ext1; simp [term, coeff₂_smul p, smul_comm g]
  small n ε p := ⟨ε / ((depth s + depth u + 1) * (n + 1 : ℕ)) ^ 4, by positivity, fun E h i l => by
    rw [← rk_idem (a := (n + 1 : ℕ)) (by rw [← sum_mul h h, i]) (by positivity)]
    refine (Eval.rk_sum_le ?_).trans_lt ((lt_div_iff₀' (by positivity)).1 l)
    apply Val₂.mono h _ _ <;> unfold pole <;> split_ifs <;> simp⟩

theorem contracts_eval : (eval φ s u).Contracts := PartialHom.contracts_of_rk _ _ fun _ _ => Eval.rk_sum_le

theorem dom_eval_eq : (eval φ s u).dom n = Val₂ (if 0 < ord s then -n else 0) (if 0 < ord u then -n else 0) := rfl
@[simp] theorem dom_eval (p : 0 < ord s) (q : 0 < ord u) : (eval φ s u).dom n = Val₂ (-n) (-n) := by simp [dom_eval_eq, p, q]
@[simp] theorem ring_eval (p : 0 < ord s) (q : 0 < ord u) : (eval φ s u).ring = plane F := by ext; simp [PartialHom.mem_ring, mem_plane, p, q]
@[simp high] theorem dom_eval_zero : (eval φ s u).dom 0 = Val₂ 0 0 := by simp [dom_eval_eq]

theorem eval_eq_adicSum (h : X ∈ plane F) : eval φ s u X = ∑ₜ p : ℤ × ℤ, (place s ^ p.1 * place u ^ p.2) • C (φ (coeff p.1 (coeff p.2 X))) := sum_eq h
@[simp] theorem eval_monomial₂ : eval φ s u (monomial₂ i j x) = (place s ^ i * place u ^ j) • C (φ x) := sum_monomial
@[simp] theorem eval_C_C : eval φ s u (C (C x)) = C (φ x) := by simpa [monomial₂] using eval_monomial₂ (φ := φ) (s := s) (u := u) (i := 0) (j := 0) (x := x)

theorem eval_mul (p : 0 < ord s) (q : 0 < ord u) (h : X ∈ plane F) (k : Y ∈ plane F) : eval φ s u (X * Y) = eval φ s u X * eval φ s u Y := by
  rw [← ring_eval (φ := φ) p q] at h k; exact (eval φ s u).map_mul h.choose_spec k.choose_spec

theorem eval_mem_val (h : X ∈ Val₂ a b) : eval φ s u X ∈ Val (depth s * a + depth u * b) := Eval.sum_mem h
@[simp] theorem eval_mem_series (h : X ∈ plane F) : eval φ s u X ∈ series F' := Val.series (eval_mem_val h.choose_spec)

macro_rules | `(tactic| is_series) => `(tactic| with_reducible (apply eval_mem_series; in_plane))

protected theorem Val₂.eval (h : X ∈ Val₂ a b) (p : 0 < ord s) (q : 0 < ord u) : eval φ s u X ∈ Val (ord s * a + ord u * b) := by
  simpa [p, q] using eval_mem_val (φ := φ) (s := s) (u := u) h

theorem Val₂.eval_integral (h : X ∈ Val₂ 0 0) : eval φ s u X ∈ Val 0 := by simpa using eval_mem_val (φ := φ) (s := s) (u := u) h

variable (φ s u) in
theorem adic₂_eval : Adic₂ (eval φ s u) := .of_linear 0 (depth_pos s) (depth_pos u) fun _ _ _ h => by simpa using eval_mem_val h

variable (φ s u) in
theorem exists_rk_eval_le (a b c : ℝ) : ∃ S : Finset (ℤ × ℤ), ∀ X ∈ Val₂ a b, rk c (eval φ s u X) ≤ ∑ p ∈ S, ‖coeff p.1 (coeff p.2 X)‖ := by
  obtain ⟨m, k⟩ := exists_int_le (min a b)
  obtain ⟨n, l⟩ := exists_nat_ge (c - (depth s + depth u) * m)
  exact ⟨_, fun X h => rk_sum (m := m) (n := n) (Val₂.mono h (by grind) (by grind)) (by linarith)⟩

end GaussianFoundations.Laurent.Ser
