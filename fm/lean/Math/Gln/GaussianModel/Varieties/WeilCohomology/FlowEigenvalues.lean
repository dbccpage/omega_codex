import Mathlib

noncomputable section
namespace GaussianVarieties.Weil
open Module Function

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (V) in
structure Polar where
  d : ℕ
  h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  ω : End ℂ V
  symm (x y) : starRingEnd ℂ (h x y) = h y x
  eq_zero {y} : (∀ x, h x y = 0) → y = 0
  adjoint (x y) : h (ω x) y = h x (ω y)
  nilpotent : ω ^ (d + 1) = 0
  sign {n x} : (ω ^ (n + 1)) x = 0 → 0 ≤ (-1) ^ ((d - n) / 2) * (h x ((ω ^ n) x)).re

theorem pow_pow (ω : End ℂ V) (a b : ℕ) (x : V) : (ω ^ a) ((ω ^ b) x) = (ω ^ (b + a)) x := by rw [add_comm, pow_add]; rfl

namespace Polar
variable (P : Polar V) {x y : V} {n : ℕ} {F : End ℂ V} {t : ℝ}

structure IsSimilitude₂ (F : End ℂ V) (t : ℝ) : Prop where
  pos : 0 < t
  ω (x : V) : F (P.ω x) = (t : ℂ) • P.ω (F x)
  h (x y : V) : P.h (F x) (F y) = t ^ P.d * P.h x y

theorem adjoint_pow (n : ℕ) (x y : V) : P.h ((P.ω ^ n) x) y = P.h x ((P.ω ^ n) y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n e => rw [pow_succ, End.mul_apply, e, P.adjoint, ← pow_succ, pow_succ']; rfl

theorem exists_longer [FiniteDimensional ℂ V] (k : (P.ω ^ (n + 1)) x = 0) (z : (P.h x ((P.ω ^ n) x)).re = 0) :
    ∃ y, (P.ω ^ (n + 1)) y = (P.ω ^ n) x := by
  have re (y) (m : (P.ω ^ (n + 1)) y = 0) : (P.h x ((P.ω ^ n) y)).re = 0 := by
    have s : (P.h y ((P.ω ^ n) x)).re = (P.h x ((P.ω ^ n) y)).re := by rw [← P.symm, adjoint_pow]; rfl
    have := discrim_le_zero (a := (-1) ^ ((P.d - n) / 2) * (P.h y ((P.ω ^ n) y)).re) (b := 2 * (-1) ^ ((P.d - n) / 2) * (P.h x ((P.ω ^ n) y)).re) (c := 0)
      fun c => (P.sign (n := n) (x := x + (c : ℂ) • y) (by simp [k, m])).trans_eq (by simp [-Complex.coe_smul, z, s]; ring)
    simpa [discrim] using this
  obtain ⟨f, e⟩ : P.h ((P.ω ^ n) x) ∈ (P.ω ^ (n + 1)).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    refine fun y (m : _ = _) => (P.adjoint_pow ..).trans (Complex.ext (re y m) ?_)
    simpa using re (Complex.I • y) (by simp [m])
  obtain ⟨y, rfl⟩ : f ∈ P.h.range := by
    have : P.h.range.dualCoannihilator = ⊥ := eq_bot_iff.2 fun y m => P.eq_zero fun x => (Submodule.mem_dualCoannihilator _).1 m _ ⟨x, rfl⟩
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P.h.range), this]; simp
  exact ⟨y, sub_eq_zero.1 (P.eq_zero fun v => by rw [← P.symm]; simp [← e, adjoint_pow])⟩

namespace IsSimilitude₂
variable {P} (D : P.IsSimilitude₂ F t) {μ ν : ℂ}
include D

theorem pow (n : ℕ) (x) : F ((P.ω ^ n) x) = (t : ℂ) ^ n • (P.ω ^ n) (F x) := by
  induction n generalizing x <;> simp [-Complex.coe_smul, pow_succ, D.ω, mul_smul, *]

theorem eigen (m : x ∈ F.maxGenEigenspace μ) : P.ω x ∈ F.maxGenEigenspace (t * μ) := by
  have : SemiconjBy P.ω ((t : ℂ) • (F - μ • 1)) (F - (t * μ) • 1) := by ext; simp [-Complex.coe_smul, D.ω]; module
  rw [End.mem_maxGenEigenspace] at m ⊢
  exact m.imp fun k e => by simpa [-Complex.coe_smul, smul_pow, e] using congr($((this.pow_right k).eq.symm) x)

theorem orthogonal (a : x ∈ F.maxGenEigenspace μ) (b : y ∈ F.maxGenEigenspace ν) (n : starRingEnd ℂ μ * ν ≠ t ^ P.d) : P.h x y = 0 := by
  rw [End.mem_maxGenEigenspace] at a b
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  induction i generalizing x y j with
  | zero => simp_all
  | succ i hi => induction j generalizing y with
    | zero => simp [show y = 0 from b]
    | succ j hj =>
      have p := hi (x := F x - μ • x) a _ b
      have q := hj (y := F y - ν • y) b
      have r := hi (x := F x - μ • x) (y := F y - ν • y) a j b
      simp [D.h] at p q r
      exact (mul_eq_mul_right_iff.1 (by linear_combination -r - ν * p - starRingEnd ℂ μ * q)).resolve_left n

theorem eq_zero (m : x ∈ F.maxGenEigenspace 0) : x = 0 := by
  have : Injective F := (injective_iff_map_eq_zero F).2 fun y z => P.eq_zero fun x => by simpa [z, D.pos.ne'] using D.h x y
  obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace ..).1 m
  exact End.iterate_injective this k (by simpa using e)

end IsSimilitude₂
end Polar

variable (V) in
structure Flow extends Polar V where
  F : End ℂ V
  t : ℝ
  one_lt : 1 < t
  dilates : toPolar.IsSimilitude₂ F t

namespace Flow
variable (P : Flow V) {x y : V} {v w : ℝ} {j n : ℕ} {G : End ℂ V} {s : ℝ}

def deg (w : ℝ) : Submodule ℂ V := ⨆ (μ) (_ : ‖μ‖ = P.t ^ (w / 2)), P.F.maxGenEigenspace μ

theorem mem_deg {μ} (m : x ∈ P.F.maxGenEigenspace μ) (e : ‖μ‖ = P.t ^ (w / 2)) : x ∈ P.deg w :=
  Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem e m)

theorem deg_le (S : Submodule ℂ V) (h : ∀ μ, ‖μ‖ = P.t ^ (w / 2) → P.F.maxGenEigenspace μ ≤ S) : P.deg w ≤ S := iSup₂_le h

theorem map_mem {V' : Type*} [AddCommGroup V'] [Module ℂ V'] (Q : Flow V') (f : V →ₗ[ℂ] V') (e : P.t = Q.t) (c : ∀ x, Q.F (f x) = f (P.F x))
    (m : x ∈ P.deg w) : f x ∈ Q.deg w := by
  refine P.deg_le ((Q.deg w).comap f) (fun μ n x m => Q.mem_deg ?_ (e ▸ n)) m
  rw [End.mem_maxGenEigenspace] at m ⊢
  exact m.imp fun k z => by
    simpa [z] using congr($(End.commute_pow_left_of_commute (f := f) (g := P.F - μ • 1) (g₂ := Q.F - μ • 1) (by ext; simp [c]) k) x)

theorem ω_mem (m : x ∈ P.deg w) : P.ω x ∈ P.deg (w + 2) :=
  P.deg_le ((P.deg _).comap P.ω) (fun _ n _ m => P.mem_deg (P.dilates.eigen m) (by
    simp [n, add_div, Real.rpow_add P.dilates.pos, abs_of_pos P.dilates.pos, mul_comm])) m

theorem pow_mem (m : x ∈ P.deg w) (n : ℕ) (e : w + 2 * n = v) : (P.ω ^ n) x ∈ P.deg v := by
  induction n generalizing x w with
  | zero => simp_all
  | succ n h => exact h (P.ω_mem m) (by push_cast at e; linarith)

theorem orthogonal (a : x ∈ P.deg v) (b : y ∈ P.deg w) (n : v + w ≠ 2 * P.d) : P.h x y = 0 := by
  refine P.deg_le (P.h.flip y).ker (fun μ p x a => P.deg_le (P.h x).ker (fun ν q y b => P.dilates.orthogonal a b fun e => n ?_) b) a
  have := congr(‖$e‖)
  rw [norm_mul, RCLike.norm_conj, p, q, ← Real.rpow_add P.dilates.pos, norm_pow, Complex.norm_of_nonneg P.dilates.pos.le, ← Real.rpow_natCast,
    Real.rpow_right_inj P.dilates.pos P.one_lt.ne'] at this
  linarith

variable [FiniteDimensional ℂ V]

theorem iSup_deg : ⨆ w, P.deg w = ⊤ := top_unique <| P.F.iSup_maxGenEigenspace_eq_top.ge.trans <| iSup_le fun μ x m => by
  obtain rfl | n := eq_or_ne μ 0
  · simp [P.dilates.eq_zero m]
  · exact Submodule.mem_iSup_of_mem (2 * Real.logb P.t ‖μ‖) (P.mem_deg m (by simp [Real.rpow_logb P.dilates.pos P.one_lt.ne' (norm_pos_iff.2 n)]))

theorem dual (m : y ∈ P.deg w) (h : ∀ x ∈ P.deg (2 * P.d - w), P.h x y = 0) : y = 0 := P.eq_zero fun _ =>
  P.iSup_deg.ge.trans (iSup_le (a := (P.h.flip y).ker) fun v x a =>
    if e : v = 2 * P.d - w then h x (e ▸ a) else P.orthogonal a m (mt eq_sub_of_add_eq e)) trivial

theorem indep : iSupIndep P.deg := fun w => Submodule.disjoint_def.2 fun _ m o => P.dual m fun x a =>
  have : ⨆ (v) (_ : v ≠ w), P.deg v ≤ (P.h x).ker := iSup₂_le fun _ n _ b => P.orthogonal a b fun _ => n (by linarith)
  this o

theorem exists_longer (m : x ∈ P.deg w) (k : (P.ω ^ (n + 1)) x = 0) (z : (P.h x ((P.ω ^ n) x)).re = 0) :
    ∃ y ∈ P.deg (w - 2), (P.ω ^ (n + 1)) y = (P.ω ^ n) x ∧ (P.ω ^ (n + 1 + 1)) y = 0 := by
  obtain ⟨y, e⟩ := P.toPolar.exists_longer k z
  obtain ⟨y, a, u, b, rfl⟩ := Submodule.mem_sup.1 ((P.iSup_deg.symm.trans (iSup_split_single _ (w - 2))).le (x := y) trivial)
  rw [map_add] at e
  have : ⨆ (v) (_ : v ≠ w - 2), P.deg v ≤ (⨆ (v) (_ : v ≠ w + 2 * n), P.deg v).comap (P.ω ^ (n + 1)) := iSup₂_le fun v e _ m =>
    Submodule.mem_iSup_of_mem (v + 2 * (n + 1)) (Submodule.mem_iSup_of_mem (fun _ => e (by linarith)) (P.pow_mem m (n + 1) (by simp)))
  have := Submodule.disjoint_def.1 (P.indep (w + 2 * n)) ((P.ω ^ (n + 1)) u)
    (by rw [eq_sub_of_add_eq' e]; exact sub_mem (P.pow_mem m _ rfl) (P.pow_mem a _ (by push_cast; ring))) (this b)
  rw [this, add_zero] at e
  exact ⟨y, a, e, by rw [← pow_pow, e, pow_pow, k]⟩

theorem exists_nat (m : x ∈ P.deg w) (k : (P.ω ^ n) x = 0) (z : x ≠ 0) : ∃ i < n, ∃ k : ℕ, w + i = P.d + k := by
  have step (l n : ℕ) (w x) (m : x ∈ P.deg w) (o : P.d < n + l) (h : ∀ k : ℕ, w + n ≠ P.d + k) (k : (P.ω ^ (n + 1)) x = 0) : (P.ω ^ n) x = 0 := by
    induction l generalizing n w x with
    | zero => simp [pow_eq_zero_of_le (n := n) o P.nilpotent]
    | succ l ih =>
      obtain ⟨y, a, e, k⟩ := P.exists_longer m k (by rw [P.orthogonal m (P.pow_mem m n rfl) fun _ => h 0 (by push_cast; linarith)]; rfl)
      exact e ▸ ih _ _ y a (by omega) (fun k e => h (k + 1) (by push_cast at e ⊢; linarith)) k
  contrapose! z
  induction n with
  | zero => exact k
  | succ n ih => exact ih (step (P.d + 1) n w x m (by omega) (z n (by omega)) k) fun i _ => z i (by omega)

theorem injective (m : x ∈ P.deg w) (k : (P.ω ^ n) x = 0) (l : w + n ≤ P.d) : x = 0 := by_contra fun z => by
  obtain ⟨i, h, k, e⟩ := P.exists_nat m k z
  linarith [(Nat.cast_lt (α := ℝ)).2 h, k.cast_nonneg (α := ℝ)]

theorem eq_nat (m : x ∈ P.deg w) (z : x ≠ 0) : ∃ j : ℕ, w = j := by
  obtain ⟨i, h, k, e⟩ := P.exists_nat m congr($P.nilpotent x) z
  exact ⟨P.d + k - i, by rw [Nat.cast_sub (by omega)]; push_cast; linarith⟩

theorem of_neg (m : x ∈ P.deg w) (l : w < 0) : x = 0 := by_contra fun z => by
  obtain ⟨j, rfl⟩ := P.eq_nat m z
  exact j.cast_nonneg.not_gt l

theorem deg_eq_bot (l : 2 * P.d < w) : P.deg w = ⊥ := eq_bot_iff.2 fun _ m => P.dual m fun x a => by simp [P.of_neg a (by linarith)]

theorem isInternal : DirectSum.IsInternal fun j : ℕ => P.deg j := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (P.indep.comp Nat.cast_injective)
    (top_unique (P.iSup_deg.ge.trans (iSup_le fun w x m => ?_)))
  obtain rfl | z := eq_or_ne x 0
  · simp
  · obtain ⟨j, rfl⟩ := P.eq_nat m z
    exact Submodule.mem_iSup_of_mem j m

theorem surjective (e : w + n = P.d) : (P.deg w).map (P.ω ^ n) = P.deg (w + 2 * n) := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun x m => P.pow_mem m n rfl) ?_
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (P.injective x.2 z e.le))]
  let b := finBasis ℂ (P.deg w)
  refine (LinearMap.finrank_le_finrank_of_injective (f := .pi fun i => (P.h (b i)).domRestrict _)
    ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (P.dual y.2 fun x m => ?_))).trans (by simp)
  exact congr($(b.ext (f₁ := (P.h.flip y).domRestrict _) (f₂ := 0) (congrFun z)) ⟨x, by convert m; linarith⟩)

structure Moves (G : End ℂ V) (s : ℝ) : Prop extends P.IsSimilitude₂ G s where
  comm (x : V) : P.F (G x) = G (P.F x)

theorem exists_lower (j : ℕ) : ∃ L : End ℂ V, ∀ x ∈ P.deg j, L x ∈ P.deg (j - 2) ∧ (P.ω ^ (P.d + 1 - j)) (x - P.ω (L x)) = 0 ∧
    ∀ G s, P.Moves G s → L (G x) = (s : ℂ) • G (L x) := by
  obtain ⟨a, e⟩ : ∃ a, j + (P.d + 1 - j) = P.d + 1 + a := ⟨j - (P.d + 1), by omega⟩
  generalize P.d + 1 - j = b at e
  rify at e
  have l : j - 2 - 2 * a + (a + 1 + b : ℕ) = (P.d : ℝ) := by push_cast; linarith
  obtain ⟨K, h⟩ := ((P.ω ^ (a + 1 + b)).domRestrict (P.deg (j - 2 - 2 * a))).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => Subtype.ext (P.injective x.2 z l.le))
  replace h (y) (m : y ∈ P.deg (j - 2 - 2 * a)) : (K ((P.ω ^ (a + 1 + b)) y)).1 = y := congr(($h ⟨y, m⟩).1)
  refine ⟨(P.ω ^ a) ∘ₗ Submodule.subtype _ ∘ₗ K ∘ₗ (P.ω ^ b), fun x m => ?_⟩
  obtain ⟨y, n, k⟩ := (P.surjective l).ge (P.pow_mem m b (by push_cast; ring))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, ← k, h y n]
  refine ⟨P.pow_mem n a (by ring), by rw [map_sub, ← k, ← pow_pow, ← pow_pow _ 1, pow_one, sub_self], fun G s M => ?_⟩
  have : (P.ω ^ b) (G x) = (s : ℂ) ^ (a + 1) • (P.ω ^ (a + 1 + b)) (G y) := smul_right_injective V (r := (s : ℂ) ^ b) (by simp [M.pos.ne']) <| by
    dsimp only; rw [← M.pow, ← k, M.pow]; module
  rw [this, map_smul, Submodule.coe_smul, h _ (P.map_mem P G rfl M.comm n), M.pow, map_smul]; module

theorem definite (e : j + n = P.d) (m : x ∈ P.deg j) (k : (P.ω ^ (n + 1)) x = 0) (z : x ≠ 0) : 0 < (-1) ^ (j / 2) * (P.h x ((P.ω ^ n) x)).re := by
  refine lt_of_le_of_ne' (by simpa [← e] using P.sign k) fun o => z ?_
  obtain ⟨y, a, b, c⟩ := P.exists_longer m k (by simpa using o)
  rify at e
  exact P.injective m (by rw [← b, P.injective a c (by push_cast; linarith), map_zero]) e.le

omit [FiniteDimensional ℂ V] in
theorem two_step {Q : ℝ → Prop} (neg : ∀ w < 0, Q w) (step : ∀ j : ℕ, Q (j - 2) → Q j) (j : ℕ) : Q j := by
  induction j using Nat.twoStepInduction with
  | more j h => exact step _ (by simpa using h)
  | _ => exact step _ (neg _ (by norm_num))

theorem induction (S : ℕ → Submodule ℂ V) (prim : ∀ j n, j + n = P.d → ∀ x ∈ P.deg j, (P.ω ^ (n + 1)) x = 0 → x ∈ S j)
    (step : ∀ j, ∀ x ∈ S j, P.ω x ∈ S (j + 2)) (j : ℕ) : P.deg j ≤ S j := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  intro x m
  obtain ⟨L, h⟩ := P.exists_lower j
  obtain ⟨a, k, -⟩ := h x m
  rw [← sub_add_cancel x (P.ω (L x))]
  refine add_mem ?_ ?_
  · obtain l | l := le_or_gt j P.d
    · exact prim j (P.d - j) (by omega) _ (sub_mem m (by simpa using P.ω_mem a)) (Nat.sub_add_comm l ▸ k)
    · rw [Nat.sub_eq_zero_of_le l] at k; exact (show x - _ = 0 from k) ▸ zero_mem _
  · obtain l | l := le_or_gt 2 j
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
      exact step j _ (ih j (by omega) (by simpa using a))
    · simp [P.of_neg a (by simpa using l)]

theorem unitary (j : ℕ) : ∃ q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, (∀ x y, starRingEnd ℂ (q x y) = q y x) ∧ (∀ x ∈ P.deg j, x ≠ 0 → 0 < (q x x).re) ∧
    ∀ G s, P.Moves G s → ∀ x ∈ P.deg j, ∀ y ∈ P.deg j, q (G x) (G y) = (s ^ (j : ℝ) : ℝ) * q x y := by
  refine two_step (Q := fun w => ∃ q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, (∀ x y, starRingEnd ℂ (q x y) = q y x) ∧ (∀ x ∈ P.deg w, x ≠ 0 → 0 < (q x x).re) ∧
    ∀ G s, P.Moves G s → ∀ x ∈ P.deg w, ∀ y ∈ P.deg w, q (G x) (G y) = (s ^ w : ℝ) * q x y)
    (fun w l => ⟨0, by simp, fun x m z => (z (P.of_neg m l)).elim, by simp⟩) (fun j ⟨q, sym, pos, inv⟩ => ?_) j
  obtain ⟨L, h⟩ := P.exists_lower j
  obtain ⟨K, hK⟩ : ∃ K : End ℂ V, ∀ x, K x = x - P.ω (L x) := ⟨1 - P.ω * L, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, ∀ x y, r x y = q (L x) (L y) + ((-1) ^ (j / 2) : ℝ) * P.h (K x) ((P.ω ^ (P.d - j)) (K y)) :=
    ⟨(q.comp L).compl₂ L + (((-1) ^ (j / 2) : ℝ) : ℂ) • (P.h.comp K).compl₂ (P.ω ^ (P.d - j) * K), fun _ _ => rfl⟩
  refine ⟨r, fun x y => by rw [hr, hr, map_add, map_mul, sym, P.symm, P.adjoint_pow, Complex.conj_ofReal], fun x m z => ?_, fun G s M x a y b => ?_⟩
  · obtain ⟨a, k, -⟩ := h x m
    rw [hr, Complex.add_re, Complex.re_ofReal_mul]
    by_cases o : K x = 0
    · simpa [o] using pos _ a fun e => z (by simpa [hK, e] using o)
    rw [← hK] at k
    have l : j ≤ P.d := not_lt.1 fun l => o (by rwa [Nat.sub_eq_zero_of_le l] at k)
    refine add_pos_of_nonneg_of_pos ?_ (P.definite (by omega) (hK x ▸ sub_mem m (by simpa using P.ω_mem a)) (Nat.sub_add_comm l ▸ k) o)
    exact (em (L x = 0)).elim (fun e => by simp [e]) fun e => (pos _ a e).le
  · have k (x) (m : x ∈ P.deg j) : K (G x) = G (K x) := by rw [hK, hK, map_sub, M.ω, (h x m).2.2 G s M, map_smul]
    have z : (s : ℂ) ≠ 0 := by simp [M.pos.ne']
    have : P.h (G (K x)) ((P.ω ^ (P.d - j)) (G (K y))) = s ^ j * P.h (K x) ((P.ω ^ (P.d - j)) (K y)) := by
      obtain l | l := le_or_gt j P.d
      · refine mul_left_cancel₀ (pow_ne_zero (P.d - j) z) ?_
        rw [← mul_assoc, pow_sub_mul_pow _ l, ← M.h, M.pow, map_smul]; rfl
      · simp [show K x = 0 by simpa [hK, Nat.sub_eq_zero_of_le l] using (h x a).2.1]
    simp [-Complex.coe_smul, hr, k x a, k y b, this, (h x a).2.2 G s M, (h y b).2.2 G s M, inv G s M _ (h x a).1 _ (h y b).1, Real.rpow_sub M.pos]
    field_simp

end Flow
end GaussianVarieties.Weil
