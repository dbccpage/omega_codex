import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Nets
import Mathlib.Tactic.LinearCombination
namespace SteinbergRankThree.Isogeny
open Lam
variable {A E V G S : Type*} [CommRing A] [Ring E] [AddCommGroup V] [Module E V] [Module A V] [AddCommMonoid G] [SetLike S V] [AddSubgroupClass S V]
  {T : G → S} {d d' e μ : G}

theorem kosExact_two {q : Fin 2 → Module.End E V} (M : ℕ → S) : KosExact q (fun I => M I.card) ↔ (∀ s ∈ M 0, q 0 s = 0 → q 1 s = 0 → s = 0) ∧
    (∀ u ∈ M 1, ∀ v ∈ M 1, q 1 u = q 0 v → ∃ s ∈ M 0, q 0 s = u ∧ q 1 s = v) ∧ ∀ s ∈ M 2, ∃ u ∈ M 1, ∃ v ∈ M 1, q 1 u + q 0 v = s := by
  refine ⟨fun h => ⟨fun s m a b => h.eq_zero m (by simp [a, b]), fun u m v n e => ?_, fun s m => ?_⟩, fun ⟨i, g, o⟩ x m e => ?_⟩
  · simpa using h.one (x := ![u, v]) (by simp [m, n]) (by simp [e])
  · obtain ⟨y, n, rfl⟩ := h.top m
    exact ⟨_, n 1, _, n 0, by simp [add_comm]⟩
  have z := i _ (m ∅) (by simpa [kos_singleton] using congr($e {0})) (by simpa [kos_singleton] using congr($e {1}))
  obtain ⟨s, a, f, g⟩ := g _ (m {0}) _ (m {1}) (sub_eq_zero.1 ((kos_pair Fin.zero_lt_one x).symm.trans congr($e _))).symm
  obtain ⟨u, b, v, c, k⟩ := o _ (m {0, 1})
  have all : ∀ I : Finset (Fin 2), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by decide
  refine ⟨fun I => if 0 ∈ I then if 1 ∈ I then 0 else -u else if 1 ∈ I then v else s, fun I => ?_, funext fun I => ?_⟩ <;>
    obtain rfl | rfl | rfl | rfl := all I <;> simp [a, b, c, z, f, g, ← k, kos_empty, kos_singleton, kos_pair Fin.zero_lt_one, add_comm]

structure IsPencil (T : G → S) (x y : E) (d e : G) : Prop where
  left : HasDeg T x d
  right : HasDeg T y e
  inj (a) : ∀ s ∈ T a, x • s = 0 → y • s = 0 → s = 0
  glue (a) : ∀ u ∈ T (a + d), ∀ v ∈ T (a + e), y • u = x • v → ∃ s ∈ T a, x • s = u ∧ y • s = v
  onto (a) : ∀ s ∈ T (a + (d + e)), ∃ u ∈ T (a + d), ∃ v ∈ T (a + e), y • u + x • v = s

theorem IsNet.isPencil {q : Fin 2 → E} (h : IsNet T q d) : IsPencil T (q 0) (q 1) d d := by
  have k (a) := (kosExact_two fun n => T (a + n • d)).1 (h.exact a)
  simp only [zero_smul, one_smul, two_smul, add_zero] at k
  exact ⟨h.deg 0, h.deg 1, fun a => (k a).1, fun a => (k a).2.1, fun a => (k a).2.2⟩

namespace IsPencil

theorem isNet {q : Fin 2 → E} (h : IsPencil T (q 0) (q 1) d d) (c : Commute (q 0) (q 1)) : IsNet T q d := by
  refine ⟨by simp [c, c.symm], by simp [h.left, h.right], fun a => (kosExact_two fun n => T (a + n • d)).2 ?_⟩
  simp only [zero_smul, one_smul, two_smul, add_zero]
  exact ⟨h.inj a, h.glue a, h.onto a⟩

omit [AddSubgroupClass S V] in
theorem symm {x y : E} (h : IsPencil T x y d e) : IsPencil T y x e d :=
  ⟨h.right, h.left, fun a s m p q => h.inj a s m q p, fun a u m v n k => (h.glue a v n u m k.symm).imp fun _ => And.imp_right .symm,
    fun a s m => let ⟨u, p, v, q, k⟩ := h.onto a s (regrade m); ⟨v, q, u, p, by rwa [add_comm]⟩⟩

omit [AddSubgroupClass S V] in
theorem shift {x y : E} (h : IsPencil T x y d e) (b) : IsPencil (fun a => T (a + b)) x y d e :=
  ⟨h.left.shift b, h.right.shift b, fun _ => h.inj _, fun a => by simpa only [add_right_comm a b] using h.glue (a + b),
    fun a => by simpa only [add_right_comm a b] using h.onto (a + b)⟩

theorem ext {x y : E} (h : IsPencil T x y d e) {a u v} (m : u ∈ T a) (n : v ∈ T a) (p : x • u = x • v) (q : y • u = y • v) : u = v :=
  sub_eq_zero.1 (h.inj a _ (sub_mem m n) (by simp [smul_sub, p]) (by simp [smul_sub, q]))

variable {x x' y : A}

theorem mul (h : IsPencil T x y d e) (k : IsPencil T x' y d' e) : IsPencil T (x * x') y (d + d') e := by
  refine ⟨h.left.mul k.left, h.right, fun a s m p q => k.inj a s m (h.inj _ _ (k.left m) (by rwa [← mul_smul]) (by simp [smul_comm y, q])) q,
    fun a u m v n p => ?_, fun a s m => ?_⟩
  · obtain ⟨r, o, rfl, q⟩ := h.glue (a + d') u (regrade m) _ (k.left.mem n) (by rwa [← mul_smul])
    exact (k.glue a r o v n q).imp fun s ⟨o, p, q⟩ => ⟨o, by rw [mul_smul, p], q⟩
  · obtain ⟨u, p, v, q, rfl⟩ := h.onto (a + d') s (regrade m)
    obtain ⟨u', r, v', o, rfl⟩ := k.onto a v (regrade q)
    exact ⟨u + x • u', add_mem (regrade p) (h.left.mem r), v', o, by module⟩

theorem unit (h : HasDeg T x 0) (k : HasDeg T x' 0) (i : x * x' = 1) (o : HasDeg T y e) : IsPencil T x y 0 e := by
  refine ⟨h, o, fun a s _ p _ => ?_, fun a u m v _ p => ⟨x' • u, k.mem m, ?_, ?_⟩, fun a s m => ⟨0, zero_mem _, x' • s, k.mem m, ?_⟩⟩
  · linear_combination (norm := module) x' • p - i • s
  · simp [← mul_smul, i]
  · linear_combination (norm := module) x' • p + i • v
  · simp [← mul_smul, i]

theorem pow_left (h : IsPencil T x y d e) : ∀ n : ℕ, IsPencil T (x ^ n) y (n • d) e
  | 0 => by simpa using unit .one .one (mul_one 1) h.right
  | n + 1 => by simpa [pow_succ, succ_nsmul] using (h.pow_left n).mul h

theorem pow (h : IsPencil T x y d e) (n : ℕ) : IsPencil T (x ^ n) (y ^ n) (n • d) (n • e) := ((h.pow_left n).symm.pow_left n).symm

end IsPencil

structure IsPeriodic (T : G → S) (φ : Bool → Module.End A V) (μ : G) : Prop where
  deg (b) : HasDeg T (φ b) μ
  comp (b s) : φ (!b) (φ b s) = 0

def KillsHomology (T : G → S) (φ : Bool → Module.End A V) (μ : G) (g : A) (e : G) : Prop :=
  ∀ b a, ∀ s ∈ T (a + μ), φ (!b) s = 0 → ∃ r ∈ T (a + e), φ b r = g • s

variable {φ : Bool → Module.End A V} {x y g : A}

theorem IsPeriodic.glue (h : IsPeriodic T φ μ) (p : IsPencil T x y d d) (k : HasDeg T g e) (X : KillsHomology T φ μ (x * g) (d + e))
    (Y : KillsHomology T φ μ (y * g) (d + e)) : KillsHomology (fun a => T (a + μ)) φ μ (g ^ 2) (2 • e) := by
  intro b a s m z
  obtain ⟨r₀, m₀, e₀⟩ := X b _ s m z
  obtain ⟨r₁, m₁, e₁⟩ := Y b _ s m z
  obtain ⟨v, n, f⟩ := X (!b) (a + 2 • d + e) (y • r₀ - x • r₁) (sub_mem (p.right.mem m₀) (p.left.mem m₁))
    (by simp only [Bool.not_not, map_sub, map_smul, e₀, e₁]; module)
  obtain ⟨u₀, n₀, u₁, n₁, o⟩ := (p.pow 2).onto (a + 2 • e) _ (p.right.mem n)
  replace o := congr(φ (!b) $o)
  simp only [map_add, map_smul, f] at o
  obtain ⟨r, l, f₀, f₁⟩ := (p.pow 2).glue (a + 2 • e + μ) ((x * g) • r₀ - φ (!b) u₀) (sub_mem ((p.left.mul k).mem m₀) ((h.deg _).mem n₀))
    ((y * g) • r₁ + φ (!b) u₁) (add_mem ((p.right.mul k).mem m₁) ((h.deg _).mem n₁)) (by linear_combination (norm := module) -o)
  have c := h.comp !b
  rw [Bool.not_not] at c
  refine ⟨r, l, (p.pow 2).ext (u := φ b r) (h.deg b l) ((k.pow 2).mem m) ?_ ?_⟩
  · rw [← map_smul, f₀, map_sub, map_smul, c, e₀]; module
  · rw [← map_smul, f₁, map_add, map_smul, c, e₁]; module

theorem IsPeriodic.exact (h : IsPeriodic T φ μ) (p : IsPencil T x y d d) (X : KillsHomology T φ μ x d) (Y : KillsHomology T φ μ y d) (b a s) :
    s ∈ T (a + μ + μ) ∧ φ (!b) s = 0 ↔ ∃ r ∈ T (a + μ), φ b r = s :=
  ⟨fun m => by simpa using h.glue p .one (by simpa) (by simpa) b a s m.1 m.2, fun ⟨_, m, e⟩ => e ▸ ⟨h.deg b m, h.comp ..⟩⟩

end SteinbergRankThree.Isogeny
