import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.Defs
import Mathlib.Tactic.Group

namespace SteinbergRankThree.Separation.Rigid
open Filter Topology

variable {H P : Type*} [Group H] [MulAction H P] {R : P → P → Prop} {σ : Equiv.Perm P} {O C V : Set H} {x y : P} {a a' : H} {f f' : ℕ → H}

def Closes (O C V : Set H) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, ∀ e : Fin 5 → H, (∀ i, e i ∈ V) → e 0 * a * e 1 * e 2 * a⁻¹ * c * (e 3)⁻¹ * c⁻¹ * (e 4)⁻¹ ∈ O

theorem eventually_closes [TopologicalSpace H] [IsTopologicalGroup H] (hO : O ∈ 𝓝 1) (hC : IsCompact C) :
    ∀ᶠ V in (𝓝 1).smallSets, Closes O C V := by
  have := (hC.prod hC).eventually_forall_of_forall_eventually (x₀ := (1 : Fin 5 → H))
    (P := fun e p => e 0 * p.1 * e 1 * e 2 * p.1⁻¹ * p.2 * (e 3)⁻¹ * p.2⁻¹ * (e 4)⁻¹ ∈ O)
    fun p _ => Tendsto.eventually_mem (by apply Continuous.tendsto' (by fun_prop); simp) hO
  rw [nhds_pi] at this
  obtain ⟨I, -, t, ht, k⟩ := mem_pi.1 this
  filter_upwards [eventually_all.2 fun i => eventually_smallSets_subset.2 (ht i)] with V hV a ha c hc e he
  exact k (fun i _ => hV i (he i)) (a, c) ⟨ha, hc⟩

structure Ray (R : P → P → Prop) (V : Set H) (a : H) (x y : P) (f : ℕ → H) : Prop where
  zero : f 0 = 1
  near (n) : R (a ^ n • x) (f n • y)
  succ (n) : ∃ e ∈ V, f (n + 1) = e * a * f n

theorem exists_ray (N : IsNear R σ O C V) (ha : a ∈ C) (h : R x y) : ∃ f, Ray R V a x y f := by
  choose! e he r using fun x y (h : R x y) => N.step h a ha
  let f (n : ℕ) : H := Nat.rec 1 (fun n g => e (a ^ n • x) (g • y) * a * g) n
  have near (n : ℕ) : R (a ^ n • x) (f n • y) := by
    induction n with
    | zero => simpa [f] using h
    | succ n ih => simpa [f, pow_succ', mul_smul] using r _ _ ih
  exact ⟨f, rfl, near, fun n => ⟨_, he _ _ (near n), rfl⟩⟩

structure Move (R : P → P → Prop) (V : Set H) (τ : P → P) (c : H) : Prop where
  comm (g : H) (x) : τ (g • x) = g • τ x
  step {x y : P} : R x y → ∃ e ∈ V, R (c • τ x) (e • c • τ y)

theorem ladder (N : IsNear R σ O C V) (cl : Closes O C V) (one : 1 ∈ V) {τ : P → P} {c e : H} (ha : a' ∈ C) (he : e ∈ V)
    (hc : ∀ n : ℕ, a' ^ n * c * (a ^ n)⁻¹ ∈ C) (m : ∀ n : ℕ, Move R V τ (a' ^ n * c * (a ^ n)⁻¹))
    (r : Ray R V a x y f) (r' : Ray R V a' (c • τ x) (e • c • τ y) f') (n : ℕ) :
    ∃ p ∈ V, ∃ q ∈ V, f' n * (e * c) = p * q * (a' ^ n * c * (a ^ n)⁻¹) * f n := by
  induction n with
  | zero => exact ⟨e, he, 1, one, by simp [r.zero, r'.zero]⟩
  | succ n ih =>
    obtain ⟨p, hp, q, hq, ih⟩ := ih
    obtain ⟨d, hd, s⟩ := r.succ n
    obtain ⟨d', hd', s'⟩ := r'.succ n
    obtain ⟨z, hz, k⟩ := (m (n + 1)).step (r.near (n + 1))
    refine ⟨f' (n + 1) * (e * c) * (z * (a' ^ (n + 1) * c * (a ^ (n + 1))⁻¹) * f (n + 1))⁻¹, N.free k _ ?_ ?_, z, hz, by simp [mul_assoc]⟩
    · convert cl _ ha _ (hc (n + 1)) ![d', p, q, d, z] (by simp [Fin.forall_fin_succ, hp, hq, hd, hd', hz]) using 1
      simp [s, s', eq_mul_inv_of_mul_eq ih, pow_succ', mul_assoc]
    · simpa [(m 0).comm, mul_smul] using r'.near (n + 1)

end SteinbergRankThree.Separation.Rigid
