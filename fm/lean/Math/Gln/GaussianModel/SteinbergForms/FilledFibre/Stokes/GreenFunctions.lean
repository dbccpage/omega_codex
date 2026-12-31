import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Finset Real
variable {E : Type*} [NormedAddCommGroup E] (R : ℝ)

def spread (x y : E × ℝ) : ℝ := max ‖x.1 - y.1‖ (max x.2 y.2)

theorem spread_comm (x y : E × ℝ) : spread x y = spread y x := by rw [spread, spread, norm_sub_rev, max_comm x.2]

def potential (y : E × ℝ) : (E × ℝ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun x => log R - log (spread x y)

@[simp] theorem potential_single (x y : E × ℝ) (c) : potential R y (.single x c) = c * (log R - log (spread x y)) := by simp [potential]

theorem potential_congr {s} {μ : E × ℝ →₀ ℝ} (m : μ ∈ Finsupp.supported ℝ ℝ s) {y z} (h : ∀ x ∈ s, spread x y = spread x z) :
    potential R y μ = potential R z μ := Finsupp.sum_congr fun x i => by simp [h x (m i)]

def energy : (E × ℝ →₀ ℝ) →ₗ[ℝ] (E × ℝ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (potential R)

@[simp] theorem energy_single (y : E × ℝ) (c μ) : energy R (.single y c) μ = c * potential R y μ := by simp [energy]

theorem energy_comm (μ ν : E × ℝ →₀ ℝ) : energy R μ ν = energy R ν μ := by
  have : (energy (E := E) R).flip = energy R := by ext; simp [spread_comm]
  exact congr($this ν μ)

structure IsBalayage (s : Set (E × ℝ)) (x : E × ℝ) (μ : E × ℝ →₀ ℝ) : Prop where
  mem : μ ∈ Finsupp.supported ℝ ℝ s
  eq : ∀ y ∈ s, potential R y (.single x 1 - μ) = 0

def Linked (u v : E × ℝ) (s : Set (E × ℝ)) : Prop := ∃ μ : E × ℝ → E × ℝ →₀ ℝ, (∀ x, IsBalayage R s x (μ x)) ∧ potential R v (.single u 1 - μ u) ≠ 0

variable {R} {s : Set (E × ℝ)} {u v x y : E × ℝ}

theorem IsBalayage.energy {μ ν} (h : IsBalayage R s x μ) (m : ν ∈ Finsupp.supported ℝ ℝ s) : energy R ν (.single x 1 - μ) = 0 := by
  rw [Stokes.energy, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]
  exact sum_eq_zero fun y k => by simp only [LinearMap.smul_apply, h.eq y (m k), smul_zero]

theorem IsBalayage.symm {μ ν} (h : IsBalayage R s x μ) (k : IsBalayage R s y ν) : potential R y (.single x 1 - μ) = potential R x (.single y 1 - ν) := by
  have := energy_comm R (.single y 1 - ν) (.single x 1 - μ)
  rwa [LinearMap.map_sub₂, LinearMap.map_sub₂, h.energy k.mem, k.energy h.mem, sub_zero, sub_zero, energy_single, energy_single, one_mul, one_mul] at this

theorem Linked.empty (p : 0 < u.2) (h : spread u v < R) : Linked R u v ∅ :=
  ⟨0, fun _ => ⟨zero_mem _, by simp⟩, by simpa [sub_eq_zero] using (log_lt_log (by simp [spread, p]) h).ne'⟩

theorem Linked.insert (h : Linked R u v s) {c : E} {b : ℝ} (far : ∀ y ∈ insert u (insert v s), b ≤ y.2 ∨ b ≤ ‖c - y.1‖) {T : Set ℝ} (inf : T.Infinite)
    (l : T ⊆ .Ioc 0 b) : ∃ t ∈ T, Linked R u v (insert (c, t) s) := by
  obtain ⟨μ, h, z⟩ := h
  let g x y := potential R y (.single x 1 - μ x)
  let d := log R - potential R (c, b) (μ (c, b))
  obtain ⟨t, m, good⟩ := inf.exists_notMem_finset {exp d, exp (d - g u (c, b) * g (c, b) v / g u v)}
  obtain ⟨p, k⟩ := l m
  have sp (y) (m : y = u ∨ y = v ∨ y ∈ s) : spread (c, t) y = spread (c, b) y := by have := far y m; simp only [spread]; grind
  have pot (x) : potential R (c, t) (μ x) = potential R (c, b) (μ x) :=
    potential_congr R (h x).mem fun y i => by simp [spread_comm y, sp y (by simp [i])]
  rw [← exp_log p] at good
  simp only [mem_insert, mem_singleton, exp_eq_exp, not_or] at good
  have nz : d - log t ≠ 0 := by grind
  let ν := Finsupp.single (c, t) 1 - μ (c, b)
  have self : potential R (c, t) ν = d - log t := by simp [ν, spread, p.le, pot, d]; ring
  have old (y) (m : y = u ∨ y = v ∨ y ∈ s) : potential R y ν = g (c, b) y := by simp [ν, g, sp y m]
  have val (x y q) : potential R y (.single x 1 - (μ x + q • ν)) = g x y - q * potential R y ν := by rw [← sub_sub, map_sub, map_smul]; rfl
  refine ⟨t, m, fun x => μ x + (g x (c, t) / (d - log t)) • ν, fun x => ⟨?_, ?_⟩, ?_⟩
  · have i (x) := Finsupp.supported_mono (Set.subset_insert (c, t) _) (h x).mem
    exact add_mem (i _) (Submodule.smul_mem _ _ (sub_mem (Finsupp.single_mem_supported _ _ (.inl rfl)) (i _)))
  · rintro y (rfl | i)
    · rw [val, self, div_mul_cancel₀ _ nz, sub_self]
    · rw [val, old y (by simp [i])]; simp only [g, (h _).eq y i]; simp
  · rw [val, old v (by simp), show g u (c, t) = g u (c, b) by simp [g, pot, spread_comm u, sp u (by simp)]]
    have : g u v ≠ 0 := z
    intro e; apply good.2; field_simp at e ⊢; linarith

end SteinbergForms.Filling.Stokes
