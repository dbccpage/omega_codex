import Gln.GaussianModel.RationalPoints.Height.LineBundles
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule Lin.Sub
variable {k : Type} [Field k] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {L : Lin} [World L] [Module k L.M] [Scalars k L]

variable (k L) in
structure Gauge where
  toFun {ι : Type} [Finite ι] : L.Sub ι → ℝ
  bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = 0
  prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Bdl X → Bdl Y → toFun (X.prod Y) = toFun X + toFun Y
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {X : L.Sub ι} : Bdl X → toFun (X ⊓ scalarKer f) + toFun (X.scalarMap₂ f) ≤ toFun X

variable (k L) in
def plain : Gauge k L := ⟨ht, ht_bot, ht_prod, fun f _ => ht_kexact f⟩

open Classical in
def Gauge.system (H : Gauge k L) (P : Point k L) (U : Submodule k (M k → k)) : ℝ :=
  if h : U.FG then H.toFun (P (ray fun f : h.choose => f.1)) else 0

theorem exists_matrix {σ : ι → M k → k} {τ : κ → M k → k} (h : ∀ a, τ a ∈ span k (Set.range σ)) :
    ∃ f : Matrix κ ι k, ∀ p (c : k), (act f fun i => c * σ i p) = fun a => c * τ a p := by
  have := Fintype.ofFinite ι
  choose f hf using fun a => (mem_span_range_iff_exists_fun k).1 (h a)
  exact ⟨.of f, fun p c => by simp [act_eq, ← hf, Finset.mul_sum, mul_left_comm]⟩

namespace Gauge
variable [Ground k] (H : Gauge k L) {P : Point k L} {U U₁ U₂ U₃ : Submodule k (M k → k)} {σ : ι → M k → k} {τ : κ → M k → k}

theorem exists_system (P : Point k L) (h : Free U) :
    ∃ (ι : Type) (_ : Finite ι) (σ : ι → M k → k), span k (Set.range σ) = U ∧ H.system P U = H.toFun (P (ray σ)) :=
  ⟨h.fg.choose, inferInstance, (·.1), by simpa using h.fg.choose_spec, by simp only [system, h.fg, dite_true]⟩

variable (hP : Bdl (P line))
include hP

theorem pull_exact {E K : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)} (f : Matrix κ ι k) (h : IsBundle E) (h' : IsBundle F)
    (e : ∀ p, act f '' (E p : Set (ι → k)) = F p) (e' : ∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) : H.toFun (P K) + H.toFun (P F) ≤ H.toFun (P E) := by
  convert H.exact f (bundle_pull_of_line hP E)
  · ext x; simp [P.kernel f h (isBundle_kernel f h h' e e') e']
  · exact SetLike.coe_injective (P.image f h h' e).symm

theorem ray_le (h : Free (span k (Set.range σ))) (h' : Free (span k (Set.range τ))) (l : span k (Set.range τ) ≤ span k (Set.range σ)) :
    H.toFun (P (ray τ)) ≤ H.toFun (P (ray σ)) := by
  obtain ⟨f, hf⟩ := exists_matrix fun a => l (subset_span ⟨a, rfl⟩)
  have := H.pull_exact hP (K := fun _ => ⊥) f h.isBundle h'.isBundle (fun p => by ext; simp [mem_ray, hf]) fun p v => by
    refine ⟨by simp +contextual, fun ⟨m, z⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := mem_ray.1 m
    obtain ⟨a, n⟩ := h'.exists_ne p
    have : c = 0 := by simpa [hf, n] using congrFun z a
    simp [this, Pi.zero_def]
  rwa [pull_bot, H.bot, zero_add] at this

theorem system_eq (h : Free U) (e : span k (Set.range σ) = U) : H.system P U = H.toFun (P (ray σ)) := by
  obtain ⟨κ, _, τ, e', q⟩ := H.exists_system P h
  exact q.trans ((H.ray_le hP (e ▸ h) (e' ▸ h) (e'.trans e.symm).le).antisymm (H.ray_le hP (e' ▸ h) (e ▸ h) (e.trans e'.symm).le))

theorem system_mono (h₁ : Free U₁) (h₂ : Free U₂) (l : U₁ ≤ U₂) : H.system P U₁ ≤ H.system P U₂ := by
  obtain ⟨ι, _, σ, rfl, e₁⟩ := H.exists_system P h₁
  obtain ⟨κ, _, τ, rfl, e₂⟩ := H.exists_system P h₂
  rw [e₁, e₂]; exact H.ray_le hP h₂ h₁ l

theorem system_pencil {a b : M k → k} (h : Free U) (h₁ : Free U₁) (h₂ : Free U₂) (h₃ : Free U₃) (e : (k ∙ a) * U₁ ⊔ (k ∙ b) * U₂ = U)
    (l₁ : ∀ f ∈ U₃, b * f ∈ U₁) (l₂ : ∀ f ∈ U₃, a * f ∈ U₂) : H.system P U + H.system P U₃ ≤ H.system P U₁ + H.system P U₂ := by
  obtain ⟨ι, _, σ, rfl, e₁⟩ := H.exists_system P h₁
  obtain ⟨κ, _, τ, rfl, e₂⟩ := H.exists_system P h₂
  obtain ⟨μ, _, ρ, rfl, e₃⟩ := H.exists_system P h₃
  obtain ⟨f, hf⟩ := exists_matrix fun i => l₁ _ (subset_span ⟨i, rfl⟩)
  obtain ⟨g, hg⟩ := exists_matrix fun i => l₂ _ (subset_span ⟨i, rfl⟩)
  replace e : span k (Set.range (Sum.elim (a * σ ·) (b * τ ·))) = U := by
    rw [← e, Set.Sum.elim_range, span_union, span_mul_span, span_mul_span, Set.singleton_mul, Set.singleton_mul, ← Set.range_comp, ← Set.range_comp]; rfl
  have ab (p) : ∃ u v, u * a p + v * b p = 1 := by
    obtain ⟨i | i, n⟩ := (e ▸ h).exists_ne p
    · exact ⟨(a p)⁻¹, 0, by simp [left_ne_zero_of_mul n]⟩
    · exact ⟨0, (b p)⁻¹, by simp [left_ne_zero_of_mul n]⟩
  rw [e₁, e₂, e₃, H.system_eq hP h e, ← H.prod (bundle_pull_of_line hP (ray σ)) (bundle_pull_of_line hP _), ← P.prod (G := fun p => submoduleDirectSum (ray σ p) (ray τ p)) h₁.isBundle h₂.isBundle fun _ _ => .rfl]
  refine H.pull_exact hP (f.fromCols (-g)) (isBundle_iff.2 (h₁.subbundle.subbundle_directSum h₂.subbundle)) h₃.isBundle (fun p => Set.ext fun w => ⟨?_, fun m => ?_⟩) fun p w => ⟨fun m => ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    obtain ⟨⟨c, hc⟩, d, hd⟩ := (mem_submoduleDirectSum.1 m).imp mem_ray.1 mem_ray.1
    exact mem_ray.2 ⟨c * b p - d * a p, by ext; simp [← hc, ← hd, hf, hg]; ring⟩
  · obtain ⟨c, rfl⟩ := mem_ray.1 m
    obtain ⟨u, v, e⟩ := ab p
    refine ⟨Sum.elim (fun i => c * v * σ i p) fun i => -(c * u) * τ i p, ⟨mem_ray.2 ⟨_, rfl⟩, mem_ray.2 ⟨_, rfl⟩⟩, ?_⟩
    ext i; simp only [act_fromCols, Sum.elim_inl, Sum.elim_inr, neg_act, hf, hg]; simp; linear_combination c * ρ i p * e
  · obtain ⟨c, rfl⟩ := mem_ray.1 m
    simp only [mem_submoduleDirectSum, act_fromCols, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply, ← mul_assoc, neg_act, hf, hg]
    exact ⟨⟨mem_ray.2 ⟨_, rfl⟩, mem_ray.2 ⟨_, rfl⟩⟩, by ext; simp; ring⟩
  · rintro ⟨m, z⟩
    obtain ⟨⟨c, hc⟩, d, hd⟩ := (mem_submoduleDirectSum.1 m).imp mem_ray.1 mem_ray.1
    obtain ⟨i, n⟩ := h₃.exists_ne p
    obtain ⟨u, v, e⟩ := ab p
    replace z : c * b p = d * a p := mul_right_cancel₀ n (by have := congrFun z i; simp [← hc, ← hd, hf, hg] at this; linear_combination this)
    refine mem_ray.2 ⟨u * c + v * d, funext ?_⟩
    rintro (i | i)
    · rw [← congrFun hc i]; simp; linear_combination σ i p * (c * e - v * z)
    · rw [← congrFun hd i]; simp; linear_combination τ i p * (d * e + u * z)

end Gauge
end GaussianFoundations.Points.Height
