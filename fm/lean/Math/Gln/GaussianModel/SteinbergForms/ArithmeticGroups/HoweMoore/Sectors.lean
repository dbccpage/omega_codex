import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module

noncomputable section

namespace SteinbergForms.Howe

open Filter Topology Submodule Function
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable (K : Type*) {V E : Type*} [NormedField K] [AddCommGroup V] [Module K V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (ρ : AddChar V (E →ₗᵢ[ℝ] E)) {u v w : V} {x y : E} {g : E →ₗᵢ[ℝ] E}

def fixed (v : V) : Submodule ℝ E where
  carrier := {x | ∀ t : K, ‖t‖ ≤ 1 → ρ (t • v) x = x}
  zero_mem' := by simp
  add_mem' a b t h := by rw [map_add, a t h, b t h]
  smul_mem' c _ a t h := by rw [map_smul, a t h]

instance : CompleteSpace (fixed K ρ v) := IsClosed.completeSpace_coe (s := {x | ∀ t : K, ‖t‖ ≤ 1 → ρ (t • v) x = x}) (hs := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (ρ _).continuous continuous_id)

abbrev sector (v w : V) : Submodule ℝ E := (⨆ c : Kˣ, fixed K ρ (c.1 • v) ⊓ (fixed K ρ (c.1 • w))ᗮ).topologicalClosure

variable {K} in
structure Shears (g : E →ₗᵢ[ℝ] E) (v w : V) (t : K) : Prop where
  onto : Surjective g
  moves (c : K) (x) : ρ (c • (v + t • w)) (g x) = g (ρ (c • v) x)
  fixes (c : K) (x) : ρ (c • w) (g x) = g (ρ (c • w) x)

variable {K ρ}

local notation "P" v:max => Submodule.starProjection (fixed K ρ v)

theorem map_mem_fixed (h : ∀ (c : K) x, ρ (c • w) (g x) = g (ρ (c • v) x)) (c : K) : g x ∈ fixed K ρ (c • w) ↔ x ∈ fixed K ρ (c • v) :=
  forall₂_congr fun t _ => by simp only [smul_smul, h, g.map_eq_iff]

theorem proj_map (s : Surjective g) (h : ∀ (c : K) x, ρ (c • w) (g x) = g (ρ (c • v) x)) (c : K) (x) : (P (c • w)) (g x) = g ((P (c • v)) x) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero ((map_mem_fixed h c).2 (starProjection_apply_mem ..)) (s.forall.2 fun y m => ?_)
  rw [← map_sub, g.inner_map_map, starProjection_inner_eq_zero _ _ ((map_mem_fixed h c).1 m)]

theorem proj_mem_fixed (h : x ∈ fixed K ρ v) (w) : (P w) x ∈ fixed K ρ v := fun t l => by
  have k (a b x) : ρ a (ρ b x) = ρ (a + b) x := by rw [ρ.map_add_eq_mul]; rfl
  have := proj_map (ρ := ρ) (g := ρ (t • v)) (v := w) (w := w) (fun y => ⟨ρ (-(t • v)) y, by simp [k]⟩) (by simp [k, add_comm]) (1 : K) x
  rwa [one_smul, h t l, eq_comm] at this

theorem fixed_le {a : K} (h : ‖a‖ ≤ 1) : fixed K ρ v ≤ fixed K ρ (a • v) := fun x m t l => by
  rw [smul_smul, m _ (by simpa using norm_mul_le_of_le l h)]

theorem fixed_anti {a b : K} (ne : b ≠ 0) (h : ‖a‖ ≤ ‖b‖) : fixed K ρ (b • v) ≤ fixed K ρ (a • v) := by
  simpa [smul_smul, ne] using fixed_le (ρ := ρ) (v := b • v) (a := a / b) (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))

theorem inner_proj {W : Submodule ℝ E} [W.HasOrthogonalProjection] (h : x ∈ W) (y) : ⟪x, W.starProjection y⟫ = ⟪x, y⟫ := by
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 h]

theorem inner_proj_of_fixed (p : x ∈ fixed K ρ v) (q : y ∈ fixed K ρ w) (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (e : u = a • v + b • w) :
    ⟪(P u) x, y⟫ = ⟪x, y⟫ := by
  rw [← inner_proj p, ← inner_proj (proj_mem_fixed p u), inner_starProjection_left_eq_right, (fixed K ρ u).starProjection_eq_self_iff.2 fun t l => ?_]
  rw [e, smul_add, ρ.map_add_eq_mul, LinearIsometry.coe_mul, comp_apply, fixed_le hb (proj_mem_fixed q v) t l, fixed_le ha (starProjection_apply_mem ..) t l]

theorem Shears.inner_sector {t : K} (s : Shears ρ g v w t) (l : 1 ≤ ‖t‖) (p : x ∈ sector K ρ v w) (q : y ∈ sector K ρ v w) : ⟪g x, y⟫ = 0 := by
  have ne := norm_pos_iff.1 (one_pos.trans_le l)
  have k {a b : K} (h : ‖a‖ ≤ ‖b‖) : ‖a / b / t‖ ≤ 1 := by
    simpa using div_le_one_of_le₀ ((div_le_one_of_le₀ h (norm_nonneg _)).trans l) (norm_nonneg _)
  suffices h : (⨆ c : Kˣ, fixed K ρ (c.1 • v) ⊓ (fixed K ρ (c.1 • w))ᗮ).map g.toLinearMap ⟂ ⨆ c : Kˣ, fixed K ρ (c.1 • v) ⊓ (fixed K ρ (c.1 • w))ᗮ by
    simpa using map_mem_closure₂ (f := fun x y => ⟪g x, y⟫) (u := {0}) (by fun_prop) p q fun x p y q => h.inner_eq (mem_map_of_mem p) q
  simp only [Submodule.map_iSup, isOrtho_iSup_left, isOrtho_iSup_right]
  refine fun b a => isOrtho_iff_inner_eq.2 ?_
  rintro _ ⟨x, ⟨p, p'⟩, rfl⟩ y ⟨q, q'⟩
  replace p := (map_mem_fixed s.moves _).2 p
  show ⟪g x, y⟫ = 0
  obtain h | h := le_total ‖a.1‖ ‖b.1‖
  · rw [← inner_proj_of_fixed (u := a.1 • w) p q (a / a / t) (-(a / b / t)) (k le_rfl) (by rw [norm_neg]; exact k h) (by match_scalars <;> field [a.ne_zero, b.ne_zero]),
      proj_map s.onto s.fixes, (starProjection_apply_eq_zero_iff _).2 p']
    simp
  · rw [real_inner_comm, ← inner_proj_of_fixed (u := b.1 • w) q p (-(b / b / t)) (b / a / t) (by rw [norm_neg]; exact k le_rfl) (k h)
      (by match_scalars <;> field [a.ne_zero, b.ne_zero]), (starProjection_apply_eq_zero_iff _).2 q', inner_zero_left]

theorem proj_mem_of_outside (h : x ∈ (sector K ρ v w)ᗮ) {c : K} (ne : c ≠ 0) : (P (c • v)) x ∈ fixed K ρ (c • w) := by
  have p := starProjection_apply_mem (fixed K ρ (c • v)) x
  have a := sub_mem p (proj_mem_fixed p (c • w))
  have b := (fixed K ρ (c • w)).sub_starProjection_mem_orthogonal ((P (c • v)) x)
  rw [← starProjection_eq_self_iff, eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, inner_proj a,
    h _ (le_topologicalClosure _ (mem_iSup_of_mem (.mk0 c ne) ⟨a, b⟩)), inner_left_of_mem_orthogonal (starProjection_apply_mem ..) b, sub_zero]

theorem tendsto_proj {U : ℕ → Submodule ℝ E} [∀ k, (U k).HasOrthogonalProjection] (m : Monotone U) (h : x ∈ (⨆ k, U k).topologicalClosure) :
    Tendsto (fun k => (U k).starProjection x) atTop (𝓝 x) := by
  simpa only [starProjection_eq_self_iff.2 h] using starProjection_tendsto_closure_iSup U m x

variable [IsUltrametricDist K]

theorem exists_fixed {ε : ℝ} (h : ∀ t : K, ‖t‖ ≤ 1 → dist (ρ (t • v) x) x ≤ ε) : ∃ z ∈ fixed K ρ v, dist z x ≤ ε := by
  let C := ⋂ (t : K) (_ : ‖t‖ ≤ 1), ρ (t • v) ⁻¹' Metric.closedBall x ε
  have c : Convex ℝ C := convex_iInter₂ fun t _ => (convex_closedBall x ε).linear_preimage (ρ _).toLinearMap
  obtain ⟨z, m, e⟩ := exists_norm_eq_iInf_of_complete_convex ⟨x, Set.mem_iInter₂.2 h⟩
    (isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall.preimage (ρ _).continuous).isComplete c 0
  refine ⟨z, fun t l => ?_, by simpa using Set.mem_iInter₂.1 m 0⟩
  have := (norm_eq_iInf_iff_real_inner_le_zero c m).1 e (ρ (t • v) z) <| Set.mem_iInter₂.2 fun s k => by
    simpa [add_smul, ρ.map_add_eq_mul] using Set.mem_iInter₂.1 m (s + t) ((IsUltrametricDist.norm_add_le_max ..).trans (max_le k l))
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
  rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero, ← sq_nonpos_iff, norm_sub_sq_real, LinearIsometry.norm_map]
  linarith

theorem Shears.inner_outside {r : K} (s : Shears ρ g w v r) (l : 1 < ‖r‖) (cont : Tendsto (fun t : K => ρ (t • v) x) (𝓝 0) (𝓝 x))
    (o : ∀ z, (∀ t : K, ρ (t • v) z = z) → ⟪z, x⟫ = 0) (p : x ∈ (sector K ρ v w)ᗮ) (q : y ∈ (sector K ρ v w)ᗮ) : ⟪g x, y⟫ = 0 := by
  have ne := norm_pos_iff.1 (one_pos.trans l)
  let f (c : K) := ⟪g ((P (c • v)) x), y⟫
  have step {c : K} (h : c ≠ 0) : f (c * r) = f c := by
    have le : fixed K ρ ((c * r) • v) ≤ fixed K ρ (c • v) := fixed_anti (mul_ne_zero h ne) (by rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) l.le)
    have := inner_proj_of_fixed (u := (c * r) • v) ((map_mem_fixed s.moves c).2 (proj_mem_of_outside p h)) (proj_mem_of_outside q h) 1 (-1)
      (by simp) (by simp) (by module)
    simp only [f, ← proj_map s.onto s.fixes] at this ⊢
    rwa [inner_proj (le (starProjection_apply_mem ..)), inner_proj (starProjection_apply_mem ..), ← ContinuousLinearMap.comp_apply,
      starProjection_comp_starProjection_of_le le] at this
  have small : Tendsto (fun k : ℕ => (P (r⁻¹ ^ k • v)) x) atTop (𝓝 x) := by
    have i : ‖r⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ l
    refine tendsto_proj (fun a b h => fixed_anti (by simp [ne]) (by simpa only [norm_pow] using pow_le_pow_of_le_one (norm_nonneg _) i.le h))
      ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_)
    obtain ⟨δ, d, h⟩ := Metric.tendsto_nhds_nhds.1 cont ε pos
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one d i
    refine (exists_fixed (K := K) (ρ := ρ) (v := r⁻¹ ^ k • v) fun t e => ?_).imp fun z m => ⟨mem_iSup_of_mem k m.1, m.2⟩
    rw [smul_smul]
    exact (h (by rw [dist_zero_right]; exact (norm_mul_le_of_le e (norm_pow ..).le).trans_lt (by rwa [one_mul]))).le
  have large : Tendsto (fun k : ℕ => (P (r ^ k • v)) x) atTop (𝓝 0) := by
    have := tendsto_proj (U := fun k => (fixed K ρ (r ^ k • v))ᗮ) (x := x)
      (fun a b h => orthogonal_le (fixed_anti (by simp [ne]) (by simpa using pow_le_pow_right₀ l.le h))) <| by
        simp only [← orthogonal_orthogonal_eq_closure, ← iInf_orthogonal, orthogonal_orthogonal]
        refine fun z m => o z fun t => ?_
        obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt ‖t‖ l
        simpa using fixed_anti (a := t) (pow_ne_zero k ne) (by simpa using lt.le) ((mem_iInf _).1 m k) 1
    simpa using this.const_sub x
  have c : Continuous fun x => ⟪g x, y⟫ := by fun_prop
  have a : f 1 = ⟪g x, y⟫ := tendsto_const_nhds_iff.1 <| ((c.tendsto _).comp small).congr fun k => show f (r⁻¹ ^ k) = _ by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [← step (by simp [ne]), pow_succ, inv_mul_cancel_right₀ ne, ih]
  have b : f 1 = ⟪g 0, y⟫ := tendsto_const_nhds_iff.1 <| ((c.tendsto _).comp large).congr fun k => show f (r ^ k) = _ by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ, step (by simp [ne]), ih]
  simpa [a] using b

end SteinbergForms.Howe
