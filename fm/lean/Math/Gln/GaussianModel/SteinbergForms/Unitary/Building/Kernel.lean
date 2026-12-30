import Gln.GaussianModel.SteinbergForms.Unitary.Building.Forms
import Gln.GaussianModel.SteinbergForms.Minors.AutomorphicKernelCocycle
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.CompactQuotient

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset Filter Topology MeasureTheory Function
open IsLattice (prob domain isFundamentalDomain)

theorem exists_points {X : Type} (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] : ∃ s : Finset X, ∀ f ∈ V, (∀ x ∈ s, f x = 0) → ∀ x, f x = 0 := by
  classical
  obtain ⟨s, -, h⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True) (fun s : Finset X => ⨅ x ∈ s, (LinearMap.proj x ∘ₗ V.subtype).ker) ⟨∅, trivial⟩
  exact ⟨s, fun f p z x => iInf₂_le (α := Submodule ℝ V) x (mem_insert_self x s) (@h (insert x s) trivial (biInf_mono (subset_insert x s)) ⟨f, p⟩ (by simpa))⟩

variable [Datum] {ψ : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ}

theorem hasSum_kernel (c : HasCompactSupport ψ) (g g') : HasSum (fun δ : deep.1.comap Γ.toSL => ψ (g'⁻¹ * Γ.toGc δ * g)) (kernel ψ g g') := by
  rw [kernel, ← tsum_eq_finsum (L := .unconditional _) (finite_terms c g g')]
  have k := (summable_of_hasFiniteSupport (L := .unconditional _) (finite_terms c g g')).hasSum
  let e : deep.1.comap Γ.toSL ≃ lattice := (Subgroup.equivMapOfInjective _ _ Γ.toGc_injective).toEquiv
  exact (e.hasSum_iff.2 k).congr_fun fun δ => congrArg (fun x => ψ (g'⁻¹ * x * g)) (Subgroup.coe_equivMapOfInjective_apply _ _ Γ.toGc_injective δ).symm

theorem hasSum_cosets (c : HasCompactSupport ψ) {w : Γ → ℝ} (level : deep.1.comap Γ.toSL ≤ periods w) {t : Finset Coset} (sub : ∀ γ, w γ ≠ 0 → ↑γ ∈ t) (g g') :
    HasSum (fun γ => ψ (shift g g' γ) * w γ) (∑ q ∈ t, kernel ψ g (q.out⁻¹ • g') * w q.out) := by
  classical
  have k (q : Coset) : HasSum (fun γ : Γ => if q = γ then ψ (shift g g' γ) * w γ else 0) (kernel ψ g (q.out⁻¹ • g') * w q.out) := by
    refine (((mul_right_injective q.out).comp Subtype.val_injective).hasSum_iff fun γ z => ite_eq_right_iff.2 fun e =>
      (z ⟨⟨_, QuotientGroup.eq.1 (q.out_eq'.trans e)⟩, by simp⟩).elim).1 (((hasSum_kernel c ..).mul_right _).congr_fun fun δ => ?_)
    simp [QuotientGroup.mk_mul_of_mem _ δ.2, level δ.2 _, shift, SteinbergForms.Lam.smul_G, mul_assoc]
  refine (hasSum_sum fun q _ => k q).congr_fun fun γ => ?_
  by_cases z : w γ = 0 <;> simp [*]

theorem mean_kernel (h : Continuous ψ) (c : HasCompactSupport ψ) (y) :
    ∫ x, kernel ψ (G.toGc x) y ∂prob deepToG = (volume (domain deepToG))⁻¹.toReal * ∫ u, ψ u := by
  have int := (h.integrable_of_hasCompactSupport (μ := volume) c).comp_mul_left y⁻¹
  have i := G.measurePreserving_toGc.integrable_comp_of_integrable int
  have e (x) : kernel ψ (G.toGc x) y = ∑' γ : deepToG.range, ψ (y⁻¹ * G.toGc (γ • x)) := by
    rw [← (hasSum_kernel c ..).tsum_eq, ← (MonoidHom.ofInjective (IsLattice.injective (d := deepToG))).toEquiv.tsum_eq]
    exact tsum_congr fun _ => congrArg ψ (mul_assoc ..)
  rw [← integral_mul_left_eq_self ψ y⁻¹, ← G.measurePreserving_toGc.map_eq, integral_map G.continuous_toGc.aemeasurable int.1, prob, integral_smul_measure]
  simp only [e]
  exact congrArg _ <| (integral_tsum (fun γ : deepToG.range => (h.comp ((G.continuous_toGc.comp (continuous_const_mul γ.1)).const_mul _)).aestronglyMeasurable)
    (((isFundamentalDomain deepToG).lintegral_eq_tsum'' _).symm.trans_ne i.2.ne)).trans ((isFundamentalDomain deepToG).integral_eq_tsum'' _ i).symm

theorem of_finiteRank (h : K ∈ finiteRank) : Continuous K ∧ (∃ C, ∀ g, |K g| ≤ C) ∧ ∃ V : Submodule ℝ (LeafGroup → ℝ), V.FG ∧ ∀ y, (fun x => K (x, y)) ∈ V := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u, v⟩, rfl⟩ := h
    exact ⟨by fun_prop, ⟨_, fun _ => norm_mul_le_of_le (u.norm_coe_le_norm _) (v.norm_coe_le_norm _)⟩, _, Submodule.fg_span_singleton ⇑u,
      fun y => Submodule.mem_span_singleton.2 ⟨v y, funext fun _ => mul_comm ..⟩⟩
  | zero => exact ⟨continuous_zero, ⟨0, by simp⟩, ⊥, Submodule.fg_bot, fun _ => rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨a, ⟨_, c⟩, _, u, p⟩, b, ⟨_, d⟩, _, v, q⟩ := And.intro a b
    exact ⟨a.add b, ⟨_, fun g => (abs_add_le ..).trans (add_le_add (c g) (d g))⟩, _, u.sup v, fun y => Submodule.add_mem_sup (p y) (q y)⟩
  | smul r _ _ a =>
    obtain ⟨a, ⟨C, c⟩, V, u, p⟩ := a
    exact ⟨a.const_smul r, ⟨|r| * C, fun g => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, c]⟩, V, u, fun y => V.smul_mem r (p y)⟩

variable (f K) in
structure IsKernel : Prop where
  rank : K ∈ finiteRank
  bump (i) : Continuous (f i) ∧ HasCompactSupport (f i)
  zero : Tendsto (fun i => ∫ u, f i u) atTop (𝓝 0)
  lim : TendstoUniformly (fun i g => kernel (f i) g.1 g.2) K atTop

variable (K) in
def columns : Submodule ℝ (LeafGroup → ℝ) := .span ℝ (.range fun y x => K (x, y))

namespace IsKernel

theorem swap (h : IsKernel f K) : IsKernel (fun i u => f i u⁻¹) (K ∘ Prod.swap) where
  rank := (Submodule.span_le (p := finiteRank.comap (.funLeft ℝ ℝ Prod.swap))).2
    (Set.range_subset_iff.2 fun w => Submodule.subset_span ⟨w.swap, funext fun _ => mul_comm ..⟩) h.rank
  bump i := ⟨(h.bump i).1.comp continuous_inv, (h.bump i).2.comp_homeomorph (.inv LeafGroup)⟩
  zero := h.zero.congr fun _ => (integral_inv_eq_self ..).symm
  lim := by
    convert h.lim.comp Prod.swap using 3 with i g
    exact .trans (by simp [kernel, mul_assoc]) (finsum_comp_equiv (Equiv.inv lattice))

theorem finite (h : IsKernel f K) : FiniteDimensional ℝ (columns K) := by
  obtain ⟨V, u, p⟩ := (of_finiteRank h.rank).2.2
  have := Module.Finite.iff_fg.2 u
  exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 p))

theorem mean_eq (h : IsKernel f K) (p : ψ ∈ columns K) : Integrable (fun x => ψ (G.toGc x)) (prob deepToG) ∧ ∫ x, ψ (G.toGc x) ∂prob deepToG = 0 := by
  induction p using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, (integral_add a.1 b.1).trans (by simp [a.2, b.2])⟩
  | smul r _ _ a => exact ⟨a.1.smul r, by simp [integral_const_mul, a.2]⟩
  | mem _ p =>
    obtain ⟨y, rfl⟩ := p
    obtain ⟨c, ⟨C, b⟩, -⟩ := of_finiteRank h.rank
    have d : Continuous fun x => (G.toGc x, y) := by fun_prop
    refine ⟨.of_bound (c.comp d).aestronglyMeasurable C (.of_forall fun _ => b _), tendsto_nhds_unique
      (tendsto_integral_filter_of_norm_le_const (F := fun i x => kernel (f i) (G.toGc x) y) (l := atTop)
        (.of_forall fun i => ((continuous_kernel (h.bump i).1 (h.bump i).2).comp d).aestronglyMeasurable) ⟨C + 1, ?_⟩ (.of_forall fun x => h.lim.tendsto_at (_, y))) ?_⟩
    · exact (Metric.tendstoUniformly_iff.1 h.lim 1 one_pos).mono fun i l => .of_forall fun x =>
        (norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le (l (G.toGc x, y)).le)).trans (add_le_add (b _) le_rfl)
    · simpa only [mean_kernel (h.bump _).1 (h.bump _).2, mul_zero] using h.zero.const_mul _

end IsKernel

end SteinbergForms.Unitary.Building
