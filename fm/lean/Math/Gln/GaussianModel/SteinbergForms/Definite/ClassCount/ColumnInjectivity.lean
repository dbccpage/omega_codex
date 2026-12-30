import Gln.GaussianModel.SteinbergForms.Definite.Defs
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.WallRemoval
import Gln.GaussianModel.SteinbergForms.Unitary.Building.Kernel

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Building Finset Filter Topology MeasureTheory Module
open IsLattice (Periodic domain isFundamentalDomain)

variable [Datum] {e ψ : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ} {φ : G → ℝ}

theorem integrable_domain (h : Continuous φ) : IntegrableOn φ (domain deepToG) :=
  (h.continuousOn.integrableOn_compact (Howe.domain_spec deepToG).2.1).mono_set subset_closure

theorem exists_norm_le (h : Continuous φ) (p : Periodic deepToG φ) : ∃ C, ∀ x, ‖φ x‖ ≤ C :=
  let ⟨_, c, k⟩ := IsLattice.cocompact (d := deepToG)
  (c.exists_bound_of_continuousOn h.continuousOn).imp fun _ l x => (k x).elim fun γ m => p γ x ▸ l _ m

theorem integrable_mul (int : Integrable ψ) (h : Continuous φ) (p : Periodic deepToG φ) (y) : Integrable fun g => ψ (G.toGc g) * φ (y * g) :=
  let ⟨_, l⟩ := exists_norm_le h p
  (G.measurePreserving_toGc.integrable_comp_of_integrable int).mul_bdd (h.comp (continuous_const_mul y)).aestronglyMeasurable (.of_forall fun _ => l _)

theorem integral_kernel (a : Continuous ψ) (c : HasCompactSupport ψ) (h : Continuous φ) (p : Periodic deepToG φ) (y) :
    ∫ x in domain deepToG, kernel ψ (G.toGc x) (G.toGc y) * φ x = ∫ g, ψ (G.toGc g) * φ (y * g) := by
  have i := (integrable_mul (a.integrable_of_hasCompactSupport c) h p y).comp_mul_left y⁻¹
  rw [← integral_mul_left_eq_self (μ := volume) _ y⁻¹]
  simp only [mul_inv_cancel_left, map_mul, map_inv] at i ⊢
  have k : Continuous fun x => ψ ((G.toGc y)⁻¹ * G.toGc x) * φ x := (a.comp (G.continuous_toGc.const_mul _)).mul h
  have e (x) : kernel ψ (G.toGc x) (G.toGc y) * φ x = ∑' γ : deepToG.range, ψ ((G.toGc y)⁻¹ * G.toGc (γ • x)) * φ (γ • x) := by
    rw [← ((hasSum_kernel c ..).mul_right _).tsum_eq, ← (MonoidHom.ofInjective (IsLattice.injective (d := deepToG))).toEquiv.tsum_eq]
    exact tsum_congr fun γ => congrArg₂ _ (congrArg ψ (mul_assoc ..)) (p γ x).symm
  simp only [e]
  exact (integral_tsum (fun γ : deepToG.range => (k.comp (continuous_const_mul γ.1)).aestronglyMeasurable)
    (((isFundamentalDomain deepToG).lintegral_eq_tsum'' _).symm.trans_ne i.2.ne)).trans ((isFundamentalDomain deepToG).integral_eq_tsum'' _ i).symm

theorem of_columns (h : IsKernel f K) (p : ψ ∈ columns K) : (Continuous fun x => ψ (G.toGc x)) ∧ Periodic deepToG fun x => ψ (G.toGc x) := by
  induction p using Submodule.span_induction with
  | zero => exact ⟨continuous_const, fun _ _ => rfl⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun γ x => congr($(a.2 γ x) + $(b.2 γ x))⟩
  | smul r _ _ a => exact ⟨a.1.const_mul r, fun γ x => congr(r * $(a.2 γ x))⟩
  | mem _ p =>
    obtain ⟨y, rfl⟩ := p
    exact ⟨(of_finiteRank h.rank).1.comp (by fun_prop), fun γ x => tendsto_nhds_unique (h.lim.tendsto_at _)
      ((h.lim.tendsto_at (G.toGc x, y)).congr fun i => (kernel_mul_left (f i) ⟨_, γ.1, γ.2, rfl⟩ (G.toGc x) y).symm)⟩

def against (h : IsKernel f K) (c : Continuous φ) : Dual ℝ (columns K) where
  toFun ψ := ∫ x in domain deepToG, ψ.1 (G.toGc x) * φ x
  map_add' a b := (congrArg _ (funext fun _ => add_mul ..)).trans
    (integral_add (integrable_domain ((of_columns h a.2).1.mul c)) (integrable_domain ((of_columns h b.2).1.mul c)))
  map_smul' r _ := (congrArg _ (funext fun _ => mul_assoc ..)).trans (integral_const_mul r _)

variable (K) in
def column (y : LeafGroup) : columns K := ⟨fun x => K (x, y), Submodule.subset_span ⟨y, rfl⟩⟩

theorem restrict_harmonic {φ} (h : IsHarmonic φ) : (Continuous fun g => φ (g, 1)) ∧ Periodic deepToG fun g => φ (g, 1) :=
  ⟨h.continuous.comp (by fun_prop), fun γ x => (h.level _ (mem_faceStabiliser.2 fun j k _ => Hs.normStabiliser_le_stab k (γ.2 j trivial) : Γ.toSL γ.1 ∈ _) 1).symm.trans
    (by simpa [deepToG] using h.periodic γ.1 (x, 1))⟩

variable (e f K) in
structure Approx : Prop extends IsKernel f K where
  integrable : Integrable e
  near : Tendsto (fun i => ∫ u, |f i u - e u|) atTop (𝓝 0)

namespace Approx
variable (h : Approx e f K)
include h

theorem integral_eq (c : Continuous φ) (p : Periodic deepToG φ) (y) : against h.1 c (column K (G.toGc y)) = ∫ g, e (G.toGc g) * φ (y * g) := by
  obtain ⟨-, ⟨C, b⟩, -⟩ := of_finiteRank h.rank
  have d : Continuous fun x => (G.toGc x, G.toGc y) := by fun_prop
  refine tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence (F := fun i x => kernel (f i) (G.toGc x) (G.toGc y) * φ x) (l := atTop)
    (fun x => (C + 1) * ‖φ x‖) (.of_forall fun i => (((continuous_kernel (h.bump i).1 (h.bump i).2).comp d).mul c).aestronglyMeasurable) ?_
      (integrable_domain (by fun_prop)) (.of_forall fun x => (h.lim.tendsto_at (_, _)).mul_const _)) ?_
  · exact (Metric.tendstoUniformly_iff.1 h.lim 1 one_pos).mono fun i l => .of_forall fun x => norm_mul_le_of_le
      ((norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le (l (G.toGc x, G.toGc y)).le)).trans (add_le_add (b _) le_rfl)) le_rfl
  obtain ⟨B, l⟩ := exists_norm_le c p
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun i => ?_) (by simpa using h.near.mul_const B))
  have int := (h.bump i).1.integrable_of_hasCompactSupport (μ := volume) (h.bump i).2
  have k := (int.sub' h.integrable).abs.mul_const B
  rw [integral_kernel (h.bump i).1 (h.bump i).2 c p, ← integral_sub (integrable_mul int c p y) (integrable_mul h.integrable c p y), ← integral_mul_const]
  refine (norm_integral_le_of_norm_le (G.measurePreserving_toGc.integrable_comp_of_integrable k) (.of_forall fun g => ?_)).trans_eq
    (integral_map G.continuous_toGc.aemeasurable k.1).symm
  rw [← sub_mul]; exact norm_mul_le_of_le le_rfl (l _)

theorem finite_steinberg : FiniteDimensional ℝ (steinberg e) := by
  have := h.finite
  let V := (LinearMap.pi fun y : G => Dual.eval ℝ _ (column K (G.toGc y))).range
  have k (φ : steinberg e) : (fun g => φ.1 (g, 1)) ∈ V ∧ ∀ (γ : Γ) x, Γ.toSL γ * x.2 ∈ faceStabiliser .univ → φ.1 x = φ.1 (Γ.toG γ * x.1, 1) := by
    obtain ⟨φ, p⟩ := φ
    dsimp only
    induction p using Submodule.span_induction with
    | zero => exact ⟨V.zero_mem, fun _ _ _ => rfl⟩
    | add _ _ _ _ a b => exact ⟨V.add_mem a.1 b.1, fun γ x s => congr($(a.2 γ x s) + $(b.2 γ x s))⟩
    | smul r _ _ a => exact ⟨V.smul_mem r a.1, fun γ x s => congr(r * $(a.2 γ x s))⟩
    | mem _ p =>
      obtain ⟨φ, p, rfl⟩ := p
      have k := restrict_harmonic p
      refine ⟨⟨against h.1 k.1, funext fun y => (h.integral_eq k.1 k.2 y).trans (by simp)⟩, fun γ (x, y) s => congrArg _ (funext fun g => congrArg _ ?_)⟩
      exact (p.periodic γ _).symm.trans (by simpa [mul_assoc] using p.level (Γ.toG γ * x * g) s 1)
  refine .of_injective ((LinearMap.funLeft ℝ ℝ (·, 1) ∘ₗ (steinberg e).subtype).codRestrict V (k · |>.1))
    ((injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext (funext fun x => ?_))
  obtain ⟨γ, s⟩ := Γ.denseRange_toSL.exists_mem_open ((isOpen_stabs .univ).preimage (continuous_mul_const x.2)) ⟨x.2⁻¹, by simp⟩
  exact ((k φ).2 γ x s).trans congr($z.1 _)

theorem exists_points : ∃ s : Finset LeafGroup, #s ≤ finrank ℝ (steinberg e) ∧
    ∀ ψ ∈ columns K, ∀ φ, IsHarmonic φ → (∀ g, φ (g, 1) = ψ (G.toGc g)) → (∀ x ∈ s, ψ x = 0) → ∀ x, ψ x = 0 := by
  have := h.finite; have := h.finite_steinberg
  have c (ψ : columns K) := of_columns h.1 ψ.2
  have symm (a b) : against h.1 (c a).1 b = against h.1 (c b).1 a := integral_congr_ae (.of_forall fun _ => mul_comm ..)
  let T := LinearMap.pi fun y => against h.1 (c (column K (G.toGc y))).1
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun ψ z => by
    have e : against h.1 (c ψ).1 = 0 := LinearMap.ext_on Submodule.span_span_coe_preimage <| by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := G.toGc_surjective y
      exact (symm ..).trans (congrFun z y)
    have k := ((c ψ).1.ae_eq_iff_eq volume continuous_zero).1 <| Howe.ae_eq_of_prob (c ψ).2 (fun _ _ => rfl) <| Measure.ae_smul_measure
      (((integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (integrable_domain ((c ψ).1.mul (c ψ).1))).1 congr($e ψ)).mono fun _ => mul_self_eq_zero.1) _
    exact Subtype.ext (G.toGc_surjective.injective_comp_right k)
  let A := Submodule.span ℝ {ψ : columns K | ∃ φ, IsHarmonic φ ∧ ∀ g, φ (g, 1) = ψ.1 (G.toGc g)}
  obtain ⟨s, le, k⟩ := exists_separating A fun x => .proj x ∘ₗ (columns K).subtype
  refine ⟨s, (le.trans_eq (A.equivMapOfInjective T inj).finrank_eq).trans <| (Submodule.finrank_mono ?_).trans
    ((steinberg e).finrank_map_le (.funLeft ℝ ℝ fun g : G => (g, 1))), fun ψ m φ p e => k ⟨ψ, m⟩ (Submodule.subset_span ⟨φ, p, e⟩)⟩
  refine (Submodule.map_span_le ..).2 fun ψ ⟨φ, p, e⟩ => ⟨_, Submodule.subset_span ⟨φ, p, rfl⟩, funext fun y => ?_⟩
  exact .trans (by simp [e]) ((symm ..).trans (h.integral_eq (c ψ).1 (c ψ).2 y)).symm

end Approx
end SteinbergForms.Definite.Count
