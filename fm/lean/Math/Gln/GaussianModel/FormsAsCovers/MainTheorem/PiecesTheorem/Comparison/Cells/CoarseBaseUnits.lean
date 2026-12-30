import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoVarietyAlgebra

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Filter NumberField
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (IsGauss RankOne step)

variable {P P₀ : Type} [Divisors P] [D : Divisors P₀] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {c₀ : P₀ → Chain n} {c : P → Chain n}

def Only (_ : Submodule ℝ (P₀ → ℝ)) := P₀

instance (U : Submodule ℝ (P₀ → ℝ)) : Divisors (Only U) := { D with units := U ⊓ units P₀, unit_mem m := D.unit_mem m.2 }

theorem IsAbove.only {ℓ} (h : IsAbove c₀ c ℓ) (U : Submodule ℝ (P₀ → ℝ)) : IsAbove (P₀ := Only U) c₀ c ℓ := ⟨(h.1 ·.2), h.2, h.3, h.4, h.5, h.6, h.7⟩

variable [NeZero n] [IsGauss (Fld n)] [RankOne n]

variable (n) in
theorem exists_fibres : ∃ (s : Finset (GaussianFoundations.Ideles.Place (Fld n))) (w : _ → ℝ), 0 ≤ w ∧ ∀ {P : Type} (c : P → Chain n), (∀ p, (c p).IsFixed) →
    (fun p => (c p).fieldAnomaly (Graph.JointVariety.two n)) = ∑ 𝔭 ∈ s, w 𝔭 • Summit.Cover.leg c 𝔭 - (Real.log 2 * fdeg n) • fast c := by
  have fin := FinitePlace.hasFiniteMulSupport (Graph.JointVariety.two n).ne_zero |>.preimage (f := FinitePlace.mk (K := Fld n)) fun _ _ _ _ => FinitePlace.mk_eq_iff.1
  refine ⟨fin.toFinset, fun 𝔭 => -Real.log (FinitePlace.mk 𝔭 (Graph.JointVariety.two n).1) / step 𝔭, fun 𝔭 => div_nonneg (neg_nonneg.2 (Real.log_nonpos (by positivity)
    (by rw [show (Graph.JointVariety.two n).1 = (2 : ℕ) by simp [Graph.JointVariety.two]]; simpa only [map_natCast, FinitePlace.mk_apply] using FinitePlace.norm_le_one (Fld n) 𝔭 (2 : ℕ)))) Graph.GraphBandOrders.step_pos.le, fun c fixed => funext fun p => ?_⟩
  have := FormsAsCovers.Cover.Link.field_degree_pos (n := n); have := Graph.GraphBandOrders.step_pos (v := (c p).prime)
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (c p).prime (fun _ _ ne => by simp [Summit.Cover.leg, Chain.zFin_of_ne _ ne]) fun m => by
    simp [show FinitePlace.mk (c p).prime (Graph.JointVariety.two n).1 = 1 from not_not.1 (mt fin.mem_toFinset.2 m)], (fixed p).fieldAnomaly_eq,
    show (c p).place (Graph.JointVariety.two n).1 = 2 by simpa [Graph.JointVariety.two] using InfinitePlace.map_natCast (c p).place 2]
  simp only [Pi.smul_apply, smul_eq_mul, Summit.Cover.leg, fast]; field_simp

theorem exists_pencils_of (fixed : ∀ p, (c₀ p).IsFixed) (a : (fun p => (c₀ p).fieldAnomaly (Graph.JointVariety.two n)) ∈ units P₀)
    (b : (fun p => (c₀ p).fieldMirror.fieldAnomaly (Graph.JointVariety.two n)) ∈ units P₀) : ∃ u v, ArePencils c₀ u v := by
  obtain ⟨s, w, pos, eq⟩ := exists_fibres n
  have d := FormsAsCovers.Cover.Link.field_degree_pos (n := n); have two := Real.log_pos one_lt_two
  let z {P : Type} (c : P → Chain n) := fast c - (Real.log 2 * fdeg n)⁻¹ • ∑ 𝔭 ∈ s, w 𝔭 • Summit.Cover.leg c 𝔭
  have unit {c : P₀ → Chain n} (f : ∀ p, (c p).IsFixed) (m : (fun p => (c p).fieldAnomaly (Graph.JointVariety.two n)) ∈ units P₀) : z c ∈ units P₀ := by
    have := Submodule.smul_mem _ (Real.log 2 * fdeg n)⁻¹ (neg_mem m)
    rwa [eq c f, neg_sub, smul_sub, inv_smul_smul₀ (by positivity)] at this
  have part {P : Type} [Divisors P] (c : P → Chain n) : (z c)⁺ = fast c := funext fun p => by
    simp only [z, Pi.posPart_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases e : (c p).z = 0
    · rw [fast_eq.2 e, posPart_eq_zero, sub_nonpos]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun 𝔭 _ => mul_nonneg (pos 𝔭) (Summit.Cover.leg_nonneg c 𝔭 p))
    simpa [fun 𝔭 => (Summit.Cover.leg_nonneg c 𝔭 p).eq_or_lt'.resolve_right (e <| Summit.Cover.sharp_of_leg ·)] using! div_nonneg (c p).z_nonneg d.le
  refine ⟨⟨_, unit fixed a⟩, (fdeg n : ℝ) • ⟨_, unit (fixed · |>.isFixed_fieldMirror) b⟩, fun {P _ c ℓ} l t pos => ?_⟩
  have smul {t : ℝ} (p : 0 ≤ t) (u : P → ℝ) : (t • u)⁺ = t • u⁺ := funext fun _ => by simp [posPart_def, mul_max_of_nonneg _ _ p]
  have e {P : Type} (c : P → Chain n) : fast (c · |>.fieldMirror) = (fdeg n : ℝ)⁻¹ • slow c := funext fun _ => by simp [fast, slow, Chain.fieldMirror_z, inv_mul_eq_div]
  have x : ℓ (z c₀) = z c := by simp only [z, map_sub, map_smul, map_sum, l.leg, l.poles]
  have y : ℓ (z (c₀ · |>.fieldMirror)) = z (c · |>.fieldMirror) := by simp only [z, e, map_sub, map_smul, map_sum, l.leg', l.poles]
  simp only [smul (inv_nonneg.2 pos.le), smul_inv_smul₀ pos.ne', Submodule.coe_smul, ℓ.map_smul, x, y, smul d.le, part, e, smul_inv_smul₀ d.ne', and_self]

end FormsAsCovers.Summit.Fibres.Finer
