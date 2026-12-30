import Gln.PadicHodgeTheory.PeriodRings.KummerTower
import Gln.PadicHodgeTheory.PeriodRings.MonodromyTheorem
import Gln.PadicHodgeTheory.PeriodRings.LogarithmEigenvectors

open WittVector Polynomial
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]
  {U : Subgroup (GalK K)} (hU : IsOpen (U : Set (GalK K)))

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

include hU

theorem exists_monic_of_fixed {x : DeRhamPeriodRingPlus₂ p 𝒪} (hx : ∀ g ∈ U ⊓ inertia O K, deRhamPlusAction p 𝒪 g x = x) :
    ∃ (k : ℕ) (f : (Ainf p 𝒪)[X]), f.Monic ∧ (∀ i n, (f.coeff i).coeff n ∈ kap p O K) ∧
      f.eval₂ (iota p 𝒪) (p ^ k * x) = 0 := by
  obtain ⟨ϖ, E, hK⟩ := exists_isKummer (p := p) (O := O) U hU
  let T : Subring (Ainf p 𝒪) := (K0 p O K).comap (ιb p 𝒪 𝐂)
  have hT : ∀ a ∈ T, ∀ g ∈ inertia O K, ainfGaloisAction g a = a := fun a ha g hg =>
    ιb_injective ((smul_ιb g a).symm.trans (smul_K0 hg ha))
  letI : Algebra T 𝐂 := ((theta p 𝒪 𝐂).comp T.subtype).toAlgebra
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖thetaP p 𝒪 𝐂 (p ^ k * x)‖ ≤ 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂))
      (IsC.norm_p 𝒪)).mul_const ‖thetaP p 𝒪 𝐂 x‖
    simpa using (this.eventually_le_const (by simp : (0 : ℝ) * _ < 1)).exists
  have hx' : ∀ g ∈ U ⊓ inertia O K, deRhamPlusAction p 𝒪 g (p ^ k * x) = p ^ k * x := fun g hg => by
    simp [hx g hg]
  obtain ⟨w, hw, e⟩ := exists_expansion inf_le_right (fun g hg => hK.fixed g hg.1) hK.norm
    hK.sharp_ne_zero hK.norm_lt hK.unif (fun g hg => by rw [← theta_deRhamPlusAction, hx' g hg]) hk
  have hE : (E.coeffs : Set (Ainf p 𝒪)) ⊆ T := fun a ha => by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 ha
    exact ιb_mem_K0 (hK.coeff i)
  have hπ : IsIntegral T (sharp p 𝒪 𝐂 ϖ) := ⟨E.toSubring T hE, (monic_toSubring ..).2 hK.monic, by
    rw [RingHom.algebraMap_toAlgebra, ← eval₂_map, map_toSubring, sharp_def, eval₂_hom,
      ← mem_kerTheta, hK.ker]
    exact Ideal.mem_span_singleton_self _⟩
  obtain ⟨f, hf, hf0⟩ : IsIntegral T (thetaP p 𝒪 𝐂 (p ^ k * x)) := e ▸ .sum _ fun i _ =>
    (isIntegral_algebraMap (x := (⟨w i, ιb_mem_K0 (hw i)⟩ : T))).mul (hπ.pow _)
  refine ⟨k, f.map T.subtype, hf.map _,
    fun i => coeff_mem_kap.2 (hT _ (by rw [coeff_map]; exact (f.coeff i).2)), ?_⟩
  rw [eval₂_map]
  refine eq_zero_of_fixed_fil U hU ?_ fun g hg => ?_
  · rw [hom_eval₂, ← hf0]
    congr 1
    exact RingHom.ext fun a => thetaP_iota _
  · refine (hom_eval₂ _ _ (deRhamPlusAction p 𝒪 g).toRingHom _).trans ?_
    congr 1
    · exact RingHom.ext fun a => (deRhamPlusAction_iota ..).trans (congrArg _ (hT _ a.2 g hg.2))
    · exact hx' g hg

theorem Eig.eq_zero_of_fixed {h : ℕ} {a : ℤ} (ha : a ≠ 0) {y : 𝐁} (hy : Eig h a y)
    (hJ : ∀ g ∈ U ⊓ inertia O K, g • y = y) : y = 0 := by
  by_contra h0
  obtain ⟨k, f, hf, hc, e⟩ := exists_monic_of_fixed hU (x := jB p 𝒪 𝐂 y) fun g hg => by
    rw [← toDeRham_smul₂, hJ g hg]
  have hE : ((f.map (ιb p 𝒪 𝐂)).coeffs : Set 𝐁) ⊆ K0 p O K := fun b hb => by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hb
    rw [coeff_map]
    exact ιb_mem_K0 (hc i)
  have hi : IsIntegral (K0 p O K) (p ^ k * y : 𝐁) :=
    ⟨toSubring _ _ hE, (monic_toSubring ..).2 (hf.map _), toDeRham_injective₂ (by
      rw [Algebra.algebraMap_ofSubring, eval₂_eq_eval_map, map_toSubring, eval_map, hom_eval₂, map_zero,
        ← e]
      congr 1
      · exact RingHom.ext toDeRham_apply_Ainf
      · simp)⟩
  letI := (isField_K0 (p := p) (O := O) (K := K)).toField
  obtain ⟨z, hz⟩ := (isUnit_of_mul_isUnit_right
    (hi.isUnit (mul_ne_zero ((isUnit_p_gaussCompletion ..).pow k).ne_zero h0))).exists_right_inv
  have hz' : Eig h (-a) z := by
    have := congrArg fr^[h] hz
    rw [iterate_map_mul, iterate_map_one, hy] at this
    rw [Eig, zpow_neg, Units.eq_inv_mul_iff_mul_eq]
    linear_combination z * this - (pB p _ _ ^ a : (𝐁)ˣ) * fr^[h] z * hz
  rcases ha.lt_or_gt with ha | ha
  · exact h0 (hy.eq_zero ha)
  · simp [hz'.eq_zero (neg_neg_of_pos ha)] at hz

theorem Plus.not_split {B : Type} [CommRing B] [TopologicalSpace B] [IsDomain B]
    (P : Plus p O K B) {y α : B} (h : ∀ g ∈ U ⊓ inertia O K, P.a g y - y = α * P.τ g) :
    P.j (P.φ α) = 0 := by
  have key : ∀ y α : B, (∀ g ∈ U ⊓ inertia O K, P.a g α = α) →
      (∀ g ∈ U ⊓ inertia O K, P.a g y - y = α * P.τ g) → P.j (P.φ ((p : B) * α)) = 0 := by
    intro y α hα h
    obtain ⟨k, f, hf, -, e⟩ := exists_monic_of_fixed hU
      (x := P.j (P.φ y) - P.j (P.φ α) * (p : DeRhamPeriodRingPlus₂ p 𝒪) * P.u) fun g hg => by
        have e := congrArg (fun z => P.j (P.φ z)) (h g hg)
        simp only [map_sub, map_mul, map_natCast, P.φ_a, P.j_a, P.φ_τ, P.j_τ] at e
        rw [← P.b_eq, map_sub, map_mul, map_mul, map_natCast, ← P.j_a g (P.φ α), ← P.φ_a, hα g hg]
        linear_combination e
    have hB : Bcris p 𝒪 ≤ Bst p 𝒪 := fun _ hx => Subring.subset_closure (.inl hx)
    have hx := mem_Bcris_of_isIntegral 𝐂 (n := p ^ k)
      (x := P.j (P.φ y) - P.j (P.φ α) * (p : DeRhamPeriodRingPlus₂ p 𝒪) * P.u) (by
      simp only [map_sub, map_mul, map_natCast]
      exact sub_mem (hB (P.j_mem y)) (mul_mem (mul_mem (hB (P.j_mem α)) (natCast_mem _ p))
        (Subring.subset_closure (.inr ⟨_, P.isU, rfl⟩))))
      (pow_ne_zero k (NeZero.ne p)) ⟨f, hf, by rwa [Nat.cast_pow]⟩
    obtain ⟨ϖ, hu⟩ := P.isU
    have hϖ := sharp_eq_of_isLog 𝐂 hu
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_frac_of_mem_Bcris 𝐂 (sub_mem (P.j_mem y) hx)
    obtain ⟨c, hc, d, hd, hd0, e'⟩ := exists_frac_of_mem_Bcris 𝐂 (P.j_mem (p * α))
    rw [← map_mul, (IsFractionRing.injective _ _).eq_iff] at e'
    rw [← map_sub, ← map_mul, (IsFractionRing.injective _ _).eq_iff] at e
    have hS := fun x => mem_of_mem_Acris hϖ (x := x)
    have := eq_zero_of_mul_log hϖ hu (mul_mem (hS c hc) (hS b hb)) (by
      convert mul_mem (hS a ha) (hS d hd) using 1
      simp only [map_mul, map_natCast] at e'
      linear_combination d * e - b * P.u * e')
    rw [← e'] at this
    simpa only [mul_eq_zero, hb0, hd0, or_false] using this
  have hp : (p : DeRhamPeriodRingPlus₂ p 𝒪) ≠ 0 := isUnit_p_deRhamPlus.ne_zero
  by_cases hτ : ∃ g' ∈ U ⊓ inertia O K, P.τ g' ≠ 0
  · obtain ⟨g', hg', hτ⟩ := hτ
    suffices hα : ∀ g ∈ U ⊓ inertia O K, P.a g α = α by simpa [hp] using key y α hα h
    intro g hg
    have e := congrArg (P.a g) (h g' hg')
    have e' := h _ (mul_mem hg hg')
    have h0 : P.a g (P.τ g') ≠ 0 := fun h0 => hτ (by
      simpa [h0] using (DFunLike.congr_fun (map_mul P.a g⁻¹ g) (P.τ g') :))
    rw [P.τ_mul, map_mul, RingHom.coe_mul, Function.comp_apply] at e'
    rw [map_sub, map_mul] at e
    exact mul_right_cancel₀ h0 (by linear_combination e' - e - h g hg)
  · push Not at hτ
    simpa [hp] using key 0 1 (by simp) fun g hg => by simp [hτ g hg]

end PeriodRingTheory
