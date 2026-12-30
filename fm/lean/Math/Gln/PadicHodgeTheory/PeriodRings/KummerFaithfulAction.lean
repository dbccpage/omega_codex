import Gln.PadicHodgeTheory.PeriodRings.KummerTower
import Gln.PadicHodgeTheory.PeriodRings.Untilt

open WittVector MulAction Polynomial
noncomputable section
namespace PeriodRingTheory

def finOrb (G M : Type) [Group G] [Ring M] [MulSemiringAction G M] : Subring M where
  carrier := {x | (stabilizer G x).FiniteIndex}
  zero_mem' := Subgroup.finiteIndex_of_le (H := ⊤) fun g _ => smul_zero g
  one_mem' := Subgroup.finiteIndex_of_le (H := ⊤) fun g _ => smul_one g
  neg_mem' := fun {a} (_ : Subgroup.FiniteIndex _) =>
    Subgroup.finiteIndex_of_le (H := stabilizer G a) fun g h => (smul_neg g a).trans (congrArg _ h)
  add_mem' := fun {a b} (_ : Subgroup.FiniteIndex _) (_ : Subgroup.FiniteIndex _) =>
    Subgroup.finiteIndex_of_le (H := stabilizer G a ⊓ stabilizer G b) fun g h =>
      (smul_add g a b).trans (congrArg₂ _ h.1 h.2)
  mul_mem' := fun {a b} (_ : Subgroup.FiniteIndex _) (_ : Subgroup.FiniteIndex _) =>
    Subgroup.finiteIndex_of_le (H := stabilizer G a ⊓ stabilizer G b) fun g h =>
      (smul_mul' g a b).trans (congrArg₂ _ h.1 h.2)

theorem finiteIndex_stabilizer {G M : Type} [Group G] [MulAction G M] {x : M} :
    (stabilizer G x).FiniteIndex ↔ (orbit G x).Finite :=
  Subgroup.finiteIndex_iff_finite_quotient.trans (orbitEquivQuotientStabilizer G x).finite_iff.symm

theorem root_mem_finOrb {G M : Type} [Group G] [CommRing M] [IsDomain M] [MulSemiringAction G M]
    (P : M[X]) (hm : P.Monic) (h : ∀ i, P.coeff i ∈ finOrb G M) (x : M) (hx : P.IsRoot x) :
    x ∈ finOrb G M := by
  have := Subgroup.finiteIndex_iInf' (s := P.support) _ fun i _ => h i
  have hP : (orbit G P).Finite := finiteIndex_stabilizer.1 <| Subgroup.finiteIndex_of_le
    (H := ⨅ i ∈ P.support, stabilizer G (P.coeff i)) fun g hg => Polynomial.ext fun i => by
      rw [coeff_smul]
      by_cases hi : i ∈ P.support
      · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg i) hi
      · simp [notMem_support_iff.1 hi]
  refine finiteIndex_stabilizer.2 ((hP.biUnion fun Q _ => Q.roots.finite_toSet).subset ?_)
  rintro _ ⟨g, rfl⟩
  refine Set.mem_biUnion (mem_orbit P g) ((mem_roots fun h0 => hm.ne_zero ?_).2 ?_)
  · simpa using congrArg (g⁻¹ • ·) h0
  · rw [IsRoot, smul_eval_smul, hx, smul_zero]

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H∞" => KummerTowerSubgroup U ϖ

include hK in
theorem IsKummer.faithful {g : GalK K} (hg : g ∈ H∞) (h : ∀ x : PreTilt 𝒪 p,
    (MulAction.orbit (H∞ : Subgroup (GalK K)) x).Finite → g • x = x) : g = 1 := by
  let S := finOrb (H∞ : Subgroup (GalK K)) (PreTilt 𝒪 p)
  have : PerfectRing S p := .ofSurjective _ _ fun x => by
    have : (stabilizer (H∞ : Subgroup (GalK K)) x.1).FiniteIndex := x.2
    exact ⟨⟨rt 1 x, Subgroup.finiteIndex_of_le (H := stabilizer _ x.1) fun g hg =>
      (smul_tiltRoot g.1 1 _).trans (congrArg _ hg)⟩,
      Subtype.ext (by simpa [frobenius_def] using tiltRoot_pow₃ 1 x.1)⟩
  have hdiv : ∀ x, ∀ y ∈ S, y ≠ 0 → y * x ∈ S → x ∈ S :=
    fun x y (_ : Subgroup.FiniteIndex _) h0 (_ : Subgroup.FiniteIndex _) =>
      Subgroup.finiteIndex_of_le (H := stabilizer _ y ⊓ stabilizer _ (y * x)) fun g hg =>
        mul_left_cancel₀ h0 (((congrArg (· * _) hg.1).symm.trans (smul_mul' g y x).symm).trans hg.2)
  have lift (a : Ainf p 𝒪) (ha : ∀ g ∈ H∞, ainfGaloisAction g a = a) :
      ∃ b : WittVector p S, WittVector.map S.subtype b = a :=
    ⟨WittVector.mk p fun n => ⟨a.coeff n, Subgroup.finiteIndex_of_le (H := ⊤) fun g _ =>
      congrArg (WittVector.coeff · n) (ha g g.2)⟩, rfl⟩
  obtain ⟨ξ, hξ⟩ := lift (E.eval (teichmuller p ϖ)) fun g hg =>
    ιb_injective ((smul_ιb g _).symm.trans (smul_Pol hg hK.xi_mem_Pol))
  have h0 : thetaS 𝐂 S ξ = 0 := mem_kerTheta.1 (hK.ker ▸ hξ ▸ Ideal.mem_span_singleton_self _)
  have h1 : ‖sharp p 𝒪 𝐂 (ξ.coeff 0)‖ = ‖(p : 𝐂)‖ := by
    refine le_antisymm (by simpa [h0] using norm_thetaS_sub (C := 𝐂) ξ) ?_
    obtain ⟨η, hη, h1⟩ := exists_kerTheta_gen p 𝒪 𝐂
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1
      (hξ ▸ hK.ker ▸ hη ▸ Ideal.mem_span_singleton_self η)
    rw [← h1, WittVector.mul_coeff_zero, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sharp_le _)
  have fix (c : 𝐂) (hc : c ∈ (untiltField hdiv h0 h1).topologicalClosure) : g • c = c := by
    refine closure_minimal (s := (untiltField hdiv h0 h1 : Set 𝐂)) (t := {c | g • c = c})
      (fun c ⟨k, a, hc⟩ => ?_) (isClosed_eq (AddMonoidHomClass.continuous_of_bound
        (MulSemiringAction.toRingHom _ 𝐂 g) 1 fun c => by simp [norm_gal]) continuous_id) hc
    have : g • thetaS 𝐂 S a = thetaS 𝐂 S a := (theta_ainfMap g _).symm.trans (congrArg _
      (WittVector.ext fun n => h _ (finiteIndex_stabilizer.1 (a.coeff n).2)))
    rw [← hc, smul_mul', smul_pow', smul_p] at this
    exact mul_left_cancel₀ (pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p 𝐂))) this
  have int (x : 𝒪) : g x = x := by
    refine (toC O K).injective ((smul_toCompletion g _).symm.trans (fix _ (mem_untilt_of_isIntegral hdiv h0 h1
      root_mem_finOrb ?_ (norm_toCompletion_le_one_iff.2 x.2))))
    obtain ⟨P, hP, e⟩ := isIntegral_emb (p := p) x
    refine ⟨P.map (((theta p 𝒪 𝐂).comp (WittVector.map (resSec p O K))).codRestrict _ fun w => ?_),
      hP.map _, ?_⟩
    · obtain ⟨b, hb⟩ := lift (WittVector.map (resSec p O K) w) fun g _ =>
        WittVector.ext fun n => (witt_spec p O K).1 g _
      rw [RingHom.comp_apply, ← hb]
      exact thetaS_mem hdiv h0 h1 b
    · have := congrArg (thetaP p 𝒪 𝐂) e
      rw [hom_eval₂, map_zero, thetaP_emb] at this
      rw [eval₂_map, ← this]
      congr 1
      exact RingHom.ext fun w => (thetaP_iota _).symm
  ext x
  have := IsFractionRing.comap_isAlgebraic_iff (A := O) (K := K) (C := AlgebraicClosure K) |>.2
    inferInstance
  obtain ⟨a, ha, hx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := O) x).exists_integral_multiple
  have : g (a • x) = a • x := int ⟨_, hx⟩
  rw [← algebraMap_smul K, Algebra.smul_def, map_mul, g.commutes] at this
  exact mul_left_cancel₀ (by simpa using ha) this

end PeriodRingTheory
