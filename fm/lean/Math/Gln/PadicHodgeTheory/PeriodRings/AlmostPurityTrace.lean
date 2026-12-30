import Gln.PadicHodgeTheory.PeriodRings.KummerFaithfulAction

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem isClosed_stabilizer_tilt (x : PreTilt 𝒪 p) :
    IsClosed (MulAction.stabilizer (GalK K) x : Set (GalK K)) := by
  convert isClosed_eq (continuous_galois_smul_tiltCompletion (ιb p 𝒪 𝐂 (teichmuller p x))) continuous_const
  ext g
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_ofPred, smul_ιb, map_teichmuller,
    ιb_injective.eq_iff]
  exact ⟨congrArg _, fun h => by simpa using congrArg (coeff · 0) h⟩

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H∞" => KummerTowerSubgroup U ϖ

include hK

theorem IsKummer.exists_trace (V : Subgroup (GalK K)) (hV : IsOpen (V : Set (GalK K))) (n : ℕ) :
    ∃ (V' : Subgroup (H∞ : Subgroup (GalK K))) (_ : V'.Normal) (_ : Fintype (_ ⧸ V'))
      (z : PreTilt 𝒪 p), (∀ g ∈ V', g.1 ∈ V ∧ g.1 • z = z) ∧
        ∑ g : _ ⧸ V', g.out.1 • z = rt n ϖ := by
  obtain ⟨X, hX⟩ := ((((U.isClosed_of_isOpen hK.isOpen).inter (isClosed_inertia (p := p))).inter
    (isClosed_stabilizer_tilt ϖ)).inter hV.isClosed_compl).isCompact.elim_finite_subcover
    (fun x : {x : PreTilt 𝒪 p // (MulAction.orbit (H∞ : Subgroup (GalK K)) x).Finite} =>
      (MulAction.stabilizer (GalK K) x.1 : Set (GalK K))ᶜ)
    (fun x => (isClosed_stabilizer_tilt x.1).isOpen_compl) fun g hg => by
      by_contra h
      simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at h
      exact hg.2 (hK.faithful hg.1 (fun x hx => h ⟨x, hx⟩) ▸ V.one_mem)
  let V' := ⨅ x ∈ X, (MulAction.stabilizer (H∞ : Subgroup (GalK K)) x.1).normalCore
  have mem : ∀ g, g ∈ V' ↔ ∀ x ∈ X, ∀ b : (H∞ : Subgroup (GalK K)), g • b • x.1 = b • x.1 := by
    intro g
    simp only [V', Subgroup.mem_iInf]
    refine forall₂_congr fun x _ => ((Equiv.inv _).forall_congr fun b => ?_)
    simp [mul_smul, smul_eq_iff_eq_inv_smul b]
  have : V'.Normal := Subgroup.normal_iInf_normal fun _ =>
    Subgroup.normal_iInf_normal fun _ => inferInstance
  have : V'.FiniteIndex := Subgroup.finiteIndex_iInf' _ fun x _ =>
    have : (MulAction.stabilizer (H∞ : Subgroup (GalK K)) x.1).FiniteIndex :=
      have : Finite (_ ⧸ _) :=
        x.2.to_subtype.of_equiv _ (MulAction.orbitEquivQuotientStabilizer _ x.1)
      Subgroup.finiteIndex_of_finite_quotient
    inferInstance
  have := Fintype.ofFinite (_ ⧸ V')
  let S := FixedPoints.submonoid V' (PreTilt 𝒪 p)
  let φ (γ : _ ⧸ V') : S →* PreTilt 𝒪 p :=
    (MulSemiringAction.toRingHom _ (PreTilt 𝒪 p) γ.out : _ →* _).comp S.subtype
  have inj : Function.Injective φ := fun γ δ h => by
    rw [← γ.out_eq', ← δ.out_eq', QuotientGroup.eq, mem]
    intro x hx b
    rw [mul_smul, inv_smul_eq_iff]
    exact (DFunLike.congr_fun h ⟨b • x.1, fun g => (mem g).1 g.2 x hx b⟩).symm
  obtain ⟨z, hz⟩ : ∃ z : S, ∑ γ : _ ⧸ V', γ.out • z.1 ≠ 0 := by
    by_contra! hc
    exact one_ne_zero (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom S (PreTilt 𝒪 p)).comp φ inj) (fun _ => 1)
      (funext fun x => by simpa [φ] using hc x) 1)
  set s := ∑ γ : _ ⧸ V', γ.out • z.1 with hs
  have fix : ∀ g : (H∞ : Subgroup (GalK K)), g • s = s := fun g => by
    rw [hs, Finset.smul_sum]
    simpa only [mul_smul] using sum_coset (N := V') (· • z.1)
      (fun g n hn => by rw [mul_smul]; exact congrArg _ (z.2 ⟨n, hn⟩)) g
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (mt (sharp_eq_zero (C := CompletedAlgebraicClosure O K)).1 hz))
    (hK.norm_sharp_tiltRoot_lt_one n)
  obtain ⟨c, hc⟩ : rt k s ∣ rt n ϖ := dvd_of_norm_sharp_le (C := CompletedAlgebraicClosure O K) (by
    refine le_of_pow_le_pow_left₀ (pow_pos (Fact.out : p.Prime).pos k).ne' (norm_nonneg _) ?_
    rw [← norm_pow (sharp p 𝒪 𝐂 (rt k s)), sharp_tiltRoot_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) (hK.norm_sharp_tiltRoot_lt_one n).le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans hk.le)
  have s0 : rt k s ≠ 0 := fun h => hz (by
    rw [← tiltRoot_pow₃ k s, h, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne'])
  have cfix : ∀ g : (H∞ : Subgroup (GalK K)), g.1 • c = c := fun g => mul_left_cancel₀ s0 (by
    have := congrArg (g.1 • ·) hc
    simp only [smul_mul', smul_tiltRoot, show g.1 • s = s from fix g, show g.1 • ϖ = ϖ from g.2.2] at this
    rw [← this, hc])
  refine ⟨V', inferInstance, inferInstance, rt k z * c, fun g hg => ⟨by_contra fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.1 (hX ⟨g.2, h⟩)
    exact h (by simpa using! (mem g).1 hg x hx 1)
  · rw [smul_mul', smul_tiltRoot, cfix, show g.1 • z.1 = z from z.2 ⟨g, hg⟩]
  · simp only [smul_mul', smul_tiltRoot, cfix, ← Finset.sum_mul, ← map_sum, hc]
    rfl

end PeriodRingTheory
