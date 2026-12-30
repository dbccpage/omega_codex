import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Dilation
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Families.Classicality.SupportPoints
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.DilatationStatements

noncomputable section
namespace Classicality
namespace DilationInjective
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sc_inj (e : ℕ) {c : OE E} (hc : c ≠ 0) : Function.Injective (sc e c) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine MvPowerSeries.ext fun n => ?_
  have h := congrArg (MvPowerSeries.coeff n) hf
  rw [MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.coeff_rescale, map_zero] at h
  rw [map_zero]
  refine (mul_eq_zero.1 h).resolve_left ?_
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hc

theorem ker_bot {A C : Type} [CommRing A] [IsDomain A] [CommRing C] {P : Type} [CommRing P]
    (φ : P →+* A) (ι : A →+* C) (hfin : φ.Finite) (hinj : Function.Injective (ι.comp φ)) :
    Function.Injective ι := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral P A := ⟨hfin.to_isIntegral⟩
  have : Nontrivial P := φ.domain_nontrivial
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hb : RingHom.ker ι = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := P)
    rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker] at hp
    rw [Ideal.mem_bot]
    apply hinj
    simp only [RingHom.comp_apply, map_zero]
    exact hp
  have : a ∈ RingHom.ker ι := ha
  rwa [hb, Ideal.mem_bot] at this

end DilationInjective
end Classicality

namespace Classicality
namespace DilationInjective

theorem dilInj : CurveDefsAssembly.DilInj := by
  intro l _ E ϖ A z s0 M fd hϖ hA hzs hs0
  have hD : ((0 + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim A ⊥ := by
    have : IsDomain A.R := hA
    exact (FramedDeformation.htPt_holds l E A ⊥ z.pt 0 fd Ideal.isPrime_bot bot_le).2 (by simp)
  obtain ⟨e, φ, -, hinj, hfin, hX⟩ := FramedDeformation.NoetherNormalizationAtPoint.normPt l E A z 0 fd hA hD
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker z) : (RingHom.ker z).FG)
  have hS0 : ∀ b : S, z b = 0 := fun b => by
    have : (b : A.R) ∈ RingHom.ker z := hS ▸ Submodule.subset_span b.2
    exact this
  choose M₀ hM₀ using fun b : S => FramedDeformation.DilatationStatements.intSc_holds l E ϖ A e φ z M b fd hϖ hA hinj hfin hX (hS0 b)
  set M' := ∑ b, M₀ b + 1 with hM'
  have hle : ∀ b, M₀ b ≤ M' := fun b =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (Nat.le_succ _)
  have hc0 : ϖ ^ M' ≠ 0 := pow_ne_zero _ (FramedDeformation.DilatationAssembly.unif_ne hϖ)
  have hc1 : ‖((ϖ ^ M' : OE E) : Ql l)‖ < 1 := by
    rw [SubmonoidClass.coe_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hϖ.1 (by omega)
  obtain ⟨C, _, _, _, ψ, ι₁, z₁, hψi, hψf, hcomm, hz₁⟩ :=
    FramedDeformation.DilatationStatements.compPt_holds l E A e φ z (ϖ ^ M') fd hA hinj hfin hX hc0 hc1
  have hz₁b : ∀ b : S, z₁ (ι₁ b) = 0 := fun b => by
    rw [← AlgHom.comp_apply, hz₁]; exact hS0 b
  obtain ⟨C₂, _, _, _, κ, z₂, hκi, hκf, hz₂, hκp⟩ := FramedDeformation.AdjoinScaling.adjSc l E ϖ e M S C ψ z₁ (fun b => ι₁ b) fd hϖ
    hψi hψf hz₁b (fun b => hM₀ b M' (hle b) C ψ ι₁ z₁ hcomm hz₁)
  obtain ⟨B, u, -⟩ := FramedDeformation.DilatationStatements.finiteLocalCNL_holds l E e C₂ (κ.comp ψ) z₂ fd (hκi.comp hψi) hκf
  have hι₁ : Function.Injective ι₁ := by
    refine ker_bot (φ : PS E e →+* A.R) (ι₁ : A.R →+* C) hfin fun x y hxy => ?_
    have h' : (ι₁.comp φ) x = (ι₁.comp φ) y := hxy
    rw [hcomm] at h'
    exact sc_inj e hc0 (hψi h')
  let ι : A.R →ₐ[OE E] B.R := (u : C₂ →ₐ[OE E] B.R).comp (κ.comp ι₁)
  let z' : OPt B := z₂.comp (u.symm : B.R →ₐ[OE E] C₂)
  have hB : IsDomain B.R := u.symm.toRingEquiv.toMulEquiv.isDomain
  have hzι : z'.comp ι = z := by
    refine AlgHom.ext fun a => ?_
    simp only [ι, z', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rw [← AlgHom.comp_apply z₂ κ, hz₂, ← AlgHom.comp_apply, hz₁]
  refine ⟨B, ι, z', hB, hzι, u.injective.comp (hκi.comp hι₁), ?_⟩
  have hker : RingHom.ker z ≤ (spanAlgebraMapPow ϖ M B.R).comap ι := by
    rw [← hS]
    refine Submodule.span_le.2 fun b hb => ?_
    exact Ideal.mem_comap.2 (FramedDeformation.DilatationAssembly.algHom_mem_spanAlgebraMapPow (u : C₂ →ₐ[OE E] B.R) ϖ M (hκp ⟨b, hb⟩))
  exact fun a ha => hker ha

end DilationInjective
end Classicality
end
end
section

theorem Classicality.curve_holds (h1 : Classicality.CurveDefsAssembly.BaseCh) (h2 : Classicality.CurveDefsAssembly.PrimeAvoidingResidueChar) : Classicality.T.Curve :=
  Classicality.CurveDefsAssembly.curve_of h1 Classicality.DilationInjective.dilInj (Classicality.CurveHitting.curveMeetsPoint_of Classicality.CurvePointIntegral.ptInt h2)

end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PolynomialRootEvaluation

theorem eval_root {l : ℕ} [Fact l.Prime] {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (y : T →+* Ql l)
    (b : T) (p : A[X]) (hp : p.Monic) :
    y (p.eval₂ α b) = y b ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, y (α (p.coeff k)) * y b ^ k := by
  rw [hom_eval₂, eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, add_comm]
  rfl

end PolynomialRootEvaluation

theorem smallOnImageAnnihilator_holds : AnnihilatorSmallness.SmallOnImageAnnihilator := by
  intro l _ E h R _ U α T' T f j y _ fd hb' hb hσ hnil hfin hy hz K
  have : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PS E h)) (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
  obtain ⟨E', fd', hE'⟩ := hy.fin
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := UltrametricSmallness.pow_small fd' (y.comp α) fun a => hE' _
  obtain ⟨K', hK'⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 (l_ne (l := l))) K) hρ1
  let _ : Module (PS E h) (T.L U j) := Module.compHom _ α
  have hα : ∀ (a : PS E h) (x : T.L U j), a • x = α a • x := fun _ _ => rfl
  obtain ⟨c, r, g, hg⟩ := hfin
  obtain ⟨-, hdep, -, hops, hspan⟩ := twDep_holds R U T j hb
  let W0 : Submodule (PS E h) (T.L U j) := Submodule.span _ (Set.range g)
  have hq : ∀ x : T.L U j, ((l : ∀ n, R n) ^ c) • x ∈ W0 := by
    intro x
    obtain ⟨a, e⟩ := hg x
    rw [e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem W0 (a k) (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨i, hi⟩ := KilledImageComposition.core α hα (IsLocalRing.maximalIdeal (PS E h)) (fun n => PolarisedDeformation.th1.fin_ps fd h n) _ W0
    (Submodule.fg_span (Set.finite_range g)) hq (LinearMap.range (f.lm U j)) (T.IsClosedInLimit U j) (fun i => {x | x.1 i = 0})
    (fun s z => hspan _ α s z hnil) (fun b S hS => (hops b S hS).2.1) (fun S hS hfi => hdep S hS hfi) K'
  refine ⟨i, fun b hbK => ?_⟩
  obtain ⟨p, hp, hc, h0⟩ := hi b fun x hx => KilledImageComposition.smul_coe_eq_zero_of_killsCohomologyImage U f j i b hbK x hx
  have hy0 : y (p.eval₂ α b) = 0 := by
    have h1 : y ((l : ∀ n, R n) ^ c * p.eval₂ α b) = 0 := by
      by_contra hne
      exact hz fun x => ⟨_, fun hm => hne (RingHom.mem_ker.1 hm), Subtype.ext (h0 x.1 x.2)⟩
    rw [map_mul, map_pow, map_natCast] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ l_ne)
  rw [PolynomialRootEvaluation.eval_root α y b p hp] at hy0
  refine le_trans (UltrametricSmallness.root_small (pow_nonneg hρ0 K') _ (fun k => y (α (p.coeff k))) (fun k hk => ?_) hy0) hK'.le
  rw [← pow_mul]
  exact hρ _ _ (by rw [pow_mul]; exact hc k)
end Classicality

end
end
