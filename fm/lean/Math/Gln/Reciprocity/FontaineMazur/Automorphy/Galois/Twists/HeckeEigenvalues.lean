import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Twists.BoundedDenominators
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.IrreducibleWhittakerModels
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.DefiniteUnitaryGroups
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual

noncomputable section

open NumberField IsDedekindDomain Filter
open AutomorphyLiftingStatement (conjPlace)

namespace FontaineMazurTheory.Automorphy.Completion.Definite

theorem esymm_one {n : ℕ} (α : Fin n → ℂ) : (AutomorphicRepresentationsGL.ms α).esymm 1 = ∑ i, α i := by
  simp only [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_apply, Multiset.prod_singleton]; rfl

theorem sqrt_pow_two_mul {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (r : ℕ) : (√(RamanujanSelberg.q w) : ℂ) ^ (2 * r) = w.asIdeal.absNorm ^ r := by
  rw [pow_mul, ← Complex.ofReal_pow, RamanujanSelberg.q, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem exists_hecke {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (r : ℕ) :
    ∃ (ι : Type) (J : Finset ι) (t : ι → GL (Fin (2 * r + 1)) (w.adicCompletion K)),
      (∀ i ∈ J, (∀ a b, Valued.v ((w.asIdeal.absNorm • (t i).val) a b) ≤ 1) ∧ ∀ a b, Valued.v ((w.asIdeal.absNorm • (t i)⁻¹.val) a b) ≤ 1) ∧
      ∀ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * r + 1)) w)) α y, AutomorphicRepresentationsGL.HeckeM ρ α → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * r + 1)), ρ.π k y = y) →
        ∑ i ∈ J, ρ.π (t i) y = (w.asIdeal.absNorm ^ r * ∑ i, α i) • y := by
  obtain ⟨same, -, ⟨ϖ, hϖ⟩, all⟩ := RamanujanSelberg.hkL K (2 * r + 1) w
  obtain ⟨finite, eigen⟩ := all ϖ hϖ 1 (by omega)
  refine ⟨_, finite.toFinset, fun h => h.out, fun h mem => ?_, fun ρ α y hα fixed => ?_⟩
  swap
  · rw [← finsum_mem_eq_finite_toFinset_sum, eigen ρ α y hα fun k hk => fixed k (same ▸ hk), esymm_one, one_mul, Nat.add_sub_cancel,
      sqrt_pow_two_mul]
  obtain ⟨k, rfl⟩ := finite.mem_toFinset.1 mem
  obtain ⟨k', e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w (2 * r + 1)) (k.1 * RamanujanSelberg.blockScalarDiagonal 1 ϖ)
  let R := (w.adicCompletionIntegers K).toSubring.matrix (n := Fin (2 * r + 1))
  have unit (k : RamanujanSelberg.KO w (2 * r + 1)) : k.1.val ∈ R := by
    obtain ⟨_, g, rfl⟩ := k
    exact fun a b => (g.val a b).2
  have double (k k' : RamanujanSelberg.KO w (2 * r + 1)) (x : (w.adicCompletion K)ˣ) (hx : Valued.v (w.asIdeal.absNorm * x.val) ≤ 1) :
      w.asIdeal.absNorm • (k.1 * RamanujanSelberg.blockScalarDiagonal 1 x * k'.1).val ∈ R := by
    rw [Units.val_mul, Units.val_mul, ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (unit k) fun a b => ?_) (unit k')
    change Valued.v (w.asIdeal.absNorm • if a = b then if a.val < 1 then x.val else 1 else 0) ≤ 1
    rw [nsmul_eq_mul]
    split_ifs
    exacts [hx, (mul_one (w.asIdeal.absNorm : w.adicCompletion K)).symm ▸ DefiniteUnitaryGroup.v_nat w _, by simp]
  have le : Valued.v (w.asIdeal.absNorm : w.adicCompletion K) ≤ Valued.v ϖ.val := by
    rw [hϖ, ← map_natCast (algebraMap K _), DefiniteUnitaryGroup.v_alg, ← map_natCast (algebraMap (𝓞 K) K), w.valuation_of_algebraMap]
    exact (w.intValuation_le_pow_iff_mem _ 1).2 (by simpa using w.asIdeal.absNorm_mem)
  change w.asIdeal.absNorm • (QuotientGroup.mk (k.1 * RamanujanSelberg.blockScalarDiagonal 1 ϖ) : _ ⧸ RamanujanSelberg.KO w _).out.val ∈ R ∧
    w.asIdeal.absNorm • (QuotientGroup.mk (k.1 * RamanujanSelberg.blockScalarDiagonal 1 ϖ) : _ ⧸ RamanujanSelberg.KO w _).out⁻¹.val ∈ R
  rw [e, mul_inv_rev, mul_inv_rev, ← mul_assoc]
  refine ⟨double k k' ϖ ?_, double k'⁻¹ k⁻¹ ϖ⁻¹ ?_⟩
  · rw [map_mul]
    exact mul_le_one' (DefiniteUnitaryGroup.v_nat w _) (hϖ.trans_le (WithZero.exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)))
  · grw [map_mul, le, ← map_mul, Units.mul_inv, map_one]

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {r : ℕ} {τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))} {w : RamanujanSelberg.Pl E} {α : Fin (2 * r + 1) → ℂ}

theorem sat_eq (h : AutomorphicRepresentationsGL.HeckeM (τ.loc w) α) : AutomorphicTensorProduct.sat (τ.loc w) = AutomorphicRepresentationsGL.ms α := (RamanujanSelberg.satakeLocalComponentProperties_holds E _ τ w).2.2.2 α h

theorem norm_sq_lt (unitary : τ.Unitary) (h : AutomorphicRepresentationsGL.HeckeM (τ.loc w) α) :
    ∀ z ∈ AutomorphicRepresentationsGL.ms α, ‖z‖ ^ 2 < w.asIdeal.absNorm ∧ ‖z⁻¹‖ ^ 2 < w.asIdeal.absNorm :=
  sat_eq h ▸ ((BaseChangeAndInduction.Main.exponentBounds_holds E _ τ w (by omega) unitary).1 h.1).1

variable [IsCMField E]

theorem conjugatePlace_eq (w : RamanujanSelberg.Pl E) : AutomorphicTensorProduct.cv w = conjPlace E w := HeightOneSpectrum.ext (Ideal.ext fun x => AutomorphicTensorProduct.mem_below _ w x)

structure Descends (τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))) : Prop where
  unramified : UnitaryLift.Unr E
  pos : 0 < r
  unitary : τ.Unitary
  selfDual : τ.cj (IsCMField.complexConj E).toRingEquiv = τ.dual
  weight : ∃ a, τ.Wt a
  supercuspidal : ∃ w, conjPlace E w ≠ w ∧ AutomorphicRepresentationsGL.SC (τ.loc w)
  spherical : ∀ w, conjPlace E w = w → (τ.loc w).Sph

namespace Descends

variable (h : Descends τ)

include h

theorem supercuspidal_conj (sc : AutomorphicRepresentationsGL.SC (τ.loc w)) : AutomorphicRepresentationsGL.SC (τ.loc (conjPlace E w)) := by
  obtain ⟨⟨f, hf⟩, pull⟩ := (BaseChangeAndInduction.Main.glob E _ τ w (by omega)).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj E).toRingEquiv
  have e : AutomorphicTensorProduct.localComponentClass (τ.cj (IsCMField.complexConj E).toRingEquiv) (AutomorphicTensorProduct.cv w) = BaseChangeAndInduction.pull f.toRingHom (AutomorphicTensorProduct.localComponentClass τ w) := pull _ f hf
  rw [h.selfDual, BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual] at e
  have dual : LocalHarmonicAnalysis.LinkedSegments.Cu (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (AutomorphicTensorProduct.localComponentClass τ (AutomorphicTensorProduct.cv w))) := by
    rw [e]; exact BaseChangeAndInduction.cuspidal_pull_class (AutomorphicTensorProduct.isometry_completion_of_automorphism _ (AutomorphicTensorProduct.qv_conjPlace_eq w).symm hf) (UnitarySimilitudeShimura.SupercuspidalBaseChange.cuspidal_class_of_supercuspidal sc)
  have := dual.dualClass_supercuspidal
  rw [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass, conjugatePlace_eq] at this
  exact UnitarySimilitudeShimura.SupercuspidalBaseChange.supercuspidal_of_cuspidal_class BaseChangeAndInduction.Main.glob (by omega) this

theorem exists_integral :
    ∃ k : ℕ, ∀ᶠ w in cofinite, conjPlace E w ≠ w → ∀ α, AutomorphicRepresentationsGL.HeckeM (τ.loc w) α → IsIntegral ℤ (w.asIdeal.absNorm ^ k * ∑ i, α i) := by
  classical
  obtain ⟨a, wt⟩ := h.weight
  obtain ⟨w₀, split, sc⟩ := h.supercuspidal
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists E
  have odd := odd_two_mul_add_one r
  have lt : 1 < 2 * r + 1 := by have := h.pos; omega
  have twice : conjPlace E (conjPlace E w₀) = w₀ := DefiniteUnitaryGroup.cPl_symm rfl
  obtain ⟨B, _, _, _, _, _, datum, ⟨A⟩⟩ := TameTaylorWilesSystems.exB E _ C {w₀, conjPlace E w₀} h.unramified odd lt (by simp) (by simp [twice, split, split.symm])
  obtain ⟨weights, ⟨F, -⟩, -⟩ := AutomorphicTensorProduct.ubsoft E B _ C _ A h.unramified odd lt datum
  obtain ⟨l, rfl⟩ := weights a (fun φ => (wt φ).1) (UnitaryBaseChange.ClozelConjugateForm.wcj E _ τ a h.selfDual wt)
  obtain ⟨π, hπ, base, -⟩ := UnitaryBaseChange.definiteUnitary_descent BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 E B _ C _ A h.unramified odd lt datum l τ
    h.unitary h.selfDual wt (by simpa using ⟨sc, h.supercuspidal_conj sc⟩) h.spherical
  obtain ⟨k, hk⟩ := exists_exponent F l
  refine ⟨k + r, (Finset.eventually_cofinite_notMem {w₀, conjPlace E w₀}).mono fun w hw split α hα => ?_⟩
  obtain ⟨σ, ⟨good, φ, ne, mem, equivariant⟩, loc⟩ := base.split w hw split (F.ψ w hw)
  obtain ⟨e, he⟩ := (RankinSelbergTheory.WhittakerModels.loc_spec τ w).2.2 σ loc
  have onto (x) : ∃ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w, DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) g = x := by
    obtain ⟨ι, -, range, sect, -⟩ := F.facts.iota w split
    refine ⟨ι (Units.map (F.ψ w hw).symm.toRingEquiv.toMonoidHom x), range ▸ ⟨_, rfl⟩, ?_⟩
    rw [DefiniteUnitaryGroup.splitPlaceProjection, MonoidHom.comp_apply, sect]
    exact Units.ext ((F.ψ w hw).apply_symm_apply _)
  choose lift local' lifts using onto
  have acts (x y) : φ (σ.π x y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (lift x) (φ y) := by rw [← equivariant _ (local' x), lifts]
  have inj : LinearMap.ker φ = ⊥ := (good.2.2 _ fun x y hy => by
    rw [LinearMap.mem_ker, acts, LinearMap.mem_ker.1 hy, map_zero]).resolve_right (mt LinearMap.ker_eq_top.1 ne)
  obtain ⟨y, y0, fixed⟩ := hα.1
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨ι, J, t, small, eigen⟩ := exists_hecke w r
  rw [pow_add, mul_assoc]
  refine hk (φ y) (hπ.1 (mem y)) (fun zero => y0 (by rw [LinearMap.ker_eq_bot'.1 inj y zero, map_zero])) ι J (fun i => lift (t i)) _ _
    (fun i hi => smul_mem_hat F hw (local' _) (by rw [lifts]; exact (small i hi).1) (by rw [lifts]; exact (small i hi).2)) ?_
  have := congrArg (φ ∘ₗ e.symm.toLinearMap) (eigen _ α _ hα fixed)
  simpa only [map_sum, map_smul, ← he, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, acts] using this

theorem exists_field : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (j : M →+* ℂ), ∀ w, conjPlace E w ≠ w → ∀ α, AutomorphicRepresentationsGL.HeckeM (τ.loc w) α →
    ∃ x, j x = ∑ i, α i ∧ ∀ e : M →+* ℂ, ‖e x‖ ≤ (2 * r + 1 : ℕ) * w.asIdeal.absNorm := by
  obtain ⟨a, wt⟩ := h.weight
  have odd := odd_two_mul_add_one r
  obtain ⟨conjugates, M, finite, mem⟩ := UnitaryBaseChange.clozel BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 E _ τ a h.unramified odd
    (by have := h.pos; omega) h.unitary h.selfDual wt h.supercuspidal h.spherical
  have : NumberField M := ⟨⟩
  refine ⟨M, _, this, M.subtype, fun w split α hα => ⟨⟨_, mem w α hα 1⟩, esymm_one α, fun e => ?_⟩⟩
  obtain ⟨s, hs⟩ := AutomorphicRepresentationsGL.aut_ext M.subtype e
  obtain ⟨τ', unitary, -, -, conj, -⟩ := conjugates s
  obtain ⟨f, -, hf⟩ := conj w split
  obtain ⟨y, y0, fixed⟩ := hα.1
  obtain ⟨β, hβ⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds E _ τ' w).2.2.1.1 ⟨f y, by simpa using y0, fun k hk => by rw [← hf, fixed k hk]⟩
  rw [← hs, Subfield.subtype_apply, ← UnitaryBaseChange.ClozelConjugateForm.hec E w _ _ _ α β s odd (conj w split) hα hβ (RamanujanSelberg.satakeLocalComponentProperties_holds E _ τ w).1.1 (RamanujanSelberg.satakeLocalComponentProperties_holds E _ τ' w).1.1, esymm_one]
  refine (norm_sum_le_of_le _ (n := fun _ => w.asIdeal.absNorm) fun i hi => ?_).trans (by simp)
  exact le_of_sq_le_sq
    ((norm_sq_lt unitary hβ _ (Multiset.mem_map_of_mem β hi)).1.le.trans (mod_cast Nat.le_self_pow two_ne_zero _)) (by positivity)

theorem exists_form : ∃ f : RamanujanSelberg.Form E, f.n = 2 * r + 1 ∧ UnitaryTraceFormula.RegAlg f ∧ UnitaryTraceFormula.ConjSelfDual f ∧
    ∀ w α, AutomorphicRepresentationsGL.HeckeM (τ.loc w) α → RamanujanSelberg.Sat w f.φ (AutomorphicRepresentationsGL.ms α) := by
  have pos : 0 < 2 * r + 1 := by omega
  obtain ⟨f, rank, sat, inf⟩ : ∃ f : RamanujanSelberg.Form E, f.n = 2 * r + 1 ∧ (∀ w, (τ.loc w).Sph → RamanujanSelberg.Sat w f.φ (AutomorphicTensorProduct.sat (τ.loc w))) ∧
    ∀ φ, RamanujanSelberg.HasInfinitesimalCharacter φ f.φ (τ.inf φ) := RamanujanSelberg.up E ⟨⟨_, τ⟩, pos, h.unitary⟩
  refine ⟨f, rank, fun φ => ⟨_, inf φ, ?_⟩, ?_, fun w α hα => sat_eq hα ▸ sat w hα.1⟩
  · obtain ⟨a, wt⟩ := h.weight
    rw [(wt φ).2, rank]
    refine ⟨Finset.univ.nodup.map (.of_lt_imp_ne fun i j lt e => ?_), Multiset.forall_mem_map_iff.2 fun i _ => ⟨i - a φ i - 2 * r, ?_⟩⟩
    · have : a φ i - i = a φ j - j := Int.cast_injective (α := ℂ) (by simp only [AutomorphicRepresentationsGL.rhoB] at e; push_cast; linear_combination -e)
      have := (wt φ).1 lt.le
      omega
    · rw [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
  have sph := (BaseChangeAndInduction.Main.glob E _ τ h.supercuspidal.choose pos).2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [sph, DefiniteUnitaryGroup.cPl_inj.tendsto_cofinite.eventually sph] with w h1 h2
  refine ⟨_, sat w h1, fun w' conj => ?_⟩
  obtain rfl : conjPlace E w = w' := DefiniteUnitaryGroup.cPl_symm (HeightOneSpectrum.ext (Ideal.ext fun x => (conj x _ rfl).symm))
  have e : AutomorphicTensorProduct.sat ((τ.cj (IsCMField.complexConj E).toRingEquiv).loc (AutomorphicTensorProduct.cv w)) = _ :=
    (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds τ pos h.unitary _ w h1).2
  rw [← e, h.selfDual, conjugatePlace_eq, (AutomorphicTensorProduct.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds pos h.unitary h2).2]
  simpa using sat _ h2

end Descends

end FontaineMazurTheory.Automorphy.Completion.Definite
