import Gln.Results.AllFields.Purity.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.CyclotomicCharacter
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Examples

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix RingOfIntegers

noncomputable section
namespace MainClauses.ArithmeticGeometry.Purity
open Model (Geometric IsTransport)
open IntegralRep (Rep Mat IsUnramifiedAt cyclotomic)
open GeneralLinearForms.MainStatements₂ (Arithmetic IntegralTraces GaloisRep)
open FontaineMazurTheory.Checks.DeRhamExamples (twist)

namespace Summand

theorem exists_add {G E : Type} [Group G] [Field E] {a b : ℕ} (A : G →* GL (Fin a) E) (B : G →* GL (Fin b) E) :
    ∃ C : G →* Mat (a + b) E, ∀ g, (C g).trace = (A g).val.trace + (B g).val.trace :=
  ⟨(reindexAlgEquiv E E finSumFinEquiv).toMonoidHom.comp ⟨⟨fun g => fromBlocks (A g).val 0 0 (B g).val, by simp⟩, fun g h => by simp [fromBlocks_multiply]⟩,
    fun g => (finSumFinEquiv.symm.sum_comp fun x => fromBlocks (A g).val 0 0 (B g).val x x).trans (Fintype.sum_sum_type _)⟩

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {ℓ r d : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {τ : Gal(AlgebraicClosure F/F) →* GL (Fin d) (PadicAlgCl ℓ)} {U : Rep F ℓ r}

theorem facts : IntegralRep.SeriesFacts F ℓ := open IntegralRep in
  series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces F ℓ

theorem isMaximal {v : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver v.asIdeal) : 𝔓.IsMaximal :=
  have := v.isMaximal
  .of_liesOver_isMaximal 𝔓 v.asIdeal

theorem unramified_iff {v} : IsUnramifiedAt ρ v ↔ FontaineMazurTheory.Checks.DeRhamExamples.Unramified ρ v :=
  ⟨fun h 𝔓 m o => h 𝔓 ⟨m.isPrime, o⟩, fun h 𝔓 p => h 𝔓 (isMaximal p.1 p.2) p.2⟩

theorem geometric_iff : Geometric ρ ↔ FontaineMazurTheory.Checks.DeRhamExamples.Geometric ρ :=
  .trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩ (FontaineMazurTheory.Checks.DeRhamExamples.geometric_iff ρ).symm

theorem image (h : PureGeometricRepresentations.IsImage τ ρ) (g : Geometric ρ) : Geometric τ :=
  ⟨h.continuous g.1, g.2.subset fun _ ⟨𝔓, a, b, x, c, ne⟩ => ⟨𝔓, a, b, x, c, mt h.eq_one ne⟩, h.isDeRham (geometric_iff.1 g)⟩

theorem untwist {m : ℤ} (g : Geometric (twist ρ m)) : Geometric ρ := by
  have h := (geometric_iff.1 g).twist (-m)
  rwa [FontaineMazurTheory.Checks.DeRhamExamples.twist_twist_neg, ← geometric_iff] at h

theorem twist_val (m : ℕ) (g) : (twist ρ m g).val = cyclotomic ℓ g ^ m • (ρ g).val := by
  rw [FontaineMazurTheory.Checks.DeRhamExamples.twist_val, ← algebraMap_smul (R := ℚ_[ℓ]) (PadicAlgCl ℓ), zpow_natCast, map_pow]
  rfl

theorem twist_trace (m : ℕ) (g) : (twist ρ m g).val.trace = cyclotomic ℓ g ^ m * (ρ g).val.trace := by
  rw [twist_val, trace_smul, smul_eq_mul]

def tateTwist (U : Rep F ℓ r) (m : ℕ) : Rep F ℓ r where
  toHom := ⟨twist U.toHom.toMonoidHom m, FontaineMazurTheory.Checks.DeRhamExamples.continuous_twist U.toHom.continuous m⟩
  unramified := (U.unramified.and (FontaineMazurTheory.Checks.DeRhamExamples.eventually_notMem ℓ F)).mono fun _ h =>
    (unramified_iff (ρ := twist U.toHom.toMonoidHom m)).2 (((unramified_iff (ρ := U.toHom.toMonoidHom)).1 h.1).twist h.2 m)

theorem irreducible_tateTwist (h : U.IsIrreducible) (m : ℕ) : (tateTwist U m).IsIrreducible := ⟨h.1, fun W s => h.2 W fun g x hx => by
  have e : (twist U.toHom.toMonoidHom m g).val *ᵥ x ∈ W := s g x hx
  rw [twist_val, smul_mulVec] at e
  exact (W.smul_mem_iff (pow_ne_zero m ((_root_.map_ne_zero _).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _))))).1 e⟩

theorem of_arithmetic : Arithmetic U.toHom → IsIntegralSummand U := fun ⟨_, m, e, V, ⟨unr, b, int⟩, d, U', tr⟩ => by
  let W : Rep F ℓ e := IntegralRep.AdicJordanHolder.ofHom ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp V.toMonoidHom))
    ((Units.continuous_val.comp V.continuous).matrix_map (continuous_algebraMap _ (PadicAlgCl ℓ)))
    (unr.mono fun v ⟨_, h⟩ 𝔓 p g i => (congrArg (fun x : GL _ _ => (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix x.val) ((h 𝔓 p.1 p.2 g).1 i)).trans (map_one _))
  have key (g) : ((tateTwist W m).mat g).trace = cyclotomic ℓ g ^ m * algebraMap ℚ_[ℓ] _ (V g).val.trace :=
    (twist_trace m g).trans (congrArg _ (AddMonoidHom.map_trace (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (V g).val).symm)
  refine ⟨m, e, d, tateTwist W m, twist U' m, ⟨b, 1, (IntegralRep.places F).cofinite ((int.and (FontaineMazurTheory.Checks.DeRhamExamples.eventually_notMem ℓ F)).mono ?_)⟩,
    fun g => by rw [key, tr, twist_trace, mul_add]; rfl⟩
  rintro v ⟨h, away⟩ g ⟨𝔓, p, f⟩
  obtain ⟨a, eq, le⟩ := h g ⟨𝔓, p.1, p.2, f⟩
  refine ⟨a, ?_, ?_⟩
  · rw [key, IntegralRep.BCyc.cyclotomic_eq away p f, ← map_intCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), ← eq, map_mul, map_pow, map_natCast]
    rfl
  · rw [one_mul, Real.rpow_natCast, IntegralRep.norm]
    exact_mod_cast le

theorem constituent (P : St_piece) {T : Rep F ℓ d} (c : T.IsConstituent U) : IsIntegralSummand U → Geometric T.toHom.toMonoidHom :=
  fun ⟨m, e, _, V, U', int, tr⟩ => by
  obtain ⟨irr, _, B, split⟩ := (facts.constituent_iff U T).1 c
  obtain ⟨C, add⟩ := exists_add (twist B.toHomUnits m) U'
  have irr := irreducible_tateTwist irr m
  obtain ⟨w, piece⟩ := (P F ℓ e d V _ int).1 ((facts.constituent_iff V _).2 ⟨irr, _, C, fun g => by
    rw [tr, split, add, twist_trace, mul_add, add_assoc]
    exact congrArg (· + _) (twist_trace m g).symm⟩)
  refine untwist (((P F ℓ e d V _ int).2 w piece).2 (.inl fun W s => ?_)).1
  obtain rfl | rfl := irr.2 W s
  exacts [⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩, ⟨⊥, fun _ _ h => by rw [(Submodule.mem_bot _).1 h, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩]

theorem semisimplify (S : SemisimplificationExists) (h : ∀ (d : ℕ) (T : Rep F ℓ d), T.IsConstituent U → Geometric T.toHom.toMonoidHom) :
    ∃ R : Rep F ℓ r, IsSemisimple R.toHom.toMonoidHom ∧ Geometric R.toHom.toMonoidHom ∧ ∀ g, (R.mat g).trace = (U.mat g).trace := by
  obtain ⟨c⟩ := facts.series U
  obtain ⟨R, s, e, -, -, g⟩ := S F ℓ r U c
  exact ⟨R, s, g fun i => h _ _ ((facts.constituent U c _).2 ⟨i, .refl _ _, fun _ _ => rfl⟩),
    fun x => by rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, e]⟩

variable {σ : K ≃+* F} {θ : Gal(AlgebraicClosure K/K) ≃* Gal(AlgebraicClosure F/F)}

theorem place (t : IsTransport σ θ) : ∃ e : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F), ∀ v, (e v).asIdeal.absNorm = v.asIdeal.absNorm ∧
    ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∃ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal ∧ 𝔔.LiesOver (e v).asIdeal ∧
      ∀ g n, (∀ x, g • x - x ^ n ∈ 𝔓) → ∀ y, θ g • y - y ^ n ∈ 𝔔 := by
  let e := (HeightOneSpectrum.equivOfRingEquiv (mapRingEquiv σ).symm).symm
  refine ⟨e, e.symm.surjective.forall.2 fun v => ?_⟩
  rw [e.apply_symm_apply]
  exact ⟨(Nat.card_congr (Ideal.quotientEquiv _ _ (mapRingEquiv σ) (Ideal.map_comap_of_surjective _ (mapRingEquiv σ).surjective _).symm).toEquiv).symm,
    fun 𝔓 p o => t.prime _ 𝔓 (isMaximal p o) o⟩

theorem move (t : IsTransport σ θ) {m : ℕ} {V : GaloisRep F ℚ_[ℓ] d} : IntegralTraces m V → IntegralTraces m (V.comp ⟨θ.toMonoidHom, t.continuous⟩) :=
  fun ⟨unr, b, int⟩ => by
  obtain ⟨e, h⟩ := place t
  refine ⟨(e.injective.tendsto_cofinite.eventually unr).mono fun v ⟨f, x⟩ => ⟨f, fun 𝔓 p o g => ?_⟩, b,
    (e.injective.tendsto_cofinite.eventually int).mono fun v x g ⟨𝔓, p, o, f⟩ => ?_⟩ <;> obtain ⟨𝔔, p', o', c⟩ := (h v).2 𝔓 p o
  · exact ⟨fun i => (x 𝔔 p'.isPrime o' (θ g)).1 fun y => by simpa using c g 1 (fun z => by simpa using i z) y,
      fun i => (x 𝔔 p'.isPrime o' (θ g)).2 (c g _ ((h v).1 ▸ i))⟩
  · exact (h v).1 ▸ x (θ g) ⟨𝔔, p'.isPrime, o', c g _ ((h v).1 ▸ f)⟩

theorem arithmetic (S : SemisimplificationExists) (h : ∀ (d : ℕ) (T : Rep F ℓ d), T.IsConstituent U → Geometric T.toHom.toMonoidHom) : Arithmetic U.toHom := by
  obtain ⟨R, s, geo, tr⟩ := semisimplify S h
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := Model.exists_transport σ
  have g := geo.move t
  obtain ⟨-, m, e, V, int, d, R', eq⟩ := ((galois_rep_definitions_comparison_holds k).2.2.1 ℓ r ⟨_, g.1⟩ ((Model.semisimple_iff θ _).1.2 s)).1.2 ⟨g.1, g.2, g.3⟩
  refine ⟨U.unramified.mono fun v u => ⟨U.localPolynomial v, fun 𝔓 p o x => ⟨u 𝔓 ⟨p, o⟩ x, fun f => ((IntegralRep.«local» F ℓ r U v).2 x u ⟨𝔓, ⟨p, o⟩, f⟩).symm⟩⟩,
    m, e, _, move t.symm int, d, R'.comp θ.symm.toMonoidHom, fun x => (eq (θ.symm x)).trans (congrArg (· + _) ?_)⟩
  exact (congrArg (fun y => (R.mat y).trace) (θ.apply_symm_apply x)).trans (tr x)

end Summand
open Summand

theorem st_criterion : St_criterion := fun S P F _ _ ℓ r _ => by
  refine ⟨fun ρ g => ⟨⟨⟨ρ, g.1⟩, (geometric_iff.1 g).2.1.mono fun _ => (unramified_iff (ρ := ρ)).2⟩, rfl⟩, fun U => ⟨?_, ?_, fun s h => ?_⟩⟩
  · tfae_have 1 → 3 := fun h _ _ c => constituent P c h
    tfae_have 3 → 2 := arithmetic S
    tfae_have 2 → 1 := of_arithmetic
    tfae_finish
  · rintro (h | g)
    · exact ⟨0, r, 0, U, 1, h, fun _ => by simp⟩
    · exact of_arithmetic (arithmetic S fun _ _ ⟨_, W, p, q⟩ =>
        image (PureGeometricRepresentations.isImage_of_isSubquotient ⟨W, p, q.onto, fun x y m => ⟨q.stable x y m, q.comm x y m⟩⟩) g)
  · obtain ⟨R, s', g, tr⟩ := semisimplify S fun _ _ c => constituent P c h
    obtain ⟨T, e⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ r _ _ s' s tr
    exact image ⟨LinearMap.mulRight _ T⁻¹.val ∘ₗ LinearMap.mulLeft _ T.val, fun x => congrArg Units.val (e x)⟩ g

end MainClauses.ArithmeticGeometry.Purity
