import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.HeckeCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} {χ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

def signTwist (a : SymmetricPowerDeduction.RI × ℝ) : SymmetricPowerDeduction.RI × ℝ := (a.1.map (Prod.map not id) id, a.2)

structure IsTwistBy (χ : CharactersWithLocalConditions.G → ℂ) (φ φ' : TotallyRealAndCMFunctoriality.Fam F) : Prop where
  finite : ∀ v, WeilDeligneTheory.chP _ (φ'.fin v) = χ * WeilDeligneTheory.chP _ (φ.fin v)
  real : ∀ (v : AutomorphicRepresentationsGL.RP F) (c : CharactersWithLocalConditions.G), c ∈ galois F → WeilDeligneTheory.IsConjAt F v.1 c → φ'.re v = if χ c = 1 then φ.re v else (φ.re v).map signTwist
  complex : φ'.co = φ.co

variable (σ) in
theorem IsFiniteCharacter.exists_complex (hχ : IsFiniteCharacter (galois F) χ) :
    ∃ ξ : CharactersWithLocalConditions.Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ξ ∧ (∀ g, ξ g = σ (χ g)) ∧ extendedTrace (lineOf σ ξ) = χ := by
  obtain ⟨ξ, value⟩ : ∃ ξ : CharactersWithLocalConditions.Gal F →* ℂˣ, ∀ g, ξ g = σ (χ g) :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun g => σ (χ g), by simp [hχ.one.self_of_nhds]⟩, fun g h => by
      simp [hχ.mul _ ((galois_eq F).ge g.2) _ ((galois_eq F).ge h.2)]⟩, fun _ => rfl⟩
  obtain ⟨N, finite, one⟩ := (krullTopology_mem_nhds_one_iff ..).1 hχ.one
  refine ⟨ξ, ⟨N, finite, fun g hg => Units.ext (by simp [value, show χ g = 1 from one hg])⟩, value, funext fun g => ?_⟩
  by_cases mem : g ∈ galois F
  · obtain ⟨g, rfl⟩ := mem
    rw [extendedTrace_inclusion, lineOf_apply, Matrix.trace_diagonal, Fin.sum_univ_one, value, σ.symm_apply_apply]
    rfl
  · rw [extendedTrace_of_notMem _ g mem, hχ.zero g mem]

variable (σ) in
include σ in
theorem IsFiniteCharacter.isArithmetic (hχ : IsFiniteCharacter (galois F) χ) : ∃ bad, IsArithmetic bad (galois F) 0 χ := by
  obtain ⟨ξ, level, -, rfl⟩ := hχ.exists_complex σ
  obtain ⟨η, art, -⟩ := (SolubleTowers.art F).1 ξ level
  exact (matches_lineOf σ level art).1

section

variable {n : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp F (Fin n)) {ξ : CharactersWithLocalConditions.Gal F →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke F} (level : SolubleTowers.HasFiniteLevel₅ ξ) (art : AutomorphicRepresentationsGL.IsArt ξ η)
include level art

private theorem parameterTrace_twist [Correspondence] {θ : CharactersWithLocalConditions.G → ℂ} (value : ∀ g, ξ g = θ g) (v P max below) :
    let x : WeilDeligneTheory.Pt := ⟨F, inferInstance, v, P, max, below⟩
    WeilDeligneTheory.chP x ((ρ.tw η).par x) = θ * WeilDeligneTheory.chP x (ρ.par x) := by
  obtain rfl : v = (PolarisedDeformation.pt F P max).v := IsDedekindDomain.HeightOneSpectrum.ext below.symm
  intro x
  rw [(LocalCoefficients.Det.parOps Correspondence.supercuspidal n x ρ).2.1 η, LocalLanglandsCorrespondence.recs.chP_tenP, mul_comm]
  ext g
  by_cases mem : g ∈ x.W
  · have fixes : g ∈ CharactersWithLocalConditions.Gal F := ((WeilDeligneTheory.weil.le x).2 mem).2
    refine congrArg (· * _) ((LocalCoefficients.Lift.chP_parQ_eq_recL x (η.loc_cont _) ⟨g, mem⟩).trans (.trans ?_ (value ⟨g, fixes⟩)))
    exact congrArg Units.val (((SolubleTowers.art F).2.2 ξ η level art).2 P max ⟨g, fixes⟩ ⟨g, mem⟩ rfl).symm
  · simp [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ mem]

private theorem parR_twist (v : AutomorphicRepresentationsGL.RP F) {c : CharactersWithLocalConditions.Gal F} (conj : WeilDeligneTheory.IsConjAt F v.1 c) :
    (ρ.tw η).parR v = if (ξ c : ℂ) = 1 then ρ.parR v else (ρ.parR v).map signTwist := by
  obtain ⟨N, finite, one⟩ := level
  obtain ⟨negative, positive⟩ := art.re ClassFieldsTheory.classFieldTheory_of_reciprocity (AutomorphicRepresentationsGL.cont_fin finite one) v
  have twist (e : Bool) (sign : (ξ c : ℂ) = (-1) ^ e.toNat) :
      (ρ.tw η).parR v = (ρ.parR v).map fun a => (a.1.map (Prod.map (xor · e) id) id, a.2) := by
    refine (((LocalCoefficients.locInf F n ρ).1 v).2.2.2.1 η e 0 0 fun y => ?_).trans (.trans (Multiset.bind_congr ?_) (Multiset.bind_singleton ..))
    · rw [AutomorphicRepresentationsGL.hecke_det_realInclusion, AutomorphicRepresentationsGL.chR]
      rcases y.ne_zero.lt_or_gt with h | h
      · rw [show η.re v y = η.re v (-1) * η.re v (-y) by simp [← map_mul], positive (-y) (by simpa), negative c conj]
        simp [sign, h]
      · simp [positive y h, h]
    · rintro ⟨a | a, x⟩ - <;> refine (Multiset.singleton_bind ..).trans (congrArg ({·} : SymmetricPowerDeduction.RI × ℝ → Multiset _) ?_) <;> simp [Prod.map] <;> rfl
  have square : (ξ c : ℂ) * ξ c = 1 := by rw [← negative c conj, ← Units.val_mul, ← map_mul]; simp
  split_ifs with even
  · simpa [← Function.id_def] using twist false (by simpa using even)
  · unfold signTwist
    simpa using twist true (by simpa using (mul_self_eq_one_iff.1 square).resolve_left even)

private theorem complexParameter_twist₄ (v : AutomorphicRepresentationsGL.CP F) : (ρ.tw η).parC v = ρ.parC v := by
  obtain ⟨N, pos, one⟩ := (SolubleTowers.PrescribedCharacters.isOfFinOrder_of_isArt level art).exists_pow_eq_one
  refine (((LocalCoefficients.locInf F n ρ).2 v).2.2.1 η 0 0 fun y => ?_).trans (by simp)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) pos
  lift z to ℂˣ using (isUnit_pow_iff pos.ne').1 (hz ▸ y.isUnit)
  obtain rfl : z ^ N = y := Units.ext hz
  rw [AutomorphicRepresentationsGL.hecke_det_complexInclusion, map_pow, show η.co v z ^ N = 1 from DFunLike.congr_fun one _]
  simp [AutomorphicRepresentationsGL.chC]

end

theorem IsAttached.exists_twist [Correspondence] (h : IsAttached σ.toRingHom w τ π) (hχ : IsFiniteCharacter (galois F) χ) :
    ∃ π' : AutomorphicRepresentationsGL.UC F, IsAttached σ.toRingHom w (χ * τ) π' ∧ IsTwistBy (σ ∘ χ) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π') := by
  obtain ⟨Z, same, almost⟩ := h
  obtain ⟨ξ, level, value, trace⟩ := hχ.exists_complex σ
  obtain ⟨η, art, finite⟩ := (SolubleTowers.art F).1 ξ level
  refine ⟨⟨⟨_, π.1.2.tw η⟩, π.2.1, unitary_twist π.2.2 finite⟩,
    ⟨product Z (heckeSystem η), ?_, (almost.and (LocalCoefficients.BaseChangeRankOne.unr_ae η)).mono fun _ k => k.1.twist π.2.1 k.2⟩,
    fun v => parameterTrace_twist π.1.2 level art value v _ _ _, fun v c mem conj => ?_, funext (complexParameter_twist₄ π.1.2 level art)⟩
  · rw [mul_comm, ← trace]
    exact same.product (matches_lineOf σ level art)
  · exact (parR_twist π.1.2 level art v (c := ⟨c, (galois_eq F).le mem⟩) conj).trans (by rw [value]; rfl)

end FontaineMazurTheory.Automorphy.CMFields
