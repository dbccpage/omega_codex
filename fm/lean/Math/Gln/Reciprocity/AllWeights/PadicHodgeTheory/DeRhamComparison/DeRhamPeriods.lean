import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DeRhamRingComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.PeriodRingQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TiltOfIntegers
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.SenFontaineTheory
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.PassageToIntervalRing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrixLemmas
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness

set_option maxHeartbeats 200000

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeRhamPeriods₃

variable {p : ℕ} [Fact p.Prime]

theorem σD_alg (g : PadicHodge.Γ p) (x : PadicHodge.BdRPlus p) : PadicHodge.σD g (algebraMap _ (PadicHodge.BdR p) x) = algebraMap _ (PadicHodge.BdR p) (PadicHodge.σDp g x) := by
  simp only [PadicHodge.σD, AlgHom.coe_mk]
  exact IsLocalization.map_eq (M := PadicHodge.deRhamSubmonoid p) (T := PadicHodge.deRhamSubmonoid p) (S := PadicHodge.BdR p) (Q := PadicHodge.BdR p) (g := PadicHodge.σDp g) _ x

theorem exists_plus : ∃ ψ : DeRhamLocal.DeRhamPeriodRingPlus p →+* PadicHodge.BdRPlus p, (∀ c : ℤ_[p], ψ (DeRhamLocal.iota p (DeRhamLocal.zW p c)) = PadicHodge.aD p (algebraMap _ _ c)) ∧
    (∀ g φ, DeRhamLocal.IsLift g φ → ∀ x, ψ (φ x) = PadicHodge.σDp g (ψ x)) ∧ ∃ a ∈ DeRhamLocal.kerTheta p, ψ (DeRhamLocal.iota p a) = PadicHodge.aD p (PadicHodge.xi p) := by
  obtain ⟨u, onto, ker, linear, natural⟩ := Tilt.exists_ainf (p := p)
  have ker' (a) : u a ∈ DeRhamLocal.kerTheta p ↔ PadicHodge.xi p ∣ a := by
    rw [ker, ← RingHom.mem_ker, PadicHodge.ai.ker, Ideal.mem_span_singleton]
  obtain ⟨ψ, value, moves⟩ := exists_compare (R := PadicHodge.AinfP p) PadicHodge.G.kerP_eq onto ker'
  exact ⟨ψ, fun c => (congrArg (fun a => ψ (DeRhamLocal.iota p a)) (linear c).symm).trans (value _),
    fun g φ lift => moves g (PadicHodge.σA g).toRingHom (PadicHodge.σDp g) φ lift (PerfectRingCohomology.xi_σ g).dvd (natural g) (PadicHodge.G.galois_ainfToBdRPlus g),
    _, (ker' _).2 dvd_rfl, value _⟩

theorem isUnit_p : IsUnit (p : PadicHodge.BdR p) := by
  have := ((IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.AinfP p) (p : PadicHodge.Ainf p)).map (algebraMap _ (PadicHodge.BdRPlus p))).map
    (algebraMap _ (PadicHodge.BdR p))
  rwa [map_natCast, map_natCast, map_natCast] at this

theorem isField : IsField (PadicHodge.BdR p) := by
  obtain ⟨_, _, irr⟩ := (PadicHodge.bdRPlusProperties_holds p).dom
  have := (PadicHodge.bdRPlusProperties_holds p).loc
  exact isField_away irr

variable {B : Type} [Field B] [Algebra ℚ_[p] B] {α : PadicHodge.Γ p → B →ₐ[ℚ_[p]] B} (f : PadicHodge.BdR p ≃+* B)
  (linear : ∀ c : ℤ_[p], f (algebraMap ℤ_[p] _ c) = algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] c)) (moves : ∀ g x, f (PadicHodge.σD g x) = α g (f x))

include linear moves

theorem adm {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicHodge.Γ p →* Matrix d d ℤ_[p]} (h : DeRhamLocal.IsDeRhamRepresentation ρ) :
    Adm α Set.univ fun g => (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨ψ, zp, act, a, ha, e⟩ := exists_plus (p := p)
  obtain ⟨F, hF⟩ : ∃ F : DeRhamLocal.DeRhamPeriodRingPlus p →+* B, ∀ x, F x = f (algebraMap _ (PadicHodge.BdR p) (ψ x)) :=
    ⟨f.toRingHom.comp ((algebraMap _ (PadicHodge.BdR p)).comp ψ), fun _ => rfl⟩
  refine adm_of_deRham F (fun c => ?_) (fun g φ lift x => ?_) ⟨a, ha, ?_⟩ h
  · rw [hF, zp]
    exact linear c
  · rw [hF, hF, act g φ lift, ← σD_alg, moves]
  · have := (PadicHodge.bdRPlusProperties_holds p).loc
    rw [hF, e]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.BdR p) (PadicHodge.aD p (PadicHodge.xi p))).map f).ne_zero

theorem adm_of_hasWeights {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicHodge.Γ p →* Matrix d d ℤ_[p]} (cont : Continuous ρ) {i : ℕ}
    (h : ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k)) :
    Adm α Set.univ fun g => (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨u, onto, ker, lin, natural⟩ := Tilt.exists_ainf (p := p)
  have Br := Tilt.bridge (S := AinfSetting p) onto PadicHodge.ai.ker ker lin natural fun _ => rfl
  let ρ' : PadicHodge.Γ p →* Matrix d d ℤ_[p] :=
    ⟨⟨fun g => (ρ g⁻¹)ᵀ, by simp⟩, fun a b => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul]⟩
  have cont' : Continuous ρ' := (cont.comp continuous_inv).matrix_transpose
  have e : (fun g => (ρ' g⁻¹)ᵀ) = ρ := funext fun g => (transpose_transpose _).trans (congrArg ρ (inv_inv g))
  refine (adm f linear moves (deRham_of_kills cont' (i := i) fun k => Br.kills (e ▸ h k))).dual fun g _ => ?_
  change ((ρ g).map _)ᵀ * ((ρ g⁻¹)ᵀ).map _ = 1
  rw [transpose_map, ← transpose_mul, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _),
    transpose_one]

theorem deR {r : ℕ} {H : Subgroup (PadicHodge.Γ p)} {L : PadicHodge.LRep p r} (h : Summand α (H : Set (PadicHodge.Γ p)) L) (op : IsOpen (H : Set (PadicHodge.Γ p))) :
    PadicHodge.DeR H L := by
  refine ⟨⟨op, h.mul, h.continuousOn (continuous_algebraMap _ _)⟩, ?_⟩
  obtain ⟨d, R, R', π, s, -, adm, one, comm, -⟩ := h
  obtain ⟨W, hW⟩ := DeR.exists_gl (k := PadicHodge.Qp p) f linear PadicHodge.σD moves (adm.quot one fun g hg => (comm g hg).2)
  refine ⟨W, fun g hg => ?_⟩
  rw [PadicHodge.act, (comm g hg).1]
  exact hW g hg

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeRhamPeriods₃
