import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.CongruenceSubgroups

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.RankinSelbergDefinitions (pinf)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem exists_exponent {N : ℕ} (hN : N ≠ 0) : ∃ L > 0, ∀ u : (𝓞 F)ˣ, (N : 𝓞 F) ∣ (u ^ L).val - 1 := by
  have : Finite (𝓞 F ⧸ Ideal.span {(N : 𝓞 F)}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hN)
  refine ⟨Nat.card (𝓞 F ⧸ Ideal.span {(N : 𝓞 F)})ˣ, Nat.card_pos, fun u => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one]
  have := pow_card_eq_one' (x := Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F)})).toMonoidHom u)
  rw [← map_pow] at this
  exact congrArg Units.val this

def centre (n : ℕ) {A : Type} [CommRing A] : Aˣ →* GL (Fin n) A := (GeneralLinearGroup.scalar (Fin n)).copy (blockScalarDiagonal n) (funext diagonal_eq_scalar₂)

section
variable {A B : Type} [CommRing A] [CommRing B]
theorem map_scalarDiagonal₃ (f : A →+* B) (u : Aˣ) : GeneralLinearGroup.map f (blockScalarDiagonal n u : GL (Fin n) A) = blockScalarDiagonal n (Units.map f.toMonoidHom u) := by
  rw [diagonal_eq_scalar₂, diagonal_eq_scalar₂]
  exact GeneralLinearGroup.map_scalar f u
theorem scalarDiagonal_mul_comm (u : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n u * g = g * blockScalarDiagonal n u := by rw [diagonal_eq_scalar₂, GeneralLinearGroup.scalar_commute]
theorem continuous_scalarMatrix₅ [TopologicalSpace A] : Continuous (blockScalarDiagonal n : Aˣ → GL (Fin n) A) := by
  rw [show (blockScalarDiagonal n : Aˣ → GL (Fin n) A) = _ from funext diagonal_eq_scalar₂]
  exact continuous_scalar
end

theorem scalarDiagonal_mem_congruenceSubgroup {N : ℕ} (hN : N ≠ 0) {u : (𝓞 F)ˣ} (h : (N : 𝓞 F) ∣ u.val - 1) : ratF (GeneralLinearGroup.map (algebraMap (𝓞 F) F) (blockScalarDiagonal n u)) ∈ K F n N :=
  ratF_mem' hN _ fun a b => by
    by_cases e : a = b <;> simp [diagonal_eq_scalar₂, e, h]

omit [NumberField F] in
theorem arch_scalarMatrix (u : (𝓞 F)ˣ) : arch (GeneralLinearGroup.map (algebraMap (𝓞 F) F) (blockScalarDiagonal n u : GL (Fin n) _)) =
    blockScalarDiagonal n (Units.map ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toMonoidHom u) := map_scalarDiagonal₃ ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)) u

def idele : (InfiniteAdeleSpace F)ˣ →* (Ad F)ˣ := Units.map ((MonoidHom.inl _ _).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toMonoidHom)

variable (B : Basic F n)
include B

theorem slice_scalarMatrix (φ : G F n → ℂ) (a : (Ad F)ˣ) (y g) :
    φ (blockScalarDiagonal n a * (jArch g * finiteAdelicInclusion y)) = slice φ (blockScalarDiagonal n (Units.map finiteAdeleProjection.toMonoidHom a) * y) (blockScalarDiagonal n (Units.map pinf.toMonoidHom a) * g) := by
  rw [parts_mul B, ← map_scalarDiagonal₃, ← map_scalarDiagonal₃]
  rfl

theorem slice_idele (φ : G F n → ℂ) (z y g) : φ (blockScalarDiagonal n (idele z) * (jArch g * finiteAdelicInclusion y)) = slice φ y (blockScalarDiagonal n z * g) := by
  rw [slice_scalarMatrix B φ, show Units.map finiteAdeleProjection.toMonoidHom (idele z) = 1 from Units.ext rfl, show blockScalarDiagonal n (1 : (FiniteAdeleRingOf F)ˣ) = 1 from map_one (centre n), one_mul,
    show Units.map pinf.toMonoidHom (idele z) = z from Units.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply _)]

theorem central (φ : G F n → ℂ) (η y) (lev : OpenLevel φ) (un : IsUnitary η) (ch : HasCharacter η φ) : Central (slice φ y) := by
  by_cases z : slice φ y = 0
  · exact ⟨1, fun _ _ => by simp [z], fun _ => IsOfFinOrder.one⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 z
  obtain ⟨ω, h⟩ : ∃ ω : (InfiniteAdeleSpace F)ˣ →* Circle, ∀ z g, slice φ y (blockScalarDiagonal n z * g) = ω z * slice φ y g :=
    ⟨(η.comp idele).codRestrict (Submonoid.unitSphere ℂ) fun z => mem_sphere_zero_iff_norm.2 (un.2.1 _), fun z g => (slice_idele B φ z y g).symm.trans (ch _ _)⟩
  refine ⟨ω, h, fun u => ?_⟩
  obtain ⟨N, N0, hN⟩ := exists_level lev y
  obtain ⟨L, L0, hL⟩ := exists_exponent (F := F) N0
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨L, L0, Circle.ext (mul_right_cancel₀ hg ?_)⟩
  have := ch (Units.map (algebraMap F (Ad F)).toMonoidHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ L))) (jArch g * finiteAdelicInclusion y)
  rw [un.2.2, ← map_scalarDiagonal₃, ← map_scalarDiagonal₃, parts_mul B, infPart_rat B, finPart_rat, arch_scalarMatrix] at this
  rw [← map_pow, ← map_pow, ← h]
  exact (congrFun (hN _ (scalarDiagonal_mem_congruenceSubgroup N0 (hL u))) _).symm.trans this

end MainClauses.ArithmeticGeometry.Congruence.Slicing
