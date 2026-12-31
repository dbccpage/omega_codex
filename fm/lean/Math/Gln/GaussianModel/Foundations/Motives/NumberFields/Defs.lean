import Gln.GaussianModel.Foundations.Theta.Defs
import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Finset
open Ideles (Place)
open GaussianFoundations.Theta (Line)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L]

structure IsFrob (p : ℕ) (𝔭 : Place K) (F : K ≃ₐ[ℚ] K) : Prop where
  mem : (p : 𝓞 K) ∈ 𝔭.asIdeal
  sub_mem (x : 𝓞 K) : F • x - x ^ p ∈ 𝔭.asIdeal

@[simps] def conjLine {𝓜 : LargeMatrices K L} (g : K ≃ₐ[ℚ] K) (X : Line 𝓜) : Line 𝓜 where
  pts := X.pts.map g.toEquiv.toEmbedding
  mark b := X.mark (g.symm b)
  off _ := X.off _
  neutral _ := X.neutral _
  mark_eq_top h := X.mark_eq_top (mt mem_map_equiv.2 h)

structure IsFieldCode (V : Place K → L.Div) (A : ℝ → (K ≃ₐ[ℚ] K) → L.Sub Unit) : Prop where
  uniformContinuous (g) : UniformContinuous (A · g)
  ht_le : ∃ C, ∀ t g, Bdl (A t g) ∧ ht (A t g) ≤ C * Real.exp t
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ t g,
    distAt ((h * Real.exp t * Real.log p) • V 𝔭) (A (t + Real.log p) (g * F)) (A t g) ≤ ε

theorem exists_layers : ∃ E : ℕ → FiniteGaloisIntermediateField ℚ Qbar, Monotone E ∧ ∀ x, ∃ n, x ∈ (E n).toIntermediateField := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨e, s⟩ := exists_surjective_nat Qbar
  exact ⟨fun n => .adjoin ℚ (e '' Set.Iic n),
    fun m n l => (FiniteGaloisIntermediateField.le_iff ..).2 (IntermediateField.normalClosure_mono _ _ (IntermediateField.adjoin.mono _ _ _ (by gcongr))),
    s.forall.2 fun n => ⟨n, FiniteGaloisIntermediateField.subset_adjoin ℚ _ ⟨n, le_refl n, rfl⟩⟩⟩

def layer (n : ℕ) : IntermediateField ℚ Qbar := exists_layers.choose n

instance (n) : NumberField (layer n) := { to_finiteDimensional := (exists_layers.choose n).finiteDimensional }
instance (n) : IsGalois ℚ (layer n) := (exists_layers.choose n).isGalois

theorem layer_mono : Monotone layer := fun _ _ l => exists_layers.choose_spec.1 l
theorem exists_mem_layer (x) : ∃ n, x ∈ layer n := exists_layers.choose_spec.2 x

variable (L) in
structure Splitting extends PrimeDivisors L Nat.Primes where
  part (n) : Place (layer n) → L.Div
  part_nonneg (n 𝔭) : 0 ≤ part n 𝔭
  divisorDegree_part_pos (n 𝔭) : 0 < ddeg (part n 𝔭)
  part_inf {n 𝔭 𝔮} : 𝔭 ≠ 𝔮 → part n 𝔭 ⊓ part n 𝔮 = 0
  sum_part {n} {p : Nat.Primes} (s : Finset (Place (layer n))) : (∀ 𝔭, 𝔭 ∈ s ↔ (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) → ∑ 𝔭 ∈ s, part n 𝔭 = div p
  part_le {m n 𝔭 𝔓} (h : m ≤ n) :
    𝔓.asIdeal.comap (RingOfIntegers.mapRingHom (IntermediateField.inclusion (layer_mono h)).toRingHom) = 𝔭.asIdeal → part n 𝔓 ≤ part m 𝔭

end GaussianFoundations.Motives.Fields
