import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TopologicalGeneralLinear

set_option autoImplicit false

noncomputable section

open NumberField Filter Function
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IrrOn)
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open Lift (U)

namespace Level

theorem sum_eig {d : ℕ} (u : U d) : u.val.trace = (unitaryMatrixEigenvalues u).sum := Matrix.trace_eq_sum_roots_charpoly u.val

theorem conj_inv {d : ℕ} (u : U d) : (u⁻¹).val.trace = conj u.val.trace := by
  have h : (u⁻¹).val = u.val.conjTranspose := rfl
  rw [h, Matrix.trace_conjTranspose]
  rfl

theorem second (n : ℕ) : SecondCountableTopology (U n) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

abbrev sub {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [SecondCountableTopology A] (G : Subgroup A) [CompactSpace G] : Cpt := Cpt.mk G

theorem separatedGL (n : ℕ) : T2Space (GL (Fin n) ℂ) := inferInstance
theorem separated (n : ℕ) : T2Space (U n) := inferInstance

section
variable {n : ℕ} {K : Subgroup (GL (Fin n) ℂ)} (u : K →ₜ* U n) (b : GL (Fin n) ℂ) (h : ∀ a, (u a).val = (b * a * b⁻¹).val)
include h

theorem keeps (a : K) : (u a).val.trace = a.val.val.trace := by
  rw [h, Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj b _

theorem keeps_inv (a : K) : conj (u a).val.trace = a⁻¹.val.val.trace := by
  rw [← conj_inv, ← map_inv, keeps u b h]

theorem faithful : Injective u := fun a a' e => by
  have h1 : (b * a * b⁻¹).val = (b * a' * b⁻¹).val := by rw [← h, ← h, e]
  exact Subtype.ext (mul_left_cancel (mul_right_cancel (Units.ext h1)))
end

end Level

theorem s_level : St_alike → St_parts → St_form → St_factor → SatoTateEquidistribution → St_level := by
  intro hA hP hF hX hE k _ n ℓ _ σ R D c γ ρ K x z L
  obtain ⟨e1, e2, -, u, b, hu, tw⟩ := hE k n ℓ σ R D c γ ρ K x z L
  have cK : CompactSpace K := isCompact_iff_compactSpace.1 L.max.prop.2
  have cΓ : CompactSpace (image ρ) := ((L.heads.sums.single n ρ).1 z L.frob).compact
  have s1 := secondGL n
  have s2 := Level.second n
  have s3 := Level.separatedGL n
  have s4 := Level.separated n
  have s5 := Level.groupGL n
  let j' : image ρ →ₜ* U n := ⟨(image ρ).subtype, continuous_subtype_val⟩
  refine hA k (Level.sub K) (Level.sub (image ρ)) n u j' x (toImage ρ ∘ z) (Level.faithful u b hu) Subtype.val_injective e1 e2 fun p q => ?_
  obtain ⟨s, d, T, t, hT, ht⟩ := hP k n ℓ σ R L.geometric K L.max.prop.1 L.max.prop.2 p q
  choose τ hτ using fun i => hF k (d i) ℓ σ (T i) D c γ L.heads L.gal (hT i).1 (hT i).2.1
  have h1 : ∀ i, ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (t i (x v)) = unitaryMatrixEigenvalues (τ i (z v)) := fun i => by
    filter_upwards [L.rep, (hτ i).2] with v hr hv
    rw [(hT i).2.2 _ _ hr, hv _ (L.frob v)]
  have h2 : ∀ g : K, ∑ i, (t i g).val.trace = (u g).val.trace ^ p * conj (u g).val.trace ^ q := fun g => by
    rw [ht, Level.keeps_inv u b hu, Level.keeps u b hu]
  obtain ⟨t', ht', hs⟩ := hX D k L.heads n p q s d ρ τ z L.frob (by
    filter_upwards [eventually_all.2 h1, tw] with v hv hw
    have hw' : (ρ (z v)).val.trace = (u (x v)).val.trace := by
      rw [Level.sum_eig, Level.sum_eig]
      exact congrArg Multiset.sum hw.symm
    rw [hw', ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [Level.sum_eig, Level.sum_eig, hv i])
  refine ⟨s, d, t, t', fun i => ⟨⟨(hτ i).1.1, fun M hM => (hτ i).1.2 M fun w _ => ?_⟩, ?_⟩, h2, hs⟩
  · have := hM (toImage ρ w) trivial
    rwa [show t' i (toImage ρ w) = τ i w from ht' i w] at this
  · filter_upwards [h1 i] with v hv
    exact hv.trans (congrArg unitaryMatrixEigenvalues (ht' i (z v)).symm)

end MainClauses.ArithmeticGeometry.Name
