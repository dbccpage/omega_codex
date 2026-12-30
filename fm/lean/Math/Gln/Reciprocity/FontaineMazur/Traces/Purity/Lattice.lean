import Gln.Reciprocity.FontaineMazur.Character.Galois
import Gln.ForMathlib.Algebra.Matrix.Compound.Basic

noncomputable section

open Finset Filter NumberField FontaineMazurTheory.Character

namespace FontaineMazurTheory.Traces.Purity

variable {G : Type} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime] {N : Subgroup G}
  {t : G → PadicAlgCl ℓ}

def IsLattice (N : Subgroup G) (t : G → PadicAlgCl ℓ) : Prop :=
  ∃ (r : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℤ_[ℓ]), Continuous ρ ∧ N ≤ ρ.ker ∧
    ∀ g, t g = algebraMap ℤ_[ℓ] _ (ρ g).trace

theorem le_ker_comp {A B : Type} [Monoid A] [Monoid B] {ρ : G →* A} (le : N ≤ ρ.ker) (f : A →* B) :
    N ≤ (f.comp ρ).ker := fun _ h => (congrArg f (le h)).trans f.map_one

theorem isLattice_of {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℤ_[ℓ])
    (continuous : Continuous ρ) (le : N ≤ ρ.ker) (eq : ∀ g, t g = algebraMap ℤ_[ℓ] _ (ρ g).trace) :
    IsLattice N t :=
  ⟨_, (Matrix.reindexRingEquiv ℤ_[ℓ] (Fintype.equivFin n)).toMonoidHom.comp ρ,
    continuous.matrix_submatrix _ _, le_ker_comp le _, fun g =>
    (eq g).trans (congrArg _ ((Fintype.equivFin n).symm.sum_comp _).symm)⟩

namespace IsLattice

variable (h : IsLattice N t)
include h

theorem isTrace : IsTrace ⊤ t := by
  obtain ⟨r, ρ, -, -, eq⟩ := h
  exact ⟨by simp, r, ((algebraMap ℤ_[ℓ] _).mapMatrix.toMonoidHom.comp ρ).comp (Subgroup.subtype _),
    fun g => (eq g).trans (AddMonoidHom.map_trace _ _)⟩

theorem continuous : Continuous t := by
  obtain ⟨r, ρ, continuous, -, eq⟩ := h
  rw [funext eq]
  exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (continuous_subtype_val.comp continuous.matrix_trace)

theorem apply_eq [N.Normal] {g g' : G} (same : (g : G ⧸ N) = g') : t g = t g' := by
  obtain ⟨r, ρ, -, le, eq⟩ := h
  rw [eq, eq, ρ.eq_iff.2 (le (QuotientGroup.eq.1 same))]

theorem add_one : IsLattice N (t + 1) := by
  obtain ⟨r, ρ, continuous, le, eq⟩ := h
  refine isLattice_of (n := Fin r ⊕ Unit)
    (.comp ⟨⟨(Matrix.fromBlocks · 0 0 1), by simp⟩, by simp [Matrix.fromBlocks_multiply]⟩ ρ)
    (continuous.matrix_fromBlocks continuous_const continuous_const continuous_const) (le_ker_comp le _) fun g => ?_
  simp [eq, Matrix.trace]

open Science.SubspaceTheorem in
theorem esymm {m : ℕ} (small : m ≤ (eigenvalues t 1).card) : IsLattice N fun g => (eigenvalues t g).esymm m := by
  obtain ⟨r, ρ, continuous, le, eq⟩ := h
  have roots (g) : eigenvalues t g = ((ρ g).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).charpoly.roots :=
    eigenvalues_eq fun i => by rw [eq, map_pow, AddMonoidHom.map_trace, Matrix.map_pow, Linear.trace_pow]
  rw [roots, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim] at small
  refine isLattice_of (.comp ⟨⟨compound m, compound_one m⟩, compound_mul m⟩ ρ)
    (continuous_matrix fun _ _ => (continuous.matrix_submatrix _ _).matrix_det) (le_ker_comp le _) fun g => ?_
  change _ = algebraMap _ _ (compound m (ρ g)).trace
  rw [roots, AddMonoidHom.map_trace, ← compound_map]
  generalize (ρ g).map _ = A
  have := A.charpoly_coeff_eq_sum_minors m small
  rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by simp), A.charpoly_monic, one_mul,
    A.charpoly_natDegree_eq_dim, Nat.sub_sub_self small] at this
  rw [mul_left_cancel₀ (by simp) this, sum_subtype (p := (· ∈ Set.powersetCard (Fin r) m)) (F := inferInstance) _ (by simp)]
  exact sum_congr rfl fun S _ => (Matrix.det_submatrix_equiv_self (S.1.orderIsoOfFin S.2).toEquiv _).symm

end IsLattice

variable {E E' : IntermediateField ℚ (PadicAlgCl ℓ)}

structure IsSmallInteger (E : IntermediateField ℚ (PadicAlgCl ℓ)) (B : ℝ) (a : PadicAlgCl ℓ) : Prop where
  mem : a ∈ E
  isIntegral : IsIntegral ℤ a
  norm_le : ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ a‖ ≤ B

theorem IsSmallInteger.mono {B B' : ℝ} {a : PadicAlgCl ℓ} (h : IsSmallInteger E B a) (le : B ≤ B') :
    IsSmallInteger E B' a := ⟨h.1, h.2, fun σ => (h.3 σ).trans le⟩

theorem isSmallInteger_map {F : Type} [Field F] [NumberField F] (j : F →+* PadicAlgCl ℓ) (a : 𝓞 F) :
    IsSmallInteger j.toRatAlgHom.fieldRange (house (a : F)) (j a) :=
  ⟨⟨a, rfl⟩, a.2.map j.toIntAlgHom, fun σ => norm_embedding_le_house _ (σ.comp j)⟩

instance instFiniteDimensionalRatSubtypePadicAlgClMemIntermediateFieldFieldRange {F : Type} [Field F] [NumberField F] (j : F →ₐ[ℚ] PadicAlgCl ℓ) : FiniteDimensional ℚ j.fieldRange :=
  j.toLinearMap.finiteDimensional_range

def Moderate (E : IntermediateField ℚ (PadicAlgCl ℓ)) (a : ℕ → PadicAlgCl ℓ) : Prop :=
  ∃ exceptions : Set ℕ,
    (∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop, ({p ∈ exceptions | (p : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p.Prime → p ∉ exceptions → IsSmallInteger E (Real.exp ((p : ℝ) ^ ε)) (a p)

open Real in
theorem eventually_mul_exp_le (C κ : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, C * (p : ℝ) ^ κ * exp ((p : ℝ) ^ (ε / 2)) ≤ exp ((p : ℝ) ^ ε) := by
  have far := (tendsto_rpow_atTop (half_pos pos)).comp tendsto_natCast_atTop_atTop
  filter_upwards [far.eventually_ge_atTop 2,
    far.eventually ((tendsto_exp_div_rpow_atTop (κ / (ε / 2))).eventually_ge_atTop C), eventually_gt_atTop 0]
    with p two large ppos
  simp only [Function.comp] at two large
  rw [← rpow_mul p.cast_nonneg, mul_div_cancel₀ _ (half_pos pos).ne', le_div_iff₀ (by positivity)] at large
  grw [large, ← exp_add, exp_le_exp]
  conv_rhs => rw [← add_halves ε, rpow_add (by positivity)]
  nlinarith

theorem Moderate.imp {a a' : ℕ → PadicAlgCl ℓ} (h : Moderate E a) (C κ : ℝ) (le : ∀ᶠ p : ℕ in atTop,
    p.Prime → ∀ B, 1 ≤ B → IsSmallInteger E B (a p) → IsSmallInteger E' (C * (p : ℝ) ^ κ * B) (a' p)) :
    Moderate E' a' := by
  refine Exists.imp (fun _ => And.imp_right fun small ε pos => ?_) h
  filter_upwards [le, small _ (half_pos pos), eventually_mul_exp_le C κ pos] with p le small room prime outside
  exact (le prime _ (Real.one_le_exp (by positivity)) (small prime outside)).mono room

end FontaineMazurTheory.Traces.Purity
