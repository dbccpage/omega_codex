import Gln.GaussianModel.Foundations.Statement.MatrixCoefficients

noncomputable section
namespace GaussianFoundations.Motives
open Submodule Set
open scoped Pointwise

theorem Arithmetic.card_pow_le {A : Type*} [CommMonoid A] [DecidableEq A] (Z : Finset A) (n : ℕ) : (Z ^ n).card ≤ (n + 1) ^ Z.card := by
  have : ∀ x ∈ Z ^ n, ∃ e : Z → ℕ, (∀ z, e z ≤ n) ∧ ∏ z, z.1 ^ e z = x := by
    induction n with
    | zero => exact fun x h => ⟨0, by simp_all⟩
    | succ n ih =>
      intro x h
      obtain ⟨x, k, z, m, rfl⟩ := Finset.mem_mul.1 (pow_succ Z n ▸ h)
      obtain ⟨e, l, rfl⟩ := ih x k
      exact ⟨fun y => e y + if y = ⟨z, m⟩ then 1 else 0, fun y => add_le_add (l y) (by split_ifs <;> simp), by
        simp only [pow_add, Finset.prod_mul_distrib]; simp⟩
  exact (Finset.card_le_card_of_surjOn (s := Fintype.piFinset fun _ : Z => Finset.Iic n) (fun e => ∏ z, z.1 ^ e z)
    fun x h => (this x h).imp fun e k => ⟨Fintype.mem_piFinset.2 fun z => Finset.mem_Iic.2 (k.1 z), k.2⟩).trans (by simp)

theorem Arithmetic.exists_subfamily {R V ι : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree R V] (v : ι → V) {Z : Finset V} (l : span R (range v) ≤ span R Z) :
    ∃ s ≤ Z.card, ∃ b : Fin s → ι, LinearIndependent R (v ∘ b) ∧ span R (range (v ∘ b)) = span R (range v) := by
  let M := span R (range v)
  have : Module.Finite R M := .of_injective _ (Submodule.inclusion_injective l)
  have := Module.finitePresentation_of_finite R M
  let w (x : ι) : M := ⟨v x, subset_span ⟨x, rfl⟩⟩
  have t : span R (range w) = ⊤ := top_unique (span_span_coe_preimage.ge.trans (span_mono fun x ⟨i, e⟩ => ⟨i, Subtype.ext e⟩))
  obtain ⟨κ, a, b, e⟩ := Module.exists_basis_of_span_of_flat w t
  let i := b.indexEquiv (Module.finBasis R M)
  have E : v ∘ a ∘ i.symm = M.subtype ∘ b.reindex i := funext fun k => by simp [e, w]
  refine ⟨_, (finrank_mono l).trans (finrank_span_finset_le_card Z), a ∘ i.symm, ?_, ?_⟩ <;> rw [E]
  · exact (b.reindex i).linearIndependent.map' _ (ker_subtype _)
  · rw [range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]

namespace System
open Arithmetic
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : System ℓ r) (N : ℕ)

theorem exists_le_span : ∃ Z : Finset (GalQ → ℚ_[ℓ]), Z.card ≤ (N + 1) ^ (r ^ 2 + 1) ∧ S.M N ≤ span _ Z := by
  classical
  obtain ⟨C, b⟩ := (isCompact_range (Continuous.norm (E := Fin r → Fin r → ℚ_[ℓ]) (f := S.ρ) S.ρ.continuous)).bddAbove
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max C 0)
  have c0 : 0 < ‖c‖ := (le_max_right ..).trans_lt l
  have k (g i j) : ‖S.ρ g i j / c‖ ≤ 1 := by
    rw [norm_div, div_le_one c0]
    exact (((norm_le_pi_norm (S.ρ g i) j).trans (norm_le_pi_norm (G := fun _ => Fin r → ℚ_[ℓ]) (S.ρ g) i)).trans (b ⟨g, rfl⟩)).trans
      ((le_max_left ..).trans l.le)
  let Z : Finset (GalQ → ℚ_[ℓ]) := insert 1 (Finset.univ.image fun (a : Fin r × Fin r) σ => c * S.ρ σ a.1 a.2)
  refine ⟨Z ^ N, (card_pow_le ..).trans (Nat.pow_le_pow_right N.succ_pos ((Finset.card_insert_le ..).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (by simp [sq]))))), span_le.2 ?_⟩
  rintro _ ⟨i, l, g, rfl⟩
  have : (fun σ => (S.ρ (σ * g)).trace) ∈ span ℤ_[ℓ] (Z : Set (GalQ → ℚ_[ℓ])) := by
    convert sum_mem fun a (_ : a ∈ Finset.univ (α := Fin r × Fin r)) => (span ℤ_[ℓ] (Z : Set (GalQ → ℚ_[ℓ]))).smul_mem ⟨_, k g a.2 a.1⟩
      (subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) with σ
    simp only [map_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_apply, Fintype.sum_prod_type]
    congr! 2 with i _ j
    change _ = S.ρ g j i / c * (c * S.ρ σ i j)
    field_simp [norm_pos_iff.1 c0]
  refine span_mono (Finset.coe_subset.2 (Finset.pow_subset_pow_right (Finset.mem_insert_self ..) l)) ?_
  rw [Finset.coe_pow, ← span_pow]
  exact pow_mem_pow _ this i

theorem exists_basis : ∃ s ≤ (N + 1) ^ (r ^ 2 + 1), ∃ b : Fin s → GalQ × Iic N,
    LinearIndependent ℚ_[ℓ] (fun a => translate (b a).1 (S.f (b a).2)) ∧ span _ (range fun a => translate (b a).1 (S.f (b a).2)) = S.M N := by
  obtain ⟨Z, c, l⟩ := S.exists_le_span N
  let v (x : GalQ × Iic N) := translate x.1 (S.f x.2)
  have e : span ℤ_[ℓ] (range v) = S.M N := congrArg _ (Set.ext fun _ => ⟨fun ⟨x, e⟩ => ⟨_, x.2.2, _, e⟩, fun ⟨i, l, g, e⟩ => ⟨(g, ⟨i, l⟩), e⟩⟩)
  obtain ⟨s, k, b, i, f⟩ := exists_subfamily v (e.trans_le l)
  exact ⟨s, k.trans c, b, (LinearIndependent.iff_fractionRing ℤ_[ℓ] _).1 i, f.trans e⟩

def rank : ℕ := (S.exists_basis N).choose

theorem rank_le : S.rank N ≤ (N + 1) ^ (r ^ 2 + 1) := (S.exists_basis N).choose_spec.1

def translateBasisElement (a : Fin (S.rank N)) : GalQ := ((S.exists_basis N).choose_spec.2.choose a).1
def basisDeg (a : Fin (S.rank N)) : ℕ := ((S.exists_basis N).choose_spec.2.choose a).2

theorem basisDeg_le (a) : S.basisDeg N a ≤ N := ((S.exists_basis N).choose_spec.2.choose a).2.2

def basis (a : Fin (S.rank N)) : GalQ → ℚ_[ℓ] := translate (S.translateBasisElement N a) (S.f (S.basisDeg N a))

theorem independent_basis : LinearIndependent ℚ_[ℓ] (S.basis N) := (S.exists_basis N).choose_spec.2.choose_spec.1
theorem span_basis : span _ (range (S.basis N)) = S.M N := (S.exists_basis N).choose_spec.2.choose_spec.2

variable {S N}

theorem f_mem {i} (l : i ≤ N) : S.f i ∈ S.M N := subset_span ⟨i, l, 1, rfl⟩

theorem sum_basis_mem {c : Fin (S.rank N) → ℚ_[ℓ]} : ∑ a, c a • S.basis N a ∈ S.M N ↔ ∀ a, ‖c a‖ ≤ 1 := by
  rw [← span_basis, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨d, e⟩ a => Fintype.linearIndependent_iffₛ.1 (S.independent_basis N) (fun a => (d a).1) c e a ▸ (d a).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩

variable (S N) in
theorem rank_pos : 0 < S.rank N := Fin.pos_iff_nonempty.2 <| not_isEmpty_iff.1 fun _ => by
  have := f_mem (S := S) N.zero_le
  simp [← span_basis, range_eq_empty, funext_iff, f] at this

theorem continuous_of_mem {x} (h : x ∈ S.M N) : Continuous x := by
  induction h using span_induction with
  | mem x h => obtain ⟨i, -, g, rfl⟩ := h; exact (S.ρ.continuous.comp (continuous_mul_const g)).matrix_trace.pow i
  | zero => exact continuous_const
  | add x y _ _ h k => exact h.add k
  | smul a x _ h => exact h.const_mul a.1

end System
end GaussianFoundations.Motives
