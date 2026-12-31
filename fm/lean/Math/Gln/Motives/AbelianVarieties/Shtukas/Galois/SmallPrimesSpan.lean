import Gln.Motives.AbelianVarieties.Shtukas.Galois.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Order

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Galois
open MeasureTheory Real Module

def InWindow (S : Finset ℕ) (x : ℝ) (σ : GalQ) : Prop := ∃ v : AlgebraicPrime, v.p ∈ window S x ∧ v.IsFrob σ

theorem le_of_mem_window {S : Finset ℕ} {x : ℝ} {p : ℕ} (h : p ∈ window S x) : p ≤ 2 * x := by
  have le := (mem_window.1 h).2.2.2
  have := nonneg_of_mul_nonneg_right (p.cast_nonneg.trans le) (exp_pos _)
  exact le.trans (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9]))

variable [Chebotarev]

theorem exists_frob_coset : ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : Subgroup GalQ) (S : Finset ℕ) (x : ℝ), IsOpen (H : Set GalQ) →
    Unram S H → (C * H.index * (1 + logSum S)) ^ 24 ≤ x → ∀ g, ∃ σ, InWindow S x σ ∧ g⁻¹ * σ ∈ H := by
  obtain ⟨C, C1, h⟩ := Chebotarev.window
  refine ⟨4 * C, by linarith, fun H S x o unr hx g => ?_⟩
  have := finiteIndex_of_isOpen o
  have m0 : (0 : ℝ) < H.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have m1 : (1 : ℝ) ≤ H.index := Nat.one_le_cast.2 (Nat.cast_pos.1 m0)
  have S0 := logSum_nonneg S
  specialize h H S ((g⁻¹ * ·) ⁻¹' H) (4 * H.index)⁻¹ x o unr
    (fun a ha k hk => by simpa [mul_assoc] using H.mul_mem ha hk) (by positivity)
    (inv_le_one_of_one_le₀ (by linarith)) (by
      refine le_trans ?_ hx
      calc _ = (1 * C * H.index * (1 + logSum S) * (4 * 1 * H.index * (1 + 0))) ^ 12 := by field_simp; ring
        _ ≤ (4 * C * H.index * (1 + logSum S) * (4 * C * H.index * (1 + logSum S))) ^ 12 := by gcongr; norm_num
        _ = _ := by rw [← sq, ← pow_mul])
  by_contra! none
  rw [Finset.sum_eq_zero, Measure.real, measure_preimage_mul, ← Measure.real, haar_subgroup o, mul_inv] at h
  · linarith [(abs_le.1 h).1, inv_pos.2 m0]
  · intro p hp
    rw [frobShare, Set.eq_empty_of_forall_notMem (s := {v : AlgebraicPrime | v.p = p ∧ v.frob ∈ (g⁻¹ * ·) ⁻¹' H})]
    · simp
    · rintro v ⟨rfl, m⟩
      exact none _ ⟨v, hp, AlgebraicPrime.isFrob_frob (mem_window.1 hp).1⟩ m

theorem span_frob (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : Type) [Ring A] [Algebra ℚ_[ℓ] A] [FiniteDimensional ℚ_[ℓ] A] (H : Subgroup GalQ) (S : Finset ℕ)
      (ρ : H →* A) (x : ℝ), finrank ℚ_[ℓ] A ≤ d → IsOpen (H : Set GalQ) → Unram S H →
      (∀ l : A →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous fun g => l (ρ g)) →
      (∀ v : AlgebraicPrime, v.p ∉ S → ∀ σ : H, v.IsInertia σ → ρ σ = 1) → (C * H.index * (1 + logSum S)) ^ 24 ≤ x →
      ∀ g, ρ g ∈ Submodule.span ℚ_[ℓ] (ρ '' {σ | InWindow S x σ}) := by
  obtain ⟨C, C1, h⟩ := exists_frob_coset
  have l1 : 1 ≤ ℓ := NeZero.one_le
  refine ⟨C * ℓ ^ d, one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ (mod_cast l1)),
    fun A _ _ _ H S ρ x dim o unr cont triv hx g => ?_⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  obtain ⟨D⟩ := exists_order ρ cont
  have op := isOpen_level D.rep 1 D.continuous
  have ix := index_level_le (ℓ := ℓ) D.rep 1
  rw [pow_one] at op ix
  have S0 := logSum_nonneg S
  specialize h ((level D.rep ℓ).map H.subtype) S x (o.isOpenMap_subtype_val _ op)
    (fun v hv σ hσ => ⟨⟨σ, unr v hv σ hσ⟩, ⟨0, D.injective (by simpa [D.ι_rep] using triv v hv ⟨σ, _⟩ hσ)⟩, rfl⟩) (by
      refine le_trans ?_ hx
      rw [Subgroup.index_map_subtype, Nat.cast_mul, ← mul_assoc]
      gcongr
      exact mod_cast ix.trans (Nat.pow_le_pow_right l1 (D.finrank_le.trans dim)))
  rw [← D.ι_rep]
  refine D.ι_mem_span ((span_eq_top_of_level D.rep D.span fun g => ?_).ge trivial)
  obtain ⟨σ, hσ, k, hk, e⟩ := h g
  exact ⟨g * k, by rwa [← eq_inv_mul_iff_mul_eq.1 e] at hσ, by simpa using hk⟩

theorem trace_eq_of_small (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V V' : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
      [AddCommGroup V'] [Module ℚ_[ℓ] V'] [FiniteDimensional ℚ_[ℓ] V'] (H : Subgroup GalQ) (S : Finset ℕ)
      (ρ : Representation ℚ_[ℓ] H V) (ρ' : Representation ℚ_[ℓ] H V') (x : ℝ),
      finrank ℚ_[ℓ] V ≤ d → finrank ℚ_[ℓ] V' ≤ d → IsOpen (H : Set GalQ) → Unram S H →
      Weights.Statement.IsContinuous ρ → Weights.Statement.IsContinuous ρ' →
      (∀ v : AlgebraicPrime, v.p ∉ S → ∀ σ : H, v.IsInertia σ → ρ σ = 1 ∧ ρ' σ = 1) → (C * H.index * (1 + logSum S)) ^ 24 ≤ x →
      (∀ σ : H, InWindow S x σ → LinearMap.trace _ V (ρ σ) = LinearMap.trace _ V' (ρ' σ)) →
      ∀ g, LinearMap.trace _ V (ρ g) = LinearMap.trace _ V' (ρ' g) := by
  obtain ⟨C, C1, h⟩ := span_frob ℓ (d * d + d * d)
  refine ⟨C, C1, fun V V' _ _ _ _ _ _ H S ρ ρ' x dim dim' o unr cont cont' triv hx eq g => ?_⟩
  specialize h (End ℚ_[ℓ] V × End ℚ_[ℓ] V') H S (MonoidHom.prod ρ ρ') x
    (by rw [finrank_prod, finrank_linearMap, finrank_linearMap]; gcongr) o unr
    (fun l => ((continuous_form cont (l ∘ₗ .inl _ _ _)).add (continuous_form cont' (l ∘ₗ .inr _ _ _))).congr
      fun g => by simp [← map_add])
    (fun v hv σ hσ => Prod.ext_iff.2 (triv v hv σ hσ)) hx g
  exact LinearMap.eqOn_span (f := LinearMap.trace _ V ∘ₗ .fst _ _ _) (g := LinearMap.trace _ V' ∘ₗ .snd _ _ _)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact eq σ hσ) h

end ShtukaTheory.Galois
