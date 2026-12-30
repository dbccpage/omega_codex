import Gln.Reciprocity.FontaineMazur.EllipticCurves.Defs
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis
import Gln.AbelianVarieties.EllipticCurves.DivisionField
import Gln.AbelianVarieties.EllipticCurves.IsogenyPointCount

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {W W' : WeierstrassCurve K} {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

variable (W ℓ) in
theorem card_torsion_pow [CharZero K] [W.IsElliptic] (n : ℕ) : Nat.card {P : Pt W (AlgebraicClosure K) // ℓ ^ n • P = 0} = (ℓ ^ n) ^ 2 := card_torsion_closure W (Nat.cast_ne_zero.2 (NeZero.ne _))

theorem eventually_ptMap_eq (σ : Gal(AlgebraicClosure K/K)) (P : Pt W (AlgebraicClosure K)) :
    ∀ᶠ τ : Gal(AlgebraicClosure K/K) in nhds σ, ptMap W τ.toAlgHom P = ptMap W σ.toAlgHom P := by
  have near (x : AlgebraicClosure K) : ∀ᶠ τ : Gal(AlgebraicClosure K/K) in nhds σ, τ x = σ x :=
    (((stabilizer_isOpen_of_isIntegral (K := K) x).preimage (continuous_const_mul σ⁻¹)).eventually_mem (by simp)).mono
      fun _ h => σ.symm_apply_eq.1 h
  rcases P with _ | ⟨x, y, h⟩
  · exact .of_forall fun _ => rfl
  filter_upwards [near x, near y] with τ hx hy
  exact (Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem exists_rep [CharZero K] [W.IsElliptic] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ Pt W (AlgebraicClosure K)} (hb : Inputs.IsTateBasis b) :
    ∃ ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Continuous ρ ∧
      ∀ (σ : Gal(AlgebraicClosure K/K)) n v, ptMap W (σ : _ →ₐ[K] _) (b n v) = b n (ρ σ *ᵥ v) :=
  hb.exists_rep (card_torsion_pow ℓ W) (fun σ : Gal(AlgebraicClosure K/K) => ptMap W (σ : _ →ₐ[K] _)) (by rintro (_ | _) <;> rfl)
    (by rintro _ _ (_ | _) <;> rfl) eventually_ptMap_eq

variable (W ℓ) in
theorem exists_isTateRep [CharZero K] [W.IsElliptic] : ∃ ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], IsTateRep W ρ :=
  let ⟨b, hb⟩ := Local.Periods.Tate.exists_isTateBasis (card_torsion_pow ℓ W)
  (exists_rep hb).imp fun _ h => ⟨b, hb, h.2⟩

theorem IsTateRep.continuous [CharZero K] [W.IsElliptic] (h : IsTateRep W ρ) : Continuous ρ := by
  obtain ⟨b, hb, acts⟩ := h
  obtain ⟨ρ', cont, acts'⟩ := exists_rep hb
  exact cont.congr fun σ => hb.matrix_ext fun n v => (acts' σ n v).symm.trans (acts σ n v)

theorem IsTateRep.continuous_cohomology [CharZero K] [W.IsElliptic] (h : IsTateRep W ρ) : Continuous (cohomology ρ) := by
  have cont : Continuous fun σ => (cohomology ρ σ).val :=
    ((h.continuous.comp continuous_inv).matrix_map
      ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val)).matrix_transpose
  exact Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩

theorem IsTateRep.of_smul_eq (h : IsTateRep W ρ) {γ : VariableChange K} (eq : γ • W = W') : IsTateRep W' ρ := by
  obtain ⟨b, hb, acts⟩ := h
  obtain ⟨e, he⟩ := exists_ptEquiv (inv_smul_eq_iff.2 eq.symm)
  refine ⟨_, hb.map (f := e.toAddMonoidHom) e.injective, fun σ n v => ?_⟩
  change ptMap W' _ (e (b n v)) = e (b n _)
  rw [← acts]
  generalize b n v = P
  obtain rfl | ne := eq_or_ne P 0
  · simp
  have ne' := (map_ne_zero_iff _ (ptMap_injective (W := W) σ.toAlgHom)).2 ne
  refine pt_ext ((map_ne_zero_iff _ (ptMap_injective _)).2 (e.map_ne_zero_iff.2 ne)) (e.map_ne_zero_iff.2 ne') ?_ ?_ <;>
    simp only [xCoord_ptMap, yCoord_ptMap, he _ ne, he _ ne', _root_.map_add, _root_.map_smul, AlgHom.commutes]

end FontaineMazurTheory.Elliptic
