import Gln.Reciprocity.FontaineMazur.Extension.Scalars.Monoid
import Gln.Reciprocity.FontaineMazur.Extension.Scalars.Divisible

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Scalars

open Frac

variable {Λ : DepthSpace} (G : Ground Λ)

abbrev NewDepth : Type := Frac (Scalar G) (Scalar G)

theorem norm_nsmul_depth (n : ℕ) (δ : NewDepth G) : ‖n • δ‖ = n * ‖δ‖ := by
  rw [norm_eq_valHom, abs_nsmul_eq, map_nsmul, norm_eq_valHom, nsmul_eq_mul]

theorem surjective_nsmul (n : ℕ) (ne : n ≠ 0) : Function.Surjective fun δ : NewDepth G => n • δ := by
  let H := (nsmulAddMonoidHom (α := NewDepth G) n).range
  have closed : IsClosed (H : Set (NewDepth G)) :=
    (AddMonoidHomClass.antilipschitz_of_bound (nsmulAddMonoidHom (α := NewDepth G) n) (K := 1) fun δ => by
      rw [nsmulAddMonoidHom_apply, norm_nsmul_depth, NNReal.coe_one, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (by omega))).isClosed_range
      (uniformContinuous_const_nsmul n)
  have shift : IsShift (of (Scalar G)) := isShift_mk 0
  have mem (a : Scalar G) : of _ a ∈ H := closed.closure_subset <| Metric.mem_closure_iff.2 fun r pos => by
    obtain ⟨x, ⟨b, ge, le⟩, lt⟩ := staircase a n (fun x => ∃ b : NewDepth G, of _ x ≤ n • b ∧ n • b ≤ of _ a)
      (fun ⟨b, ge, le⟩ h => ⟨b, (shift.mono h).trans ge, le⟩)
      (fun ⟨b, h₁, h₂⟩ ⟨c, k₁, k₂⟩ => ⟨b ⊔ c, by
        rw [nsmul_sup_eq, shift.sup]; exact ⟨sup_le_sup h₁ k₁, sup_le h₂ k₂⟩⟩)
      (fun t => ⟨of _ (ofDepth G ((n : ℝ)⁻¹ • t) + (ofDepth G (-t) + a) ⊓ 0), by
        rw [← map_nsmul, nsmul_add, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n (_ • t),
          smul_inv_smul₀ (by positivity)]
        refine ⟨le_rfl, shift.mono ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
        calc _ ≤ ofDepth G t + (ofDepth G (-t) + a) := add_le_add le_rfl <| by
              rw [succ_nsmul]; exact add_le_of_nonpos_of_le (nsmul_nonpos inf_le_right _) inf_le_left
          _ = a := by rw [ofDepth_add_add, add_neg_cancel, map_zero, zero_add]⟩) pos
    refine ⟨n • b, ⟨b, rfl⟩, ?_⟩
    rw [dist_comm, dist_of_le le]
    linarith [val_mono ge, shift.val_sub a x]
  exact induction₁ (p := (· ∈ H)) (fun a b => by rw [mk_eq_sub]; exact sub_mem (mem b) (mem a)) closed

instance : NormedSpace ℝ (NewDepth G) := (nonempty_normedSpace (norm_nsmul_depth G) (surjective_nsmul G)).some

instance : IsOrderedModule ℝ (NewDepth G) := .of_smul_nonneg fun r hr δ hδ => by
  refine (abs_nonneg _).trans (eq_of_le_of_val_le (le_abs_self (r • δ)) ?_).ge
  change valHom _ _ ≤ valHom _ _
  rw [← norm_eq_valHom, norm_smul, norm_eq_valHom, abs_of_nonneg hδ, Real.norm_of_nonneg hr,
    map_real_smul (valHom (Scalar G)) continuous_val, smul_eq_mul]

theorem val_of_ofDepth (δ : Λ) : val (of _ (ofDepth G δ)) = size δ := by
  rw [of_apply, val_mk, val_ofDepth, IsTwist.val_zero, sub_zero]

instance : Nontrivial (NewDepth G) := by
  obtain ⟨δ, -, one⟩ := exists_size_eq Λ zero_le_one
  refine ⟨of _ (ofDepth G δ), of _ (ofDepth G 0), ne_of_apply_ne val ?_⟩
  rw [val_of_ofDepth, val_of_ofDepth, one, size_zero]; exact one_ne_zero

@[reducible] def depthSpace : DepthSpace where
  carrier := NewDepth G
  size' := (valHom (Scalar G)).toRealLinearMap continuous_val
  norm_eq' := norm_eq_valHom

def depthHom : DepthHom Λ (depthSpace G) where
  toLinearMap := ((of (Scalar G)).comp (ofDepth G)).toRealLinearMap <|
    (isShift_mk 0).isometry.continuous.comp ((continuous_id.vadd continuous_const).subtype_mk _)
  map_inf' δ η := show mk 0 (ofDepth G (δ ⊓ η)) = mk 0 (ofDepth G δ) ⊓ mk 0 (ofDepth G η) by
    rw [mk_inf]; exact congrArg _ (Subtype.ext (Bundle.Lat.inf_vadd ..))
  size_map' := val_of_ofDepth G

end FontaineMazurTheory.Scalars
