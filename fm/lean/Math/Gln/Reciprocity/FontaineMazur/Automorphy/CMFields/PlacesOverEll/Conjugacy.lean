import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Points

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {ℓ r : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

variable (M V) in
structure IsPeriodsOf (e : CharactersWithLocalConditions.Qb →+* 𝕜) (A : Matrix (Fin r) (Fin r) 𝔹) : Prop where
  mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1
  smooth : ∀ᶠ g in 𝓝 1, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k ∧ Fixes (fun g => M (Periods.restrict e g)) g A
  der_eq : A.map (der ℓ) = A * up V.N
  weil_eq : ∀ (φ : x.W) (g : GalK ℚ_[ℓ]) (j : ℕ), Periods.restrict e g = φ → (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) →
    up (M (Periods.restrict e g)) * A.map (weil j g) = A * up (V.ρ φ)
  free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : Fin r → 𝕜, η • (A * up (replicateCol Unit y)) = 0 → y = 0

theorem exists_isPeriodsOf (h : IsFontaine x M V) : ∃ e A, IsPeriodsOf M V e A := by
  obtain ⟨e, H, ι, b, h⟩ := h
  obtain ⟨k, free⟩ := exists_free H ι fun g => M (Periods.restrict e g)
  obtain ⟨e', he⟩ : ∃ e' : CharactersWithLocalConditions.Qb →+* 𝕜, ∀ z, e' z = k (e z) := ⟨k.toRingHom.comp e, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin r) (Fin r) 𝔹, ∀ a i, A a i = act k (b (Pi.single i 1) a) := ⟨_, fun _ _ => rfl⟩
  have mem (y) := h.range_eq.le (LinearMap.mem_range_self b y)
  have conj (g) : Periods.restrict e' g = Periods.restrict e (k⁻¹ * g * k) := AlgEquiv.ext fun z => e'.injective <| by
    rw [Periods.restrict_apply, he, he, Periods.restrict_apply]; exact (k.apply_symm_apply _).symm
  have product {m : Type} (Y : Matrix (Fin r) m 𝕜) (a i) : (A * up Y) a i = act k (b (Y.col i) a) := by
    rw [pi_eq_sum_univ' (Y.col i), map_sum, Finset.sum_apply, map_sum, mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, Pi.smul_apply, map_smul, hA, mul_comm]; exact (Algebra.smul_def (R := 𝕜) (A := 𝔹) ..).symm
  have move (j g a i) : (up (M (Periods.restrict e' g)) * A.map (weil j g)) a i =
      act k (weilAction (fun g => M (Periods.restrict e g)) j (k⁻¹ * g * k) (b (Pi.single i 1)) a) := by
    have comm : act k * weil j (k⁻¹ * g * k) = weil j g * act k := by
      rw [← weil_zero, ← weil_mul, ← weil_mul, add_comm, mul_assoc, mul_inv_cancel_left]
    rw [weilAction_apply, map_sum, mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, ← AlgHom.mul_apply, comm, conj, map_apply, hA]; exact (Algebra.smul_def (R := 𝕜) (A := 𝔹) ..).symm
  refine ⟨e', A, fun z => by rw [he, norm_galois, h.mem_iff], ((tendsto_conj k).eventually_mem H.mem_nhds_one).mono fun g m =>
    ⟨conj g ▸ h.le _ m, Matrix.ext fun a i => ?_⟩, Matrix.ext fun a i => ?_, fun φ g j eq deg => Matrix.ext fun a i => ?_, fun η const val y zero => ?_⟩
  · rw [← weil_zero, move, weilAction_of_mem (mem _) m, hA]
  · rw [product, ← mulVec_single_one, ← h.monodromy_eq, map_apply, hA, der_act]; rfl
  · rw [move, h.action_eq φ _ j (conj g ▸ eq) deg, product, mulVec_single_one]
  · exact (map_eq_zero_iff b h.injective).1 (free _ (mem y) η const val fun a =>
      (congrArg (η * ·) (product (replicateCol Unit y) a ())).symm.trans (congrFun₂ zero a ()))

end FontaineMazurTheory.Automorphy.CMFields.Above
