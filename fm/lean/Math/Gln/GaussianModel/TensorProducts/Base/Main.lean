import Gln.GaussianModel.TensorProducts.Base.Primitive
import Gln.GaussianModel.TensorProducts.Base.Separation

namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q Q' t : ι → ℝ} {𝒯 : Theory R P} {ρ : ℝ} {S T : ι → Finset ℕ} {A : ι → Set ℕ}

theorem Base.site_actual (α : ℝ) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (good : ∀ i, 𝒯.good i = placesOver (A i)) (bt : Bounded R fun i => exp |t i|)
    (b : Bounded R Q) (hS : ∀ i, ∀ q ∈ S i, q.Prime ∧ q ≤ Q i ∧ q ∈ A i) (b' : Bounded R Q') (hT : ∀ i, ∀ q ∈ T i, q.Prime ∧ q ≤ Q' i ∧ q ∉ A i) :
    Site 𝒯 ρ (fun i => α + t i) S fun i p => actual ρ α (T i) (flow (t i) p) :=
  have sharp (i p) (m : p ∈ 𝒯.good i) : z p = 0 := z_of_over (good i ▸ m)
  { pos := r, small := r', sharp
    bounded := ((Bounded.const (exp |α|)).mul bt).of_nonneg (fun _ => exp_nonneg _) fun _ => by grw [abs_add_le, exp_add]
    primes := ⟨Q, b, fun i q m => (hS i q m).imp_right And.left⟩
    good i := good i ▸ over_mono fun q m => (hS i q m).2.2
    normed := (((hasVerticalGraphs_full (L := fun _ => |α| + 2 * ρ) sharp (fun _ => by positivity) (.const _)).actual_band_of_bounded_primes r (fun _ => le_rfl) b'
      fun i q m => (hT i q m).imp_right And.left).flow bt).normed
    eq i p m := (actual_of_good r (fun q m => (hT i q m).imp_right And.right) ((flow_mem_over (p := p) (t i)).2 (good i ▸ m))).trans (strip_flow ..)
    nonneg _ _ := actual_nonneg _
    legs i p q m pos l := primeFibre_flow (q := q) (t i) p ▸ (actual_legs r (hS i q m).1 pos).1 ((mul_pos (exp_pos _) l).trans_eq (zp'_flow (t i) p).symm) }

end GaussianTensorProducts
