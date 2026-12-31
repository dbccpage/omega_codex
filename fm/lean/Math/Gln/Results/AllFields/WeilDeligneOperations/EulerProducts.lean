import Mathlib

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂

theorem hasProd_change {ι : Type} {f g : ι → ℂ} {a : ℂ} (h : HasProd (fun v => (f v)⁻¹) a) (S : Finset ι) (ne : ∀ v, f v ≠ 0) (e : ∀ v ∉ S, g v = f v) :
    HasProd (fun v => (g v)⁻¹) (a * ((∏ v ∈ S, f v) / ∏ v ∈ S, g v)) := by
  have k : HasProd (fun v => f v / g v) (∏ v ∈ S, f v / g v) := hasProd_prod_of_ne_finset_one fun v m => by rw [e v m, div_self (ne v)]
  have := HasProd.mul h k
  rwa [Finset.prod_div_distrib, funext fun v => show (f v)⁻¹ * (f v / g v) = (g v)⁻¹ by rw [div_eq_mul_inv, inv_mul_cancel_left₀ (ne v)]] at this

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
