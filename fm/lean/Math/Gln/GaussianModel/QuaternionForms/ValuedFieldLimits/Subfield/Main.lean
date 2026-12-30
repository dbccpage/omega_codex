import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main
import Gln.GaussianModel.QuaternionForms.Rings.Main

namespace QuaternionForms
open GaussianFoundations.Laurent Set

theorem Completing.map_inverse {K E : Type} [OpField K] [OpField E] (j : K →ₒ E) (a : K) : j (Ring.inverse a) = Ring.inverse (j a) := by
  by_cases u : IsUnit a
  · exact (u.map j).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (u.map j), map_one])
  · rw [Ring.inverse_non_unit _ u, Ring.inverse_non_unit _ (by simpa [isUnit_iff_rank] using u), map_zero]

theorem exists_valuedSubfield {k E : Type} [OpField k] [VField E] (c : k →ᵣ 𝒪 E) (S : Subring E) (closed : IsClosed (S : Set E))
    (copy : ∀ g : 𝔖, ∀ a ∈ S, g • a ∈ S) (inverse : ∀ a ∈ S, Ring.inverse a ∈ S) (const : ∀ a, (c a : E) ∈ S)
    (swaps : ∀ (g : 𝔖) (T : Set Site) (x : ℕ → E), T.Countable → (∀ s ∈ T, g s = s) → (∀ n, x n ∈ S) →
      ∃ θ : k, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, c θ * x n = g • x n * c θ)
    (small : ∀ ε > 0, ∃ a ∈ S, ∃ s > 0, Within s ε a) :
    ∃ (K : Type) (_ : VField K) (φ : K →ᵥ E), range φ = S ∧ ∀ a, a ∈ consts K ↔ ∃ b, φ a = c b := by
  let P : NSubring E := ⟨S, fun g => copy g _⟩
  obtain ⟨L, _, j, y, jy, k, t⟩ := ConstSubfield.exists_generated_hom (c := ((𝒪.incl E).comp c).codRestrict P const) (fun g T x n f =>
    (swaps g T (x ·) n f fun n => (x n).2).imp fun θ h => ⟨h.1, h.2.1, fun n => Subtype.ext (h.2.2 n)⟩) P.incl
  have cs (a) : a ∈ consts L ↔ ∃ b, j a = c b := by
    rw [← SetLike.mem_coe, k]
    exact exists_congr fun b => by rw [← j.injective.eq_iff, eq_comm, NHom.comp_apply, jy]; rfl
  have val := ValuedSub.isValuation j (fun a m => let ⟨b, e⟩ := (cs a).1 m; e ▸ (c b).v_nonneg) fun ε p =>
    let ⟨a, m, s, q, w⟩ := small _ (half_pos p); ⟨y ⟨a, m⟩, s, _, q, half_lt_self p, by rwa [jy]⟩
  let := val.vField
  refine ⟨L, this, ⟨j, fun _ => rfl⟩, subset_antisymm (range_subset_iff.2 fun a => ?_) fun a m => ⟨y ⟨a, m⟩, jy _⟩, cs⟩
  refine ConstSubfield.adjoin_induction (P := (j · ∈ S)) ?_ (fun a m => let ⟨b, e⟩ := (cs a).1 m; e ▸ const b) (by simp +contextual [add_mem])
    (by simp +contextual [mul_mem]) (fun a _ m => Completing.map_inverse j a ▸ inverse _ m) (closed.preimage j.continuous) (t ▸ ConstSubfield.mem_top)
  rintro _ ⟨a, rfl⟩ g
  rw [← map_smul, jy]; exact (g • a).2

end QuaternionForms
