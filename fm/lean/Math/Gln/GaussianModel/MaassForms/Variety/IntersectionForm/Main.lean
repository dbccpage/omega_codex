import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.TeissierHodge

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Cycles
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)} {ξ η ρ : 𝓕.Cl} {c : 𝓕.Chow} {i : ι}

theorem Nef.inter_eq_ruling (h : Nef ξ) (z : ∀ j ≠ i, 𝓕.degree j ξ = 0) (c : 𝓕.Chow) :
    𝓕.inter (ξ * c) = 𝓕.degree i ξ * 𝓕.inter (𝓕.ruling i * c) := by
  classical
  have sq {ξ : 𝓕.Cl} (h : Nef ξ) (z : ∀ j ≠ i, 𝓕.degree j ξ = 0) (c : 𝓕.Chow) : 𝓕.inter (ξ * ξ * c) = 0 := by
    obtain ⟨X, x, rfl⟩ := h.exists_cls
    rw [← sq, inter_cls_sq x fun j n => degree_cls x j ▸ z j n]
  have w := sq (𝓕.nef_ruling i) (by simp [degree_ruling])
  have o (c : 𝓕.Chow) : 𝓕.inter (ξ * 𝓕.ruling i * c) = 0 := by
    simpa [add_mul, mul_add, sq h z, w, mul_comm (𝓕.ruling i : 𝓕.Chow) ξ] using sq (h.add (𝓕.nef_ruling i)) (by simp +contextual [degree_ruling, z]) c
  obtain ⟨u, e⟩ := exists_ratio (ξ := ξ) (i := i) (by simp [sub_mul, mul_sub, sq h z, w, o, mul_comm (𝓕.ruling i : 𝓕.Chow) ξ])
  replace e (c : 𝓕.Chow) : 𝓕.inter (ξ * c) = u * 𝓕.inter (𝓕.ruling i * c) := by simpa only [mul_comm c] using e c
  rw [degree_apply, e, e, ← degree_apply]
  simp [degree_ruling]

theorem teissier_inequality (h : Nef ξ) (h' : Nef η) : 𝓕.inter ((ξ : 𝓕.Chow) ^ Fintype.card ι) ^ (Fintype.card ι - 1) * 𝓕.inter ((η : 𝓕.Chow) ^ Fintype.card ι) ≤
    𝓕.inter ((ξ : 𝓕.Chow) ^ (Fintype.card ι - 1) * η) ^ Fintype.card ι := by
  obtain ⟨m, d⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  simpa [d] using first_derivative h h' d

theorem hodge (r : Nef ρ) (m : ℕ) (s : Finset ι) (e : c = (ρ : 𝓕.Chow) ^ m * ∏ i ∈ s, (𝓕.ruling i : 𝓕.Chow)) (ξ η : 𝓕.Cl)
    (p : 0 ≤ 𝓕.inter (ξ * ξ * c)) : 𝓕.inter (ξ * ξ * c) * 𝓕.inter (η * η * c) ≤ 𝓕.inter (ξ * η * c) ^ 2 :=
  p.eq_or_lt.elim (fun z => by simp [← z, sq_nonneg]) (e ▸ reversed r ξ η m s)

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem inter_prod_eq {α : Type} (s : Finset α) (ξ : α → 𝓕.Cl) (h : s.card = Fintype.card ι) :
    𝓕.inter (∏ j ∈ s, (ξ j : 𝓕.Chow)) = ∑ t ∈ s.powerset, (-1) ^ (s.card - t.card) * 𝓕.vol (∑ j ∈ t, ξ j) := by
  rw [polarise]; simp [vol, h, div_mul_eq_mul_div, mul_div_assoc]

end
end Maass.Varieties
