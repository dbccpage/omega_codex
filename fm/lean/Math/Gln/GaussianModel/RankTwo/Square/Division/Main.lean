import Gln.GaussianModel.RankTwo.Square.Division.Basic
import Gln.GaussianModel.RankTwo.Square.Division.KernelIsomorphism

namespace RankTwoForms.Square
open GaussianFoundations Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι α : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {s : Finset α} {φ ρ : α → Posn → ℝ}
  {ψ : Posn → ℝ} {A : α → L.Sub ι} {w : ℝ}

namespace Factor

private theorem apart (F G : Q.Factor) (d : Disjoint F.sites G.sites) (p : Profile ψ) (l : w ≤ F.width) (k : w - mass ψ ≤ G.width)
    (h : ∀ a ∈ s, Profile (φ a) ∧ Profile (ρ a) ∧ φ a ⊔ ψ = ψ + ρ a ∧ On F.sitesᶜ (A a) ∧ On G.sitesᶜ (A a)) :
    F.width * rk (F.marked s φ A w ⊓ (F.K ψ).pow ι) = G.count s ρ A (w - mass ψ) := by
  choose q r e o o' using h
  have e₁ (a) (m : a ∈ s) : φ a ∘ posFlow.out ⊔ ψ ∘ posFlow.out = ψ ∘ posFlow.out + ρ a ∘ posFlow.out := funext fun _ => congrFun (e a m) _
  have e₂ (a) (m : a ∈ s) : ρ a ∘ posFlow.out ⊔ 0 = 0 + ρ a ∘ posFlow.out := by rw [zero_add, sup_of_le_left (r a m).raw.1]
  have := (Multiply.rk_marked_le l k p.raw .zero (by simp) (fun a m => ⟨(q a m).raw, (r a m).raw, (r a m).raw, e₁ a m, e₂ a m, o a m, o' a m⟩) d).antisymm
    (Multiply.rk_marked_le k l .zero p.raw (by simp) (fun a m => ⟨(r a m).raw, (q a m).raw, (r a m).raw, e₂ a m, e₁ a m, o' a m, o a m⟩) d.symm)
  rwa [Rules.Factor.K_zero, top_inf_eq, Lin.Sub.pow_inf, inf_assoc, inf_comm] at this

theorem divide (F G : Q.Factor) (p : Profile ψ) (l : w ≤ F.width) (k : w - mass ψ ≤ G.width)
    (h : ∀ a ∈ s, Profile (φ a) ∧ Profile (ρ a) ∧ φ a ⊔ ψ = ψ + ρ a ∧ On F.sitesᶜ (A a) ∧ On G.sitesᶜ (A a)) :
    F.width * rk (F.marked s φ A w ⊓ (F.K ψ).pow ι) = G.count s ρ A (w - mass ψ) := by
  choose q r e o o' using h
  obtain ⟨S, c, on⟩ := exists_on_family fun a : s => A a
  obtain ⟨H, wide, d⟩ := Q.curve.square.exists_factor (c.union (F.raw.countable.union G.raw.countable)) (w - mass ψ)
  simp only [Set.disjoint_union_left] at d
  have := apart G ⟨H⟩ d.2.2 .zero k (by rwa [mass_zero, sub_zero]) fun a m =>
    ⟨r a m, r a m, by rw [zero_add, sup_of_le_left (r a m).1], o' a m, On.compl (on ⟨a, m⟩) d.1.symm⟩
  rw [show G.K 0 = ⊤ from G.raw.K_zero, Lin.Sub.pow_top, inf_top_eq, mass_zero, sub_zero] at this
  exact (apart F ⟨H⟩ d.2.1 p l wide fun a m => ⟨q a m, r a m, e a m, o a m, On.compl (on ⟨a, m⟩) d.1.symm⟩).trans this.symm

end Factor

instance : Q.Division where
  out F _ _ _ _ _ p l h := mul_left_cancel₀ F.raw.width_pos.ne' <| F.divide F p l ((sub_le_self _ p.mass_nonneg).trans l) fun a m =>
    let ⟨q, d, o⟩ := h a m; ⟨q, q, (sup_eq_add d).trans (add_comm ..), o, o⟩

end RankTwoForms.Square
