import Gln.GaussianModel.TensorProducts.Polarisation.SignProposition
import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.DivisorAction

noncomputable section
namespace GaussianTensorProducts.Theory.Seed
open Grand.Limit Filter Real Polar

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R Q : ι → ℝ} {𝒯 𝒮 : Theory R P} {s : 𝒯.Seed J} {t : Bool → ι → ℝ}
  {Ω Y Y' : ι → P → ℝ} {d : J → ι → Cls P} {a : Bool → J → ι → ℂ} {ξ : ι → Cls P} {L : Bool → J → ι → P → ℝ}

theorem HasSign.stump (h : s.HasSign Q 𝒮 t Ω d) (apart : s.Apart 𝒮 t Ω) (pol : s.Polarises 𝒮 t Ω Y Y') (le : ∀ σ j i, ‖a σ j i‖ ^ 2 ≤ exp (half n * t σ i))
    (b : Bdd R ξ) (st : 𝒮.IsDivisorClassCombination Y fun i => ξ i - ∑ σ, ∑ j, a σ j i • (isMap_flow P (t σ i)).pull (d j i)) (outer : IsNegligibleClass R fun i => cl (Y' i) * ξ i)
    (lin : ∀ σ j, IsLinear R (L σ j)) (inner : IsNegligibleClass R fun i => cl (Y i) * ξ i - ∑ σ, ∑ j, a σ j i • (cl (L σ j i) * (isMap_flow P (t σ i)).pull (d j i))) :
    ∀ᶠ i in Polar.large R, -(Q i + 1) ≤ (-1) ^ half n * (deg (ξ i * star (ξ i))).re := by
  obtain ⟨ρ, acts, bdd, gr, near⟩ := st.exists_acts (.of_convex apart.convex apart.size)
  obtain ⟨η, eq⟩ : ∃ η : ι → Cls P, ∀ i, η i = ∑ σ, ∑ j, a σ j i • (isMap_flow P (t σ i)).pull (d j i) + ρ i := ⟨_, fun _ => rfl⟩
  replace near : IsNegligibleClass R fun i => η i - ξ i := near.congr fun i => by rw [eq]; ring
  have small : IsNegligibleClass R fun i => η i * star (η i) - ξ i * star (ξ i) :=
    ((near.mul (near.bdd.add b).star).add (near.star.mul b)).congr fun i => by simp only [sub_add_cancel, star_sub]; ring
  obtain ⟨T, small⟩ := small.deg.exists_scale one_pos
  filter_upwards [h le eq pol gr bdd acts ((outer.add (near.mul (.cl (.of_convex pol.base'.convex pol.base'.size)))).congr fun _ => by ring)
    ⟨L, lin, (inner.add (near.mul (.cl (.of_convex pol.base.convex pol.base.size)))).congr fun _ => by ring⟩, preimage_mem_comap (Ici_mem_atTop T)] with i h l
  have := abs_le.1 ((Complex.abs_re_le_norm _).trans (small i l))
  rw [map_sub, Complex.sub_re] at this
  obtain e | e := neg_one_pow_eq_or ℝ (half n) <;> rw [e] at h ⊢ <;> linarith

end GaussianTensorProducts.Theory.Seed
