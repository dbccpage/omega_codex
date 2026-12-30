import Gln.GaussianModel.TensorProducts.Polarisation.AbstractStatement
import Gln.GaussianModel.TensorProducts.Polarisation.Sign
import Gln.GaussianModel.TensorProducts.Polarisation.Perturbation
import Gln.GaussianModel.TensorProducts.Polarisation.Flow

noncomputable section
namespace GaussianTensorProducts.Theory.Seed
open Grand.Limit Polar

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R : ι → ℝ} {𝒯 : Theory R P} (s : 𝒯.Seed J)

theorem claim : s.Claim := by
  obtain ⟨m⟩ := s.nonempty_mild
  obtain ⟨N, bN, sign⟩ := exists_sign_of_sides P J m.bounded_bound
  have op (j) := (m.shown j).operator
  have whole (j) := (m.shown j).evals (op j).normed fun i p => ⟨(op j).nonneg i p, le_rfl⟩
  refine ⟨_, N, bN, fun j => ⟨(whole j).near (s.cycle j).near.symm, fun i => (op j).grade i ((op j).normed.divisor i)⟩, fun 𝒮 t Ω h convex => ?_⟩
  have deep (j) := ((op j).normed.sub h.linear.normed).max (.const .zero)
  refine ⟨fun j i => eval (fun p => max (s.B j i p - Ω i p) 0) (m.Y j i), fun a ρ ξ Y Y' la eq base grade bdd acts kills ⟨L, lin, prim⟩ => ?_, fun j => ?_⟩
  swap
  · have l (i p) : 0 ≤ max (s.B j i p - Ω i p) 0 ∧ max (s.B j i p - Ω i p) 0 ≤ s.B j i p := by simp [h.nonneg, (op j).nonneg]
    have e := (m.shown j).evals (deep j) l
    have near := (s.cycle j).near.symm
    have o (i p) := le_min ((op j).nonneg i p) (h.nonneg i p)
    have rest := (op j).normed.min h.linear.normed
    refine ⟨fun i => (op j).grade i ((deep j).divisor i), e.near ((near.sub .refl).max .refl), ?_⟩
    exact ((((m.shown j).evals rest fun i p => ⟨o i p, min_le_left ..⟩).mono (.of_le fun i p => (abs_of_nonneg (o i p)).trans_le (min_le_right ..))).near (near.min .refl)).err
      (Values.eval_add (G := 𝒯.good) ((m.shown j).solid.full (𝒮 := 𝒯)) (m.shown j).test.full (deep j) rest ⟨(op j).normed, (op j).nonneg, fun _ _ _ => le_rfl⟩
        fun i p => ⟨(l i p).1, o i p, by clear * -; grind, min_le_right ..⟩).symm
  have good (σ i) : GaussianTensorProducts.flow (t σ i) ⁻¹' 𝒯.good i = 𝒮.good i := by obtain ⟨_, f⟩ := h.fits σ; simp [← f.good, Set.preimage_preimage]
  obtain ⟨U, δ, lU, vU, d, sep⟩ := h.separate
  refine sign (Y := Y) (Y' := Y') (ρ := ρ) (a := fun e => a e.1 e.2) (B := fun σ j i p => s.B j i (GaussianTensorProducts.flow (t σ i) p)) (T := fun σ j i => GaussianTensorProducts.flow (t σ i) ⁻¹' s.tube j i)
    (X := fun σ j i => carry (t σ i) (eval · (m.Y j i))) ⟨h.bounded, ⟨h.convex, h.size⟩, ⟨h.linear, h.nonneg⟩,
    ⟨_, U, ⟨d.abs, fun _ => abs_nonneg _⟩, convex, h.zero, lU, vU, fun σ j i p l => (sep σ j i p l).trans (by have := majorant_pos p; gcongr; exact le_abs_self _)⟩,
    fun _ => la _ _, by simpa only [Fintype.sum_prod_type, carry, flow_flow_neg, h.invariant] using eq, ⟨base.base, base.base'⟩, base.fibres,
    fun σ j => ⟨⟨base.base, base.base'⟩, base.fibres, base.linear σ j, ?_⟩, ⟨grade, bdd, acts⟩, kills, fun e => L e.1 e.2, fun _ => lin _ _,
    by simpa only [Fintype.sum_prod_type, carry, flow_flow_neg, h.invariant] using prim⟩ fun σ => Classical.choice ?_
  · obtain ⟨g, Q, b, size, o, dom, e⟩ := base.own σ j
    have near := ((Near.min (s.cycle j).near.symm (.refl (u := Ω))).flow (h.bounded σ)).mono (S' := fun i => 𝒮.good i ∩ GaussianTensorProducts.flow (t σ i) ⁻¹' s.tube j i) (by simp [good])
    exact ⟨g, Q, b, size, dom, (((NegligibleOn.neg o).congr fun i p m => by simp [h.zero i p m, (op j).nonneg]).union ((near.sub e).congr (by simp [h.invariant]))).mono
      fun i p m => by simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff] at m ⊢; tauto⟩
  obtain ⟨Γ, f⟩ := h.fits σ
  have := (m.nonempty_slope f (fun i => (isMap_flow P _).convex (h.convex i)) (Pos.size_flow (by simpa using h.bounded σ) h.size)).map (·.flow (h.bounded σ))
  simpa only [h.invariant, show (𝒮.flow fun i => -t σ i).flow (t σ) = 𝒮 by simp [Theory.flow, Set.preimage_preimage]] using this

end GaussianTensorProducts.Theory.Seed
