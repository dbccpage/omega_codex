import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.MixtureApproximation
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.Restriction
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.ThinFrameJets

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {X : Sys Ω} {N A B : Ω.Sub Unit} {d δ : ℝ}

theorem degLe_of_twisted {ψ : Profile G} (x : (sys N A).Over v.const v.field) (l : A ≤ N) (s : tsupport ψ ⊆ S.nhd) (z : ψ ≠ 0)
    (j : v.IsJets ψ A B) (h : ∀ δ > 0, ∀ R : Set Site, R.Countable → On R N → On R A → ∃ (N₀ K₀ 𝒜 : Ω.Sub Unit) (b : ℝ), ∃ T₀ ∈ v.frames,
      (sys N₀ K₀).Over v.const v.field ∧ On Rᶜ N₀ ∧ On Rᶜ K₀ ∧ K₀ ≤ 𝒜 ∧ 𝒜 ≤ N₀ ∧
      (∀ ε > 0, ∀ᶠ β in thin G, v.Has ε (T₀.width + b) β (v.pad T₀ β * sys N₀ K₀)) ∧
      v.variety.Finite (sys (N₀ ⊓ N) 𝒜) ∧ v.H ⬝ v.variety.cls (sys (N₀ ⊓ N) 𝒜) ≤ b + d + δ ∧
      ∀ Y, v.field Y → On R Y → |exc (N₀ ⊓ Y) 𝒜 / exc N₀ K₀ - v.acts ψ Y A| ≤ δ) : v.DegLe (sys N B) d := by
  have e : S.IsCell ψ := ⟨s, z⟩
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  have o {B} (j : v.IsJets ψ A B) : (sys N B).Over v.const v.field := Sys.over_sys.2 ⟨n, j.field e a, j.excess_eq_of_const_of_le e a n l ▸ p⟩
  obtain ⟨R, r, oN, oA⟩ := Sys.exists_sites N A
  refine degLe_of_near (o j) ⟨rk N / exc N A, fun δ d0 => ?_⟩
  obtain ⟨k, ε, e0, sort⟩ := Twisted.exists_copies e x l r oN oA d0
  obtain ⟨γ, g0, g1, g2⟩ : ∃ γ > 0, γ ≤ ε / 2 ∧ γ ≤ δ / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨N₀, K₀, 𝒜, b, T₀, m, x₀, o₁, o₂, le, -, has, fin, deg, near⟩ := h γ g0 R r oN oA
  simp only [inf_comm N₀] at fin deg near
  have ⟨n₀, _, p₀⟩ := Sys.over_sys.1 x₀
  have sh : Twisted.Shares v.H R N (fun Y => exc (Y ⊓ N₀) 𝒜 / exc N₀ K₀) N₀ K₀ 𝒜 (exc N₀ K₀) (b + d + γ) :=
    ⟨oN, n, o₁, n₀, o₂, le, Twisted.tame fin, by
      simpa [Variety.chern, div_mul_cancel₀ _ p₀.ne', mul_comm (b + d + γ)] using mul_le_mul_of_nonneg_left deg (exc_nonneg (N ⊓ N₀) 𝒜),
      fun _ => (div_mul_cancel₀ _ p₀.ne').symm⟩
  refine ⟨k * (2 * (T₀.width + b)), fun η h0 => ?_⟩
  obtain ⟨ζ, z0, small⟩ := exists_pos_mul_lt (lt_min h0 g0) (2 * k + 5)
  have ⟨z1, z2⟩ := lt_min_iff.1 small
  have z3 := mul_nonneg k.cast_nonneg z0.le
  obtain ⟨W, K, E, flat, oW, oK, le, tm, deg, shares⟩ := sh.exists_flat r x₀ m has
    ((v.tower.nef_H.dot_nonneg (Variety.nef_cls _)).trans deg) (div_pos (Sys.over_sys.1 fin.over).2.2 p₀) z0
  obtain ⟨B', Q, j', tw, fin, deg⟩ := sort W K E (d + γ + 5 * ζ) flat.finite oW oK le tm
    (by linarith [flat.le_stableRadius, stableRadius_le_dot flat.finite flat.nonneg])
    fun Y y o => ((abs_sub_le ..).trans (add_le_add (shares Y o) (near Y y o))).trans (by linarith)
  exact ⟨_, _, Q, (flat.pow k).mono (by linarith), o j', by simp [j'.excess_eq_of_const_of_le e a n l, p.ne'], (j.into e a j' n l d0).covers v.rich (o j) (o j'), tw, fin,
    by linarith [(flat.pow k).dot_le]⟩

end SteinbergRankThree.Surface.Var
