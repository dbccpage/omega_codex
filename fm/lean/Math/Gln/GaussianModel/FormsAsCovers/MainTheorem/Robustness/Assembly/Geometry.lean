import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoverHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.CoverData

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole.PolarisationData
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Set Covers
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} (p : PolarisationData D H) (S : Scales) {b : Numbers} (half : b.T ≤ 1 / 2)

abbrev geometry : (p.plane S).Geometry D.hosts 1 b.T (2 * b.T) where
  deep E m := let ⟨x, z, k⟩ := Data.deep p.base E m; ⟨x / 2, by positivity, k.mono (le_of_eq (by push_cast; module))⟩
  deg := p.wide.deg
  own := D.owns
  j₀ := p.j
  close := p.isLate.close
  grows := p.grows
  w i := (i.2 + 1 : ℝ)⁻¹ • p.h
  ample i := ⟨ample_of p.ample (T := (i.2 + 1 : ℝ)⁻¹) (by positivity) (Cvx.zero.congr (sub_self _).symm) _, smul_nonneg (by positivity) p.le.1⟩
  small ε z := by
    obtain ⟨M, -, l⟩ := Data.exists_small (A := p.h.1) p.base p.ample.nef
    refine ((map_levels ▸ runs).later fun _ => ⌈M / ε⌉₊).mono fun i (k : _ ≤ i.2) => (smul_le_smul_of_nonneg_left (l i.2) (by positivity)).trans ?_
    rw [one_smul, smul_smul]
    exact smul_le_smul_of_nonneg_right ((inv_mul_le_iff₀ (by positivity)).2 (by linarith only [(div_le_iff₀ z).1 (Nat.ceil_le.1 k), z]))
      (add_nonneg (D.hosts.Z.nonneg _) (Data.nonneg p.base))
  p q := p.Q + p.h + S.N q • p.Z
  le q := ((cvx p.ample).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (le_add_of_nonneg_left q.1.2.cast_nonneg)))).congr
  pos := one_pos
  near := ⟨⟨b.mem.1.le, b.mem.2⟩, by linarith only [b.mem.1], by linarith only [half]⟩

end FormsAsCovers.Summit.Robustness.Whole.PolarisationData
