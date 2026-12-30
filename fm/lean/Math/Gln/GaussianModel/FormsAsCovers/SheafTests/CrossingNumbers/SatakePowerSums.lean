import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.BandFormula
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.SublatticeValues

namespace FormsAsCovers.Tests.Global
open Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open scoped ContDiff
variable {n m N j : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} [HasField n]
  [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))]
  {v : HeightOneSpectrum (𝓞 (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {χ : ℝ → ℂ} {ψ ψ' : ℝ → ℝ} {σ : ℝ}

theorem AtPrime.power_sums (h : AtPrime N S c d v) (K : Charts S c (fun p => graph (d p)) N) (tame : IsTame N φ) (cusp : IsCuspForm φ)
    (satake : HasSatake v φ α) (pos : j ≠ 0) (lip : LocallyLipschitz χ) (supp : ∀ t, χ t ≠ 0 → |t - (σ - j * step v)| ≤ 1 / 5)
    {f : Lattices n N → ℝ} (rapid : K.net.Rapid {x | |spot x - σ| ≤ 1 / 5} f)
    (s : ContDiff ℝ ∞ ψ) (one : ψ ≤ 1) (near : ∀ t, ψ t ≠ 0 → |t - σ| ≤ 1 / 5) (s' : ContDiff ℝ ∞ ψ') (far : ∀ t, ψ' t ≠ 0 → |t - (σ - j * step v)| ≤ 1 / 5)
    {Ω} (big : Below (fibre S c v) Ω) (big' : Below (fun p : S => band (d p) ψ') Ω) :
    K.net.Crossing f (weight N φ χ)
      (weight N φ fun t => ((√(v.asIdeal.absNorm) : ℝ) : ℂ) ^ ((frank n - 1) * j) * (∑ i, α i ^ j) * χ (t - j * step v))
      (strict N S c d ψ) (fibre S c v) Ω (fun p => band (d p) ψ') K.xi := by
  obtain ⟨ϖ, span, O⟩ := h.isGood
  have : IsScalarTower (𝓞 (Fld n)) (v.adicCompletionIntegers (Fld n)) (v.adicCompletion (Fld n)) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨L, g, mat, sum⟩ := (completes span).exists_sublattices (K := v.adicCompletion (Fld n)) (k := frank n) pos
  choose y sub using fun x => FormsAsCovers.Tests.Cusp.exists_isSub span h.level (det_smith (γ := L.γ x) (c := L.c x))
  have cpt : HasCompactSupport χ := .of_support_subset_isCompact (isCompact_closedBall (σ - j * step v) _) supp
  refine h.crossing K O L pos (fun x _ => sub x) rapid (tame.rapid K (Z := {t | |t - (σ - j * step v)| ≤ 1 / 5}) lip cpt supp) (tame.isWeight lip cpt).frames
    ((tame.isWeight ?_ ?_).smooth K) (fun x m => ?_) s one near s' far big big'
  · exact (lipschitzWith_smul (_ : ℂ)).locallyLipschitz.comp (lip.comp (LocallyLipschitz.id.sub (.const _)))
  · exact (cpt.comp_homeomorph (.subRight _)).mul_left
  obtain ⟨F, eigen, top, val⟩ := tame.exists_eigen span h.level cusp satake m
  rw [weight, mul_right_comm, ← top, ← RamanujanBound.Cusp.residues_eq, ← sum α F eigen, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun l k => ?_
  rw [val det_smith (sub l) (mat l), weight, spot_mul, (sub l).spot det_smith, (Finset.mem_filter.1 k).2, O.norm, ← sub_eq_add_neg, mul_assoc,
    mul_comm (χ _), ← Complex.re_ofReal_mul, Complex.ofReal_intCast]

end FormsAsCovers.Tests.Global
