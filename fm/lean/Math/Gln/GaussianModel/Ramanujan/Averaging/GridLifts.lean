import Gln.GaussianModel.Ramanujan.Averaging.LiftJets
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Main
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Main
import Gln.GaussianModel.Ramanujan.Lifting.Main
import Gln.GaussianModel.Ramanujan.Lifting.GenericFibre

namespace RamanujanBound.Average

open CategoryTheory Variety GrMod Filter Lift
open scoped PowerSeries LaurentSeries

variable {k : Type} [Field k] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω]
  {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {B : P.Params} [B.Good π.I]

theorem exists_len_le (β : B.generic.CMBound) (d : P.Point → P.Mod → ℝ) (b : P.G) : ∃ M, ∀ {K : Type} [Field K] {C : LenCat K} {E : P.Sheaf C}
    (c : E.Colouring π 𝒞), E.OnGeneric B β → (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |c.cls x V A| ≤ d x V * 𝒞.mass A) →
      len ((E.satOn (horizontal B π.I)).obj b) ≤ M := by
  obtain ⟨z, hz, -⟩ := B.exists_maximal π.I
  obtain ⟨m, ne, mono⟩ := ((eventually_ne_atTop 0).and (B.eventually_mono_jet β π.I b hz)).exists
  let Q : π.Patch := ⟨π.closure z hz.1 1, z.ideal ^ m, (zeros_pow ne).trans_le Covering.base_closure.ge⟩
  obtain ⟨M, h⟩ := B.exists_density_le β d (onPatch Q) b
  refine ⟨M, fun c g l => .trans ?_ ((Coloured.len_le_density _).trans (h c g l))⟩
  have := mono g (z.ideal ^ m) (supp_quot_ring.ge.trans (onPatch Q).supp_subset) Point.le_near
  exact len_le_of_mono ((jet _ _ (P.O.toQuot (z.ideal ^ m))).app b)

theorem algebraMap_laurent (x : k) : algebraMap k k⸨X⸩ x = algebraMap k⟦X⟧ _ (.C x) := rfl

variable [PerfectField k] [Countable k] {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p} [π.Small] [π.Smooth]

theorem exists_lifted (Λ : π.Lamination 𝒞 𝔽) (lef : P.WeakLefschetz₃ π.I) (hB : B.Regular) (R : Roots B) {z : P.Point} (hz : z ∈ π.Z)
    (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) :
    ∃ (β : B.generic.CMBound) (std : P.Mod → ℝ), IsStandard 𝒞 π std ∧ ∀ n, ∃ t : Fin R.s → Fin n → k⸨X⸩, (∀ i, (t i).Injective) ∧
      ∀ φ, IsSmall φ → ∃ D : LenCat k⸨X⸩, D.Over 𝔽 ∧ ∀ a : Fin R.s → Fin n, ∃ l : Lifted D R π 𝒞, (∀ i, l.a i = t i (a i)) ∧ l.E.OnGeneric B β ∧
        ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, l.col.cls x V A = std V * 𝒞.mass A + φ (meet p π z x V A) := by
  obtain ⟨h, c, size, std, hh, -, add, H⟩ := exists_lifts Λ lef hB (B.horizontal_generic π.I) hz lci
  have pol : B.generic.Polarises h := (hh.extend _).cut _
  obtain ⟨m, ne, gen⟩ := ((eventually_ne_atTop 0).and (pol.ample.eventually_generated 0)).exists
  rw [zero_add] at gen
  let β : B.generic.CMBound := ⟨m • h, c • h, -(c • h), pol.nsmul ne, gen⟩
  obtain ⟨u, ind, zero⟩ := exists_arcs k
  let ι : k⟦X⟧ →ₐ[k] k⸨X⸩ := ⟨algebraMap _ _, fun x => (algebraMap_laurent x).symm⟩
  have inj : Function.Injective ι := IsFractionRing.injective k⟦X⟧ k⸨X⸩
  refine ⟨β, std, add, fun n => ⟨fun i x => ι (u (Nat.pair i x)),
    fun i x y e => Fin.ext (Nat.pair_eq_pair.1 (ind.injective (inj e))).2, fun φ small => ?_⟩⟩
  obtain ⟨D, hD, H⟩ := H φ small
  refine ⟨D, hD, fun a => ?_⟩
  let w (i : Fin R.s) := u (Nat.pair i (a i))
  have free : AlgebraicIndependent k w := ind.comp _ fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1
  have arc : IsArc fun v => (R.sym v).aeval w := ⟨fun v => by
    simpa [MvPolynomial.map_aeval, w, zero] using R.constantCoeff v, R.independent.map' free⟩
  obtain ⟨E, col, l, -, cls⟩ := H _ arc
  let ψ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B.τ k)) (arc.independent.map' inj)
  obtain ⟨N, e, -, isRegular, reg, deep⟩ := l.exists_fibre isGeneric (B.horizontal_generic π.I) hh ψ.toRingHom
    (fun x => (ψ.commutes x).trans (algebraMap_laurent x)) fun v =>
      (IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial B.τ k)) (arc.independent.map' inj) _).trans (MvPolynomial.aeval_X _ v)
  have g : E.OnGeneric B β := ⟨N, ⟨isRegular, reg.nsmul m, deep.nsmul m⟩, e⟩
  have := l.isRegular
  have := g.hasSat π.I
  exact ⟨⟨fun i => ι (w i), E, col, ⟨fun b x => by rw [l.scalar, act_one, algebraMap_laurent],
    fun v _ => (l.eqn ..).trans (congrArg (· • _) (MvPolynomial.comp_aeval_apply w ι _))⟩, fun V => g.saturated_sec π.I V.supp_subset⟩, fun _ => rfl, g, cls⟩

end RamanujanBound.Average
