import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} [Divisors P] {Z : P → ℝ} {n N : ℕ} (d : ℕ) [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n}
  {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}

set_option maxHeartbeats 800000 in
open Infinity.True.Finite in
theorem PullbackFormula.exists_norm (Φ : PullbackFormula Z pr f σ) (ξ : Tests.Poly P) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z W : Deg H}, W.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
    SeesOnly Y z (sharp pr) → ∀ (d' : ℕ) [NeZero d'] (C : ℝ), ∃ B > 0, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {t}, Sums (R := R) Y z Φ.1 ξ t →
      ∀ {P' : Type} [Divisors P'] {X' : Summit.Model P' d'} {Y' : X'.Over} {ρ H'} (e : Link.Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') {h} (b : ℕ) {E}, IsAmple (Y'.all.rich H') h →
        Dom (Y'.all.rich H') (C • h) (e.deg m (Tests.Space.polar H)) → (kind Y' (e.deg m z) (b • e.deg m W)).Has h E → |t (e.cx m E)| ≤ B * size h E := by
  obtain ⟨H₀, cH, norm⟩ := Φ.bound
  obtain ⟨a, sum, terms⟩ := norm (const d 0)
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) (terms.and (Tests.Space.eventually_absorbs (Y := whole P) cH))), Link.sums_unique d Φ] with H rich unique X Y z W eW cz pz sees d' _ C
  subst eW
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := Tests.exists_values
  obtain ⟨ρ, one, nef⟩ := (rich Y R₀).2
  obtain ⟨β, isTest⟩ := exists_isTest Y H ξ
  have := cost_twist_constant_pos d' d; have := cost_twist_constant_pos d' C
  refine ⟨(|∑' l, a ρ l * β| + 1) * ((d + 1) * cost d' d * cost d' C), by positivity, fun {R} _ _ _ t sums _ _ _ Y' _ H' e m h b E am dom has => ?_⟩
  choose s term bound using (rich Y R).1 ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)) (isTest R) ρ one nef
  replace has := e.has_cx m (W := b • W) (h := Tests.Space.polar H) pz (nsmul_nonneg Φ.eff.2 b) H.2 am (by rwa [map_nsmul])
  have away := isAway_of .polar has
  have le : ‖e.cx m E‖ ≤ (d + 1) * cost d' d * cost d' C * size h E :=
    (size_polar _).ge.trans ((e.size_directImage_le m E (h := Tests.Space.polar H) H.2).trans (by grw [size_le am.nef dom, ← mul_assoc]))
  rw [unique cz pz sees sums (t' := fun E => ∑' l, s l (ob E)) ⟨s, term, fun _ _ _ => rfl⟩ away (liesOn_of has Φ.eff.2), mul_assoc]
  exact (tsum_of_norm_bounded (f := fun l => s l (ob (e.cx m E))) (((sum ρ).mul_right β).hasSum.mul_right ‖e.cx m E‖) fun l =>
    (bound l _ (away.out cz pz) (liesOn_of has Φ.eff.2)).trans_eq (congrArg _ Tests.Cox.mass_isoClass)).trans
    (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) le (size_polar (e.cx m E) ▸ size_nonneg ..) (by positivity))

end FormsAsCovers.Summit.Generic
