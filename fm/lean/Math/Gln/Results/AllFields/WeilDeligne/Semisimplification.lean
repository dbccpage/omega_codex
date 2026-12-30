import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Assembly
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist

set_option autoImplicit false

open NumberField Matrix Polynomial FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Place

theorem Mixed.trace_ext {G E : Type} [Group G] [Field E] {n : ℕ} (d : G → ℤ) (add : ∀ a b, d (a * b) = d a + d b) (Φ : G) (neg : d Φ = -1)
    (ρ ρ' : G →* Matrix (Fin n) (Fin n) E) (h : ∀ g, d g < 0 → (ρ g).trace = (ρ' g).trace) (g : G) : (ρ g).trace = (ρ' g).trace := by
  have pow (i : ℕ) : d (Φ ^ (i + 1)) < 0 := by
    induction i with
    | zero => simp [neg]
    | succ i k => rw [pow_succ, add]; omega
  have unit (τ : G →* Matrix (Fin n) (Fin n) E) : (τ Φ).charpoly.coeff 0 ≠ 0 := fun z =>
    ((isUnit_iff_isUnit_det _).1 ((Group.isUnit Φ).map τ)).ne_zero (by rw [det_eq_sign_charpoly_coeff, z, mul_zero])
  set p := (ρ Φ).charpoly * (ρ' Φ).charpoly with hp
  have sum (τ : G →* Matrix (Fin n) (Fin n) E) (z : aeval (τ Φ) p = 0) (g) :
      ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) * (τ (g * Φ ^ (i + 1))).trace + p.coeff 0 * (τ g).trace = 0 := by
    have := congrArg (fun M => (τ g * M).trace) z
    simpa only [aeval_eq_sum_range, Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul, ← map_pow, ← map_mul, mul_zero, trace_zero,
      Finset.sum_range_succ', pow_zero, mul_one, mul_add, trace_add] using this
  have step (m : ℕ) : ∀ g, d g < m → (ρ g).trace = (ρ' g).trace := by
    induction m with
    | zero => exact h
    | succ m k =>
      intro g lt
      have a := sum ρ (by rw [hp, map_mul, aeval_self_charpoly, zero_mul]) g
      have b := sum ρ' (by rw [hp, map_mul, aeval_self_charpoly (ρ' Φ), mul_zero]) g
      rw [Finset.sum_congr rfl fun i _ => congrArg (p.coeff (i + 1) * ·) (k (g * Φ ^ (i + 1)) (by have := pow i; rw [add]; omega))] at a
      exact mul_left_cancel₀ (by rw [hp, mul_coeff_zero]; exact mul_ne_zero (unit ρ) (unit ρ')) (add_left_cancel (a.trans b.symm))
  exact step ((d g).toNat + 1) g (by omega)

open _root_.MainClauses.ArithmeticGeometry.PureGeometricRepresentations in
theorem st_mixed : St_mixed := fun k _ c ℓ r _ ι S A geo mat => by
  obtain ⟨S', ss, im, fontaine⟩ := st_above k c ℓ r S ((st_geo k c ℓ r S).1.1 geo).1
  have geo' := ((st_image k c ℓ r r S' S).2 im).1 geo
  obtain ⟨wt, exact⟩ := ((isobaricReciprocity.2 k c ℓ ι).compatible r _ A geo' (semisimple_comp c ss.2.2) (matches_congr c ss.2.1 mat)).2.2
  rw [comp_comp] at exact
  have tr (g) : (S' g).val.trace = (S g).val.trace := trace_eq (ss.2.1 g)
  have ext : FontaineMazurTheory.Character.Euler.extendedTrace S' = FontaineMazurTheory.Character.Euler.extendedTrace S := by
    rw [Above.extendedTrace_eq_trace, Above.extendedTrace_eq_trace]
    exact funext (trace_matrixOf tr)
  refine ⟨S', wt, exact, tr, fun e h => ?_, fun w p => (st_members st_geo LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ k c ℓ ι r S' A wt geo' exact).2.1 w (((st_image k c ℓ r r S' S).2 im).2 ι w p),
    fun π m => ?_, fun v U hU => ?_⟩
  · obtain ⟨a, ha⟩ := (st_geo k c ℓ r S).2.1 geo e
    obtain ⟨b, hb⟩ := (st_geo k c ℓ r S').2.1 geo' e
    obtain rfl : a = b := ha.hasWeightsAt.unique (ext ▸ hb.hasWeightsAt)
    exact ⟨fun x => x.unique ha ▸ hb, fun x => x.unique hb ▸ ha⟩
  · obtain ⟨π₀, u, eq, -⟩ := exact.tempered π m
    have : π.f.twAbs ((wt π : ℂ) / 2) = π₀ := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq])
    rw [neg_div, neg_neg, Factor.half, this]
    exact u.2
  · rcases hU with ⟨n, hU⟩ | ⟨n, hU⟩
    · obtain ⟨U', hU'⟩ := (exact.finite v).1
      exact ⟨U', hU', fun g => (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) (hU'.resolve_right fun h => n h.1).2) g).symm.trans
        ((trace_matrixOf tr _).trans (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) hU) g))⟩
    · obtain ⟨U', hU', t⟩ := fontaine geo'.deRham v U hU
      obtain ⟨mem, neg, -⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV k v)
      exact ⟨U', .inr ⟨n, hU'⟩, Mixed.trace_ext (fun g : (WeilDeligneTheory.ptV k v).W => WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P g) (fun a b => WeilDeligneTheory.weil.mul (WeilDeligneTheory.ptV k v) a a.2 b b.2) ⟨_, mem⟩ neg _ _ t⟩

end MainClauses.ArithmeticGeometry.Place
