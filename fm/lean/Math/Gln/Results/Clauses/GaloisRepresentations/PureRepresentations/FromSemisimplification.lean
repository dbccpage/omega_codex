import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnipotentAwayFromEll

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R R' : Rep F ℓ r} {A : AutomorphicTensorProduct.Isob F}

omit [NumberField F] in
theorem comp_comp (R : Rep F ℓ r) : (R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom = R :=
  MonoidHom.ext fun g => congrArg R (c.autCongr.symm_apply_apply g)

theorem matches_congr (h : ∀ g, (R' g).val.charpoly = (R g).val.charpoly) (k : Matches σ (R.comp c.autCongr.symm.toMonoidHom) A) :
    Matches σ (R'.comp c.autCongr.symm.toMonoidHom) A :=
  Eventually.mono k fun _ k => ⟨k.1, fun 𝔓 max lies g frob =>
    (congrArg (fun p => (Polynomial.map σ.toRingHom p).roots) (h _)).trans (k.2 𝔓 max lies g frob)⟩

omit [NumberField F] in
theorem semisimple_comp (h : IsSemisimple R) : IsSemisimple (R.comp c.autCongr.symm.toMonoidHom) := fun W hW => by
  obtain ⟨W', st, compl⟩ := h W fun g v hv => by
    have := hW (c.autCongr g) v hv
    rwa [show (R.comp c.autCongr.symm.toMonoidHom) (c.autCongr g) = R g from congrArg R (c.autCongr.symm_apply_apply g)] at this
  exact ⟨W', fun g => st _, compl⟩

theorem trace_eq {E : Type} [Field E] {M M' : Matrix (Fin r) (Fin r) E} (h : M'.charpoly = M.charpoly) : M'.trace = M.trace := by
  rcases isEmpty_or_nonempty (Fin r) with _ | _
  · rw [Subsingleton.elim M' M]
  · rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h]

omit [NumberField F] in
theorem trace_matrixOf (h : ∀ g, (R' g).val.trace = (R g).val.trace) (s : CharactersWithLocalConditions.G) : (matrixOf R' s).trace = (matrixOf R s).trace := by
  by_cases mem : ∃ g : Gal(CharactersWithLocalConditions.Qb/F), g.restrictScalars ℚ = s
  · obtain ⟨g, rfl⟩ := mem
    rw [ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, h]
  · rw [matrixOf, matrixOf, Function.extend_apply' _ _ _ mem, Function.extend_apply' _ _ _ mem]

theorem _root_.MainClauses.ArithmeticGeometry.IsExact.congr_weight {wt wt' : AutomorphicTensorProduct.CF F → ℤ} (h : IsExact σ R A wt) (eq : ∀ π ∈ A, wt π = wt' π) : IsExact σ R A wt' where
  rank := h.rank
  tempered π mem := eq π mem ▸ h.tempered π mem
  finite := h.finite
  weights e := ⟨(h.weights e).1, fun a ha => ((h.weights e).2 a ha).imp fun _ k => ⟨k.1, fun π mem => eq π mem ▸ k.2 π mem⟩⟩
  sign v e g place conj := (h.sign v e g place conj).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun π mem => by rw [eq π mem]))
  summands := h.summands.imp fun _ k => ⟨fun π mem => eq π mem ▸ k.1 π mem, k.2⟩

end

variable (recip : IsobaricReciprocity) (image : St_image) (geo : St_geo) (above : St_above)
include recip image geo above

theorem geometric_of : GeometricRepresentations := by
  intro F _ ℓ _ σ r ρ hρ
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equiv F _ _
  obtain ⟨R, rfl⟩ : ∃ R : Rep F ℓ r, ρ = R.comp c.autCongr.symm.toMonoidHom :=
    ⟨ρ.comp c.autCongr.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (c.autCongr.apply_symm_apply g).symm⟩
  obtain ⟨R', ss, im, -⟩ := above F c ℓ r R ((geo F c ℓ r R).1.1 hρ).1
  obtain ⟨A, alg, mat⟩ := (recip.2 F c ℓ σ).automorphic r _ (((image F c ℓ r r R' R).2 im).1 hρ) (semisimple_comp c ss.2.2)
  replace mat := matches_congr c (fun g => (ss.2.1 g).symm) mat
  exact ⟨A, alg, mat, fun B hB => (recip.2 F c ℓ σ).form_unique r _ B A hB mat⟩

theorem pure_of (serre : SerreFactorsOfExact) (twist : St_twist) (members : St_members) (monodromy : St_monodromy) (par : St_par) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists)
    (wm : ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy) : PureRepresentations := by
  intro F _ c ℓ _ σ r R w hR pure
  obtain ⟨A, alg, mat, unique⟩ := geometric_of recip image geo above F ℓ σ r _ hR
  suffices exact : IsExact σ R A fun _ => w from ⟨⟨A, alg, mat, exact, fun B hB => unique B
    (hB.elim id fun ⟨wt, k⟩ => (members geo S F c ℓ σ r R B wt hR k).1)⟩, serre F ℓ σ r R A w exact⟩
  obtain ⟨R', ss, im, fontaine⟩ := above F c ℓ r R ((geo F c ℓ r R).1.1 hR).1
  have hR' := ((image F c ℓ r r R' R).2 im).1 hR
  obtain ⟨wt, exact⟩ := ((recip.2 F c ℓ σ).compatible r _ A hR' (semisimple_comp c ss.2.2) (matches_congr c ss.2.1 mat)).2.2
  rw [comp_comp] at exact
  obtain ⟨-, same, temp⟩ := members geo S F c ℓ σ r R' A wt hR' exact
  replace same := same w (((image F c ℓ r r R' R).2 im).2 σ w pure)
  replace temp := temp w same
  replace exact := exact.congr_weight same
  rcases Nat.eq_zero_or_pos r with rfl | pos
  · obtain rfl : R' = R := MonoidHom.ext fun g => Units.ext (Subsingleton.elim _ _)
    exact exact
  have tr (g) : (R' g).val.trace = (R g).val.trace := trace_eq (ss.2.1 g)
  have ext : FontaineMazurTheory.Character.Euler.extendedTrace R' = FontaineMazurTheory.Character.Euler.extendedTrace R := by
    rw [Above.extendedTrace_eq_trace, Above.extendedTrace_eq_trace]
    exact funext (trace_matrixOf tr)
  refine ⟨exact.rank, exact.tempered, fun v => ?_, fun e => ?_, fun v e g place conj => tr g ▸ exact.sign v e g place conj,
    exact.summands.imp fun _ k => ⟨k.1, fun g => (ss.2.1 g).symm.trans (k.2 g)⟩⟩
  · obtain ⟨ex, each⟩ := monodromy geo twist wm F c ℓ σ r R w pos hR pure v
    refine ⟨ex, fun V hV => ?_⟩
    obtain ⟨m, u, V', sum, tw, hV'⟩ := each V hV
    obtain ⟨U, hU, traces⟩ : ∃ U, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R' v U ∧
        ∀ g : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0 → (U.ρ g).trace = (V.ρ g).trace := by
      rcases hV with ⟨k, hV⟩ | ⟨k, hV⟩
      · obtain ⟨U, hU⟩ := (exact.finite v).1
        refine ⟨U, hU, fun g _ => ?_⟩
        have hU' := (hU.resolve_right fun h => k h.1).2
        exact (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hU') g).symm.trans
          ((trace_matrixOf tr _).trans (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV) g))
      · exact (fontaine hR'.deRham v V hV).imp fun U h => ⟨.inr ⟨k, h.1⟩, h.2⟩
    have eq := (exact.finite v).2 U hU
    exact (par (WeilDeligneTheory.ptV F v) ℓ σ r U V V' w m u sum tw hV' (fun a ha => temp v a (eq ▸ ha)) traces).trans eq
  · obtain ⟨a, ha⟩ := (geo F c ℓ r R).2.1 hR e
    obtain ⟨⟨b, hb, -⟩, each⟩ := exact.weights e
    refine ⟨⟨a, ha, fun _ k => k.unique ha⟩, fun h k => ?_⟩
    obtain rfl : h = b := k.hasWeightsAt.unique (ext ▸ hb.hasWeightsAt)
    exact each h hb

omit recip above in
theorem cohomology_of (pure : PureRepresentations) (twist : St_twist) (del : ReciprocityAllWeights.EtaleCohomologyOfVarieties.DelignePurity) (deRham : ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamOverNumberFields) :
    EtaleCohomology := by
  intro F _ c X f d hf ℓ _ σ i
  refine ⟨(deRham F X f d hf ℓ i).1, fun r R hR => ?_⟩
  obtain ⟨p, g⟩ := (geo F c ℓ r R).2.2 i (del F X f d hf ℓ i r R hR)
  replace g := g (hR.continuous hf.sp) ((deRham F X f d hf ℓ i).2 r R hR c)
  refine ⟨g, pure F c ℓ σ r R i g (p σ), fun m => ⟨(twist F c ℓ r R m).1, fun R' tw n T sub => ?_⟩⟩
  obtain ⟨g', p'⟩ := (twist F c ℓ r R m).2 R' tw
  obtain ⟨g'', p''⟩ := (image F c ℓ n r T R').2 ((image F c ℓ n r T R').1 sub)
  exact ⟨g'' (g' g), pure F c ℓ σ n T _ (g'' (g' g)) (p'' σ _ (p' σ i (p σ)))⟩

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
