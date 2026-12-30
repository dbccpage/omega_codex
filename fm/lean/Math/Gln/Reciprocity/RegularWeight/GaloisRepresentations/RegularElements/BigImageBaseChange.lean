import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.TraceNonvanishing
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Purity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.AutomorphicHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.SenPolynomialScalar
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.GelfandFormula
section

namespace EichlerShimuraIwahori.RegularElementSpan

section
open scoped Matrix Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EichlerShimuraIwahori.AdjointCommonEigenvector EichlerShimuraIwahori.OpenCentraliserScalar
variable {p n : ℕ} [Fact p.Prime] {r : Rep n (Ol p)}

theorem gal_anti {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K := fun g hg => by
  unfold CharactersWithLocalConditions.Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem span_reg (k K : Fld) [FiniteDimensional ℚ K] (hK : Gal K ≤ Gal k) (hrep : IsRep (Gal k) r)
    (hS : ∀ K' : Fld, FiniteDimensional ℚ K' → Gal K' ≤ Gal k → Irr (Gal K') (gen r)) (hn : 0 < n)
    {h : G} (hh : h ∈ Gal K) (he : eps p h = 1) (hsep : (gen r h).val.charpoly.Separable) :
    Submodule.span (Ql p) ((fun x => (gen r x).val) '' FramedDeformation.RegularSemisimpleElements K r) = ⊤ := by
  set W := Submodule.span (Ql p) ((fun x => (gen r x).val) '' FramedDeformation.RegularSemisimpleElements K r) with hW
  obtain ⟨f, hf⟩ := DeRhamReciprocity.F.SeparabilityPolynomial.separable_charpoly_symProduct (Ql p) n
  set Φ : G → Ql p := fun g => MvPolynomial.eval (fun q => (gen r g).val q.1 q.2) f
  have hc : Continuous fun x : Matrix (Fin n) (Fin n) (Ql p) => MvPolynomial.eval (fun q => x q.1 q.2) f :=
    (MvPolynomial.continuous_eval f).comp (continuous_pi fun q => (continuous_apply q.2).comp (continuous_apply q.1))
  have hΦ : ContinuousOn Φ (Gal K) := hc.comp_continuousOn (hrep.2.mono hK)
  have hne : Φ h ≠ 0 := (hf _).2 hsep
  have ht := (hΦ h hh).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne)
  obtain ⟨u, hu, hhu, hus⟩ := mem_nhdsWithin.1 ht
  have hV : (fun x => h * x) ⁻¹' u ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hhu))
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hV
  have hK2 : Gal (K ⊔ E) ≤ Gal K := gal_anti le_sup_left
  have hsp := irr_span (p := p) k (K ⊔ E) (hK2.trans hK) hrep hS hn
  have hmem : ∀ v ∈ hsub p (K ⊔ E), (gen r h).val * (gen r v).val ∈ W := by
    intro v hv
    have hvK := hK2 hv.1
    have hvE : v ∈ Gal E := gal_anti le_sup_right hv.1
    have hm : h * v ∈ Gal K := (Gal K).mul_mem hh hvK
    have hsv : (gen r (h * v)).val.charpoly.Separable := (hf _).1 (hus ⟨hEs hvE, hm⟩)
    rw [← Units.val_mul, ← gen_hom (fun a ha b hb => hrep.1 a (hK ha) b (hK hb)) h hh v hvK]
    refine Submodule.subset_span ⟨h * v, ⟨FramedDeformation.CyclotomicMembership.mem_cyclotomicTowerGroup hm ?_, hsv⟩, rfl⟩
    rw [eps_mul, he, hv.2, one_mul]
  have key : Submodule.span (Ql p) ((fun g => (gen r g).val) '' (hsub p (K ⊔ E) : Set G)) ≤
      W.comap (LinearMap.mulLeft (Ql p) (gen r h).val) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact hmem v hv
  rw [hsp] at key
  rw [eq_top_iff]
  intro M _
  have h1 := key (Submodule.mem_top (x := (gen r h⁻¹).val * M))
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc,
    gen_inv (fun a ha b hb => hrep.1 a (hK ha) b (hK hb)) hh, one_mul] at h1
  exact h1
end

section
open scoped Matrix
open Filter Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EichlerShimuraIwahori.AdjointCommonEigenvector
variable {p : ℕ} [Fact p.Prime]

theorem root_inv {m : ℕ} (M : GL (Fin m) (Ql p)) {x : Ql p} (hx : M.val.charpoly.IsRoot x) :
    x ≠ 0 ∧ (M⁻¹).val.charpoly.IsRoot x⁻¹ := by
  have hs : ∀ t : Ql p, (Matrix.scalar (Fin m)) t = t • (1 : Matrix (Fin m) (Fin m) (Ql p)) := fun t => by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [IsRoot, Matrix.eval_charpoly, hs] at hx
  have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit |>.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_sub, Matrix.det_neg] at hx
    exact hdet ((mul_eq_zero.1 hx).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  refine ⟨hx0, ?_⟩
  rw [IsRoot, Matrix.eval_charpoly, hs]
  have hMi : (M⁻¹).val * M.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : x⁻¹ • (1 : Matrix (Fin m) (Fin m) (Ql p)) - (M⁻¹).val = (-x⁻¹) • ((M⁻¹).val * (x • 1 - M.val)) := by
    rw [mul_sub, hMi, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hx0,
      neg_smul, one_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
  rw [e, Matrix.det_smul, Matrix.det_mul, hx, mul_zero, mul_zero]

theorem pure_of {k : Fld} [NumberField k] [NumberField.IsCMField k] (ι : Ql p ≃+* ℂ) {n : ℕ}
    (P : AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)) (hRA : P.IsRegularAlgebraicConjSelfDual) (hrep : IsRep (Gal k) r)
    (hcof : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) :
    ∃ B : Finset ℕ, ∀ P' : Ideal Zb, P'.IsMaximal → (∀ q ∈ B, q.Prime → (q : Zb) ∉ P') → ∀ φ, IsFrob k P' φ → ∀ x y,
      (gen r φ).val.charpoly.IsRoot x → (gen r φ).val.charpoly.IsRoot y → ‖ι x‖ = ‖ι y‖ := by
  obtain ⟨a, ha⟩ := hRA.1
  obtain ⟨s, hs⟩ := AutomorphicCohomology.pureSat_holds k (n + 1) P a ha
  have hsph : ∀ᶠ w in cofinite, (P.loc w).Sph := AutomorphicTensorProduct.glob_sph CyclicBaseChange.Top.inn (AutomorphicTensorProduct.cf P (Nat.succ_pos n))
  have hT := eventually_cofinite.1 (hsph.and hcof)
  obtain ⟨B, hB⟩ := RegularReciprocity.HeckeEigenvalueInterpolation.exB hT
  refine ⟨B, fun P' hP' hoff φ hφ x y hx hy => ?_⟩
  have hw := hB P' hP' hoff
  set w := RegularReciprocity.TensorDualLaws.pl k P' hP'
  have hgood : (P.loc w).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
    by_contra h; exact hw h
  let v : UnitarySimilitudeShimura.Over k w := ⟨P', hP', rfl⟩
  have hF := (hgood.2 v).2 φ hφ
  have hr : IsHom (Gal k) r := hrep.1
  have hinv : gen r φ⁻¹ = (gen r φ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← gen_hom hr φ hφ.1 _ ((Gal k).inv_mem hφ.1), mul_inv_cancel, gen_one hr])
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2)
  have key : ∀ z, (gen r φ).val.charpoly.IsRoot z → ‖ι z‖ = (‖c‖ * (SymplecticTransfer.qv w : ℝ) ^ s)⁻¹ := by
    intro z hz
    obtain ⟨hz0, hzi⟩ := root_inv (gen r φ) hz
    rw [← hinv] at hzi
    have h1 : ((gen r φ⁻¹).val.charpoly.map ι.toRingHom).IsRoot (ι z⁻¹) := by
      rw [IsRoot, eval_map]
      change eval₂ ι.toRingHom (ι.toRingHom z⁻¹) _ = 0
      rw [eval₂_at_apply, hzi.eq_zero, map_zero]
    rw [hF] at h1
    unfold UnitaryTraceFormula.NormalizedHeckePolynomial at h1
    rw [IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h1
    obtain ⟨α, hα, hα0⟩ := Multiset.mem_map.1 h1
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hα0
    have e : ι z⁻¹ = c * α := sub_eq_zero.1 hα0
    rw [map_inv₀] at e
    have := congrArg norm e
    rw [norm_inv, norm_mul, hs w hgood.1 α hα] at this
    rw [← this, inv_inv]
  rw [key x hx, key y hy]
end

section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
theorem exists_injective_weights (hG : NonPolarizableAndCovers.GeoPol) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {n : ℕ} (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)) (hx : IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r) :
    ∃ (j : Qb →+* Ql p) (a : Fin (n + 1) → ℤ), PadicHodge.W.HasWeightEigenbasis₂ (PadicHodge.localPullbackRep j r) 1 a ∧ Function.Injective a := by
  obtain ⟨-, -, -, ⟨w₀, hw₀, -⟩, hRA, hRep, hSS, hcof⟩ := hx
  obtain ⟨a, ha⟩ := hRA.1
  obtain ⟨Q, hQm, hQo⟩ := WeilDeligneTheory.exists_over k w₀
  let v : UnitarySimilitudeShimura.Over k w₀ := ⟨Q, hQm, hQo.symm⟩
  have hE : NonPolarizableAndCovers.ExD ι a v.P r := hG k p ι n P a r hRA ha ⟨hRep, hSS, hcof⟩ w₀ v hw₀
  obtain ⟨⟨hfd, hmax, hpP, -⟩, hall⟩ := id hE
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind hmax hpP
  have hgl := NonPolarizableAndCovers.glue p (n + 1) k v.P r hmax hpP hRep
  obtain ⟨w, hDR, hw⟩ := ((hgl.1 _).1 hE) j hj
  have hinj : Function.Injective w := by
    have hnd : (Finset.univ.val.map w).Nodup := by
      rw [← hw]; exact Multiset.Nodup.map (HodgeTateRegularNotScalar.expectedWeights_injective _ (ha _).1) Finset.univ.nodup
    exact fun x y h => Multiset.inj_on_of_nodup_map hnd x (Finset.mem_univ_val _) y (Finset.mem_univ_val _) h
  exact ⟨j, w, PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hDR, hinj⟩
end

end EichlerShimuraIwahori.RegularElementSpan
end
section

namespace EichlerShimuraIwahori

theorem bcBig (hG : NonPolarizableAndCovers.GeoPol) (hR : ∀ (p : ℕ) [Fact p.Prime], RegularElementStatements.RegInf p) : SolubleBaseChangeStatements.RegularSemisimpleImagesSpan := by
  intro k _ _ p _ ι n P r hx hS K hK hKk
  obtain ⟨j, a, hHB, hinj⟩ := RegularElementSpan.exists_injective_weights hG ι P r hx
  obtain ⟨-, -, -, -, hRA, hRep, -, hcof⟩ := hx
  obtain ⟨B, hB⟩ := RegularElementSpan.pure_of ι P r hRA hRep hcof
  obtain ⟨g, hg, he, hsep⟩ := hR p ι (n + 1) k r j 1 a hRep hHB hinj ⟨B, hB⟩ K hK
  have : FiniteDimensional ℚ K := hK
  exact RegularElementSpan.span_reg k K hKk hRep hS (Nat.succ_pos n) (Subgroup.mem_inf.1 hg).2 he hsep

end EichlerShimuraIwahori

end
