import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.WeightGapEstimate
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.GrothendieckMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.NilpotentSkew
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.UniformiserEmbeddings
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

section emb
variable {w : Pl k} (e : Fv k w →+* Ql p) (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1)
include c3
theorem e_le (x : Fv k w) : ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 :=
  (c3 x).symm.trans Valued.toNormedField.norm_le_one_iff.symm
theorem e_lt (x : Fv k w) : ‖e x‖ < 1 ↔ ‖x‖ < 1 := by
  by_cases x0 : x = 0
  · subst x0; simp
  have h := e_le e c3 x⁻¹
  rw [map_inv₀, norm_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero e).2 x0)),
    inv_le_one₀ (norm_pos_iff.2 x0)] at h
  exact not_le.symm.trans (h.not.trans not_le)
theorem e_unit (u : (Fv k w)ˣ) (hu : ‖u.val‖ = 1) : ‖e u.val‖ = 1 := by
  have h1 : ‖e u.val‖ ≤ 1 := (e_le e c3 _).2 hu.le
  have h2 : ‖e (u⁻¹ : (Fv k w)ˣ).val‖ ≤ 1 := (e_le e c3 _).2 (by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one])
  have h3 : ‖e u.val‖ * ‖e (u⁻¹ : (Fv k w)ˣ).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ‖e u.val‖ * ‖e (u⁻¹ : (Fv k w)ˣ).val‖ := h3.symm
    _ ≤ ‖e u.val‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖e u.val‖ := mul_one _
theorem e_unif_lt : ‖e (SymplecticTransfer.unif w : (Fv k w)ˣ)‖ < 1 :=
  (e_lt e c3 _).2 (by rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
end emb

theorem p_ne {w : Pl k} (e : Fv k w →+* Ql p) : ((p : ℕ) : Fv k w) ≠ 0 := fun h => by
  have := congrArg e h
  rw [map_natCast, map_zero] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

theorem e_pow {w : Pl k} (e : Fv k w →+* Ql p) (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1) (m : ℤ) (u : (Fv k w)ˣ)
    (hu : ‖u.val‖ = 1) (hx : ((p : ℕ) : Fv k w) = ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w) ^ m * u.val) :
    ‖((p : ℕ) : Ql p)‖ = ‖e (SymplecticTransfer.unif w : (Fv k w)ˣ)‖ ^ m := by
  rw [← map_natCast e, hx, map_mul, map_zpow₀, norm_mul, norm_zpow, e_unit e c3 u hu, mul_one]

theorem e_eq {w : Pl k} (e e' : Fv k w →+* Ql p) (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1)
    (c3' : ∀ x, Valued.v x ≤ 1 ↔ ‖e' x‖ ≤ 1) :
    ‖e (SymplecticTransfer.unif w : (Fv k w)ˣ)‖ = ‖e' (SymplecticTransfer.unif w : (Fv k w)ˣ)‖ := by
  obtain ⟨m, u, hu, hx⟩ := SymplecticTransfer.exists_unif_zpow (Units.mk0 _ (p_ne e))
  have hx' : ((p : ℕ) : Fv k w) = ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w) ^ m * u.val := by
    have := congrArg Units.val hx
    simpa [Units.val_zpow_eq_zpow_val] using this
  have a1 := e_pow e c3 m u hu hx'
  have a2 := e_pow e' c3' m u hu hx'
  have m0 : m ≠ 0 := fun h => by
    rw [h, zpow_zero] at a1
    exact (lt_irrefl (1 : ℝ)) (a1 ▸ DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))
  exact (zpow_left_inj₀ (norm_nonneg _) (norm_nonneg _) m0).1 (a1.symm.trans a2)

theorem place_eq_of_over₃ {τ : k →+* ℂ} {w : Pl k} (h : OvT ι τ w) : DefiniteUnitaryGroup.placeOfEmbedding₄ (ι.symm.toRingHom.comp τ) = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => DefiniteUnitaryGroup.mem_embeddingIdeal_iff.trans (h x).symm)

theorem ex_data {τ : k →+* ℂ} {w : Pl k} (h : OvT ι τ w) :
    ∃ e : Fv k w →+* Ql p, IsEx ι τ w e ∧ ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1 := by
  obtain ⟨φ, h1, h2, h3⟩ := DefiniteUnitaryGroup.ex_ext (ι.symm.toRingHom.comp τ)
  have e := place_eq_of_over₃ ι h
  subst e
  exact ⟨φ, ⟨h1, h2⟩, h3⟩

theorem ex_unique {w : Pl k} {e e' : Fv k w →+* Ql p} (h : Continuous e) (h' : Continuous e')
    (a : ∀ x : k, e (algebraMap k _ x) = e' (algebraMap k _ x)) : e = e' :=
  RingHom.ext fun x => congrFun ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap k w).equalizer h h' (funext a)) x

variable {ι} in
theorem uniformiserImage_eq_of_extends {τ : k →+* ℂ} {u : Pl k} {e : Fv k u →+* Ql p} (h : IsEx ι τ u e) :
    uniformiserImage ι τ u = e (SymplecticTransfer.unif u : (Fv k u)ˣ) := by
  obtain ⟨e', h', z⟩ := Classical.epsilon_spec (p := fun z => ∃ e, IsEx ι τ u e ∧ z = e (SymplecticTransfer.unif u : (Fv k u)ˣ)) ⟨_, e, h, rfl⟩
  have : e' = e := ex_unique h'.1 h.1 fun x => (h'.2 x).trans (h.2 x).symm
  unfold uniformiserImage
  rw [z, this]

theorem norm_uniformiserImage_lt_one_and_eq {τ : k →+* ℂ} {w : Pl k} (h : OvT ι τ w) : ‖uniformiserImage ι τ w‖ < 1 ∧ uniformiserImage ι τ w ≠ 0 ∧
    ∀ τ', OvT ι τ' w → ‖uniformiserImage ι τ' w‖ = ‖uniformiserImage ι τ w‖ := by
  obtain ⟨e, he, c3⟩ := ex_data ι h
  rw [uniformiserImage_eq_of_extends he]
  refine ⟨e_unif_lt e c3, (map_ne_zero e).2 (Units.ne_zero _), fun τ' h' => ?_⟩
  obtain ⟨e', he', c3'⟩ := ex_data ι h'
  rw [uniformiserImage_eq_of_extends he']
  exact e_eq e' e c3' c3

end NonPolarizableAndCovers.UniformiserEmbeddings
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SlopeNormRatio

theorem prod_zpow_eq_zpow_sum₁₃ (c : ℝ) (hc : c ≠ 0) {β : Type} (s : Finset β) (f : β → ℤ) :
    ∏ x ∈ s, c ^ f x = c ^ (∑ x ∈ s, f x) := by
  refine Finset.induction_on s (by simp) ?_
  intro x s hx ih
  rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hc]

variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem norm_normalisedRefinement {N : ℕ} (w : Pl k) (c : ℝ) (c0 : c ≠ 0) (hc : ∀ τ, OvT ι τ w → ‖uniformiserImage ι τ w‖ = c)
    (a : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ) (j : Fin N) :
    ‖normalisedRefinement ι a w α j‖ = ‖ι.symm ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j)‖ /
      c ^ (∑ τ with OvT ι τ w, a τ j.rev) := by
  unfold normalisedRefinement
  rw [norm_div, norm_prod, ← prod_zpow_eq_zpow_sum₁₃ c c0]
  congr 1
  refine Finset.prod_congr rfl fun τ hτ => ?_
  rw [norm_zpow, hc τ (Finset.mem_filter.1 hτ).2]

theorem q_eq (w : Pl k) : ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) := by
  rw [show ((SymplecticTransfer.qv w : ℝ) : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) by simp [SymplecticTransfer.qv]]
  exact map_natCast _ _

theorem ratio {N : ℕ} (w : Pl k) (α : Fin N → ℂ) (i j : Fin N) (h : α i = (SymplecticTransfer.qv w : ℂ) * α j) :
    ‖ι.symm ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N i * α i)‖ =
      ‖ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ)‖ ^ (1 + (j : ℤ) - i) * ‖ι.symm ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j)‖ := by
  have q0 : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have e : (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N i * α i =
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (1 + (j : ℤ) - i) * ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j) := by
    rw [h, ← Complex.cpow_intCast, ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ q0]
    congr 1
    rw [show ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ AutomorphicRepresentationsGL.rhoB N i * ((SymplecticTransfer.qv w : ℝ) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (AutomorphicRepresentationsGL.rhoB N i + 1) by
      rw [Complex.cpow_add _ _ q0, Complex.cpow_one]]
    congr 1
    unfold AutomorphicRepresentationsGL.rhoB
    push_cast
    ring
  rw [e, map_mul, map_zpow₀, norm_mul, norm_zpow]

theorem slope_property_holds : Slp := by
  intro k _ _ p _ ι N w hw
  refine ⟨fun τ h => UniformiserEmbeddings.norm_uniformiserImage_lt_one_and_eq ι h, fun ν hν => ?_⟩
  by_cases hτ : ∃ τ, OvT ι τ w
  swap
  · exact ⟨0, fun a α τ₀ h0 => absurd ⟨τ₀, h0⟩ hτ⟩
  obtain ⟨τ1, h1⟩ := hτ
  obtain ⟨cl1, cn0, ceq⟩ := UniformiserEmbeddings.norm_uniformiserImage_lt_one_and_eq ι h1
  have c0 : 0 < ‖uniformiserImage ι τ1 w‖ := norm_pos_iff.2 cn0
  have qn : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  have Q0 : 0 < ‖ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ)‖ := by
    rw [q_eq]
    exact norm_pos_iff.2 (Nat.cast_ne_zero.2 qn)
  have Q1 : ‖ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ)‖ < 1 := by
    rw [q_eq]
    have := (h1 (Ideal.absNorm w.asIdeal : 𝓞 k)).1 (Ideal.absNorm_mem _)
    simpa using this
  obtain ⟨g, hg⟩ := WeightGapRealEstimate.gapEx _ _ c0 cl1 Q0 N ν hν
  refine ⟨g, fun a α τ₀ h0 ha hgap hn i j hij => ?_⟩
  have hc : ∀ τ, OvT ι τ w → ‖uniformiserImage ι τ w‖ = ‖uniformiserImage ι τ1 w‖ := fun τ h => ceq τ h
  refine WeightGapRealEstimate.sepNe _ _ c0 cl1 Q0 Q1 N ν hν g hg i j (1 + (j : ℤ) - i)
    ((∑ τ with OvT ι τ w, a τ j.rev) - ∑ τ with OvT ι τ w, a τ i.rev)
    (by have := i.isLt; have := j.isLt; omega) (by have := i.isLt; have := j.isLt; omega) ⟨?_, ?_, ?_⟩ ?_
  · intro hl
    rw [← Finset.sum_sub_distrib]
    have m0 : τ₀ ∈ Finset.univ.filter (fun τ => OvT ι τ w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun τ => a τ j.rev - a τ i.rev) (fun τ _ => ?_) m0)
    · have := hgap j.rev i.rev (Fin.rev_lt_rev.2 hl)
      omega
    · have := ha τ (Fin.rev_le_rev.2 hl.le)
      omega
  · intro hl
    rw [← Finset.sum_sub_distrib]
    have m0 : τ₀ ∈ Finset.univ.filter (fun τ => OvT ι τ w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    have e : ∑ τ with OvT ι τ w, (a τ j.rev - a τ i.rev) = -∑ τ with OvT ι τ w, (a τ i.rev - a τ j.rev) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [e, neg_le_neg_iff]
    refine le_trans ?_ (Finset.single_le_sum (f := fun τ => a τ i.rev - a τ j.rev) (fun τ _ => ?_) m0)
    · have := hgap i.rev j.rev (Fin.rev_lt_rev.2 hl)
      omega
    · have := ha τ (Fin.rev_le_rev.2 hl.le)
      omega
  · rintro rfl
    exact ⟨sub_self _, by ring⟩
  · rw [← hn i, ← hn j, norm_normalisedRefinement ι w _ c0.ne' hc, norm_normalisedRefinement ι w _ c0.ne' hc, ratio ι w α i j hij,
      zpow_sub₀ c0.ne']
    have := zpow_pos c0 (∑ τ with OvT ι τ w, a τ j.rev)
    have := zpow_pos c0 (∑ τ with OvT ι τ w, a τ i.rev)
    field_simp

end NonPolarizableAndCovers.SlopeNormRatio
end
end
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Filter

noncomputable section
namespace NonPolarizableAndCovers.GenericFibreOfIntegralRep
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem isRep_loc {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} (h : IsRep (Gal k) r) : IsRep (loc k P) r :=
  ⟨fun a ha b hb => h.1 a (Subgroup.mem_inf.1 ha).2 b (Subgroup.mem_inf.1 hb).2,
    h.2.mono fun _ hg => (Subgroup.mem_inf.1 hg).2⟩

theorem isRep_local_pullback {k : Fld} [NumberField k] {P : Ideal Zb} {j : Qb →+* Ql p} {r : Rep N (Ol p)}
    (hj : LocalLiftingRing.Induces j P) (h : IsRep (Gal k) r) : IsRepL (localGaloisComap j k P) (localPullbackRep j r) :=
  ((trans p).rep N P j k r hj inferInstance).1 (isRep_loc h)

theorem isOpen_localSubgroup₃ {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) :
    IsOpen (localGaloisComap j k P : Set (Γ p)) := ((trans p).op P j k hj inferInstance).1

theorem mem_gal {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {g : Γ p} (hg : g ∈ localGaloisComap j k P) : res j g ∈ Gal k :=
  (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hg)).2

theorem ind_conj (δ : Γ p) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : LocalLiftingRing.Induces j P) :
    LocalLiftingRing.Induces ((δ : Qp p →+* Qp p).comp j) P := fun x => by
  change x ∈ P ↔ ‖δ (j x)‖ < 1
  rw [norm_gal]; exact hj x

theorem res_conj (δ g : Γ p) (j : Qb →+* Ql p) :
    res ((δ : Qp p →+* Qp p).comp j) (δ * g * δ⁻¹) = res j g := by
  ext x
  apply ((δ : Qp p →+* Qp p).comp j).injective
  rw [res_spec, RingHom.comp_apply, RingHom.comp_apply, res_spec]
  change (δ * g * δ⁻¹) (δ (j x)) = δ (g (j x))
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem deRhamBasis_conj_embedding (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (δ : Γ p) {j : Qb →+* Ql p} {H : Subgroup (Γ p)} {r : Rep N (Ol p)}
    (hr : IsRepL H (localPullbackRep ((δ : Qp p →+* Qp p).comp j) r)) {w : Fin N → ℤ}
    (h : PhiModuleTheory.T.DBs (localPullbackRep ((δ : Qp p →+* Qp p).comp j) r) 1 w) : PhiModuleTheory.T.DBs (localPullbackRep j r) δ w :=
  hD.res N ⊤ _ _ 1 δ⁻¹ δ w isOpen_univ (fun g _ => by
    rw [inv_inv, one_mul, inv_one, mul_one]
    exact (congrArg (gen r) (res_conj δ g j)).symm) ⟨H, hr⟩ (by rwa [mul_inv_cancel])

theorem gen_mul {H : Subgroup G} {r : Rep N (Ol p)} (h : IsRep H r) :
    ∀ a ∈ H, ∀ b ∈ H, gen r (a * b) = gen r a * gen r b :=
  fun a ha b hb => by simp only [gen, h.1 a ha b hb, map_mul]

theorem gen_le (r : Rep N (Ol p)) (g : G) (i k : Fin N) : ‖(gen r g).val i k‖ ≤ 1 :=
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((r g).val i k).2

end NonPolarizableAndCovers.GenericFibreOfIntegralRep
end
end
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Filter

noncomputable section
namespace NonPolarizableAndCovers.DeRhamGluing
open NonPolarizableAndCovers.GenericFibreOfIntegralRep
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem dR_iff_forall_induces_exists_DRj (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {k : Fld} [NumberField k] {P : Ideal Zb} {r : Rep N (Ol p)}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hr : IsRep (Gal k) r) (M : LocalLiftingRing.HodgeTateWeightFamily p) :
    PadicHodge.D.dR N p k P r M ↔ ∀ j, LocalLiftingRing.Induces j P → ∃ w, DRj j r w ∧ M j = Finset.univ.val.map w := by
  change PadicHodge.deRhamWithHodgeTateWeights N p k P r M ↔ _
  constructor
  · rintro ⟨-, h⟩ j hj
    obtain ⟨hdr, hht⟩ := h j hj
    obtain ⟨w, hw⟩ := ((hD.dR N _ _).1 hdr).2 1
    exact ⟨w, hw, W.hasHodgeTateWeights_unique hht ((hD.hb _ _ _ _ hw).has (isRep_local_pullback hj hr))⟩
  · intro h
    refine ⟨⟨inferInstance, hP, hp, isRep_loc hr⟩, fun j hj => ⟨(hD.dR _ _ _).2 ⟨isRep_local_pullback hj hr, fun δ => ?_⟩, ?_⟩⟩
    · obtain ⟨w, hw, -⟩ := h _ (ind_conj δ hj)
      exact ⟨w, deRhamBasis_conj_embedding hD δ (isRep_local_pullback (ind_conj δ hj) hr) hw⟩
    · obtain ⟨w, hw, e⟩ := h j hj
      rw [e]
      exact (hD.hb _ _ _ _ hw).has (isRep_local_pullback hj hr)

theorem glue (hL : LocalDeRhamSenInputs) : Glue := by
  intro p N _ k _ P r hP hp hr
  obtain ⟨hD, hS, -, -⟩ := hL p
  refine ⟨dR_iff_forall_induces_exists_DRj hD hP hp hr, fun j w hj hw => hS.isSen_of_hodgeBasis _ _ _ _ (hD.hb _ _ _ _ hw),
    fun j hj => ?_, fun k' r' X hk' he j hj => ?_⟩
  · obtain ⟨Q, hQ⟩ := hS.ex _ _ _ 1 (isRep_local_pullback hj hr)
    exact ⟨Q, hQ, fun Q' h' => hS.uq _ _ _ _ _ h' hQ⟩
  · have hop := (trans p).op P j k' hj hk'
    have he' : ∀ g ∈ localGaloisComap j k' P, localPullbackRep j r' g = X * localPullbackRep j r (1⁻¹ * g * 1) * X⁻¹ := fun g hg => by
      rw [inv_one, one_mul, mul_one]
      rw [hop.2.1] at hg
      exact he _ hg
    exact ⟨fun w hw => hD.res _ _ _ _ X 1 1 w hop.1 he' ⟨_, isRep_local_pullback hj hr⟩ (by rwa [mul_one]),
      fun Q hQ => hS.res _ _ _ _ X 1 1 Q hop.1 he' ⟨_, isRep_local_pullback hj hr⟩ (by rwa [mul_one])⟩

theorem limitsOfPoints_of_localInputs (hL : LocalDeRhamSenInputs) : LimitsOfPoints := by
  intro p N _ k _ r s ε hr hss hs hε htr P j hP hj
  obtain ⟨hD, hS, hCl, hPL⟩ := hL p
  obtain ⟨X, ε', hε', hX⟩ := hPL G (Gal k) N (gen r) (fun m => gen (s m)) ε (gen_mul hr)
    (fun m => gen_mul (hs m)) (fun g _ => gen_le r g) (fun m g _ => gen_le (s m) g) hss hε htr
  have ho : IsOpen (localGaloisComap j k P : Set (Γ p)) := isOpen_localSubgroup₃ hj
  have e : ∀ m, ∀ g ∈ localGaloisComap j k P, (fun γ => X m * localPullbackRep j (s m) γ * (X m)⁻¹) g =
      X m * localPullbackRep j (s m) (1⁻¹ * g * 1) * (X m)⁻¹ := fun m g _ => by rw [inv_one, one_mul, mul_one]
  have hrr : ∀ m, IsRepL (localGaloisComap j k P) (fun γ => X m * localPullbackRep j (s m) γ * (X m)⁻¹) := fun m =>
    W.rep_res ho (fun g hg => by rwa [inv_one, one_mul, mul_one]) (e m) (isRep_local_pullback hj (hs m))
  obtain ⟨h1, h2⟩ := hCl N (localGaloisComap j k P) (localPullbackRep j r) (fun m γ => X m * localPullbackRep j (s m) γ * (X m)⁻¹) ε' 1
    (isRep_local_pullback hj hr) hrr hε' (fun m g hg i l => hX m _ (mem_gal hg) i l)
  refine ⟨fun a b hab => ?_, fun Q R hQ hR i => h2 Q R hQ (fun m =>
    hS.res _ _ _ _ (X m) 1 1 (R m) ho (e m) ⟨_, isRep_local_pullback hj (hs m)⟩ (by rw [mul_one]; exact hR m)) i⟩
  obtain ⟨-, w, hw, hdb⟩ := h1 a b fun m => by
    obtain ⟨w, hw, hdb⟩ := hab m
    exact ⟨hrr m, w, hw, hD.res _ _ _ _ (X m) 1 1 w ho (e m) ⟨_, isRep_local_pullback hj (hs m)⟩ (by rwa [mul_one])⟩
  exact ⟨w, hw, hdb⟩

end NonPolarizableAndCovers.DeRhamGluing

theorem NonPolarizableAndCovers.glue_holds : NonPolarizableAndCovers.GluingImplication₂ := fun hL => ⟨NonPolarizableAndCovers.DeRhamGluing.glue hL, NonPolarizableAndCovers.DeRhamGluing.limitsOfPoints_of_localInputs hL⟩
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.GeometricWeightBox

theorem geo_box (hL : PlaceSplittingProperties) (hGl : Glue) (hT : IwahoriBaseChange) (hD : CuspFormPointExists) (hG : PointsDeRhamInBox) : GeoBox := by
  intro k _ _ p _ ι n P a r hn hRA hW hr w v hw
  obtain ⟨k', i1, i2, h, P', gF, coh', sph', at', fix⟩ := hT k p ι n P a r hRA hW hr
  obtain ⟨ex', -, -, mem', -⟩ := hL.2.2.1 k'
  obtain ⟨w', v', e⟩ := ex' v.P v.max
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have hw' : w' ∈ ovP k' p := (mem' w' v' p).2 (e ▸ hpv)
  obtain ⟨l, D, S, Y, α, la, pl, -, -, pg⟩ := hD k' p ι n P' _ r {w'} gF coh' sph' at' fun x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hw', fun h' => gF.spl x hw' (Finset.mem_singleton.1 h'), fix x hw'⟩
  have bx := hG k' p ι n l D S {w'} Y _ α r w' v' hn gF.bs pl (Finset.mem_singleton_self _) (gF.oth w' hw')
    (gF.two w' hw') pg
  rw [e, la] at bx
  obtain ⟨M, hM, hb⟩ := bx
  have g1 := (hGl p (n + 1) k' v.P r v.max hpv at'.1).1 M
  have g2 := (hGl p (n + 1) k v.P r v.max hpv hr.1).1 M
  have ee : ∀ j : Qb →+* Ql p, (emb ι k' j).comp (IntermediateField.inclusion h).toRingHom = emb ι k j :=
    fun j => RingHom.ext fun x => rfl
  exact ⟨M, g2.2 (g1.1 hM), fun j hj x hx => ee j ▸ hb j hj x hx⟩
end NonPolarizableAndCovers.GeometricWeightBox
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def LargeGapsForceSphericity : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (w : Pl k), w ∈ ovP k p →
  ∀ ν : Fin N → ℝ, (∀ j, 0 < ν j) → ∃ g : ℕ, ∀ (a : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ), (∀ τ, Antitone (a τ)) →
    (∀ i j, i < j → (g : ℤ) ≤ ∑ τ with OvT ι τ w, (a τ i - a τ j)) → (∀ j, ‖normalisedRefinement ι a w α j‖ = ν j) → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α
def SplitBaseChangeRefinement : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsAttachedAlmostEverywhere ι P r →
  (∀ w ∈ ovP k p, ∃ τ τ', τ ≠ τ' ∧ OvT ι τ w ∧ OvT ι τ' w) →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k') (P' : Cusp k' (Fin (n + 1))), IsGoodField k' p ι (n + 1) ∧
    Coh (fun τ => a (τ.comp (IntermediateField.inclusion h).toRingHom)) P' ∧ SphIn P' ∧ IsAttachedAlmostEverywhere ι P' r ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc k Q ≤ Gal k') ∧
    ∀ w ∈ ovP k' p, (∀ α, HasIwahoriEigenvector (P.loc (AutomorphicTensorProduct.und h w)) α → HasIwahoriEigenvector (P'.loc w) α) ∧
      ((P.loc (AutomorphicTensorProduct.und h w)).Sph → (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und h w)))
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SphericityFromGaps

variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem cEx (w : Pl k) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ τ, OvT ι τ w → ‖uniformiserImage ι τ w‖ = c := by
  by_cases hτ : ∃ τ, OvT ι τ w
  · obtain ⟨τ1, h1⟩ := hτ
    obtain ⟨cl1, cn0, ceq⟩ := UniformiserEmbeddings.norm_uniformiserImage_lt_one_and_eq ι h1
    exact ⟨_, norm_pos_iff.2 cn0, cl1, fun τ h => ceq τ h⟩
  · exact ⟨1 / 2, by norm_num, by norm_num, fun τ h => absurd ⟨τ, h⟩ hτ⟩

theorem pDvd (w : Pl k) (hw : w ∈ UnitaryTraceFormula.ovP k p) : p ∣ Ideal.absNorm w.asIdeal := by
  by_contra h
  have cop : Nat.Coprime p (Ideal.absNorm w.asIdeal) := ((Fact.out : p.Prime).coprime_iff_not_dvd).2 h
  have e := Nat.gcd_eq_gcd_ab p (Ideal.absNorm w.asIdeal)
  rw [cop, Nat.cast_one] at e
  have hp : ((p : ℕ) : 𝓞 k) ∈ w.asIdeal := hw
  have hN : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal := Ideal.absNorm_mem _
  have h1 : ((1 : ℤ) : 𝓞 k) ∈ w.asIdeal := by
    rw [e]
    push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hp) (w.asIdeal.mul_mem_right _ hN)
  rw [Int.cast_one] at h1
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem qLt (w : Pl k) (hw : w ∈ UnitaryTraceFormula.ovP k p) : ‖ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ)‖ < 1 := by
  rw [SlopeNormRatio.q_eq]
  obtain ⟨m, hm⟩ := pDvd w hw
  rw [hm, Nat.cast_mul, norm_mul]
  calc ‖((p : ℕ) : Ql p)‖ * ‖((m : ℕ) : Ql p)‖ ≤ ‖((p : ℕ) : Ql p)‖ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ m) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact DefiniteUnitaryGroup.norm_prime_lt_one₇

theorem largeGapsForceSphericity_holds : LargeGapsForceSphericity := by
  intro k _ _ p _ ι N w hw ν hν
  obtain ⟨c, c0, cl1, hc⟩ := cEx ι w
  have qn : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  have Q0 : 0 < ‖ι.symm ((SymplecticTransfer.qv w : ℝ) : ℂ)‖ := by
    rw [SlopeNormRatio.q_eq]
    exact norm_pos_iff.2 (Nat.cast_ne_zero.2 qn)
  have Q1 := qLt ι w hw
  obtain ⟨g, hg⟩ := WeightGapRealEstimate.gapEx _ _ c0 cl1 Q0 N ν hν
  refine ⟨g, fun a α ha hgap hn i j hij => ?_⟩
  refine WeightGapRealEstimate.sepNe _ _ c0 cl1 Q0 Q1 N ν hν g hg i j (1 + (j : ℤ) - i)
    ((∑ τ with OvT ι τ w, a τ j.rev) - ∑ τ with OvT ι τ w, a τ i.rev)
    (by have := i.isLt; have := j.isLt; omega) (by have := i.isLt; have := j.isLt; omega) ⟨?_, ?_, ?_⟩ ?_
  · intro hl
    rw [← Finset.sum_sub_distrib]
    exact hgap j.rev i.rev (Fin.rev_lt_rev.2 hl)
  · intro hl
    have e : (∑ τ with OvT ι τ w, a τ j.rev) - ∑ τ with OvT ι τ w, a τ i.rev =
        -∑ τ with OvT ι τ w, (a τ i.rev - a τ j.rev) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e, neg_le_neg_iff]
    exact hgap i.rev j.rev (Fin.rev_lt_rev.2 hl)
  · rintro rfl
    exact ⟨sub_self _, by ring⟩
  · rw [← hn i, ← hn j, SlopeNormRatio.norm_normalisedRefinement ι w _ c0.ne' hc, SlopeNormRatio.norm_normalisedRefinement ι w _ c0.ne' hc,
      SlopeNormRatio.ratio ι w α i j hij, zpow_sub₀ c0.ne']
    have := zpow_pos c0 (∑ τ with OvT ι τ w, a τ j.rev)
    have := zpow_pos c0 (∑ τ with OvT ι τ w, a τ i.rev)
    field_simp

end NonPolarizableAndCovers.SphericityFromGaps
end
end
section
namespace NonPolarizableAndCovers

theorem largeGapsForceSphericity_holds₂ : NonPolarizableAndCovers.LargeGapsForceSphericity := SphericityFromGaps.largeGapsForceSphericity_holds

end NonPolarizableAndCovers
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace IwahoriEigenvectorPullback
section iso
variable {H : Type} [Group H] {ρ ρ' : Rp H}
theorem hecke_linearEquiv_comm (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (J : Subgroup H) (t : H) (y : ρ.Y) :
    e (hk ρ J t y) = hk ρ' J t (e y) := by
  unfold hk
  rw [show (e : ρ.Y → ρ'.Y) = e.toAddEquiv from rfl, AddEquiv.map_finsum]
  refine finsum_congr fun c => ?_
  rw [AddEquiv.map_finsum]
  refine finsum_congr fun _ => ?_
  exact he _ _
end iso
section loc
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {w : Pl E}
theorem hasIwahoriEigenvector_iso {ρ ρ' : Rp (GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {α : Fin N → ℂ} (hα : HasIwahoriEigenvector ρ α) : HasIwahoriEigenvector ρ' α := by
  obtain ⟨e, he⟩ := h
  obtain ⟨h0, y, y0, hy, hev⟩ := hα
  refine ⟨h0, e y, by simpa using y0, ?_, fun a ha => ?_⟩
  · intro g
    have h1 : ρ.π g y = y := hy g
    show ρ'.π g (e y) = e y
    rw [← he, h1]
  · rw [← hecke_linearEquiv_comm e he, hev a ha, map_smul]
end loc
section fld
open AutomorphicRepresentationsGL.Ld SymplecticTransfer Matrix
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {N : ℕ}
  {c : Fv K v ≃+* Fv L w}
theorem map_mem_iwahori (h : IsNormPreservingLocalIso c) {g : GLv (Fin N) v} (hg : g ∈ AutomorphicRepresentationsGL.Iw v N) : gm c g ∈ AutomorphicRepresentationsGL.Iw w N := by
  have : (AutomorphicRepresentationsGL.Iw v N).map (gm c) ≤ AutomorphicRepresentationsGL.Iw w N := by
    unfold AutomorphicRepresentationsGL.Iw
    rw [MonoidHom.map_closure]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact Subgroup.subset_closure ⟨h.map_mem_integralGL_iff₃.2 hx1, fun a b hab => by rw [gm_val, h.nrm]; exact hx2 a b hab⟩
  exact this ⟨g, hg, rfl⟩
theorem exists_iwahori_gm_tmu_eq_mul (h : IsNormPreservingLocalIso c) (μ : Fin N → ℤ) : ∃ d ∈ AutomorphicRepresentationsGL.Iw w N, gm c (tμ N v μ) = tμ N w μ * d := by
  have e1 : gm c (tμ N v μ) = dg fun i => Units.map c.toRingHom.toMonoidHom (unif v ^ μ i) :=
    Units.ext (Matrix.ext fun a b => by simp [tμ, diagonalGL_val, diagonal_apply, apply_ite c])
  refine ⟨(tμ N w μ)⁻¹ * gm c (tμ N v μ), ?_, by group⟩
  have hk : (tμ N w μ)⁻¹ * gm c (tμ N v μ) ∈ IntegralGLSubgroup w (Fin N) := by
    rw [e1, tμ]
    refine (congrArg (· ∈ _) ((dgH.map_mul _ _).trans (congrArg (· * _) (dgH.map_inv _)))).mp (diagonal_mem_integralGL_iff.2 fun i => ?_)
    show ‖((unif w ^ μ i)⁻¹ * _ : (Fv L w)ˣ).val‖ = 1
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow]
    erw [h.nrm, norm_unif_zpow, h.q]
    exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ w) _).ne'
  refine Subgroup.subset_closure ⟨hk, fun a b hab => ?_⟩
  have e2 : ((tμ N w μ)⁻¹ * gm c (tμ N v μ)).val a b = 0 := by
    rw [e1, tμ]
    have e3 : (dg fun i => unif w ^ μ i)⁻¹ * (dg fun i => Units.map c.toRingHom.toMonoidHom (unif v ^ μ i)) =
        dg ((fun i => unif w ^ μ i)⁻¹ * fun i => Units.map c.toRingHom.toMonoidHom (unif v ^ μ i)) :=
      ((dgH.map_mul _ _).trans (congrArg (· * _) (dgH.map_inv _))).symm
    rw [e3, diagonalGL_val, diagonal_apply_ne _ hab.ne']
  rw [e2, norm_zero]; exact zero_lt_one
theorem out_mul {H : Type} [Group H] {J : Subgroup H} (x : H) : ∃ j ∈ J, ((x : H ⧸ J).out) = x * j :=
  ⟨x⁻¹ * (x : H ⧸ J).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm, by group⟩
theorem mk_mul {H : Type} [Group H] {J : Subgroup H} (x : H) {j : H} (hj : j ∈ J) : ((x * j : H) : H ⧸ J) = x :=
  QuotientGroup.eq.2 (by simpa [mul_assoc] using J.inv_mem hj)
theorem hecke_pull_iwahori_fixed (h : IsNormPreservingLocalIso c) (ρ : Rp (GLv (Fin N) w)) (μ : Fin N → ℤ) (y : ρ.Y) (hy : ∀ g ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π g y = y) :
    hk (pull c ρ) (AutomorphicRepresentationsGL.Iw v N) (tμ N v μ) y = hk ρ (AutomorphicRepresentationsGL.Iw w N) (tμ N w μ) y := by
  obtain ⟨d, hd, ed⟩ := exists_iwahori_gm_tmu_eq_mul h μ
  have gg : ∀ g : GLv (Fin N) v, gm c.symm (gm c g) = g := fun g => gm_gm (c := c.symm) g
  unfold hk
  refine finsum_mem_eq_of_bijOn (fun q => ((gm c q.out : GLv (Fin N) w) : GLv (Fin N) w ⧸ AutomorphicRepresentationsGL.Iw w N)) ⟨?_, ?_, ?_⟩ ?_
  · rintro q ⟨u, hu, rfl⟩
    obtain ⟨j, hj, ej⟩ := out_mul (J := AutomorphicRepresentationsGL.Iw v N) (u * tμ N v μ)
    refine ⟨gm c u, map_mem_iwahori h hu, ?_⟩
    have e2 : gm c (u * tμ N v μ * j) = (gm c u * tμ N w μ) * (d * gm c j) := by
      rw [map_mul, map_mul, ed]; group
    show ((gm c (((u * tμ N v μ : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N).out) : GLv (Fin N) w) : GLv (Fin N) w ⧸ AutomorphicRepresentationsGL.Iw w N) = _
    rw [ej, e2]
    exact mk_mul (J := AutomorphicRepresentationsGL.Iw w N) (gm c u * tμ N w μ) (mul_mem hd (map_mem_iwahori h hj))
  · intro q₁ _ q₂ _ e
    simp only at e
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    refine QuotientGroup.eq.2 ?_
    have := map_mem_iwahori h.symm (QuotientGroup.eq.1 e)
    rwa [← map_inv, ← map_mul, gg] at this
  · rintro r ⟨u, hu, rfl⟩
    refine ⟨((gm c.symm u * tμ N v μ : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N), ⟨_, map_mem_iwahori h.symm hu, rfl⟩, ?_⟩
    obtain ⟨j, hj, ej⟩ := out_mul (J := AutomorphicRepresentationsGL.Iw v N) (gm c.symm u * tμ N v μ)
    have e2 : gm c (gm c.symm u * tμ N v μ * j) = (u * tμ N w μ) * (d * gm c j) := by
      rw [map_mul, map_mul, ed, gm_gm]; group
    show ((gm c (((gm c.symm u * tμ N v μ : GLv (Fin N) v) : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N).out) : GLv (Fin N) w) : GLv (Fin N) w ⧸ AutomorphicRepresentationsGL.Iw w N) = _
    rw [ej, e2]
    exact mk_mul (J := AutomorphicRepresentationsGL.Iw w N) (u * tμ N w μ) (mul_mem hd (map_mem_iwahori h hj))
  · intro q _
    obtain ⟨j, hj, ej⟩ := out_mul (J := AutomorphicRepresentationsGL.Iw w N) (gm c q.out)
    show ρ.π (gm c q.out) y = ρ.π _ y
    rw [ej, map_mul, Module.End.mul_apply, hy j hj]
theorem hasIwahoriEigenvector_pull (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin N) w)} {α : Fin N → ℂ} (hα : HasIwahoriEigenvector ρ α) : HasIwahoriEigenvector (pull c ρ) α := by
  obtain ⟨h0, y, y0, hy, hev⟩ := hα
  have fixw : ∀ g ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π g y = y := fun g hg => hy ⟨g, hg⟩
  refine ⟨h0, y, y0, fun g => fixw _ (map_mem_iwahori h g.2), fun a ha => ?_⟩
  rw [hecke_pull_iwahori_fixed h ρ a y fixw, hev a ha, refinementEigenvalue, refinementEigenvalue, h.q]
end fld
end IwahoriEigenvectorPullback
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.UniformiserPowerNorm
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem placesOver_finite₃ : (ovP k p).Finite := by
  have h0 : (Ideal.span {((p : ℕ) : 𝓞 k)} : Ideal (𝓞 k)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  change w.asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]
  exact hw

theorem ex_x (w : Pl k) : ∃ x : 𝓞 k, x ∈ w.asIdeal ∧ x ∉ w.asIdeal ^ 2 ∧
    ∀ w' ∈ ovP k p, w' ≠ w → x ∉ w'.asIdeal := by
  obtain ⟨a, ha, ha'⟩ := Ideal.exists_mem_pow_notMem_pow_succ w.asIdeal w.ne_bot w.isPrime.ne_top 1
  rw [pow_one] at ha
  change a ∉ w.asIdeal ^ 2 at ha'
  set S : Finset (Pl k) := insert w (placesOver_finite₃ (k := k) (p := p)).toFinset
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun v : Pl k => v.asIdeal)
    (fun v => if v = w then 2 else 1) (fun v _ => v.prime)
    (fun v _ v' _ h e => h (HeightOneSpectrum.ext e)) (fun v => if v.1 = w then a else 1)
  have hw := hy w (Finset.mem_insert_self _ _)
  simp only [if_true] at hw
  refine ⟨y, ?_, ?_, fun w' hw' hne => ?_⟩
  · have := Ideal.pow_le_self two_ne_zero hw
    simpa using w.asIdeal.add_mem this ha
  · intro h
    exact ha' (by simpa using (w.asIdeal ^ 2).sub_mem h hw)
  · have h' := hy w' (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hw'))
    simp only [hne, if_false, pow_one] at h'
    intro hy'
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using w'.asIdeal.sub_mem hy' h'))

theorem val_one {w : Pl k} {x : 𝓞 k} (h1 : x ∈ w.asIdeal) (h2 : x ∉ w.asIdeal ^ 2) :
    Valued.v (algebraMap k (Fv k w) (x : k)) = WithZero.exp (-1 : ℤ) := by
  have hx : x ≠ 0 := fun h => h2 (by rw [h]; exact zero_mem _)
  have e : Valued.v (algebraMap k (Fv k w) (x : k)) = w.intValuation x := by
    rw [show algebraMap k (Fv k w) (x : k) = ((x : k) : w.adicCompletion k) from rfl,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← HeightOneSpectrum.valuation_of_algebraMap (K := k)]
  rw [e]
  have a1 := (w.intValuation_le_pow_iff_mem x 1).2 (by rwa [pow_one])
  have a2 := mt (w.intValuation_le_pow_iff_mem x 2).1 h2
  rw [HeightOneSpectrum.intValuation_if_neg _ hx] at a1 a2 ⊢
  set c := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {x} : Ideal (𝓞 k))).factors
  rw [WithZero.exp_le_exp] at a1 a2
  have : c = 1 := by push_cast at a1 a2; omega
  rw [this]; rfl

theorem norm_over {w : Pl k} {x : 𝓞 k} (h1 : x ∈ w.asIdeal) (h2 : x ∉ w.asIdeal ^ 2) {τ : k →+* ℂ}
    (h : OvT ι τ w) : ‖ι.symm (τ x)‖ = ‖uniformiserImage ι τ w‖ := by
  obtain ⟨e, he, c3⟩ := NonPolarizableAndCovers.UniformiserEmbeddings.ex_data ι h
  rw [NonPolarizableAndCovers.UniformiserEmbeddings.uniformiserImage_eq_of_extends he, ← he.2 x]
  have key : ∀ X : Fv k w, ‖X‖ = ‖((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w)‖ →
      ‖e X‖ = ‖e ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w)‖ := by
    intro X hn
    have hX : X ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hn
      exact norm_ne_zero_iff.2 (Units.ne_zero (SymplecticTransfer.unif w)) hn.symm
    obtain ⟨u, hud⟩ : ∃ u : (Fv k w)ˣ, u = Units.mk0 X hX * (SymplecticTransfer.unif w)⁻¹ := ⟨_, rfl⟩
    have hu : ‖u.val‖ = 1 := by
      rw [hud, Units.val_mul, Units.val_mk0, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hn,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (Units.ne_zero _))]
    have eX : X = ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w) * u.val := by
      rw [hud, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, mul_comm X, ← mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    rw [eX, map_mul, norm_mul, NonPolarizableAndCovers.UniformiserEmbeddings.e_unit e c3 u hu, mul_one]
  exact key _ (by rw [SymplecticTransfer.norm_of_val w (val_one h1 h2), SymplecticTransfer.norm_unif, zpow_neg_one])

theorem norm_off {w : Pl k} {x : 𝓞 k} (h3 : ∀ w' ∈ ovP k p, w' ≠ w → x ∉ w'.asIdeal) {τ : k →+* ℂ}
    (h : ¬ OvT ι τ w) : ‖ι.symm (τ x)‖ = 1 := by
  have hw' : DefiniteUnitaryGroup.placeOfEmbedding₄ (ι.symm.toRingHom.comp τ) ∈ ovP k p := DefiniteUnitaryGroup.prime_mem_embeddingIdeal _
  have hne : DefiniteUnitaryGroup.placeOfEmbedding₄ (ι.symm.toRingHom.comp τ) ≠ w := fun e => h fun y => by
    rw [← e]
    exact DefiniteUnitaryGroup.mem_embeddingIdeal_iff (τ := ι.symm.toRingHom.comp τ)
  have := h3 _ hw' hne
  have h4 : ¬ ‖ι.symm (τ x)‖ < 1 := fun hl => this ((DefiniteUnitaryGroup.mem_embeddingIdeal_iff (τ := ι.symm.toRingHom.comp τ)).2 hl)
  exact le_antisymm (DefiniteUnitaryGroup.int_norm (ι.symm.toRingHom.comp τ) x) (not_lt.1 h4)

theorem prod_emb (x : 𝓞 k) : ‖algebraMap ℚ (Ql p) (Algebra.norm ℚ (x : k))‖ = ∏ τ : k →+* ℂ, ‖ι.symm (τ x)‖ := by
  rw [Algebra.norm_eq_prod_embeddings ℚ (Ql p) (x : k), norm_prod]
  let e : (k →ₐ[ℚ] Ql p) ≃ (k →+* ℂ) :=
    { toFun := fun σ => ι.toRingHom.comp σ.toRingHom
      invFun := fun τ => (ι.symm.toRingHom.comp τ).toRatAlgHom
      left_inv := fun σ => by ext y; simp
      right_inv := fun τ => by ext y; simp }
  exact Fintype.prod_equiv e _ _ fun σ => by simp [e]

theorem absNorm_w (w : Pl k) : Ideal.absNorm w.asIdeal = UnitarySimilitudeShimura.qw w := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem norm_split {w : Pl k} {x : 𝓞 k} (h1 : x ∈ w.asIdeal) (h2 : x ∉ w.asIdeal ^ 2)
    (h3 : ∀ w' ∈ ovP k p, w' ≠ w → x ∉ w'.asIdeal) :
    ∃ m : ℕ, (Algebra.norm ℤ x).natAbs = UnitarySimilitudeShimura.qw w * m ∧ ¬ p ∣ m := by
  obtain ⟨J, hJ⟩ : w.asIdeal ∣ Ideal.span {x} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h1)
  refine ⟨Ideal.absNorm J, by rw [← Ideal.absNorm_span_singleton, hJ, map_mul, absNorm_w], fun hd => ?_⟩
  have hx0 : x ≠ 0 := fun h => h2 (by rw [h]; exact zero_mem _)
  have hJ0 : Ideal.absNorm J ≠ 0 := fun h => by
    have := congrArg Ideal.absNorm hJ
    rw [map_mul, h, mul_zero, Ideal.absNorm_span_singleton, Int.natAbs_eq_zero,
      Algebra.norm_eq_zero_iff] at this
    exact hx0 this
  have : Finite (𝓞 k ⧸ J) := Nat.finite_of_card_ne_zero (by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hJ0)
  letI := Fintype.ofFinite (𝓞 k ⧸ J)
  have hd' : p ∣ Fintype.card (𝓞 k ⧸ J) := by
    rwa [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card p hd'
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha0 : a0 ∉ J := fun h => by
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 h, addOrderOf_zero] at ha
    exact (Fact.out : p.Prime).one_lt.ne ha
  have hpa : (p : 𝓞 k) * a0 ∈ J := by
    have := addOrderOf_nsmul_eq_zero (Ideal.Quotient.mk J a0)
    rw [ha, ← map_nsmul, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hQ : J ⊔ Ideal.span {(p : 𝓞 k)} ≠ ⊤ := fun htop => by
    obtain ⟨j, hj, r, hr, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    apply ha0
    have : a0 = j * a0 + s * ((p : 𝓞 k) * a0) := by
      rw [← mul_assoc, ← add_mul, e, one_mul]
    rw [this]
    exact J.add_mem (J.mul_mem_right _ hj) (J.mul_mem_left _ hpa)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hQ
  have hpM : (p : 𝓞 k) ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hJM : J ≤ M := le_trans le_sup_left hle
  have hMb : M ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hpM
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hpM)
  let wM : Pl k := ⟨M, hM.isPrime, hMb⟩
  by_cases e : wM = w
  · apply h2
    have : Ideal.span {x} ≤ w.asIdeal ^ 2 := by
      rw [hJ, pow_two]
      exact Ideal.mul_mono_right (by rw [← e]; exact hJM)
    exact this (Ideal.mem_span_singleton_self _)
  · apply h3 wM hpM e
    have : Ideal.span {x} ≤ M := by rw [hJ]; exact le_trans Ideal.mul_le_right hJM
    exact this (Ideal.mem_span_singleton_self _)

theorem norm_nat_cop {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := by
  have a := Padic.norm_int_le_one (p := p) (m : ℤ)
  have b := mt (Padic.norm_intCast_lt_one_iff (p := p) (k := (m : ℤ))).1 (by exact_mod_cast h)
  push_cast at a b
  exact le_antisymm a (not_lt.1 b)

theorem norm_N {w : Pl k} {f : ℕ} (hq : UnitarySimilitudeShimura.qw w = p ^ f) {x : 𝓞 k} (h1 : x ∈ w.asIdeal) (h2 : x ∉ w.asIdeal ^ 2)
    (h3 : ∀ w' ∈ ovP k p, w' ≠ w → x ∉ w'.asIdeal) :
    ‖algebraMap ℚ (Ql p) (Algebra.norm ℚ (x : k))‖ = ‖((p : ℕ) : Ql p)‖ ^ f := by
  obtain ⟨m, hm, hpm⟩ := norm_split h1 h2 h3
  rw [← Algebra.coe_norm_int, map_intCast,
    show ((Algebra.norm ℤ x : ℤ) : Ql p) = algebraMap ℚ_[p] (Ql p) ((Algebra.norm ℤ x : ℤ) : ℚ_[p]) by simp,
    PadicAlgCl.norm_extends, ← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends]
  have e : ‖((Algebra.norm ℤ x : ℤ) : ℚ_[p])‖ = ‖(((Algebra.norm ℤ x).natAbs : ℕ) : ℚ_[p])‖ := by
    rw [show (((Algebra.norm ℤ x).natAbs : ℕ) : ℚ_[p]) = (((Algebra.norm ℤ x).natAbs : ℤ) : ℚ_[p]) from
      (Int.cast_natCast _).symm,
      Int.natCast_natAbs]
    rcases abs_choice (Algebra.norm ℤ x) with h | h
    · rw [h]
    · rw [h, Int.cast_neg, norm_neg]
  rw [e, hm, hq, Nat.cast_mul, norm_mul, norm_nat_cop hpm, mul_one, Nat.cast_pow, norm_pow]

theorem unif_pow {w : Pl k} {f : ℕ} (hq : UnitarySimilitudeShimura.qw w = p ^ f) {τ₀ : k →+* ℂ} (h₀ : OvT ι τ₀ w) :
    ‖uniformiserImage ι τ₀ w‖ ^ (Finset.univ.filter fun τ => OvT ι τ w).card = ‖((p : ℕ) : Ql p)‖ ^ f := by
  obtain ⟨x, h1, h2, h3⟩ := ex_x (p := p) w
  rw [← norm_N hq h1 h2 h3, prod_emb ι x, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ => OvT ι τ w)]
  rw [Finset.prod_congr rfl fun τ hτ => norm_off ι h3 (Finset.mem_filter.1 hτ).2, Finset.prod_const_one, mul_one,
    Finset.prod_congr rfl fun τ hτ => (norm_over ι h1 h2 (Finset.mem_filter.1 hτ).2).trans
      ((NonPolarizableAndCovers.UniformiserEmbeddings.norm_uniformiserImage_lt_one_and_eq ι h₀).2.2 τ (Finset.mem_filter.1 hτ).2), Finset.prod_const]

end NonPolarizableAndCovers.UniformiserPowerNorm
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FiniteFieldPolynomialRoots
variable {p : ℕ} [Fact p.Prime]

theorem sum_le {ι : Type} (s : Finset ι) (g : ι → Ql p) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖g i‖ ≤ C) :
    ‖∑ i ∈ s, g i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem norm_root {q : ℕ} (hq : 1 < q) {z : Ql p} (hz : z ^ q = z) : ‖z‖ ≤ 1 := by
  by_contra h
  replace h := lt_of_not_ge h
  have := pow_lt_pow_right₀ h hq
  rw [pow_one, ← norm_pow, hz] at this
  exact lt_irrefl _ this

theorem pow_sub_le {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (i : ℕ) : ‖a ^ i - b ^ i‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) (sum_le _ _ zero_le_one fun j _ => ?_)
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hb)

theorem root_far {q : ℕ} (hq : 1 < q) (hq' : ‖(q : Ql p)‖ < 1) {a b : Ql p} (ha : a ^ q = a) (hb : b ^ q = b)
    (hab : a ≠ b) : ¬ ‖a - b‖ < 1 := by
  intro hlt
  have na := norm_root hq ha
  have nb := norm_root hq hb
  set S := ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) with hS
  have e1 : S * (a - b) = a - b := by rw [hS, geom_sum₂_mul, ha, hb]
  have e2 : S = 1 := by
    have : (S - 1) * (a - b) = 0 := by rw [sub_mul, e1, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hab
  have e3 : S = (q : Ql p) * b ^ (q - 1) + ∑ i ∈ Finset.range q, (a ^ i - b ^ i) * b ^ (q - 1 - i) := by
    have h : ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) =
        ∑ i ∈ Finset.range q, ((a ^ i - b ^ i) * b ^ (q - 1 - i) + b ^ (q - 1)) :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        rw [sub_mul, ← pow_add, show i + (q - 1 - i) = q - 1 by omega]; ring
    rw [hS, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have b1 : ‖(q : Ql p) * b ^ (q - 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nb)) hq'
  have b2 : ‖∑ i ∈ Finset.range q, (a ^ i - b ^ i) * b ^ (q - 1 - i)‖ ≤ ‖a - b‖ := by
    refine sum_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nb) |>.trans (pow_sub_le na nb i)
  have : ‖S‖ < 1 := by
    rw [e3]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt b1 (lt_of_le_of_lt b2 hlt))
  rw [e2, norm_one] at this
  exact lt_irrefl _ this

abbrev XPowSubX (p q : ℕ) [Fact p.Prime] : (Ql p)[X] := X ^ q - X
theorem natDegree_Fq {q : ℕ} (hq : 1 < q) : (XPowSubX p q).natDegree = q := by
  unfold XPowSubX; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
theorem monic_Fq {q : ℕ} (hq : 1 < q) : (XPowSubX p q).Monic := by
  unfold XPowSubX; exact monic_X_pow_sub (by simp; omega)
theorem Fq_ne_zero {q : ℕ} (hq : 1 < q) : XPowSubX p q ≠ 0 := (monic_Fq hq).ne_zero
def RootsXPowSubX (p q : ℕ) [Fact p.Prime] : Finset (Ql p) := (XPowSubX p q).roots.toFinset
theorem mem_roots_iff_pow_eq_self {q : ℕ} (hq : 1 < q) {z : Ql p} : z ∈ RootsXPowSubX p q ↔ z ^ q = z := by
  rw [RootsXPowSubX, Multiset.mem_toFinset, mem_roots (Fq_ne_zero hq)]
  simp [XPowSubX, sub_eq_zero]
theorem nodup_roots_XPowSubX {q : ℕ} (hq : 1 < q) (hq' : ‖(q : Ql p)‖ < 1) : (XPowSubX p q).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  rw [count_roots]
  by_contra h
  replace h := lt_of_not_ge h
  have := ((one_lt_rootMultiplicity_iff_isRoot (Fq_ne_zero hq)).1 h).2
  have hr := ((one_lt_rootMultiplicity_iff_isRoot (Fq_ne_zero hq)).1 h).1
  have hr' : r ^ q = r := by simpa [XPowSubX, sub_eq_zero] using hr
  have nr := norm_root hq hr'
  simp only [XPowSubX, derivative_sub, derivative_X_pow, derivative_X, IsRoot, eval_sub, eval_mul,
    eval_pow, eval_X, eval_one, sub_eq_zero] at this
  have : ‖((q : ℕ) : Ql p) * r ^ (q - 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nr)) hq'
  simp_all
theorem card_roots_XPowSubX {q : ℕ} (hq : 1 < q) (hq' : ‖(q : Ql p)‖ < 1) : (RootsXPowSubX p q).card = q := by
  rw [RootsXPowSubX, Multiset.toFinset_card_of_nodup (nodup_roots_XPowSubX hq hq'), IsAlgClosed.card_roots_eq_natDegree, natDegree_Fq hq]
theorem pow_sub_self_eq_prod_roots {q : ℕ} (hq : 1 < q) (hq' : ‖(q : Ql p)‖ < 1) (a : Ql p) : a ^ q - a = ∏ r ∈ RootsXPowSubX p q, (a - r) := by
  have e := (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_Fq (p := p) hq)
    (by rw [IsAlgClosed.card_roots_eq_natDegree])).symm
  have := congrArg (eval a) e
  rw [eval_multiset_prod, Multiset.map_map] at this
  rw [RootsXPowSubX, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots_XPowSubX hq hq').dedup]
  simpa [XPowSubX] using this
theorem near_root {q : ℕ} (hq : 1 < q) (hq' : ‖(q : Ql p)‖ < 1) {a : Ql p} (h : ‖a ^ q - a‖ < 1) :
    ∃ r ∈ RootsXPowSubX p q, ‖a - r‖ < 1 := by
  by_contra hn
  push_neg at hn
  rw [pow_sub_self_eq_prod_roots hq hq', norm_prod] at h
  have := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hn
  rw [Finset.prod_const_one] at this
  exact absurd this (not_le.2 h)

section dec
variable {k : Fld} [NumberField k] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
  {j : Qb →+* Ql p} (hj : PadicHodge.Ind j v.P)
include hj
theorem mem_w (x : 𝓞 k) : x ∈ w.asIdeal ↔ ‖j (algebraMap k Qb (x : k))‖ < 1 := by
  rw [v.ov, Ideal.mem_comap, hj]
  rfl
theorem fix_k {g : Γ p} (hg : g ∈ localGaloisComap j k v.P) (y : k) : g (j (algebraMap k Qb y)) = j (algebraMap k Qb y) := by
  rw [← res_spec]
  congr 1
  exact (mem_fixingSubgroup_iff _).1 (NonPolarizableAndCovers.GenericFibreOfIntegralRep.mem_gal hg) _ y.2
theorem fix_root {f : ℕ} (hf : 0 < f) (hq : UnitarySimilitudeShimura.qw w = p ^ f) {g : Γ p} (hg : g ∈ localGaloisComap j k v.P) {ζ : Ql p}
    (hζ : ζ ^ (p ^ f) = ζ) : g ζ = ζ := by
  set q := p ^ f with hqd
  have q1 : 1 < q := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  have q2 : ‖(q : Ql p)‖ < 1 := by
    rw [hqd, Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ hf.ne'
  have := w.isMaximal
  letI : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  have cq : Nat.card (𝓞 k ⧸ w.asIdeal) = q := hq
  have : Finite (𝓞 k ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [cq]; omega)
  letI := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  have ex : ∃ x : 𝓞 k, ‖j (algebraMap k Qb (x : k)) - ζ‖ < 1 := by
    by_contra hn
    push_neg at hn
    have near : ∀ c : 𝓞 k ⧸ w.asIdeal, ∃ r ∈ (RootsXPowSubX p q).erase ζ,
        ‖j (algebraMap k Qb ((Ideal.Quotient.mk_surjective c).choose : k)) - r‖ < 1 := fun c => by
      set x := (Ideal.Quotient.mk_surjective c).choose
      have h1 : x ^ q - x ∈ w.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
        rw [show q = Fintype.card (𝓞 k ⧸ w.asIdeal) by rw [← Nat.card_eq_fintype_card, cq], FiniteField.pow_card,
          sub_self]
      have h2 := (mem_w v hj _).1 h1
      push_cast at h2
      simp only [map_sub, map_pow] at h2
      obtain ⟨r, hr, hr'⟩ := near_root q1 q2 h2
      refine ⟨r, Finset.mem_erase.2 ⟨fun e => ?_, hr⟩, hr'⟩
      subst e
      exact absurd hr' (not_lt.2 (hn x))
    choose ψ hψ using near
    have inj : Function.Injective fun c => (⟨ψ c, (hψ c).1⟩ : (RootsXPowSubX p q).erase ζ) := by
      intro c c' e
      have e : ψ c = ψ c' := congrArg Subtype.val e
      have h3 := (hψ c).2
      have h4 := (hψ c').2
      rw [e] at h3
      have h5 : ‖j (algebraMap k Qb ((Ideal.Quotient.mk_surjective c).choose : k)) -
          j (algebraMap k Qb ((Ideal.Quotient.mk_surjective c').choose : k))‖ < 1 := by
        rw [← sub_add_sub_cancel _ (ψ c') _]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 (by rwa [norm_sub_rev]))
      rw [← (Ideal.Quotient.mk_surjective c).choose_spec, ← (Ideal.Quotient.mk_surjective c').choose_spec]
      refine Ideal.Quotient.eq.2 ((mem_w v hj _).2 ?_)
      push_cast
      simpa only [map_sub] using h5
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe, Finset.card_erase_of_mem ((mem_roots_iff_pow_eq_self q1).2 hζ), card_roots_XPowSubX q1 q2,
      ← Nat.card_eq_fintype_card, cq] at this
    omega
  obtain ⟨x, hx⟩ := ex
  by_contra hne
  refine root_far q1 q2 (by rw [← map_pow, hζ]) hζ hne ?_
  rw [← sub_add_sub_cancel _ (g (j (algebraMap k Qb (x : k)))) _]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [← map_sub, norm_gal, norm_sub_rev]; exact hx
  · rw [fix_k v hj hg]; exact hx
theorem exD {f : ℕ} (hq : UnitarySimilitudeShimura.qw w = p ^ f) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides (localGaloisComap j k v.P) f) : SemistableCompatibility.ExD (localGaloisComap j k v.P) f :=
  ⟨hR, fun g hg ζ hζ => fix_root v hj hR.1 hq hg hζ⟩
end dec

end NonPolarizableAndCovers.FiniteFieldPolynomialRoots
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.SemilinearDiagonalAction
open PadicHodge PadicHodge.G NonPolarizableAndCovers.TateSeparationTensor
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem twistedEmbedding_one : PadicHodge.W.cI (1 : Γ p) = (cA (p := p)).toRingHom := by
  ext a; simp [PadicHodge.W.cI]

def mulLeftMulTranspose (A : Matrix (Fin n) (Fin n) ℂ_[p]) (B : Matrix (Fin m) (Fin m) ℂ_[p]) :
    Matrix (Fin n) (Fin m) ℂ_[p] →ₗ[ℂ_[p]] Matrix (Fin n) (Fin m) ℂ_[p] where
  toFun Z := A * Z * Bᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem zL_eq_mul_mul_transpose (A : Matrix (Fin n) (Fin n) ℂ_[p]) (B : Matrix (Fin m) (Fin m) ℂ_[p]) (Z) : mulLeftMulTranspose A B Z = A * Z * Bᵀ := rfl

def EigenCoordinateSubspace (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) (A : GL (Fin n) ℂ_[p]) (B : GL (Fin m) ℂ_[p]) :
    Submodule ℂ_[p] (Matrix (Fin n) (Fin m) ℂ_[p]) := (SpanOverCp T).comap (mulLeftMulTranspose A.val B.val)

def fZ (a : Fin n → ℤ) (b : Fin m → ℤ) (g : Γ p) (Z : Matrix (Fin n) (Fin m) ℂ_[p]) : Matrix (Fin n) (Fin m) ℂ_[p] :=
  of fun i k => eC g ^ (-(a i + b k)) * σC g (Z i k)

theorem hb_inv {ρ : Γ p → GL (Fin n) (Qp p)} {a : Fin n → ℤ} {g : Γ p} {A : GL (Fin n) ℂ_[p]}
    (h : (ρ g).val.map (PadicHodge.W.cI 1) * A.val.map (σC g) * diagonal (fun l => eC g ^ a l) = A.val) :
    (ρ g).val.map (cA (p := p)) * A.val.map (σC g) = A.val * diagonal (fun l => eC g ^ (-a l)) := by
  have : (fun l => eC g ^ a l * eC g ^ (-a l)) = fun _ => (1 : ℂ_[p]) := funext fun l => by
    rw [← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), add_neg_cancel, zpow_zero]
  have hD : diagonal (fun l => eC g ^ a l) * diagonal (fun l => eC g ^ (-a l)) = 1 := by
    rw [diagonal_mul_diagonal, this, diagonal_one]
  rw [twistedEmbedding_one] at h
  calc (ρ g).val.map (cA (p := p)) * A.val.map (σC g)
      = (ρ g).val.map (cA (p := p)).toRingHom * A.val.map (σC g) * diagonal (fun l => eC g ^ a l) *
        diagonal (fun l => eC g ^ (-a l)) := by rw [Matrix.mul_assoc _ (diagonal _) (diagonal _), hD, Matrix.mul_one]; rfl
    _ = _ := by rw [h]

theorem semi {L : DworkFamily.St.Fld} [FiniteDimensional ℚ L] {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p}
    (hj : LocalLiftingRing.Induces j P) {ρ : DworkFamily.St.Rep p n} {σ : DworkFamily.St.Rep p m} (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p)))
    (hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (σ g).valᵀ ∈ T) {a : Fin n → ℤ} {b : Fin m → ℤ}
    {Ua Ub : Subgroup (Γ p)} (hUa : IsOpen (Ua : Set (Γ p))) (hUb : IsOpen (Ub : Set (Γ p)))
    (A : GL (Fin n) ℂ_[p]) (B : GL (Fin m) ℂ_[p])
    (hA : ∀ g ∈ Ua, (DworkFamily.St.pullbackToLocalGalois j ρ g).val.map (PadicHodge.W.cI 1) * A.val.map (σC g) * diagonal (fun l => eC g ^ a l) = A.val)
    (hB : ∀ g ∈ Ub, (DworkFamily.St.pullbackToLocalGalois j σ g).val.map (PadicHodge.W.cI 1) * B.val.map (σC g) * diagonal (fun l => eC g ^ b l) = B.val) :
    ∃ (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ∀ Z ∈ EigenCoordinateSubspace T A B, (A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val) * Z *
        (B⁻¹.val * (σ g).val.map (cA (p := p)) * B.val)ᵀ ∈ EigenCoordinateSubspace T A B) ∧
      ∀ g ∈ U, ∀ Z ∈ EigenCoordinateSubspace T A B, fZ a b g Z ∈ EigenCoordinateSubspace T A B := by
  obtain ⟨UT, hUT, hfix⟩ := semilinear_action_mem_TC T
  refine ⟨Ua ⊓ Ub ⊓ UT ⊓ PadicHodge.localGaloisComap j L P,
    ((hUa.inter hUb).inter hUT).inter (NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj), fun g hg Z hZ => ?_, fun g hg Z hZ => ?_⟩
  · have hA1 : A.val * A⁻¹.val = 1 := Units.mul_inv A
    have hB1 : (B⁻¹.val)ᵀ * B.valᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    have key := linear_action_mem_TC T (ρ g).val (σ g).val (hT g hg) _ hZ
    rw [zL_eq_mul_mul_transpose] at key
    rw [EigenCoordinateSubspace, Submodule.mem_comap, zL_eq_mul_mul_transpose]
    simp only [Matrix.mul_assoc] at key
    convert key using 1
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.val A⁻¹.val, hA1, Matrix.one_mul, hB1, Matrix.mul_one]
  · obtain ⟨⟨⟨hga, hgb⟩, hgT⟩, hgL⟩ := hg
    have hres : DworkFamily.St.res j g ∈ DworkFamily.St.Gal L := NonPolarizableAndCovers.GenericFibreOfIntegralRep.mem_gal hgL
    have e1 := hb_inv (hA g hga)
    have e2 := hb_inv (hB g hgb)
    have hR : ∀ Y ∈ T, (ρ (DworkFamily.St.res j g)).val.map (cA (p := p)) * cM Y * ((σ (DworkFamily.St.res j g)).val.map (cA (p := p)))ᵀ
        ∈ SpanOverCp T := fun Y hY => linear_action_mem_TC T _ _ (hT _ hres) _ (Submodule.subset_span ⟨Y, hY, rfl⟩)
    have key := hfix g hgT _ _ hR _ hZ
    rw [zL_eq_mul_mul_transpose] at key
    rw [EigenCoordinateSubspace, Submodule.mem_comap, zL_eq_mul_mul_transpose]
    have e3 : fZ a b g Z = diagonal (fun l => eC g ^ (-a l)) * Z.map (σC g) * diagonal (fun l => eC g ^ (-b l)) := by
      ext i k
      simp only [fZ, of_apply, diagonal_mul, mul_diagonal, Matrix.map_apply, neg_add, zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g)]
      ring
    convert key using 1
    rw [e3, Matrix.map_mul, Matrix.map_mul, transpose_map]
    change _ = (DworkFamily.St.pullbackToLocalGalois j ρ g).val.map (cA (p := p)) * _ * ((DworkFamily.St.pullbackToLocalGalois j σ g).val.map (cA (p := p)))ᵀ
    calc A.val * (diagonal (fun l => eC g ^ (-a l)) * Z.map (σC g) * diagonal (fun l => eC g ^ (-b l))) * B.valᵀ
        = (A.val * diagonal (fun l => eC g ^ (-a l))) * Z.map (σC g) * (B.val * diagonal (fun l => eC g ^ (-b l)))ᵀ := by
          rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← e1, ← e2, transpose_mul]; simp only [Matrix.mul_assoc]

end NonPolarizableAndCovers.SemilinearDiagonalAction
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.MatrixEntryThetaRows
open PadicHodge PadicHodge.G NonPolarizableAndCovers.TateSeparationTensor NonPolarizableAndCovers.SemilinearDiagonalAction NonPolarizableAndCovers.StablePartDecomposition
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

def rectEntryLinearMap {C : Type*} [Field C] (q : Fin n × Fin m) : Matrix (Fin n) (Fin m) C →ₗ[C] C where
  toFun M := M q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rectEntryLinearMap_single {C : Type*} [Field C] (v q : Fin n × Fin m) :
    rectEntryLinearMap v (single q.1 q.2 (1 : C)) = if v = q then 1 else 0 := by
  change single q.1 q.2 (1 : C) v.1 v.2 = _
  by_cases h : v = q
  · subst h; simp
  · rw [if_neg h, single_apply_of_ne]
    rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)

theorem diag_mul_single {C : Type*} [Field C] (a : Fin n → C) (i : Fin n) (k : Fin m) :
    diagonal a * single i k (1 : C) = a i • single i k 1 := by
  ext x y
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = x
  · subst h; rfl
  · rw [single_apply_of_row_ne h, mul_zero, mul_zero]

theorem single_mul_diag {C : Type*} [Field C] (b : Fin m → C) (i : Fin n) (k : Fin m) :
    single i k (1 : C) * diagonal b = b k • single i k 1 := by
  ext x y
  rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : k = y
  · subst h; rw [mul_comm]
  · rw [single_apply_of_col_ne _ _ h, zero_mul, mul_zero]

theorem cM_inj {Y : Matrix (Fin n) (Fin m) (Qp p)} (h : cM Y = 0) : Y = 0 := by
  ext i k
  exact (map_eq_zero_iff _ (cA (p := p)).toRingHom.injective).1 (congrFun (congrFun h i) k)

theorem mulLeftMulTranspose_inv (A : GL (Fin n) ℂ_[p]) (B : GL (Fin m) ℂ_[p]) (X : Matrix (Fin n) (Fin m) ℂ_[p]) :
    mulLeftMulTranspose A.val B.val (A⁻¹.val * X * (B⁻¹.val)ᵀ) = X := by
  rw [zL_eq_mul_mul_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.val, Units.mul_inv, Matrix.one_mul, ← transpose_mul, Units.mul_inv, transpose_one,
    Matrix.mul_one]

theorem T_of_S {T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))} {A : GL (Fin n) ℂ_[p]} {B : GL (Fin m) ℂ_[p]}
    (h : EigenCoordinateSubspace T A B = ⊥ ∨ EigenCoordinateSubspace T A B = ⊤) : T = ⊥ ∨ T = ⊤ := by
  rcases h with h | h
  · refine Or.inl (eq_bot_iff.2 fun Y hY => (Submodule.mem_bot _).2 (cM_inj ?_))
    have h1 : A⁻¹.val * cM Y * (B⁻¹.val)ᵀ ∈ EigenCoordinateSubspace T A B := by
      rw [EigenCoordinateSubspace, Submodule.mem_comap, mulLeftMulTranspose_inv]; exact Submodule.subset_span ⟨Y, hY, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    rw [← mulLeftMulTranspose_inv A B (cM Y), h1, map_zero]
  · refine Or.inr (eq_top_iff.2 fun Y _ => mem_of_mem_span_baseChange T Y ?_)
    have h1 : A⁻¹.val * cM Y * (B⁻¹.val)ᵀ ∈ EigenCoordinateSubspace T A B := h ▸ Submodule.mem_top
    rw [EigenCoordinateSubspace, Submodule.mem_comap, mulLeftMulTranspose_inv] at h1
    exact h1

theorem theta_row {C : Type*} [Field C] {S : Submodule C (Matrix (Fin n) (Fin m) C)}
    (hparts : ∀ Z ∈ S, ∀ q : Fin n × Fin m, rectEntryLinearMap q Z • single q.1 q.2 (1 : C) ∈ S) (a : Fin n → C) :
    ∀ Z ∈ S, diagonal a * Z ∈ S := by
  let Fl : Matrix (Fin n) (Fin m) C →ₗ[C] Matrix (Fin n) (Fin m) C :=
    { toFun := fun Z => diagonal a * Z
      map_add' := Matrix.mul_add _
      map_smul' := fun c Z => Matrix.mul_smul _ c Z }
  exact stable_of_parts rectEntryLinearMap (fun q => single q.1 q.2 (1 : C)) ⊤ S le_top (fun _ => trivial)
    rectEntryLinearMap_single (fun y _ hy => by ext i k; exact hy (i, k)) hparts Fl (fun q => a q.1) (fun q => diag_mul_single _ _ _)

theorem theta_col {C : Type*} [Field C] {S : Submodule C (Matrix (Fin n) (Fin m) C)}
    (hparts : ∀ Z ∈ S, ∀ q : Fin n × Fin m, rectEntryLinearMap q Z • single q.1 q.2 (1 : C) ∈ S) (b : Fin m → C) :
    ∀ Z ∈ S, Z * diagonal b ∈ S := by
  let Fr : Matrix (Fin n) (Fin m) C →ₗ[C] Matrix (Fin n) (Fin m) C :=
    { toFun := fun Z => Z * diagonal b
      map_add' := fun X Y => Matrix.add_mul _ _ _
      map_smul' := fun c Z => Matrix.smul_mul c Z _ }
  exact stable_of_parts rectEntryLinearMap (fun q => single q.1 q.2 (1 : C)) ⊤ S le_top (fun _ => trivial)
    rectEntryLinearMap_single (fun y _ hy => by ext i k; exact hy (i, k)) hparts Fr (fun q => b q.2) (fun q => single_mul_diag _ _ _)

end NonPolarizableAndCovers.MatrixEntryThetaRows
end
end
