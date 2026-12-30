import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
section
open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace WeightedShifting.ConjugateDual
open WeightedShifting.ComplexConjugationCM
variable {l m : ℕ} [Fact l.Prime]

def inverseTransposeGL₄ {A : Type} [CommRing A] (X : GL (Fin m) A) : GL (Fin m) A :=
  ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem inverseTranspose_val₂ {A : Type} [CommRing A] (X : GL (Fin m) A) : (inverseTransposeGL₄ X).val = (X⁻¹).valᵀ := rfl

theorem inverseTranspose_mul₂ {A : Type} [CommRing A] (X Y : GL (Fin m) A) : inverseTransposeGL₄ (X * Y) = inverseTransposeGL₄ X * inverseTransposeGL₄ Y :=
  _root_.Units.ext (by simp [inverseTranspose_val₂, mul_inv_rev, Matrix.transpose_mul])

theorem inverseTranspose_one₂ {A : Type} [CommRing A] : inverseTransposeGL₄ (1 : GL (Fin m) A) = 1 :=
  _root_.Units.ext (by simp [inverseTranspose_val₂])

theorem cyclotomicCharacter_mem_padicIntegers (g : G) : eps l g ∈ Ol l := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp [_root_.TotallyRealModularity.NebentypusCharacter.norm_eps]

def epsUnit (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ :=
  ⟨⟨eps l g, cyclotomicCharacter_mem_padicIntegers g⟩, ⟨eps l g⁻¹, cyclotomicCharacter_mem_padicIntegers g⁻¹⟩,
    _root_.Subtype.ext (by simp [← GaloisComparison.eps_mul, _root_.GaloisComparison.eps_one]),
    _root_.Subtype.ext (by simp [← GaloisComparison.eps_mul, _root_.GaloisComparison.eps_one])⟩

theorem coe_epsUnit (g : G) : ((epsUnit l g : Ol l) : Ql l) = eps l g := rfl

theorem epsUnit_mul (g h : G) : epsUnit l (g * h) = epsUnit l g * epsUnit l h :=
  _root_.Units.ext (_root_.Subtype.ext (by simp [coe_epsUnit, GaloisComparison.eps_mul]))

def R2dual (l : ℕ) [Fact l.Prime] (c : G) (R' : _root_.AutomorphyLiftingStatement.Rep m (Ol l)) : _root_.AutomorphyLiftingStatement.Rep m (Ol l) :=
  fun g => (epsUnit l g⁻¹ ^ (m - 1)) • inverseTransposeGL₄ (R' (c * g * c))

theorem R2_val (c : G) (R' : _root_.AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) :
    (R2dual l c R' g).val = ((epsUnit l g⁻¹ ^ (m - 1) : (Ol l)ˣ) : Ol l) • (inverseTransposeGL₄ (R' (c * g * c))).val := rfl

theorem hom_one {A : Type} [CommRing A] {H : Subgroup G} {r : _root_.AutomorphyLiftingStatement.Rep m A} (hom : IsHom H r) : r 1 = 1 := by
  have := hom 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact mul_eq_left.1 this.symm

theorem hom_inv {A : Type} [CommRing A] {H : Subgroup G} {r : _root_.AutomorphyLiftingStatement.Rep m A} (hom : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hom _ (_root_.InvMemClass.inv_mem hg) _ hg, inv_mul_cancel, _root_.WeightedShifting.ConjugateDual.hom_one hom]

theorem units_mul_smul_mul_GL {A : Type} [CommRing A] (u v : Aˣ) (X Y : GL (Fin m) A) :
    (v * u) • (X * Y) = (u • X) * (v • Y) := _root_.Units.ext (by
  show ((v * u : Aˣ) : A) • (X.val * Y.val) = ((u : A) • X.val) * ((v : A) • Y.val)
  rw [smul_mul_smul_comm, _root_.Units.val_mul, mul_comm])

variable {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {c : G}

theorem R2_hom (hc : AutomorphicRepresentationsGL.IsCx c) {R' : _root_.AutomorphyLiftingStatement.Rep m (Ol l)} (hR : IsHom (Gal L) R') : IsHom (Gal L) (R2dual l c R') :=
  fun a ha b hb => by
  have e : c * (a * b) * c = (c * a * c) * (c * b * c) := by
    rw [show (c * a * c) * (c * b * c) = c * a * (c * c) * b * c by group, isComplexConj_mul_self hc]; group
  simp only [R2dual]
  rw [e, hR _ (_root_.WeightedShifting.ComplexConjugationCM.conj_mem hc ha) _ (_root_.WeightedShifting.ComplexConjugationCM.conj_mem hc hb), inverseTranspose_mul₂, mul_inv_rev, epsUnit_mul, mul_pow, units_mul_smul_mul_GL]

theorem gen_R2 (hc : AutomorphicRepresentationsGL.IsCx c) {R' : _root_.AutomorphyLiftingStatement.Rep m (Ol l)} (hR : IsHom (Gal L) R') {g : G} (hg : g ∈ Gal L) :
    (_root_.AutomorphyLiftingStatement.gen (R2dual l c R') g).val = (eps l g⁻¹) ^ (m - 1) • ((_root_.AutomorphyLiftingStatement.gen R' (c * g⁻¹ * c)).val)ᵀ := by
  have e : (R' (c * g * c))⁻¹ = R' (c * g⁻¹ * c) := by
    rw [← _root_.WeightedShifting.ConjugateDual.hom_inv hR (_root_.WeightedShifting.ComplexConjugationCM.conj_mem hc hg)]
    congr 1
    rw [mul_inv_rev, mul_inv_rev, isComplexConj_inv hc, mul_assoc]
  ext i j
  simp [_root_.AutomorphyLiftingStatement.gen, R2_val, inverseTranspose_val₂, e, coe_epsUnit, _root_.Matrix.GeneralLinearGroup.map]

theorem R2_cont (hc : AutomorphicRepresentationsGL.IsCx c) {R' : _root_.AutomorphyLiftingStatement.Rep m (Ol l)} (hR : IsRep (Gal L) R') :
    ContinuousOn (fun g => (_root_.AutomorphyLiftingStatement.gen (R2dual l c R') g).val) (Gal L) := by
  have h1 : ContinuousOn (fun g : G => (eps l g⁻¹) ^ (m - 1) • ((_root_.AutomorphyLiftingStatement.gen R' (c * g⁻¹ * c)).val)ᵀ) (Gal L) := by
    refine _root_.ContinuousOn.smul (f := fun g : G => (eps l g⁻¹) ^ (m - 1))
      (g := fun g : G => ((_root_.AutomorphyLiftingStatement.gen R' (c * g⁻¹ * c)).val)ᵀ) ?_ ?_
    · exact (((_root_.GaloisComparison.eps_cont l).comp continuous_inv).pow _).continuousOn
    · refine (Continuous.matrix_transpose continuous_id).comp_continuousOn ?_
      refine hR.2.comp (f := fun g : G => c * g⁻¹ * c)
        ((continuous_const.mul continuous_inv).mul continuous_const).continuousOn ?_
      intro g hg
      exact _root_.WeightedShifting.ComplexConjugationCM.conj_mem hc (_root_.InvMemClass.inv_mem hg)
  exact h1.congr fun g hg => gen_R2 hc hR.1 hg

end WeightedShifting.ConjugateDual
end
end
section
open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace WeightedShifting.ConjugateDualUnramified
open WeightedShifting.ComplexConjugationCM WeightedShifting.FrobeniusConjugation WeightedShifting.ConjugateDual
variable {l m : ℕ} [Fact l.Prime] {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {c : G} {S : Finset (TameTaylorWilesSystems.Pl L)}

omit [Fact l.Prime] in
theorem l_notin (hS : WeightedShifting.OkS l S) {w : TameTaylorWilesSystems.Pl L} (hw : w ∉ S) {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) : (l : Zb) ∉ P := by
  intro hl
  apply hw
  have : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← h.2]
    show algebraMap (𝓞 L) Zb l ∈ P
    simpa using hl
  exact hS.2 this

omit [Fact l.Prime] in
theorem conjPlace_notMem (hS : WeightedShifting.OkS l S) {w : TameTaylorWilesSystems.Pl L} (hw : w ∉ S) : AutomorphyLiftingStatement.conjPlace L w ∉ S := fun h => by
  have : AutomorphyLiftingStatement.conjPlace L (AutomorphyLiftingStatement.conjPlace L w) ∈ S := (hS.1 _ h).2
  rw [AutomorphyLiftingStatement.cPl_cPl] at this
  exact hw this

theorem R2_unram (hc : AutomorphicRepresentationsGL.IsCx c) (hS : WeightedShifting.OkS l S) {R' : Rep m (Ol l)}
    (hR : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') {w : TameTaylorWilesSystems.Pl L} (hw : w ∉ S) {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) :
    Unram L P (R2dual l c R') := by
  intro g hg
  obtain ⟨hi, hg'⟩ := Subgroup.mem_inf.1 hg
  have e1 : R' (c * g * c) = 1 :=
    hR _ (conjPlace_notMem hS hw) _ (liesOver_complexConj_smul hc h) _ (Subgroup.mem_inf.2 ⟨conj_mem_inertia_smul hc hi, _root_.WeightedShifting.ComplexConjugationCM.conj_mem hc hg'⟩)
  have e2 : epsUnit l g⁻¹ = 1 :=
    _root_.Units.ext (_root_.Subtype.ext (by simp [coe_epsUnit, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia h.1 (l_notin hS hw h) (_root_.InvMemClass.inv_mem hi)]))
  simp [R2dual, e1, e2, inverseTranspose_one₂]

theorem R2_int (hc : AutomorphicRepresentationsGL.IsCx c) {E : LocalLiftingRing.Cf l} {R' : Rep m (Ol l)} (hR : IsHom (Gal L) R')
    (hE : ∀ g ∈ Gal L, ∀ i j, (_root_.AutomorphyLiftingStatement.gen R' g).val i j ∈ LocalLiftingRing.OE E) :
    ∀ g ∈ Gal L, ∀ i j, (_root_.AutomorphyLiftingStatement.gen (R2dual l c R') g).val i j ∈ LocalLiftingRing.OE E := by
  intro g hg i j
  rw [gen_R2 hc hR hg]
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  exact Subring.mul_mem _ (_root_.Subring.pow_mem _ (show eps l g⁻¹ ∈ LocalLiftingRing.OE E from (PolarisedDeformation.integralCyclotomicChar E g⁻¹).2) _)
    (hE _ (_root_.WeightedShifting.ComplexConjugationCM.conj_mem hc (_root_.InvMemClass.inv_mem hg)) j i)

end WeightedShifting.ConjugateDualUnramified
end
end
section
open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace WeightedShifting.ConjugateDualTrace
open WeightedShifting.ComplexConjugationCM WeightedShifting.FrobeniusConjugation WeightedShifting.ConjugateDual WeightedShifting.ConjugateDualUnramified
variable {l m : ℕ} [Fact l.Prime] {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {c : G}

def gTwo (c : G) (g₁ : Fin m × Fin m → G) : Fin m × Fin m → G := fun k => c * (g₁ k)⁻¹ * c

omit [Fact l.Prime] in
theorem conj_inv_mem_hinf (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ _root_.FramedDeformation.CyclotomicTowerGroup l L) : c * g⁻¹ * c ∈ _root_.FramedDeformation.CyclotomicTowerGroup l L := by
  have hg' : g ∈ Gal L ⊓ ⨅ n : ℕ, Gal (_root_.AutomorphyLiftingStatement.cyc (l ^ n)) := hg
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg'
  show c * g⁻¹ * c ∈ Gal L ⊓ ⨅ n : ℕ, Gal (_root_.AutomorphyLiftingStatement.cyc (l ^ n))
  refine Subgroup.mem_inf.2 ⟨_root_.WeightedShifting.ComplexConjugationCM.conj_mem hc (_root_.InvMemClass.inv_mem h1), Subgroup.mem_iInf.2 fun n => ?_⟩
  have := TotallyRealModularity.CyclotomicInertiaAction.conj_mem_gal_cyclotomic₄ (l ^ n) c (_root_.InvMemClass.inv_mem (Subgroup.mem_iInf.1 h2 n))
  rwa [isComplexConj_inv hc] at this

theorem g2_prod (hc : AutomorphicRepresentationsGL.IsCx c) (g₁ : Fin m × Fin m → G) (k j : Fin m × Fin m) :
    c * (gTwo c g₁ k * gTwo c g₁ j)⁻¹ * c = g₁ j * g₁ k := by
  have e : c * (gTwo c g₁ k * gTwo c g₁ j)⁻¹ * c = (c * c⁻¹) * g₁ j * (c⁻¹ * c⁻¹) * g₁ k * (c⁻¹ * c) := by
    simp only [gTwo]; group
  rw [e, isComplexConj_inv hc, isComplexConj_mul_self hc]
  group

theorem norm_u (g : G) : ‖eps l g ^ (m - 1)‖ = 1 := by
  rw [norm_pow, _root_.TotallyRealModularity.NebentypusCharacter.norm_eps, one_pow]

theorem R2_gram (hc : AutomorphicRepresentationsGL.IsCx c) {a₀ : ℕ} {R' : Rep m (Ol l)} (hR : IsHom (Gal L) R') {g₁ : Fin m × Fin m → G}
    (hg : WeightedShifting.RepGramDetValuationLe L R' a₀ g₁) : WeightedShifting.RepGramDetValuationLe L (R2dual l c R') a₀ (gTwo c g₁) := by
  obtain ⟨h1, h2⟩ := hg
  have hL : ∀ k, g₁ k ∈ Gal L := fun k =>
    (Subgroup.mem_inf.1 (show g₁ k ∈ Gal L ⊓ ⨅ n : ℕ, Gal (_root_.AutomorphyLiftingStatement.cyc (l ^ n)) from h1 k)).1
  have hL2 : ∀ k, gTwo c g₁ k ∈ Gal L := fun k => _root_.WeightedShifting.ComplexConjugationCM.conj_mem hc (_root_.InvMemClass.inv_mem (hL k))
  refine ⟨fun k => conj_inv_mem_hinf hc (h1 k), ?_⟩
  set u : Fin m × Fin m → Ql l := fun k => eps l (gTwo c g₁ k)⁻¹ ^ (m - 1) with hu
  have e : (Matrix.of fun k j => (_root_.AutomorphyLiftingStatement.gen (R2dual l c R') (gTwo c g₁ k * gTwo c g₁ j)).val.trace) =
      Matrix.diagonal u * (Matrix.of fun k j => (_root_.AutomorphyLiftingStatement.gen R' (g₁ k * g₁ j)).val.trace)ᵀ * Matrix.diagonal u := by
    ext k j
    rw [Matrix.of_apply, gen_R2 hc hR (mul_mem (hL2 k) (hL2 j)), g2_prod hc, Matrix.trace_smul,
      Matrix.trace_transpose, mul_inv_rev, GaloisComparison.eps_mul, mul_pow]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hu]
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, norm_mul, norm_mul, norm_prod]
  simp only [hu, norm_u, Finset.prod_const_one, one_mul, mul_one]
  exact h2

theorem tr_conj_pow {A : Type} [CommRing A] (X Y : GL (Fin m) A) (k : ℕ) :
    (((X * Y * X⁻¹ : GL (Fin m) A).val) ^ k).trace = ((Y.val) ^ k).trace := by
  rw [← Units.val_pow_eq_pow_val, conj_pow, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Units.val_pow_eq_pow_val]

theorem R2_tr (hc : AutomorphicRepresentationsGL.IsCx c) {S : Finset (TameTaylorWilesSystems.Pl L)} (hS : WeightedShifting.OkS l S) {R' : Rep m (Ol l)}
    (hRh : IsHom (Gal L) R') (hR : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') {w : TameTaylorWilesSystems.Pl L} {P P' : Ideal Zb}
    {φ φ' : G} (hw : w ∉ S) (o : TameTaylorWilesSystems.Ov w P) (f : IsFrob L P φ) (o' : TameTaylorWilesSystems.Ov (AutomorphyLiftingStatement.conjPlace L w) P')
    (f' : IsFrob L P' φ') (k : ℕ) :
    ((_root_.AutomorphyLiftingStatement.gen (R2dual l c R') φ⁻¹).val ^ k).trace =
      (Ideal.absNorm w.asIdeal : Ql l) ^ ((m - 1) * k) * ((_root_.AutomorphyLiftingStatement.gen R' φ').val ^ k).trace := by
  have hq : eps l φ = (Ideal.absNorm w.asIdeal : Ql l) := by
    rw [_root_.LocalLiftingRing.B.eps_frob o.1 (l_notin hS hw o) f, _root_.GaloisComparison.qq, o.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨s, hs, e⟩ := frob_rel hRh (liesOver_complexConj_smul hc o) o' (hR _ (conjPlace_notMem hS hw) _ o') (isFrobenius_complexConj_conj hc f) f'
  have e2 : _root_.AutomorphyLiftingStatement.gen R' φ' = _root_.AutomorphyLiftingStatement.gen R' s * _root_.AutomorphyLiftingStatement.gen R' (c * φ * c) * (_root_.AutomorphyLiftingStatement.gen R' s)⁻¹ := by
    simp only [_root_.AutomorphyLiftingStatement.gen, e, map_mul, _root_.WeightedShifting.ConjugateDual.hom_inv hRh hs, map_inv]
  rw [gen_R2 hc hRh (_root_.InvMemClass.inv_mem f.1), inv_inv, e2, tr_conj_pow, smul_pow, ← Matrix.transpose_pow, Matrix.trace_smul,
    Matrix.trace_transpose, hq, ← pow_mul, smul_eq_mul]

end WeightedShifting.ConjugateDualTrace
end
end
