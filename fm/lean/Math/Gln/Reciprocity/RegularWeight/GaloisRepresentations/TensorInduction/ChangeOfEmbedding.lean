import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SwissCheeseFunctions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.BlockDiagonalMatrices
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace SemistableCompatibility.EmbeddingTwistCrystalline
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

def twEmb (j : Qb →+* Ql p) (σ : G) (γ : Γ p) : Qb →+* Ql p :=
  (γ.toRingEquiv : Ql p →+* Ql p).comp (j.comp (σ⁻¹.toRingEquiv : Qb →+* Qb))

theorem twEmb_apply (j : Qb →+* Ql p) (σ : G) (γ : Γ p) (x : Qb) : twEmb j σ γ x = γ (j (σ⁻¹ x)) := rfl

theorem res_tw (j : Qb →+* Ql p) (σ : G) (γ δ : Γ p) :
    PadicHodge.res (twEmb j σ γ) δ = σ * PadicHodge.res j (γ⁻¹ * δ * γ) * σ⁻¹ := by
  apply AlgEquiv.ext; intro x
  apply (twEmb j σ γ).injective
  rw [PadicHodge.res_spec, twEmb_apply, twEmb_apply]
  simp only [AlgEquiv.mul_apply]
  rw [show σ⁻¹ (σ (PadicHodge.res j (γ⁻¹ * δ * γ) (σ⁻¹ x))) = PadicHodge.res j (γ⁻¹ * δ * γ) (σ⁻¹ x) by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply], PadicHodge.res_spec]
  simp only [AlgEquiv.mul_apply]
  rw [← AlgEquiv.mul_apply γ γ⁻¹, mul_inv_cancel, AlgEquiv.one_apply]

theorem ind_tw {j : Qb →+* Ql p} {P : Ideal Zb} (h : PadicHodge.Ind j P) (σ : G) (γ : Γ p) : PadicHodge.Ind (twEmb j σ γ) (σ • P) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h, twEmb_apply, norm_gal]
  rfl

theorem mem_tw {j : Qb →+* Ql p} {σ : G} {γ : Γ p} {K : Fld} (hK : ∀ g, g ∈ Gal K ↔ σ⁻¹ * g * σ ∈ Gal K)
    {P : Ideal Zb} {δ : Γ p} (hδ : δ ∈ localGaloisComap (twEmb j σ γ) K (σ • P)) : γ⁻¹ * δ * γ ∈ localGaloisComap j K P := by
  have h1 : PadicHodge.res (twEmb j σ γ) δ ∈ AutomorphyLiftingStatement.loc K (σ • P) := hδ
  rw [res_tw] at h1
  show PadicHodge.res j (γ⁻¹ * δ * γ) ∈ AutomorphyLiftingStatement.loc K P
  obtain ⟨hd, hg⟩ := Subgroup.mem_inf.1 h1
  refine Subgroup.mem_inf.2 ⟨?_, by simpa [mul_assoc] using (hK _).1 hg⟩
  rw [CharactersWithLocalConditions.mem_Dec] at hd ⊢
  have e := congrArg (fun Q => σ⁻¹ • Q) hd
  simp only [smul_smul] at e
  simpa [mul_assoc] using e

variable {n : ℕ}

theorem rep_one' {H : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) : r 1 = 1 := by
  have e := h.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [one_mul] at e
  exact (mul_left_cancel (a := r 1) (by rw [mul_one, ← e])).symm

theorem gen_conj {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsRep H r) {t ρ : G} (ht : t ∈ H) (hρ : ρ ∈ H) :
    gen r (t * ρ * t⁻¹) = gen r t * gen r ρ * (gen r t)⁻¹ := by
  have h1 : r (t * ρ * t⁻¹) = r t * r ρ * r t⁻¹ := by
    rw [hr.1 _ (H.mul_mem ht hρ) _ (H.inv_mem ht), hr.1 _ ht _ hρ]
  have h2 : r t⁻¹ = (r t)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hr.1 _ ht _ (H.inv_mem ht), mul_inv_cancel, rep_one' hr]
  simp only [gen, h1, h2, map_mul, map_inv]

theorem gal_norm {K : Fld} {t : G} (ht : t ∈ Gal K) : ∀ g, g ∈ Gal K ↔ t⁻¹ * g * t ∈ Gal K := fun g =>
  ⟨fun h => (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem ht) h) ht, fun h => by
    have := (Gal K).mul_mem ((Gal K).mul_mem ht h) ((Gal K).inv_mem ht)
    simpa [mul_assoc] using this⟩

theorem res_mem {j : Qb →+* Ql p} {K : Fld} {P : Ideal Zb} {δ : Γ p} (h : δ ∈ localGaloisComap j K P) : PadicHodge.res j δ ∈ Gal K :=
  (Subgroup.mem_inf.1 (show PadicHodge.res j δ ∈ AutomorphyLiftingStatement.loc K P from h)).2

theorem crys_gal (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {K : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) {t : G} (ht : t ∈ Gal K)
    {j : Qb →+* Ql p} {γ : Γ p} {P : Ideal Zb} (hO : IsOpen (localGaloisComap (twEmb j t γ) K (t • P) : Set (Γ p)))
    (hc : Crys (localGaloisComap j K P) (localPullbackRep j r)) : Crys (localGaloisComap (twEmb j t γ) K (t • P)) (localPullbackRep (twEmb j t γ) r) := by
  refine (hL.res n _ _ _ _ (gen r t) γ hO (fun g hg => mem_tw (gal_norm ht) hg) (fun g hg => ?_)).1 hc
  have hm := mem_tw (gal_norm ht) hg
  show gen r (PadicHodge.res (twEmb j t γ) g) = gen r t * gen r (PadicHodge.res j (γ⁻¹ * g * γ)) * (gen r t)⁻¹
  rw [res_tw]
  exact gen_conj hr ht (res_mem hm)

def contragredientLocalRep (ρ : LRep p n) : LRep p n := fun g => ⟨(ρ g)⁻¹.valᵀ, (ρ g).valᵀ,
  by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
  by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

def twistL (ρ : LRep p n) : LRep p n := fun g =>
  Units.map (algebraMap (Qp p) (Matrix (Fin n) (Fin n) (Qp p))).toMonoidHom (epsL g ^ (-1 : ℤ)) * ρ g

theorem twistL_val (ρ : LRep p n) (g : Γ p) : (twistL ρ g).val = ((epsL g ^ (-1 : ℤ) : (Qp p)ˣ) : Qp p) • (ρ g).val := by
  simp [twistL, Algebra.smul_def]

theorem pair_solve {A : GL (Fin n) (Ql p)} {X B : Matrix (Fin n) (Fin n) (Ql p)} {e : Ql p} (he : e ≠ 0)
    (hX : X.det ≠ 0) (h : e • (A.valᵀ * X * B) = X) : B = X⁻¹ * (e⁻¹ • A⁻¹.valᵀ) * X := by
  have hAi : A⁻¹.valᵀ * A.valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hXi : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (Ne.isUnit hX)
  have key : X * B = e⁻¹ • (A⁻¹.valᵀ * X) := by
    have := congrArg (fun M => e⁻¹ • (A⁻¹.valᵀ * M)) h
    simp only [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ he, one_smul] at this
    rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAi, Matrix.one_mul]
  calc B = X⁻¹ * (X * B) := by rw [← Matrix.mul_assoc, hXi, Matrix.one_mul]
    _ = X⁻¹ * (e⁻¹ • A⁻¹.valᵀ) * X := by rw [key]; simp [Matrix.mul_assoc]

theorem crystalline_at_conjugate_place (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) {K : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) {c : G}
    (hcc : c⁻¹ = c) (hcK : ∀ g, g ∈ Gal K ↔ c⁻¹ * g * c ∈ Gal K) {X : Matrix (Fin n) (Fin n) (Ql p)} (hX : X.det ≠ 0)
    (hP : ∀ g ∈ Gal K, eps p g • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X)
    {j : Qb →+* Ql p} {γ : Γ p} {P : Ideal Zb} (hO : IsOpen (localGaloisComap (twEmb j c γ) K (c • P) : Set (Γ p)))
    (hc : Crys (localGaloisComap j K P) (localPullbackRep j r)) : Crys (localGaloisComap (twEmb j c γ) K (c • P)) (localPullbackRep (twEmb j c γ) r) := by
  have c2 : Crys (localGaloisComap j K P) (contragredientLocalRep (localPullbackRep j r)) := (hL.dual n _ _ _ (fun g _ => rfl)).1 hc
  have c3 : Crys (localGaloisComap j K P) (twistL (contragredientLocalRep (localPullbackRep j r))) :=
    (hL.twist n _ _ _ (-1) (fun g _ => twistL_val _ g)).1 c2
  set Xg := Matrix.GeneralLinearGroup.mkOfDetNeZero X hX
  refine (hL.res n _ _ _ _ Xg⁻¹ γ hO (fun g hg => mem_tw hcK hg) (fun g hg => ?_)).1 c3
  have hm := res_mem (mem_tw hcK hg)
  apply Units.ext
  rw [inv_inv, Units.val_mul, Units.val_mul, twistL_val]
  show (gen r (PadicHodge.res (twEmb j c γ) g)).val = _
  rw [res_tw, hcc]
  have he : eps p (PadicHodge.res j (γ⁻¹ * g * γ)) = (epsL (γ⁻¹ * g * γ) : Qp p) := hT.eps j _
  have hne : (epsL (γ⁻¹ * g * γ) : Qp p) ≠ 0 := Units.ne_zero _
  have hP' := hP _ hm
  rw [he] at hP'
  have hXg : (Xg⁻¹ : GL (Fin n) (Ql p)).val = X⁻¹ := Matrix.coe_units_inv Xg
  rw [pair_solve hne hX hP', Units.val_zpow_eq_zpow_val, zpow_neg_one, hXg]
  rfl

end
end SemistableCompatibility.EmbeddingTwistCrystalline
end
section

open scoped NumberField Matrix Classical Pointwise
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
namespace SemistableCompatibility.ComplexConjugationBox
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem conj_sq {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  exact AlgEquiv.ext fun x => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ]; simp)

theorem res_conj {c : G} (cc : c * c = 1) (j : Qb →+* Ql p) (γ : PadicHodge.Γ p) :
    PadicHodge.res (j.comp (c : Qb →+* Qb)) γ = c * PadicHodge.res j γ * c := by
  have c2 : ∀ y, c (c y) = y := fun y => by rw [← AlgEquiv.mul_apply, cc]; rfl
  refine AlgEquiv.ext fun x => ?_
  have h1 := PadicHodge.res_spec (j.comp (c : Qb →+* Qb)) γ x
  have h2 := PadicHodge.res_spec j γ (c x)
  simp only [RingHom.comp_apply] at h1
  have h3 : c (PadicHodge.res (j.comp (c : Qb →+* Qb)) γ x) = PadicHodge.res j γ (c x) := j.injective (h1.trans h2.symm)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h3, c2]

def inverseTransposeRep₂ (ρ : PadicHodge.LRep p 2) : PadicHodge.LRep p 2 := fun g =>
  ⟨((ρ g)⁻¹).valᵀ, (ρ g).valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
def twT (ρ : PadicHodge.LRep p 2) : PadicHodge.LRep p 2 := fun g =>
  ⟨((PadicHodge.epsL g ^ (-1 : ℤ) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • (ρ g).val,
    (((PadicHodge.epsL g ^ (-1 : ℤ))⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • ((ρ g)⁻¹).val, by simp [smul_smul], by simp [smul_smul]⟩

theorem cnt (M : Multiset ℤ) (i : ℤ) : (M.map fun h => 1 - h).count i = (M.map fun h => -h).count (i + -1) := by
  have i1 : Function.Injective fun h : ℤ => 1 - h := fun a b e => by simp at e; omega
  have i2 : Function.Injective fun h : ℤ => -h := fun a b e => by simpa using e
  have e1 : i = (fun h : ℤ => 1 - h) (1 - i) := by simp
  have e2 : i + -1 = (fun h : ℤ => -h) (1 - i) := by simp; ring
  rw [e2, Multiset.count_map_eq_count' _ _ i2]
  conv_lhs => rw [e1]
  rw [Multiset.count_map_eq_count' _ _ i1]

theorem mat_id {A Xv Bv Bi Xi : Matrix (Fin 2) (Fin 2) (Ql p)} {e : Ql p} (hne : e ≠ 0)
    (he : e • (A * Xv * Bvᵀ) = Xv) (hB : Bvᵀ * Biᵀ = 1) (hX : Xv * Xi = 1) : A = Xv * (e⁻¹ • Biᵀ) * Xi := by
  calc A = A * Xv * (Bvᵀ * Biᵀ) * Xi := by rw [hB, Matrix.mul_one, Matrix.mul_assoc, hX, Matrix.mul_one]
    _ = e⁻¹ • ((e • (A * Xv * Bvᵀ)) * Biᵀ * Xi) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
      simp only [Matrix.mul_assoc]
    _ = Xv * (e⁻¹ • Biᵀ) * Xi := by rw [he, Matrix.mul_smul, Matrix.smul_mul]

theorem gal_conj (fd : PolarisedDeformation.Fd k) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal k) : c * g * c ∈ Gal k := by
  have c1 : c ∈ Gal (PolarisedDeformation.kp k) := PolarisedDeformation.kb.conj_mem hc
  have c2 : c ∉ Gal k := fd.1.cx c hc
  have gl : Gal k ≤ Gal (PolarisedDeformation.kp k) := IntermediateField.fixingSubgroup_antitone fd.1.le
  refine fd.1.two (c * g) (mul_mem c1 (gl hg)) c c1 (fun h => c2 ?_) c2
  simpa using mul_mem h (inv_mem hg)

theorem boxD_conjugatePlace (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) (fd : PolarisedDeformation.Fd k) (ι : Ql p ≃+* ℂ) {m : ℕ}
    {a : (k →+* ℂ) → Fin (1 + 1) → ℤ} (ha : ∀ τ, a τ 0 = m ∧ a τ 1 = -m) {r : Rep 2 (Ol p)}
    (rep : IsRep (Gal k) r) (conjSelfDual₂ : UnitarySimilitudeShimura.IsConjugateSelfDual k r) {w : Pl k} (hbox : ∀ v : UnitarySimilitudeShimura.Over k w, NonPolarizableAndCovers.IsDeRhamInWeightBox ι a v.P r)
    (v' : UnitarySimilitudeShimura.Over k (cP w)) : NonPolarizableAndCovers.IsDeRhamInWeightBox ι a v'.P r := by
  obtain ⟨c, hc⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have cc : c * c = 1 := conj_sq hc
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have o' : TameTaylorWilesSystems.Ov (cP w) v'.P := ⟨v'.max, v'.ov.symm⟩
  have o := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o' (PolarisedDeformation.kb.conj_mem hc) (fd.1.cx c hc)
  rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, AutomorphyLiftingStatement.cPl_cPl] at o
  obtain ⟨M, ⟨⟨fk, -, hpP, -⟩, hdr⟩, hb⟩ := hbox ⟨c • v'.P, o.1, o.2.symm⟩
  have ind : ∀ j : Qb →+* Ql p, PadicHodge.Ind j v'.P → PadicHodge.Ind (j.comp (c : Qb →+* Qb)) (c • v'.P) := fun j hj x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ci, hj]; rfl
  refine ⟨fun j => (M (j.comp (c : Qb →+* Qb))).map (fun h => 1 - h), ⟨⟨fk, v'.max, ?_, ?_⟩, fun j hj => ?_⟩,
    fun j hj h hh => ?_⟩
  · have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hpP
    rw [ci] at this
    convert this using 1
    refine RingOfIntegers.ext ?_
    show ((p : Zb) : Qb) = c ((p : Zb) : Qb)
    rw [show ((p : Zb) : Qb) = (p : Qb) by simp]
    exact (map_natCast c p).symm
  · exact ⟨fun x hx y hy => rep.1 x (Subgroup.mem_inf.1 hx).2 y (Subgroup.mem_inf.1 hy).2,
      rep.2.mono fun g hg => (Subgroup.mem_inf.1 hg).2⟩
  · set j' := j.comp (c : Qb →+* Qb) with hj'
    obtain ⟨hD, hH⟩ := hdr j' (ind j hj)
    have rs := res_conj cc j
    have sub : ∀ γ ∈ PadicHodge.localGaloisComap j k v'.P, γ ∈ PadicHodge.localGaloisComap j' k (c • v'.P) := fun γ hγ => by
      rw [PadicHodge.localGaloisComap, Subgroup.mem_comap] at hγ ⊢
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hγ
      rw [rs]
      refine Subgroup.mem_inf.2 ⟨?_, gal_conj fd hc h2⟩
      rw [Dec, MulAction.mem_stabilizer_iff] at h1 ⊢
      rw [mul_smul, mul_smul, ← mul_smul c c, cc, one_smul, h1]
    obtain ⟨X, hX⟩ := conjSelfDual₂ c hc
    have d := hL.dual 2 (PadicHodge.localGaloisComap j' k (c • v'.P)) (PadicHodge.localPullbackRep j' r) (inverseTransposeRep₂ (PadicHodge.localPullbackRep j' r)) (fun g _ => rfl)
    have t := hL.twist 2 (PadicHodge.localGaloisComap j' k (c • v'.P)) (inverseTransposeRep₂ (PadicHodge.localPullbackRep j' r)) (twT (inverseTransposeRep₂ (PadicHodge.localPullbackRep j' r))) (-1)
      (fun g _ => rfl)
    have dR2 := t.2.2.1 (d.2.1 hD)
    have ht1 := (d.2.2 (hL.hodgeTateOfDeRham 2 _ _ hD)).2 1 _ hH
    have ht2 : PadicHodge.HasHT (PadicHodge.localGaloisComap j' k (c • v'.P)) (twT (inverseTransposeRep₂ (PadicHodge.localPullbackRep j' r))) 1
        ((M j').map fun h => 1 - h) := fun i => by
      rw [t.2.2.2 1 i, ← ht1 (i + -1), cnt]
    have rl := hL.res 2 (PadicHodge.localGaloisComap j' k (c • v'.P)) (PadicHodge.localGaloisComap j k v'.P) (twT (inverseTransposeRep₂ (PadicHodge.localPullbackRep j' r))) (PadicHodge.localPullbackRep j r) X 1
      (hT.op v'.P j k hj fk).1 (fun g hg => by simpa using sub g hg) (fun g hg => ?_)
    · exact ⟨rl.2.2.1 dR2, ((rl.2.2.2.1 (hL.hodgeTateOfDeRham 2 _ _ dR2)).2 1 _).1 (by simpa using ht2)⟩
    · simp only [inv_one, one_mul, mul_one]
      have hg' := gal_conj fd hc (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hg)).2
      have e := hX _ hg'
      have ee : c * (c * PadicHodge.res j g * c) * c⁻¹ = PadicHodge.res j g := by
        rw [ci, ← mul_assoc, ← mul_assoc, cc, one_mul, mul_assoc, cc, mul_one]
      rw [ee, ← rs g, hT.eps] at e
      have e2 : ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : Ql p) • ((PadicHodge.localPullbackRep j r g).val * X.val * (PadicHodge.localPullbackRep j' r g).valᵀ) = X.val := by
        simpa [PadicHodge.localPullbackRep, hj'] using e
      have := mat_id (Units.ne_zero _) e2
        (by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]) (Units.mul_inv X)
      refine Units.ext ?_
      rw [this]
      simp [twT, inverseTransposeRep₂]
  · obtain ⟨h₀, hh₀, rfl⟩ := Multiset.mem_map.1 hh
    have b := hb _ (ind j hj) h₀ hh₀
    have fl : (Fin.last 1 : Fin (1 + 1)) = 1 := rfl
    rw [fl] at b ⊢
    rw [(ha _).1, (ha _).2] at b ⊢
    omega
end SemistableCompatibility.ComplexConjugationBox
end
end
section

open scoped NumberField Matrix Classical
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
namespace SemistableCompatibility

theorem stGal_of (hGD : GaloisDefiniteAllForms) (hUI : UpIrr) (I : SpectralInputs) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hLD : T.LocalGlobalIwahoriDefinite) (hCW : FramedDeformation.CrystallineBox.CrystallineDefiniteBox)
    (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : T.StGal := by
  intro k _ _ p _ ι w m l D Y lam α hB hMu hw hdeg hwt hIrr hSph hOff hρ hα
  obtain ⟨gF, b2⟩ := SphericalLocalComponents.goodF_and_bs_of_two_le_deg ι hB hdeg
  have sp := gF.spl
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := hGD k p ι 1 l D Y b2 sp hIrr hSph
  have hcw : cP w ∈ ovP k p := UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw
  have offP : ∀ u, u ≠ w → u ≠ cP w → cP u ≠ u → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam u :=
    fun u a b c => hOff u (by simp [a, b]) c
  have nw : ∀ u, u ∉ ovP k p → u ≠ w ∧ u ≠ cP w := fun u hu =>
    ⟨fun e => hu (e ▸ hw), fun e => hu (e ▸ hcw)⟩
  have frob : ∀ u (v : UnitarySimilitudeShimura.Over k u), u ∉ ovP k p → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial 2 u (lam u)) := by
    intro u v hu hc
    obtain ⟨ρ, hl, hs, he⟩ := offP u (nw u hu).1 (nw u hu).2 hc
    rw [← he]
    exact h4 u v ρ hu hc hl hs
  have fin := UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)
  have memS : ∀ u, u ∈ fin.toFinset ↔ u ∈ ovP k p := fun u => Set.Finite.mem_toFinset fin
  obtain ⟨w₁, hw₁, n1, n2⟩ := gF.oth w hw
  have plc : NonPolarizableAndCovers.IwahoriPlaceSets p fin.toFinset {w} := by
    refine ⟨fun u hu => ⟨sp u hu, (memS u).2 hu⟩, fun u hu => (memS _).2 (UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ ((memS u).1 hu)),
      fun u hu => ?_, ⟨w₁, (memS _).2 hw₁, sp _ hw₁, by simpa using n1, ?_⟩⟩
    · rw [Finset.mem_singleton] at hu
      subst hu
      exact ⟨hw, by simpa using sp _ hw⟩
    · rw [Finset.mem_singleton]
      intro e
      apply n2
      rw [← e, UnitaryLift.conjPlace_conjPlace₆]
  have att : NonPolarizableAndCovers.AtL ι lam r := ⟨h1, h2, Filter.eventually_cofinite.2 (fin.subset fun u hu => by
    by_contra hn
    exact hu fun hc v => frob u v hn hc)⟩
  have unr : ∀ᶠ u in cofinite, ∀ v : UnitarySimilitudeShimura.Over k u, Unram k v.P r := Filter.eventually_cofinite.2
    (fin.subset fun u hu => by
      by_contra hn
      apply hu
      intro v
      by_cases hc : cP u = u
      · exact h5 u v hc
      · exact (frob u v hn hc).1)
  have pnt : NonPolarizableAndCovers.PointWithGaloisRep ι D fin.toFinset {w} Y lam (fun _ => α) r := by
    refine ⟨⟨hIrr, hSph, fun u hu hc => ?_, fun u hu => ?_⟩, att, h3, unr⟩
    · have hu' : u ∉ ovP k p := fun h => hu ((memS u).2 h)
      exact offP u (nw u hu').1 (nw u hu').2 hc
    · rw [Finset.mem_singleton] at hu
      subst hu
      exact hρ
  have lg := fun v : UnitarySimilitudeShimura.Over k w =>
    hLD k p ι 1 l D fin.toFinset {w} Y lam (fun _ => α) r w v one_pos gF (hdeg w v hw) plc
      (Finset.mem_singleton_self w) pnt
  have boxw : ∀ v : UnitarySimilitudeShimura.Over k w, NonPolarizableAndCovers.IsDeRhamInWeightBox ι l.a v.P r := fun v => (lg v).2.1
  have ev : ∀ᶠ u in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k u) ρ, cP u ≠ u → IsSplitLocalComponent D.q D.M Y u ρ → ρ.Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (1 + 1) u (AutomorphicTensorProduct.sat ρ)) := Filter.eventually_cofinite.2 (fin.subset fun u hu => by
    by_contra hn
    exact hu fun v ρ hc hl hs => h4 u v ρ hn hc hl hs)
  refine ⟨r, ⟨h1, h2, h3, fun u v a b c d => frob u v d c, fun u v hc _ => h5 u v hc, fun u a b c => ?_,
    fun v => ⟨(lg v).1, (lg v).2.2⟩, ?_, fun u v hu => ?_⟩, fun hi => ?_⟩
  · obtain ⟨ρ, hl, hs, he⟩ := offP u a b c
    rw [← he]
    exact SphericalLocalComponents.satake_card_eq_two_and_norm_prod_eq_one I hIL D hIrr hSph c hl hs
  · obtain ⟨ρ, hl, he⟩ := hρ
    exact SphericalLocalComponents.cen I D hIrr hSph (sp w hw) hl he
  · by_cases e1 : u = w
    · subst e1
      exact boxw v
    by_cases e2 : u = cP w
    · subst e2
      exact ComplexConjugationBox.boxD_conjugatePlace (PadicHodge.local_admissibility_laws p) (hT p) hB.fd ι hwt h1 h3 boxw v
    obtain ⟨ρ, hl, hs, -⟩ := offP u e1 e2 (sp u hu)
    exact (hCW k p ι 1 l D Y r one_pos b2 sp hIrr hSph h1 h2 ev u v hu ⟨ρ, hl, hs⟩
      ⟨w, hw, Ne.symm e1, fun h => e2 (by rw [h, UnitaryLift.conjPlace_conjPlace₆])⟩).2
  · obtain ⟨E₀, hBl⟩ := gF.bl
    refine hUI k p ι E₀ 1 l D Y (ovP k p) lam r hBl hIrr hSph fin
      (fun u hu hc => offP u (nw u hu).1 (nw u hu).2 hc) ⟨h1, h2, fun u v hu hs => ?_⟩ hi
    exact frob u v hu (UnitaryTraceFormula.AttachedGaloisRepresentation.split_ne hs)
end SemistableCompatibility
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility.SymmetricSquarePolarisation
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

def symSquareRep (r : Rep 2 (Ol p)) : Rep 3 (Ol p) := fun g => PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL 2 (r g)

theorem gen_sym2 (r : Rep 2 (Ol p)) (g : G) : (gen (symSquareRep r) g).val = DeRhamReciprocity.F.symMat 2 (gen r g).val := by
  simp only [gen, symSquareRep, Matrix.GeneralLinearGroup.map]
  exact (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_map _ 2 _).symm

theorem sym2_rep {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsRep H r) : IsRep H (symSquareRep r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    simp only [symSquareRep, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, Units.val_mul, h.1 a ha b hb, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul]
  · have e : (fun g => (gen (symSquareRep r) g).val) = DeRhamReciprocity.F.symMat 2 ∘ fun g => (gen r g).val := funext fun g => gen_sym2 r g
    rw [e]
    exact (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_cont 2).comp_continuousOn h.2

theorem sym2_one {r : Rep 2 (Ol p)} {g : G} (h : r g = 1) : symSquareRep r g = 1 := by
  apply Units.ext
  simp only [symSquareRep, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symPowerGL_val, h, Units.val_one, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]

theorem sym2_unr {K : Fld} {r : Rep 2 (Ol p)} (h : AutomorphyLifting.UnrAe K r) : AutomorphyLifting.UnrAe K (symSquareRep r) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP hO g hg => sym2_one (hB P hP hO g hg)⟩

def symSquareCoeffPoly (c : Fin 3 → Ql p) (v : Fin 3 → Ql p) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 0 × Fin 0)) (Ql p) :=
  ∑ i, MvPolynomial.C (c i) * ∑ j, DeRhamReciprocity.F.symMat 2 (fun a b => MvPolynomial.X (Sum.inl (a, b))) i j * MvPolynomial.C (v j)

theorem eval_symSquareCoeffPoly (c v : Fin 3 → Ql p) (x : Matrix (Fin 2) (Fin 2) (Ql p)) (y : Matrix (Fin 0) (Fin 0) (Ql p)) :
    MvPolynomial.eval (DeRhamReciprocity.co2 x y) (symSquareCoeffPoly c v) = c ⬝ᵥ (DeRhamReciprocity.F.symMat 2 x *ᵥ v) := by
  have e : ∀ i j, MvPolynomial.eval (DeRhamReciprocity.co2 x y)
      (DeRhamReciprocity.F.symMat 2 (fun a b => MvPolynomial.X (Sum.inl (a, b))) i j) = DeRhamReciprocity.F.symMat 2 x i j := fun i j => by
    have := congrFun (congrFun (PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_map (MvPolynomial.eval (DeRhamReciprocity.co2 x y)) 2
      (fun a b => (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 0 × Fin 0)) (Ql p)))) i) j
    rw [Matrix.map_apply] at this
    rw [← this]
    congr 2
    ext a b
    show MvPolynomial.eval (DeRhamReciprocity.co2 x y) (MvPolynomial.X (Sum.inl (a, b))) = x a b
    simp [DeRhamReciprocity.co2]
  simp only [symSquareCoeffPoly, map_sum, map_mul, MvPolynomial.eval_C, e, dotProduct, Matrix.mulVec, Finset.mul_sum]

theorem rep_one {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsRep H r) : r 1 = 1 := by
  have e := h.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [one_mul] at e
  exact (mul_left_cancel (a := r 1) (by rw [mul_one, ← e])).symm

theorem eps_one : eps p (1 : G) = 1 := by
  have e1 : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, e1]

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  intro h
  have e := LocalLiftingRing.B.eps_mul (l := p) g g⁻¹
  rw [mul_inv_cancel, h, zero_mul, eps_one] at e
  exact one_ne_zero e

theorem sl2_stable (T : DeRhamReciprocity.SharedTransferHypotheses) {K F : Fld} (fK : FiniteDimensional ℚ K) (fF : FiniteDimensional ℚ F) (hKF : K ≤ F)
    {r : Rep 2 (Ol p)} (hr : IsRep (Gal K) r) (hb : DeRhamReciprocity.HasBigAdjointImage K r) (V : Submodule (Ql p) (Fin 3 → Ql p))
    (hV : ∀ g ∈ Gal F, eps p g = 1 → ∀ v ∈ V, (gen (symSquareRep r) g).val *ᵥ v ∈ V) :
    ∀ s : Matrix (Fin 2) (Fin 2) (Ql p), s.det = 1 → ∀ v ∈ V, DeRhamReciprocity.F.symMat 2 s *ᵥ v ∈ V := by
  intro s hs v hv
  by_contra hu
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  set c : Fin 3 → Ql p := fun i => φ (fun j => if i = j then 1 else 0) with hc
  have hφw : ∀ w, φ w = c ⬝ᵥ w := fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ φ w, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have van : ∀ w ∈ V, φ w = 0 := fun w hw => by
    have : φ w ∈ V.map φ := Submodule.mem_map_of_mem hw
    rw [hmap] at this; exact (Submodule.mem_bot _).1 this
  have dens := (T.jd1 T.jd0 p 2 0 K r (DeRhamReciprocity.N.SeparationPolynomial.rankZeroRep p) fK hr (DeRhamReciprocity.N.SeparationPolynomial.isRep_rankZeroRep _) hb).1 (by norm_num)
  have hsup : K ⊔ F = F := sup_eq_right.2 hKF
  have h1 : (1 : G) ∈ DeRhamReciprocity.CyclotomicTowerGalois p (K ⊔ F) := ⟨Subgroup.one_mem _, eps_one⟩
  have key := dens F fF 1 (Subgroup.one_mem _) (symSquareCoeffPoly c v) (fun g hg => by
    rw [eval_symSquareCoeffPoly, ← hφw, one_mul, ← gen_sym2]
    rw [hsup] at hg
    exact van _ (hV g hg.1 hg.2 v hv)) 1 h1 s hs
  rw [eval_symSquareCoeffPoly, ← hφw, one_mul] at key
  have g1 : (gen r 1).val = 1 := by simp [gen, rep_one hr]
  rw [g1, Matrix.one_mul] at key
  exact hφ key

theorem irrInf (T : DeRhamReciprocity.SharedTransferHypotheses) {K F : Fld} (fK : FiniteDimensional ℚ K) (fF : FiniteDimensional ℚ F) (hKF : K ≤ F)
    {r : Rep 2 (Ol p)} (hr : IsRep (Gal K) r) (hb : DeRhamReciprocity.HasBigAdjointImage K r) : RegularReciprocity.St.IrrInf F (gen (symSquareRep r)) :=
  fun V hV => SemistableCompatibility.SlTwoAdjointIrreducible.sl2_irr (sl2_stable T fK fF hKF hr hb V fun g hg he v hv => hV g hg he v hv)

theorem irrSym (T : DeRhamReciprocity.SharedTransferHypotheses) {K F : Fld} (fK : FiniteDimensional ℚ K) (fF : FiniteDimensional ℚ F) (hKF : K ≤ F)
    {r : Rep 2 (Ol p)} (hr : IsRep (Gal K) r) (hb : DeRhamReciprocity.HasBigAdjointImage K r) : Irr (Gal F) (gen (symSquareRep r)) :=
  fun V hV => SemistableCompatibility.SlTwoAdjointIrreducible.sl2_irr (sl2_stable T fK fF hKF hr hb V fun g hg _ v hv => hV g hg v hv)

def dHalf : Matrix (Fin 3) (Fin 3) (Ql p) := Matrix.diagonal ![1, 1 / 2, 1]

theorem tr_dHalf (x : Matrix (Fin 2) (Fin 2) (Ql p)) : (DeRhamReciprocity.F.symMat 2 x)ᵀ * dHalf = dHalf * DeRhamReciprocity.F.symMat 2 xᵀ := by
  rw [SemistableCompatibility.SlTwoAdjointIrreducible.sym2_eq, SemistableCompatibility.SlTwoAdjointIrreducible.sym2_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dHalf] <;> ring

theorem dHalf_det : (dHalf (p := p)).det ≠ 0 := by
  simp [dHalf, Matrix.det_diagonal, Fin.prod_univ_three]

theorem sym_det {X : Matrix (Fin 2) (Fin 2) (Ql p)} (h : X.det ≠ 0) : (DeRhamReciprocity.F.symMat 2 X).det ≠ 0 := by
  have u : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).2 (Ne.isUnit h)
  obtain ⟨U, rfl⟩ := u
  have e : DeRhamReciprocity.F.symMat 2 U.val * DeRhamReciprocity.F.symMat 2 U⁻¹.val = 1 := by
    rw [← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, U.mul_inv, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_one]
  intro h0
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem pair_sym {a b X : Matrix (Fin 2) (Fin 2) (Ql p)} {t : Ql p} (h : aᵀ * X * b = t • X) :
    (DeRhamReciprocity.F.symMat 2 a)ᵀ * (dHalf * DeRhamReciprocity.F.symMat 2 X) * DeRhamReciprocity.F.symMat 2 b = t ^ 2 • (dHalf * DeRhamReciprocity.F.symMat 2 X) := by
  rw [← Matrix.mul_assoc, tr_dHalf, Matrix.mul_assoc dHalf, Matrix.mul_assoc dHalf, ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul,
    ← PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_mul, h, SemistableCompatibility.SlTwoAdjointIrreducible.sym2_smul, Matrix.mul_smul]

theorem polarized_symSquareRep {k : Fld} {ε : ℤˣ} {r : Rep 2 (Ol p)} (h : SemistableCompatibility.HasPairingOfSign k 1 ε r) : RegularReciprocity.IsSymmetricPairingPolarised k (gen (symSquareRep r)) := by
  intro c hc
  obtain ⟨X, hXt, hXd, hP⟩ := h c hc
  have hY : (dHalf * DeRhamReciprocity.F.symMat 2 X).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero dHalf_det (sym_det hXd)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hY, ?_, fun g hg => ?_⟩
  · show (dHalf * DeRhamReciprocity.F.symMat 2 X)ᵀ = dHalf * DeRhamReciprocity.F.symMat 2 X
    have dt : (dHalf (p := p))ᵀ = dHalf := Matrix.diagonal_transpose _
    rw [Matrix.transpose_mul, dt, tr_dHalf, hXt, SemistableCompatibility.SlTwoAdjointIrreducible.sym2_smul, Matrix.mul_smul]
    have : ((ε : ℤ) : Ql p) ^ 2 = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [this, one_smul]
  · show (gen (symSquareRep r) g).valᵀ * (dHalf * DeRhamReciprocity.F.symMat 2 X) * (gen (symSquareRep r) (c * g * c)).val =
      (eps p g)⁻¹ ^ (3 - 1) • (dHalf * DeRhamReciprocity.F.symMat 2 X)
    rw [gen_sym2, gen_sym2]
    have e0 : eps p g ≠ 0 := eps_ne g
    have hp := hP g hg
    rw [zpow_one] at hp
    have h2 : (gen r g).valᵀ * X * (gen r (c * g * c)).val = (eps p g)⁻¹ • X := by
      rw [← hp, smul_smul, inv_mul_cancel₀ e0, one_smul, hp]
    exact pair_sym h2

end
end SemistableCompatibility.SymmetricSquarePolarisation
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge SemistableCompatibility.EmbeddingTwistCrystalline

namespace SemistableCompatibility.CrystallineSymmetricLocal
noncomputable section
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime]

theorem cm_complexConj_mul_mul_mem_gal {k : Fld} [NumberField k] [NumberField.IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G}
    (hg : g ∈ Gal k) : c * g * c ∈ Gal k := by
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  have cm : c y ∈ k := by rw [← AutomorphicRepresentationsGL.La.cc_eq hc ⟨y, hy⟩]; exact SetLike.coe_mem _
  have cc : c (c y) = y := by
    have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) y; simpa using this
  simp only [AlgEquiv.mul_apply]
  rw [hg _ cm, cc]

theorem crys_near (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) {k : Fld} [NumberField k] [NumberField.IsCMField k]
    (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) {r : Rep n (Ol p)} (hr : IsRep (Gal k) r) {ε : ℤˣ} (hPol : SemistableCompatibility.HasPairingOfSign k 1 ε r)
    {P₀ : Ideal Zb} {j₀ : Qb →+* Ql p} (hI₀ : PadicHodge.Ind j₀ P₀) (hC₀ : Crys (localGaloisComap j₀ k P₀) (localPullbackRep j₀ r))
    {P : Ideal Zb} (hS : Same (PolarisedDeformation.kp k) P₀ P) : ∀ j, PadicHodge.Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j r) := by
  intro j hj
  obtain ⟨g, hg, rfl⟩ := hS
  have fk : FiniteDimensional ℚ k := inferInstance
  have op : ∀ j' P', PadicHodge.Ind j' P' → IsOpen (localGaloisComap j' k P' : Set (Γ p)) := fun j' P' h => (hT.op P' j' k h fk).1
  have gal_step : ∀ t ∈ Gal k, ∀ j', PadicHodge.Ind j' (t • P₀) → Crys (localGaloisComap j' k (t • P₀)) (localPullbackRep j' r) := by
    intro t ht j' hj'
    obtain ⟨γ, hγ⟩ := hT.conj (t • P₀) (twEmb j₀ t 1) j' (ind_tw hI₀ t 1) hj'
    have e : j' = twEmb j₀ t γ := RingHom.ext fun x => by rw [hγ x]; rfl
    subst e
    exact crys_gal hL hr ht (op _ _ hj') hC₀
  by_cases hgk : g ∈ Gal k
  · exact gal_step g hgk j hj
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hcc : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hck : c ∈ Gal (PolarisedDeformation.kp k) := DeRhamReciprocity.F.GaloisActionOnEmbeddings.mem_gal_kp_of_conj hc k
  have hcn : c ∉ Gal k := hCM.cx c hc
  have ht : c * g ∈ Gal k := hCM.two c hck g hg hcn hgk
  have hgt : g • P₀ = c • ((c * g) • P₀) := by rw [smul_smul, ← mul_assoc, hcc, one_mul]
  rw [hgt] at hj ⊢
  obtain ⟨γ, hγ⟩ := hT.conj _ (twEmb (twEmb j₀ (c * g) 1) c 1) j (ind_tw (ind_tw hI₀ (c * g) 1) c 1) hj
  have e : j = twEmb (twEmb j₀ (c * g) 1) c γ := RingHom.ext fun x => by rw [hγ x]; rfl
  subst e
  obtain ⟨X, -, hXd, hP⟩ := hPol c hc
  refine crystalline_at_conjugate_place hL hT hr hci (fun h => ?_) hXd (fun h hh => ?_) (op _ _ hj)
    (gal_step _ ht _ (ind_tw hI₀ (c * g) 1))
  · rw [hci]
    refine ⟨fun h1 => cm_complexConj_mul_mul_mem_gal hc h1, fun h1 => ?_⟩
    have := cm_complexConj_mul_mul_mem_gal hc h1
    rwa [show c * (c * h * c) * c = h by
      rw [← mul_assoc, ← mul_assoc, hcc, one_mul, mul_assoc, hcc, mul_one]] at this
  · simpa [zpow_one] using hP h hh

theorem rep_le {k k' : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal k) r) (h : k ≤ k') : IsRep (Gal k') r :=
  ⟨fun a ha b hb => hr.1 a (CharactersWithLocalConditions.Gal_anti h ha) b (CharactersWithLocalConditions.Gal_anti h hb), hr.2.mono (CharactersWithLocalConditions.Gal_anti h)⟩

theorem crys_far (hT : PadicHodge.T.Trans p) (hW : PadicHodge.T.WeilDeligneProperties p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {k : Fld} [NumberField k]
    {r : Rep n (Ol p)} (hr : IsRep (Gal k) r) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    {ι : Ql p ≃+* ℂ} {e : ℤ} (hPure : ∀ j, PadicHodge.Ind j P → ∃ H ≤ localGaloisComap j k P, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H (localPullbackRep j r)) :
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ ∀ j, PadicHodge.Ind j P → Crys (localGaloisComap j k' P) (localPullbackRep j r) := by
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨j₁, hj₁⟩ := hT.ex P hP hp
  obtain ⟨H, hH, r', hWD, -⟩ := hPure j₁ hj₁
  obtain ⟨H', hH', hC⟩ := ((hW.cris n H _ r' 0 hWD).1).2 rfl
  obtain ⟨k', hkk', fk', he⟩ := hT.exact P j₁ k hj₁ fk H' (hH'.trans hH) hC.1.1
  refine ⟨k', hkk', fk', fun j hj => ?_⟩
  have e1 : (1 : G) • P = P := one_smul _ _
  have i1 : PadicHodge.Ind (twEmb j₁ 1 1) P := by simpa [e1] using ind_tw hj₁ 1 1
  obtain ⟨γ, hγ⟩ := hT.conj P (twEmb j₁ 1 1) j i1 hj
  have e : j = twEmb j₁ 1 γ := RingHom.ext fun x => by rw [hγ x]; rfl
  subst e
  have hO : IsOpen (localGaloisComap (twEmb j₁ 1 γ) k' ((1 : G) • P) : Set (Γ p)) := by
    rw [e1]; exact (hT.op P _ k' hj fk').1
  have := crys_gal hL (rep_le hr hkk') (Subgroup.one_mem _) hO (he ▸ hC)
  rwa [e1] at this

theorem crys_w (hW : PadicHodge.T.WeilDeligneProperties p) {H : Subgroup (Γ p)} {ρ : LRep p n} {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (hWD : IsWeilDeligneRepOf H ρ R 0) (hS : SSt H ρ) : Crys H ρ :=
  (hW.cris n H ρ R 0 hWD).2.2 rfl H le_rfl hWD.1.1 ((hW.cris n H ρ R 0 hWD).2.1 hS)

theorem loc_rep {k : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (hr : IsRep (Gal k) r) : IsRep (AutomorphyLiftingStatement.loc k P) r :=
  ⟨fun a ha b hb => hr.1 a (Subgroup.mem_inf.1 ha).2 b (Subgroup.mem_inf.1 hb).2, hr.2.mono fun _ h => (Subgroup.mem_inf.1 h).2⟩

theorem symSq_potentiallyCrystalline_with_weights (hSym : SemistableCompatibility.T.SymL p) {k : Fld} [NumberField k] {m : ℕ} {r : Rep 2 (Ol p)} (hr : IsRep (Gal k) r)
    (hdr : SemistableCompatibility.DrW k (SemistableCompatibility.stW p m) r)
    (hcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧
      ∀ j, PadicHodge.Ind j P → Crys (localGaloisComap j k' P) (localPullbackRep j r)) :
    DeRhamReciprocity.IsPotCrystallineWithWeights k (fun _ => DeRhamReciprocity.F.symPowerWeights 2 (-(m : ℤ)) ((m : ℤ) + 1)) (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r) := by
  have hS := SemistableCompatibility.SymmetricSquarePolarisation.sym2_rep hr
  have sy : ∀ (H : Subgroup (Γ p)) (j : Qb →+* Ql p), ∀ g ∈ H,
      (localPullbackRep j (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r) g).val = DeRhamReciprocity.F.symMat 2 (localPullbackRep j r g).val := fun H j g _ =>
    SemistableCompatibility.SymmetricSquarePolarisation.gen_sym2 r _
  intro P hP hp
  obtain ⟨k', hkk', fk', hc⟩ := hcr P hP hp
  refine ⟨⟨k', hkk', fk', ⟨fk', hP, hp, loc_rep (rep_le hS hkk')⟩, fun j hj =>
    (hSym 2 _ _ _ (sy _ j)).2.1 (hc j hj)⟩, ?_⟩
  obtain ⟨⟨fk, -, -, -⟩, hd⟩ := hdr P hP hp
  refine ⟨⟨fk, hP, hp, loc_rep hS⟩, fun j hj => ?_⟩
  obtain ⟨hdR, hHT⟩ := hd j hj
  have := (hSym 2 _ _ _ (sy _ j)).2.2.1 hdR
  exact ⟨this.1, this.2 1 _ _ hHT⟩

end
end SemistableCompatibility.CrystallineSymmetricLocal
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility.SymmetricWeightsRegular
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

def muSym (p : ℕ) [Fact p.Prime] (m : ℕ) : LocalLiftingRing.HodgeTateWeightFamily p := fun _ => DeRhamReciprocity.F.symPowerWeights 2 (-(m : ℤ)) ((m : ℤ) + 1)

theorem muSym_nodup (m : ℕ) (j : Qb →+* Ql p) : (muSym p m j).Nodup ∧ (muSym p m j).card = 3 := by
  refine ⟨?_, by simp [muSym, DeRhamReciprocity.F.symPowerWeights]⟩
  simp only [muSym, DeRhamReciprocity.F.symPowerWeights, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, Multiset.nodup_zero]
  push_cast
  refine ⟨?_, ?_, not_false, trivial⟩
  · rintro (h | h | h) <;> omega
  · rintro (h | h) <;> omega

theorem regGeom (T : DeRhamReciprocity.SharedTransferHypotheses) {k : Fld} [NumberField k] {m : ℕ} {r : Rep 2 (Ol p)} (hr : IsRep (Gal k) r)
    (hu : AutomorphyLifting.UnrAe k r) (hpcr : DeRhamReciprocity.IsPotCrystallineWithWeights k (fun _ => DeRhamReciprocity.F.symPowerWeights 2 (-(m : ℤ)) ((m : ℤ) + 1)) (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)) :
    RegularReciprocity.St.RegGeom .pcr k (muSym p m) (gen (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)) := by
  have fk : FiniteDimensional ℚ k := inferInstance
  have geo := (((T.brG p 3 k fk).1 (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)).2.2.2.2.2.2.2.2.1 (muSym p m)).1
    ⟨SemistableCompatibility.SymmetricSquarePolarisation.sym2_rep hr, SemistableCompatibility.SymmetricSquarePolarisation.sym2_unr hu, hpcr, fun j => (muSym_nodup m j).2⟩
  exact RegularReciprocity.regGeom_iff.2 ⟨geo, fun j => (muSym_nodup m j).1⟩

theorem le_of_chain {F L : Fld} (h : RegularReciprocity.GalChain F L) : F ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

theorem exists_potentially_automorphic_extension (hPA : RegularReciprocity.W0.PotentialAutomorphyPolarised .pcr) {k : Fld} [NumberField k] [NumberField.IsCMField k] (ι : Ql p ≃+* ℂ)
    (hMu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p k) {μ : RegularReciprocity.HTw p} {ρ : DworkFamily.St.Rep p 3} (hrg : RegularReciprocity.St.RegGeom .pcr k μ ρ) (hii : RegularReciprocity.St.IrrInf k ρ)
    (polarization_condition : RegularReciprocity.IsSymmetricPairingPolarised k ρ) : ∃ L : Fld, RegularReciprocity.IsCMNumberField₂ L ∧ k ≤ L ∧ ∃ (s : RegularReciprocity.W0.C L) (w : ℤ),
      RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {s} w ρ ∧ RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {s} w μ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RegularReciprocity.W0.sph s P := by
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨L, hL, hch, -, s, w, hmt, hwt, hsph⟩ := hPA p 3 k ι μ ρ k ⟨inferInstance, inferInstance⟩ hMu (by norm_num)
    hrg hii polarization_condition fk le_rfl (fun g hg x hx => by
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx]; exact hx)
  exact ⟨L, hL, le_of_chain hch, s, w, hmt, hwt, hsph rfl⟩

end
end SemistableCompatibility.SymmetricWeightsRegular
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial

namespace SemistableCompatibility.WeilDeligneEigenvalues
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

theorem eig_of_root {F : Type} [Field F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {a : F}
    (h : M.charpoly.eval a = 0) : ∃ v ≠ 0, M *ᵥ v = a • v := by
  rw [Matrix.eval_charpoly] at h
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hmv
  rw [← hmv]
  simp [Matrix.scalar_apply, Matrix.smul_mulVec]

theorem root_of_eig {F : Type} [Field F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {a : F} {u : Fin n → F}
    (hu : u ≠ 0) (h : M *ᵥ u = a • u) : M.charpoly.IsRoot a := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, h, sub_eq_zero]
  simp [Matrix.scalar_apply, Matrix.smul_mulVec]

theorem pow_eig {F : Type} [Field F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {a : F} {v : Fin n → F}
    (h : M *ᵥ v = a • v) (t : ℕ) : (M ^ t) *ᵥ v = a ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem pow_mem_open {H : Subgroup (Γ p)} (hO : IsOpen (H : Set (Γ p))) (g : Γ p) : ∃ t, 0 < t ∧ g ^ t ∈ H := by
  have : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen H hO
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((g ^ k : Γ p) : Γ p ⧸ H))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨k + 1, k.succ_pos, ?_⟩
  have := QuotientGroup.eq.1 e
  rwa [show i + k + 1 = i + (k + 1) by ring, pow_add, inv_mul_cancel_left] at this

theorem wd_pow (hLW : SemistableCompatibility.T.WeilDeligneLaws p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hWD : IsWeilDeligneRepOf H ρ R N) {g : Γ p} (hg : g ∈ H) {f : ℕ} (hd : Deg g 0 f) :
    ∀ t, R (g ^ (t + 1)) = R g ^ (t + 1) := by
  have hs := (hLW.str n H ρ R N hWD).2.2.1
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ g (t + 1), hs _ (H.pow_mem hg _) _ hg ⟨0 * (t + 1), f * (t + 1), PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd _⟩ ⟨0, f, hd⟩,
      ih, ← pow_succ]

theorem wd_false (hLW : SemistableCompatibility.T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hSym : SemistableCompatibility.T.SymL p) (ι : Ql p ≃+* ℂ) {k K : Fld}
    {P : Ideal Zb} {j : Qb →+* Ql p} {r : Rep 2 (Ol p)} (hKk : localGaloisComap j K P ≤ localGaloisComap j k P)
    {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} (hWD : IsWeilDeligneRepOf (localGaloisComap j k P) (localPullbackRep j r) R 0) {e : ℤ}
    (hPure : ∃ H ≤ localGaloisComap j K P, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H (localPullbackRep j (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r))) {g₀ : Γ p} {f₀ : ℕ}
    (hg₀ : g₀ ∈ localGaloisComap j k P) (hdeg : Deg g₀ 0 f₀) (hf₀ : 0 < f₀) {c q a₀ a₁ : ℂ}
    (hcp : (R g₀).charpoly.map ι.toRingHom = (X - C (c * a₀)) * (X - C (c * a₁))) (hc : c ≠ 0) (ha₀ : a₀ ≠ 0)
    (ha₁ : a₁ = q * a₀) (hq : 1 < ‖q‖) : False := by
  obtain ⟨H, hH, r'', hWD'', hpur⟩ := hPure
  obtain ⟨t, ht, hgt⟩ := pow_mem_open hWD''.1.1 g₀
  obtain ⟨N', hS⟩ := (hSym 2 _ (localPullbackRep j r) (localPullbackRep j (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r))
    (fun g _ => SemistableCompatibility.SymmetricSquarePolarisation.gen_sym2 r _)).2.2.2.2.2.2 R 0 hWD
  have hSH := (hL.res 3 (localGaloisComap j k P) H (localPullbackRep j (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)) (localPullbackRep j (SemistableCompatibility.SymmetricSquarePolarisation.symSquareRep r)) 1 1 hWD''.1.1 (fun g hg => by simpa using hKk (hH hg))
    (fun g _ => by simp)).2.2.2.2 _ _ hS
  obtain ⟨Y, -, hY⟩ := hLW.uq 3 H _ r'' 0 _ N' hWD'' hSH
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hdg : Deg (g₀ ^ (t' + 1)) 0 (f₀ * (t' + 1)) := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hdeg (t' + 1)
  have key := hY _ hgt ⟨0, _, hdg⟩
  simp only [inv_one, one_mul, mul_one] at key
  rw [wd_pow hLW hWD hg₀ hdeg t'] at key
  have hr'' : r'' (g₀ ^ (t' + 1)) = Y⁻¹.val * (DeRhamReciprocity.F.symMat 2 (R g₀ ^ (t' + 1)) * Y.val) := by
    rw [key, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have norm_of : ∀ x : Ql p, (R g₀).charpoly.eval x = 0 →
      ‖ι (x ^ (t' + 1)) ^ 2‖ ^ 2 = ((p : ℝ) ^ (f₀ * (t' + 1))) ^ e := by
    intro x hx
    obtain ⟨v, hv, hMv⟩ := eig_of_root hx
    have h1 := SemistableCompatibility.SlTwoAdjointIrreducible.sym2_eig (pow_eig hMv (t' + 1))
    have hu : Y⁻¹.val *ᵥ SemistableCompatibility.SlTwoAdjointIrreducible.sqVec v ≠ 0 := by
      intro h0
      have := congrArg (fun u => Y.val *ᵥ u) h0
      simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact SemistableCompatibility.SlTwoAdjointIrreducible.sqVec_ne hv this
    have h2 : r'' (g₀ ^ (t' + 1)) *ᵥ (Y⁻¹.val *ᵥ SemistableCompatibility.SlTwoAdjointIrreducible.sqVec v) =
        (x ^ (t' + 1)) ^ 2 • (Y⁻¹.val *ᵥ SemistableCompatibility.SlTwoAdjointIrreducible.sqVec v) := by
      rw [hr'']
      simp only [← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_mulVec (SemistableCompatibility.SlTwoAdjointIrreducible.sqVec v) Y.val Y⁻¹.val, Units.mul_inv, Matrix.one_mulVec, h1, Matrix.mulVec_smul]
    have := hpur _ hgt (f₀ * (t' + 1)) (Nat.mul_pos hf₀ t'.succ_pos) hdg _ (root_of_eig hu h2)
    simpa [map_pow] using this
  have ev : ∀ z : ℂ, (X - C (c * a₀)) * (X - C (c * a₁)) = (R g₀).charpoly.map ι.toRingHom →
      (z = c * a₀ ∨ z = c * a₁) → (R g₀).charpoly.eval (ι.symm z) = 0 := by
    intro z hz hzz
    apply ι.injective
    have h3 : ι.toRingHom ((R g₀).charpoly.eval (ι.symm z)) =
        ((R g₀).charpoly.map ι.toRingHom).eval (ι.toRingHom (ι.symm z)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [map_zero]
    change ι.toRingHom _ = 0
    rw [h3, ← hz]
    simp only [RingEquiv.coe_toRingHom, eval_mul, eval_sub, eval_X, eval_C]
    rcases hzz with rfl | rfl <;> simp
  have e0 := norm_of _ (ev _ hcp.symm (Or.inl rfl))
  have e1 := norm_of _ (ev _ hcp.symm (Or.inr rfl))
  rw [map_pow, RingEquiv.apply_symm_apply] at e0 e1
  rw [ha₁, ← e0] at e1
  have hA : 0 < ‖c‖ * ‖a₀‖ := mul_pos (norm_pos_iff.2 hc) (norm_pos_iff.2 ha₀)
  have : c * (q * a₀) = q * (c * a₀) := by ring
  rw [this] at e1
  simp only [norm_pow, norm_mul] at e1
  have e2 : ((‖q‖ ^ (t' + 1)) ^ 2) ^ 2 * (((‖c‖ * ‖a₀‖) ^ (t' + 1)) ^ 2) ^ 2 =
      1 * (((‖c‖ * ‖a₀‖) ^ (t' + 1)) ^ 2) ^ 2 := by
    calc _ = (((‖q‖ * (‖c‖ * ‖a₀‖)) ^ (t' + 1)) ^ 2) ^ 2 := by ring
      _ = _ := e1
      _ = _ := by ring
  have hB : 0 < (((‖c‖ * ‖a₀‖) ^ (t' + 1)) ^ 2) ^ 2 := by positivity
  have e3 := mul_right_cancel₀ hB.ne' e2
  have h1 : 1 < ‖q‖ ^ (t' + 1) := one_lt_pow₀ hq (by omega)
  have h2 : 1 < (‖q‖ ^ (t' + 1)) ^ 2 := one_lt_pow₀ h1 (by norm_num)
  have h3 : 1 < ((‖q‖ ^ (t' + 1)) ^ 2) ^ 2 := one_lt_pow₀ h2 (by norm_num)
  linarith

end
end SemistableCompatibility.WeilDeligneEigenvalues
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore
namespace T

def BlockMonomialSharedTwistRegularity : Prop := SymmetricPowerBlockAlgebra → ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (I IM : Type) [Fintype I] [Fintype IM]
  [DecidableEq I] (s D N o : ℕ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (e : Fin N ≃ I × Fin D)
  (π : Equiv.Perm I) (πM : Equiv.Perm IM) (mI : I → IM) (c : I → F) (P Q : I → Matrix (Fin D) (Fin D) F)
  (w : IM → Fin s → Matrix (Fin 2) (Fin 2) F),
  let Φ : (Fin s → Matrix (Fin 2) (Fin 2) F) → Matrix (Fin D) (Fin D) F :=
    fun y u v => ∏ t, symMat (k t) (y t) (eZ u t) (eZ v t)
  (∃ t, ¬ 2 ∣ k t) → (∀ j : ℕ, (∃ i, (π ^ j) i = i) → π ^ j = 1) → (∀ j : ℕ, (∃ m, (πM ^ j) m = m) → πM ^ j = 1) →
  π ^ o = 1 → (∀ i, mI (π i) = πM (mI i)) → (∀ i, Q i * P i = 1) → (∀ i, c i ≠ 0) → (∀ m t, (w m t).det ≠ 0) →
  (∀ i i', mI i = mI i' → (∀ j : ℕ, (π ^ j) i ≠ i') →
    ∏ j ∈ Finset.range o, c ((π ^ j) i) ≠ ∏ j ∈ Finset.range o, c ((π ^ j) i')) →
  ∃ z : IM → Fin s → Matrix (Fin 2) (Fin 2) F, (∀ m t, (z m t).det = 1) ∧
    (Matrix.reindex e.symm e.symm (fun u v => if π u.1 = v.1 then
      (c u.1 • (Q u.1 * Φ (w (mI u.1) * z (mI v.1)) * P v.1)) u.2 v.2 else 0)).charpoly.Separable

end T
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.CyclotomicSubgroupAvoidance
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity

theorem eps_mul {p : ℕ} [Fact p.Prime] (a b : G) : eps p (a * b) = eps p a * eps p b := by
  unfold eps
  have e : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  rw [e, map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem eps_one {p : ℕ} [Fact p.Prime] : eps p (1 : G) = 1 := by
  unfold eps
  rw [show (1 : G).toRingEquiv = 1 from rfl, map_one, Units.val_one, PadicInt.coe_one, map_one]

def hSub (p : ℕ) [Fact p.Prime] (K : Fld) : Subgroup G where
  carrier := CyclotomicTowerGalois p K
  mul_mem' := fun {a b} ha hb => ⟨(Gal K).mul_mem ha.1 hb.1, by rw [eps_mul, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨(Gal K).one_mem, eps_one⟩
  inv_mem' := fun {a} ha => ⟨(Gal K).inv_mem ha.1, by
    have h := eps_mul (p := p) a⁻¹ a
    rw [inv_mul_cancel, eps_one, ha.2, mul_one] at h
    exact h.symm⟩

theorem avoid {H A ι : Type} [Group H] [Group A] (s : Finset ι) (ρ : ι → H →* A) (κ : ι → A)
    (hinf : ∀ k ∈ s, (Set.range (ρ k)).Infinite) : ∃ h : H, ∀ k ∈ s, ρ k h ≠ κ k := by
  by_contra hall
  push Not at hall
  let s' := s.filter fun k => ∃ h, ρ k h = κ k
  let g : ι → H := fun k => if hk : ∃ h, ρ k h = κ k then hk.choose else 1
  have hcov : ⋃ k ∈ s', g k • ((ρ k).ker : Set H) = Set.univ := by
    refine Set.eq_univ_of_forall fun h => ?_
    obtain ⟨k, hk, hh⟩ := hall h
    have hk' : ∃ h, ρ k h = κ k := ⟨h, hh⟩
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hk'⟩, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
    have hg : g k = hk'.choose := dif_pos hk'
    rw [hg, hk'.choose_spec, hh, inv_mul_cancel]
  obtain ⟨k, hk, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
  have hks : k ∈ s := (Finset.mem_filter.mp hk).1
  apply hinf k hks
  have : Finite (ρ k).range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (ρ k)).toEquiv
  rw [← MonoidHom.coe_range]
  exact Set.toFinite _

end SemistableCompatibility.CyclotomicSubgroupAvoidance
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.OrbitProductCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.ConjugationPermutation SemistableCompatibility.CharacterOrbitTelescope SemistableCompatibility.CyclotomicSubgroupAvoidance

def conjugateCharacterProduct {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) (o : ℕ) (g₀ a h : G) : (Ol p)ˣ :=
  ∏ t ∈ Finset.range o, θ ((g₀⁻¹ ^ t * (g₀⁻¹ * a))⁻¹ * h * (g₀⁻¹ ^ t * (g₀⁻¹ * a)))

theorem psf_apply_one {p : ℕ} [Fact p.Prime] {M : Fld} {θ : G → (Ol p)ˣ} (hθ : IsRep (Gal M) (c1 θ)) (o : ℕ) (g₀ a : G) :
    conjugateCharacterProduct θ o g₀ a 1 = 1 := by
  simp [conjugateCharacterProduct, chr_one' hθ]

theorem psf_map_mul_of_mem_gal {p : ℕ} [Fact p.Prime] {L M : Fld} (hgal : GalOver L M) {θ : G → (Ol p)ˣ}
    (hθ : IsRep (Gal M) (c1 θ)) (o : ℕ) {g₀ a h h' : G} (hg₀ : g₀ ∈ Gal L) (ha : a ∈ Gal L) (hh : h ∈ Gal M)
    (hh' : h' ∈ Gal M) : conjugateCharacterProduct θ o g₀ a (h * h') = conjugateCharacterProduct θ o g₀ a h * conjugateCharacterProduct θ o g₀ a h' := by
  rw [conjugateCharacterProduct, conjugateCharacterProduct, conjugateCharacterProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hx : g₀⁻¹ ^ t * (g₀⁻¹ * a) ∈ Gal L := mul_mem (pow_mem (inv_mem hg₀) _) (mul_mem (inv_mem hg₀) ha)
  rw [← chr_mul hθ (conj_mem hgal hx hh) (conj_mem hgal hx hh')]
  congr 1
  group

theorem g1_ex (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) {p : ℕ} [Fact p.Prime] {L M M'' N' : Fld} {IM I : Type} [Fintype I]
    {σM : IM → G} {σ : I → G} {θ : G → (Ol p)ˣ} {aθ : (Qb →+* Ql p) → ℤ} (mI : I → IM)
    (hL : FiniteDimensional ℚ L) (hM'' : FiniteDimensional ℚ M'') (hN' : FiniteDimensional ℚ N') (hLM : L ≤ M'')
    (hgal : GalOver L M'') (hrps : IsCosetRepresentativeSystem L M'' σ) (hθ : IsRep (Gal M'') (c1 θ))
    (hpcr : IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (c1 θ)) (hsep : SemistableCompatibility.WeightsSeparateCycles L M M'' (Fintype.card I) aθ)
    (hmI : ∀ i, (σM (mI i))⁻¹ * σ i ∈ Gal M) {g₀ : G} (hg₀ : g₀ ∈ Gal L) {π : Equiv.Perm I}
    (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M'' ↔ π i = j) :
    ∃ g₁ ∈ CyclotomicTowerGalois p (M'' ⊔ N'), ∀ i i', mI i = mI i' → (∀ j : ℕ, (π ^ j) i ≠ i') →
      θ ((σ i)⁻¹ * (g₀ * g₁) ^ Fintype.card I * σ i) ≠ θ ((σ i')⁻¹ * (g₀ * g₁) ^ Fintype.card I * σ i') := by
  set o := Fintype.card I
  have hg₀o : g₀ ^ o ∈ Gal M'' := pow_card hgal hrps hg₀
  have hHM : ∀ h ∈ hSub p (M'' ⊔ N'), h ∈ Gal M'' := fun h hh =>
    IntermediateField.fixingSubgroup_antitone le_sup_left hh.1
  let ρ : I × I → hSub p (M'' ⊔ N') →* (Ol p)ˣ := fun q =>
    { toFun := fun h => conjugateCharacterProduct θ o g₀ (σ q.1) h / conjugateCharacterProduct θ o g₀ (σ q.2) h
      map_one' := by simp [psf_apply_one hθ]
      map_mul' := fun h h' => by
        simp only [Subgroup.coe_mul]
        rw [psf_map_mul_of_mem_gal hgal hθ o hg₀ (hrps.1 _) (hHM _ h.2) (hHM _ h'.2),
          psf_map_mul_of_mem_gal hgal hθ o hg₀ (hrps.1 _) (hHM _ h.2) (hHM _ h'.2), mul_div_mul_comm] }
  let κ : I × I → (Ol p)ˣ := fun q => θ ((σ q.2)⁻¹ * g₀ ^ o * σ q.2) / θ ((σ q.1)⁻¹ * g₀ ^ o * σ q.1)
  let S := Finset.univ.filter fun q : I × I => mI q.1 = mI q.2 ∧ ∀ j : ℕ, (π ^ j) q.1 ≠ q.2
  have hinf : ∀ q ∈ S, (Set.range (ρ q)).Infinite := by
    intro q hq
    obtain ⟨hm, hc⟩ := (Finset.mem_filter.mp hq).2
    have hs : g₀⁻¹ * σ q.1 ∈ Gal L := mul_mem (inv_mem hg₀) (hrps.1 _)
    have hs' : g₀⁻¹ * σ q.2 ∈ Gal L := mul_mem (inv_mem hg₀) (hrps.1 _)
    have h1 : (g₀⁻¹ * σ q.1)⁻¹ * (g₀⁻¹ * σ q.2) ∈ Gal M := by
      have e : (g₀⁻¹ * σ q.1)⁻¹ * (g₀⁻¹ * σ q.2) = ((σM (mI q.1))⁻¹ * σ q.1)⁻¹ * ((σM (mI q.2))⁻¹ * σ q.2) := by
        rw [hm]; group
      rw [e]
      exact mul_mem (inv_mem (hmI _)) (hmI _)
    have h2 : ∀ t : ℕ, (g₀⁻¹ ^ t * (g₀⁻¹ * σ q.1))⁻¹ * (g₀⁻¹ * σ q.2) ∉ Gal M'' := by
      intro t ht
      have e : (g₀⁻¹ ^ t * (g₀⁻¹ * σ q.1))⁻¹ * (g₀⁻¹ * σ q.2) = (σ q.1)⁻¹ * g₀ ^ t * σ q.2 := by group
      rw [e] at ht
      exact hc t ((pow_iff hgal hrps hπ t _ _).1 ht)
    have H := hCI p L M'' N' θ aθ o g₀⁻¹ (g₀⁻¹ * σ q.1) (g₀⁻¹ * σ q.2) hL hM'' hN' hLM hgal hθ hpcr (inv_mem hg₀)
      hs hs' (hsep g₀⁻¹ (inv_mem hg₀) _ hs _ hs' h1 h2)
    convert H using 1
    ext y
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨h, hh⟩ := avoid S ρ κ hinf
  refine ⟨h.1, h.2, fun i i' hm hc he => hh (i, i') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hc⟩) ?_⟩
  have hsplit : ∀ a ∈ Gal L, θ (a⁻¹ * (g₀ * h.1) ^ o * a) = conjugateCharacterProduct θ o g₀ a h.1 * θ (a⁻¹ * g₀ ^ o * a) := by
    intro a ha
    obtain ⟨t1, t2⟩ := character_mul_pow_eq_prod_conj hgal hθ hg₀ (hHM _ h.2) ha o
    have e : a⁻¹ * (g₀ * h.1) ^ o * a = (a⁻¹ * ((g₀ * h.1) ^ o * (g₀ ^ o)⁻¹) * a) * (a⁻¹ * g₀ ^ o * a) := by group
    rw [e, chr_mul hθ t1 (conj_mem hgal ha hg₀o), t2]
    rfl
  rw [hsplit _ (hrps.1 i), hsplit _ (hrps.1 i')] at he
  change conjugateCharacterProduct θ o g₀ (σ i) h.1 / conjugateCharacterProduct θ o g₀ (σ i') h.1 =
    θ ((σ i')⁻¹ * g₀ ^ o * σ i') / θ ((σ i)⁻¹ * g₀ ^ o * σ i)
  rw [div_eq_div_iff_mul_eq_mul, he, mul_comm]

end SemistableCompatibility.OrbitProductCharacter
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockDiagonalPolynomial₂ DeRhamReciprocity.F.ConjugationPermutation DeRhamReciprocity.F.RepresentationValueAtOne SemistableCompatibility.BlockDiagonalPolynomial SemistableCompatibility.CharacterOrbitTelescope SemistableCompatibility.InducedBlockMonomialMatrix SemistableCompatibility.OrbitProductCharacter

theorem coReg2_of (hR2 : T.BlockMonomialSharedTwistRegularity) : T.CoReg2 := by
  intro hCI hSeparableCharpolyDetector hRegM hSymA p s D N _ L M M'' IM I _ _ σM σ Y θ aθ k eZ eB Z B hL hM'' hLM hMM'' hgalM hgal
    hrpsM hrps hprd hind hB hZ hY hθ hpcr hodd hJZ hsep N' hN' g₀ hg₀
  by_contra hne
  have hS := hSymA (Ql p) s D k eZ
  dsimp only at hS
  have hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f) := hS.2.2.2.2.2
  have hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), phi k eZ (y * y') = phi k eZ y * phi k eZ y' := hS.1
  have hΦ1 : phi k eZ (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := hS.2.1
  obtain ⟨f, hf⟩ := hSeparableCharpolyDetector (Ql p) N
  have hMM : Gal M'' ≤ Gal M := IntermediateField.fixingSubgroup_antitone hMM''
  obtain ⟨π, hπ, hcyc⟩ := perm_ex hgal hrps hg₀.1
  obtain ⟨πM, hπM, hcycM⟩ := perm_ex hgalM hrpsM hg₀.1
  obtain ⟨mI, hmI, hcomp⟩ := exists_equivariant_coset_index_map hMM hrpsM hrps hπ hπM
  obtain ⟨F0, hF0⟩ := exists_poly_eval_eq_blockDiagonal k eZ eB mI hsm (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)))
    (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) f (gen B g₀).val
  have key1 : ∀ g ∈ CyclotomicTowerGalois p (M'' ⊔ N'), MvPolynomial.eval (cz (fam σM Y) (conjugateCharacters σ θ) g 1) F0 = 0 := by
    intro g hg
    have hgM : g ∈ Gal M'' := IntermediateField.fixingSubgroup_antitone le_sup_left hg.1
    have e : (gen B g₀).val * bdd k eZ eB mI (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)))
        (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) (cz (fam σM Y) (conjugateCharacters σ θ) g 1) = (gen B (g₀ * g)).val := by
      rw [← blk2 hsm hΦ hY hMM hgalM hgal hrpsM hrps hprd hind mI hmI hgM, gen_mul hB hg₀.1 (gal_le hgal hgM)]
    rw [hF0, e]
    by_contra h
    exact hne ⟨g, ⟨IntermediateField.fixingSubgroup_antitone (sup_le_sup_right (hLM.trans hMM'') N') hg.1, hg.2⟩,
      (hf _).1 h⟩
  obtain ⟨g₁, hg₁, hsep1⟩ := g1_ex hCI mI hL hM'' hN' (hLM.trans hMM'') hgal hrps hθ hpcr hsep hmI hg₀.1 hπ
  have hg₁M : g₁ ∈ Gal M'' := IntermediateField.fixingSubgroup_antitone le_sup_left hg₁.1
  have hpo := perm_pow hgal hrps hg₀.1 hπ hcyc
  let c : I → Ql p := fun i => ((θ ((σ i)⁻¹ * g₀ * σ (π i)) : Ol p) : Ql p) *
    ((θ ((σ (π i))⁻¹ * g₁ * σ (π i)) : Ol p) : Ql p)
  let w : IM → Fin s → Matrix (Fin 2) (Fin 2) (Ql p) := fun m =>
    yg Y ((σM m)⁻¹ * g₀ * σM (πM m)) * yg Y ((σM (πM m))⁻¹ * g₁ * σM (πM m))
  have hQP : ∀ i, phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹) * phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)) = 1 :=
    fun i => (pq hΦ hΦ1 hY (hmI i)).2
  have hc0 : ∀ i, c i ≠ 0 := fun i => mul_ne_zero (fun h => (θ _).ne_zero (by exact_mod_cast h))
    (fun h => (θ _).ne_zero (by exact_mod_cast h))
  have hw0 : ∀ m t, (w m t).det ≠ 0 := by
    intro m t
    simp only [w, Pi.mul_apply, yg, Matrix.det_mul]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
  have hprodc : ∀ i, ∏ j ∈ Finset.range (Fintype.card I), c ((π ^ j) i) =
      ((θ ((σ i)⁻¹ * (g₀ * g₁) ^ Fintype.card I * σ i) : Ol p) : Ql p) := by
    intro i
    have h := (orb hgal hrps hθ hg₁M hπ (fun x => θ ((σ x)⁻¹ * g₀ * σ (π x)) * θ ((σ (π x))⁻¹ * g₁ * σ (π x)))
      (fun x => rfl) (Fintype.card I) i).2
    rw [hpo, Equiv.Perm.one_apply] at h
    rw [← h]
    push_cast
    rfl
  have hsepc : ∀ i i', mI i = mI i' → (∀ j : ℕ, (π ^ j) i ≠ i') →
      ∏ j ∈ Finset.range (Fintype.card I), c ((π ^ j) i) ≠ ∏ j ∈ Finset.range (Fintype.card I), c ((π ^ j) i') := by
    intro i i' hm hc he
    rw [hprodc, hprodc] at he
    exact hsep1 i i' hm hc (Units.ext (Subtype.ext he))
  obtain ⟨z, hz1, hzsep⟩ := hR2 hSymA (Ql p) I IM s D N (Fintype.card I) k eZ eB π πM mI c
    (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i))) (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) w
    hodd hcyc hcycM hpo hcomp hQP hc0 hw0 hsepc
  have key2 := hJZ N' hN' F0 key1 g₁ hg₁ (fun q => z q.1 q.2) (fun q => hz1 _ _)
  have hα : ∀ i, yg Y ((σM (mI i))⁻¹ * g₀ * σM (mI (π i))) *
      yv mI (cz (fam σM Y) (conjugateCharacters σ θ) g₁ (fun q => z q.1 q.2)) (π i) = w (mI i) * z (mI (π i)) := by
    intro i
    funext t
    change yg Y ((σM (mI i))⁻¹ * g₀ * σM (mI (π i))) t * ((gen (Y t) ((σM (mI (π i)))⁻¹ * g₁ * σM (mI (π i)))).val *
      z (mI (π i)) t) = yg Y ((σM (mI i))⁻¹ * g₀ * σM (πM (mI i))) t *
      yg Y ((σM (πM (mI i)))⁻¹ * g₁ * σM (πM (mI i))) t * z (mI (π i)) t
    rw [hcomp]
    exact (Matrix.mul_assoc _ _ _).symm
  have e2 : (gen B g₀).val * bdd k eZ eB mI (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)))
      (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) (cz (fam σM Y) (conjugateCharacters σ θ) g₁ (fun q => z q.1 q.2)) =
      Matrix.reindex eB.symm eB.symm (fun u v => if π u.1 = v.1 then (c u.1 •
        (phi k eZ (yg Y ((σM (mI u.1))⁻¹ * σ u.1)⁻¹) * phi k eZ (w (mI u.1) * z (mI v.1)) *
          phi k eZ (yg Y ((σM (mI v.1))⁻¹ * σ v.1)))) u.2 v.2 else 0) := by
    rw [mul_bdd k eZ eB mI π (fun i => ((θ ((σ i)⁻¹ * g₀ * σ (π i)) : Ol p) : Ql p))
      (fun i => yg Y ((σM (mI i))⁻¹ * g₀ * σM (mI (π i)))) (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)))
      (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) (fun i => (pq hΦ hΦ1 hY (hmI i)).1) hΦ _
      (induced_entry_of_perm hsm hΦ hY hMM hprd hind mI hmI hg₀.1 hπ)]
    refine congrArg (Matrix.reindex eB.symm eB.symm) ?_
    funext u v
    split_ifs with h
    · rw [← h, hα]
      rfl
    · rfl
  rw [hF0, e2] at key2
  exact (hf _).2 hzsep key2

end SemistableCompatibility
end
end
