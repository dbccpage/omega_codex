import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.RegularAlgebraicForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.SemistablePeriodRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.CutOutIntegralModel
open AutomorphyLiftingStatement CharactersWithLocalConditions
variable {p n d : ℕ} [Fact p.Prime]

def columnLattice₂ (A : Matrix (Fin d) (Fin n) (Ql p)) : Submodule (Ol p) (Fin d → Ql p) :=
  Submodule.span (Ol p) (Set.range fun k a => A a k)

theorem torsion_columnLattice_eq_bot (A : Matrix (Fin d) (Fin n) (Ql p)) : Submodule.torsion (Ol p) (columnLattice₂ A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h0 : ((a : Ol p) : Ql p) ≠ 0 := fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h)
  have h1 : ((a : Ol p) : Ql p) • (x : Fin d → Ql p) = 0 := by
    have := congrArg Subtype.val ha
    rw [Submonoid.smul_def, Submodule.coe_smul, Submodule.coe_zero] at this
    exact this
  rw [Submodule.mem_bot]
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h0)

theorem free_columnLattice (A : Matrix (Fin d) (Fin n) (Ql p)) : Module.Free (Ol p) (columnLattice₂ A) := by
  have : Module.Finite (Ol p) (columnLattice₂ A) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) (columnLattice₂ A) := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsion_columnLattice_eq_bot A)
  exact Module.free_of_flat_of_isLocalRing

theorem col_mem {κ : Type} (A : Matrix (Fin d) (Fin n) (Ql p)) (b : Module.Basis κ (Ol p) (columnLattice₂ A)) (x : columnLattice₂ A) :
    (x : Fin d → Ql p) ∈ Submodule.span (Ql p) (Set.range fun i => (b i : Fin d → Ql p)) := by
  classical
  have hx := congrArg Subtype.val (b.linearCombination_repr x)
  rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Submodule.coe_smul]
  change ((b.repr x i : Ol p) : Ql p) • (b i : Fin d → Ql p) ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_top {κ : Type} (A : Matrix (Fin d) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin d) (Ql p)) (hAB : A * B = 1)
    (b : Module.Basis κ (Ol p) (columnLattice₂ A)) : Submodule.span (Ql p) (Set.range fun i => (b i : Fin d → Ql p)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ k, (B *ᵥ y) k • fun a => A a k := by
    have e : y = A *ᵥ (B *ᵥ y) := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    conv_lhs => rw [e]
    ext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hy]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact col_mem A b ⟨_, Submodule.subset_span ⟨k, rfl⟩⟩

theorem lin_indep {κ : Type} (A : Matrix (Fin d) (Fin n) (Ql p)) (b : Module.Basis κ (Ol p) (columnLattice₂ A)) :
    LinearIndependent (Ql p) fun i => (b i : Fin d → Ql p) := by
  have h : LinearIndependent (Ol p) fun i => (b i : Fin d → Ql p) :=
    b.linearIndependent.map' (columnLattice₂ A).subtype (Submodule.ker_subtype _)
  exact (LinearIndependent.iff_fractionRing (Ol p) (Ql p)).1 h

theorem stab (r : Rep n (Ol p)) (σ : G → GL (Fin d) (Ql p)) (A : Matrix (Fin d) (Fin n) (Ql p)) (g : G)
    (hs : A * (gen r g).val = (σ g).val * A) : ∀ x ∈ columnLattice₂ A, (σ g).val *ᵥ x ∈ columnLattice₂ A := by
  have : columnLattice₂ A ≤ (columnLattice₂ A).comap (((σ g).val.mulVecLin).restrictScalars (Ol p)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change (σ g).val *ᵥ (fun a => A a k) ∈ columnLattice₂ A
    have e : (σ g).val *ᵥ (fun a => A a k) = ∑ m, (r g).val m k • fun a => A a m := by
      ext a
      have := congrFun (congrFun hs a) k
      simp only [Matrix.mul_apply] at this
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, ← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [gen, Algebra.smul_def, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  exact fun x hx => this hx

theorem fin_basis (A : Matrix (Fin d) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin d) (Ql p)) (hAB : A * B = 1) :
    Nonempty (Module.Basis (Fin d) (Ol p) (columnLattice₂ A)) := by
  have := free_columnLattice A
  have : Module.Finite (Ol p) (columnLattice₂ A) := Module.Finite.span_of_finite _ (Set.finite_range _)
  let b0 := Module.Free.chooseBasis (Ol p) (columnLattice₂ A)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (Ol p) (columnLattice₂ A)) = d := by
    let bq := Module.Basis.mk (lin_indep A b0) (span_top A B hAB b0).ge
    simpa using (Module.finrank_eq_card_basis bq).symm
  exact ⟨b0.reindex (Fintype.equivFinOfCardEq hcard)⟩

theorem int_model (H : Subgroup G) (r : Rep n (Ol p)) (σ : G → GL (Fin d) (Ql p))
    (A : Matrix (Fin d) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin d) (Ql p)) (hAB : A * B = 1)
    (hs : ∀ g ∈ H, A * (gen r g).val = (σ g).val * A) :
    ∃ (W : GL (Fin d) (Ql p)) (c : G → Matrix (Fin d) (Fin d) (Ol p)),
      ∀ g ∈ H, (W : Matrix (Fin d) (Fin d) (Ql p)) * (c g).map (fun x : Ol p => (x : Ql p)) = (σ g).val * W := by
  classical
  obtain ⟨b⟩ := fin_basis A B hAB
  let W : Matrix (Fin d) (Fin d) (Ql p) := Matrix.of fun a k => (b k : Fin d → Ql p) a
  have hW : IsUnit W := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact lin_indep A b
  refine ⟨hW.unit, fun g => if hg : g ∈ H then Matrix.of fun i j =>
    b.repr ⟨(σ g).val *ᵥ (b j : Fin d → Ql p), stab r σ A g (hs g hg) _ (b j).2⟩ i else 0, fun g hg => ?_⟩
  rw [IsUnit.unit_spec]
  simp only [dif_pos hg]
  ext a j
  have hy := congrArg Subtype.val
    (b.sum_repr ⟨(σ g).val *ᵥ (b j : Fin d → Ql p), stab r σ A g (hs g hg) _ (b j).2⟩)
  have ha := congrFun hy a
  rw [Submodule.coe_sum, Finset.sum_apply] at ha
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, W]
  change _ = ((σ g).val *ᵥ (b j : Fin d → Ql p)) a
  refine Eq.trans ?_ ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul]
  change _ = ((b.repr _ i : Ol p) : Ql p) • (b i : Fin d → Ql p) a
  rw [smul_eq_mul, mul_comm]

theorem int_rep (H : Subgroup G) (r : Rep n (Ol p)) (σ : G → GL (Fin d) (Ql p))
    (A : Matrix (Fin d) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin d) (Ql p)) (hAB : A * B = 1)
    (hs : ∀ g ∈ H, A * (gen r g).val = (σ g).val * A) (hm : ∀ a ∈ H, ∀ b ∈ H, σ (a * b) = σ a * σ b)
    (hc : ContinuousOn (fun g => (σ g).val) H) :
    ∃ (τ : Rep d (Ol p)) (W : GL (Fin d) (Ql p)), IsRep H τ ∧ ∀ g ∈ H, gen τ g = W⁻¹ * σ g * W := by
  classical
  obtain ⟨W, c, hW⟩ := int_model H r σ A B hAB hs
  let f := (algebraMap (Ol p) (Ql p)).mapMatrix (m := Fin d)
  have hf : Function.Injective f := Matrix.map_injective (show Function.Injective (algebraMap (Ol p) (Ql p)) from fun x y h => Subtype.ext h)
  have hcq : ∀ g ∈ H, f (c g) = ((W⁻¹ * σ g * W : GL (Fin d) (Ql p)) : Matrix (Fin d) (Fin d) (Ql p)) := by
    intro g hg
    have e := hW g hg
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
    rfl
  have h1 : σ 1 = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hmul : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b := by
    intro a ha b hb
    apply hf
    rw [map_mul, hcq _ (H.mul_mem ha hb), hcq a ha, hcq b hb, ← Units.val_mul, hm a ha b hb]
    congr 1; group
  have hinv : ∀ g ∈ H, c g * c g⁻¹ = 1 ∧ c g⁻¹ * c g = 1 := by
    intro g hg
    have e1 := hmul g hg g⁻¹ (H.inv_mem hg)
    have e2 := hmul g⁻¹ (H.inv_mem hg) g hg
    have c1 : c 1 = 1 := by
      apply hf
      rw [hcq 1 H.one_mem, h1, map_one]
      simp
    rw [mul_inv_cancel, c1] at e1
    rw [inv_mul_cancel, c1] at e2
    exact ⟨e1.symm, e2.symm⟩
  let τ : Rep d (Ol p) := fun g => if hg : g ∈ H then ⟨c g, c g⁻¹, (hinv g hg).1, (hinv g hg).2⟩ else 1
  have hτ : ∀ g ∈ H, gen τ g = W⁻¹ * σ g * W := by
    intro g hg
    apply Units.ext
    rw [← hcq g hg]
    simp only [gen, τ, dif_pos hg]
    rfl
  refine ⟨τ, W, ⟨fun a ha b hb => ?_, ?_⟩, hτ⟩
  · apply Units.ext
    simp only [τ, dif_pos ha, dif_pos hb, dif_pos (H.mul_mem ha hb), Units.val_mul]
    exact hmul a ha b hb
  · have hcont : Continuous fun M : Matrix (Fin d) (Fin d) (Ql p) =>
        ((W⁻¹ : GL (Fin d) (Ql p)) : Matrix (Fin d) (Fin d) (Ql p)) * M * W :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine (hcont.comp_continuousOn hc).congr fun g hg => ?_
    simp only [Function.comp, hτ g hg, Units.val_mul]

end NonPolarizableAndCovers.CutOutIntegralModel
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.IrreducibilityUnderConjugation
open AutomorphyLiftingStatement CharactersWithLocalConditions
variable {p d : ℕ} [Fact p.Prime]

theorem pull_conj {K : Fld} {τ : AutomorphyLiftingStatement.Rep d (Ol p)} {σ : DworkFamily.St.Rep p d} (W : GL (Fin d) (Ql p))
    (h : ∀ g ∈ CharactersWithLocalConditions.Gal K, gen τ g = W⁻¹ * σ g * W) (j : Qb →+* Ql p) (P : Ideal Zb) :
    ∀ g ∈ DworkFamily.St.localGaloisSubgroup j K P, DworkFamily.St.pullbackToLocalGalois j σ g = W * PadicHodge.localPullbackRep j τ g * W⁻¹ := by
  intro g hg
  change σ (DworkFamily.St.res j g) = W * gen τ (PadicHodge.res j g) * W⁻¹
  rw [show PadicHodge.res j g = DworkFamily.St.res j g from rfl, h _ hg.2]
  group

theorem regAt_conj (s : Prop) {K : Fld} {τ : AutomorphyLiftingStatement.Rep d (Ol p)} {σ : DworkFamily.St.Rep p d} (W : GL (Fin d) (Ql p))
    (h : ∀ g ∈ CharactersWithLocalConditions.Gal K, gen τ g = W⁻¹ * σ g * W) {lo hi : ℤ} {P : Ideal Zb} (hR : RegAt s lo hi K P τ) :
    (s → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
    (∀ j, DworkFamily.St.Ind j P → RegularReciprocity.St.IsSemistableRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
    ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ) ∧
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j σ) 1 (M j) ∧ (M j).Nodup := by
  obtain ⟨hc, hst, M, hdr, hM⟩ := hR
  refine ⟨fun hs j hj => DworkFamily.SatakeParameterLemmas.crys_conj W (pull_conj W h j P) ((hc hs).2 j hj), fun j hj => ?_, M, fun j hj => ?_⟩
  · have x := hst.2 j hj
    exact ⟨DworkFamily.SatakeParameterLemmas.isRepL_conj W (pull_conj W h j P) x.1, DworkFamily.SatakeParameterLemmas.adm_conj _ W (pull_conj W h j P) x.2⟩
  · have x := hdr.2 j hj
    exact ⟨DworkFamily.SatakeParameterLemmas.deRham_conj W (pull_conj W h j P) x.1, DworkFamily.SatakeParameterLemmas.hasHodgeTateWeights_conj W (pull_conj W h j P) x.2, (hM j hj).1⟩

theorem over_of_max {K : Fld} [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ (a : AdelicSymplecticBasics.Pl K) (v : UnitarySimilitudeShimura.Over K a), a ∈ UnitaryTraceFormula.ovP K p ∧ v.P = P := by
  have hm : ((p : NumberField.RingOfIntegers K)) ∈ P.comap (algebraMap (NumberField.RingOfIntegers K) Zb) := by
    rw [Ideal.mem_comap, map_natCast]; exact hp
  let a : AdelicSymplecticBasics.Pl K := ⟨P.comap (algebraMap (NumberField.RingOfIntegers K) Zb), Ideal.IsPrime.comap _, fun h => by
    rw [h, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hm⟩
  exact ⟨a, ⟨P, hP, rfl⟩, hm, rfl⟩

theorem irr_conj {K : Fld} {τ : AutomorphyLiftingStatement.Rep d (Ol p)} {σ : DworkFamily.St.Rep p d} (W : GL (Fin d) (Ql p))
    (h : ∀ g ∈ CharactersWithLocalConditions.Gal K, gen τ g = W⁻¹ * σ g * W) (hi : RegularReciprocity.St.Irr K σ) : AutomorphyLiftingStatement.Irr (CharactersWithLocalConditions.Gal K) (gen τ) := by
  intro V hV
  let V' : Submodule (Ql p) (Fin d → Ql p) := V.comap ((W⁻¹ : GL (Fin d) (Ql p)).val.mulVecLin)
  have hV' : RegularReciprocity.St.Stab K σ V' := by
    intro g hg x hx
    change (W⁻¹ : GL (Fin d) (Ql p)).val *ᵥ ((σ g).val *ᵥ x) ∈ V
    have e : (W⁻¹ : GL (Fin d) (Ql p)).val *ᵥ ((σ g).val *ᵥ x) = (gen τ g).val *ᵥ ((W⁻¹ : GL (Fin d) (Ql p)).val *ᵥ x) := by
      rw [h g hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Units.val_mul W, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [e]
    exact hV g hg _ hx
  have back : ∀ v, v ∈ V ↔ W.val *ᵥ v ∈ V' := fun v => by
    change _ ↔ (W⁻¹ : GL (Fin d) (Ql p)).val *ᵥ (W.val *ᵥ v) ∈ V
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rcases hi V' hV' with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have := (back v).1 hv
    rw [h0, Submodule.mem_bot] at this
    have e : v = (W⁻¹ : GL (Fin d) (Ql p)).val *ᵥ (W.val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [Submodule.mem_bot, e, this, Matrix.mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    exact (back v).2 (h1 ▸ Submodule.mem_top)

end NonPolarizableAndCovers.IrreducibilityUnderConjugation
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.LocalRegularSummand
open AutomorphyLiftingStatement CharactersWithLocalConditions NonPolarizableAndCovers.IrreducibilityUnderConjugation

theorem summand_loc (s : Prop) (hG : ConstituentsRegularOverGoodField s) {K : Fld} [NumberField K] [NumberField.IsCMField K] {p n d : ℕ}
    [Fact p.Prime] (ι : Ql p ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (Ol p))
    (hn : 0 < n) (hgood : GoodN (F := K) ι s (2 * n)) (hwt : P.Wt wt) (hsph : UnitaryTraceFormula.SphIn P) (hat : AtN ι P r)
    (hlev : ∀ a ∈ UnitaryTraceFormula.ovP K p, LevAt s P a) (ρ : DworkFamily.St.Rep p n) (hiso : RegularReciprocity.St.Iso K (gen r) ρ)
    (σ : DworkFamily.St.Rep p d) (hσ : DworkFamily.St.IsRep K σ) (hirr : RegularReciprocity.St.Irr K σ) {A : Matrix (Fin d) (Fin n) (Ql p)}
    {B : Matrix (Fin n) (Fin d) (Ql p)} (hcut : RegularReciprocity.SemistablePeriodInvariants.CutOut (DworkFamily.St.Gal K : Set DworkFamily.St.AbsGaloisRat) ρ σ A B) :
    ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q →
      (s → ∀ j, DworkFamily.St.Ind j Q → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
      (∀ j, DworkFamily.St.Ind j Q → RegularReciprocity.St.IsSemistableRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ)) ∧
      ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, DworkFamily.St.Ind j Q → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ) ∧
        DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K Q) (DworkFamily.St.pullbackToLocalGalois j σ) 1 (M j) ∧ (M j).Nodup := by
  obtain ⟨X, hX⟩ := hiso
  have hXr : ∀ g ∈ DworkFamily.St.Gal K, X.val * (gen r g).val = (ρ g).val * X.val := by
    intro g hg
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Units.val_mul X⁻¹, inv_mul_cancel, Units.val_one,
      Matrix.mul_one]
  have hAB' : (A * X.val) * ((X⁻¹ : GL (Fin n) (Ql p)).val * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      hcut.one]
  have hs' : ∀ g ∈ CharactersWithLocalConditions.Gal K, (A * X.val) * (gen r g).val = (σ g).val * (A * X.val) := by
    intro g hg
    rw [Matrix.mul_assoc, hXr g hg, ← Matrix.mul_assoc, hcut.lft g hg, Matrix.mul_assoc]
  obtain ⟨τ, W, hτ, hconj⟩ := CutOutIntegralModel.int_rep (CharactersWithLocalConditions.Gal K) r σ _ _ hAB' hs' hσ.1 hσ.2
  have hirr' := irr_conj W hconj hirr
  have hXY : ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) * (((X⁻¹ : GL (Fin n) (Ql p)).val * B) * W.val) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A * X.val), hAB', Matrix.one_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  have hint : ∀ g ∈ CharactersWithLocalConditions.Gal K, ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) * (gen r g).val =
      (gen τ g).val * ((W⁻¹ : GL (Fin d) (Ql p)).val * (A * X.val)) := by
    intro g hg
    rw [Matrix.mul_assoc, hs' g hg, hconj g hg, Units.val_mul, Units.val_mul, Matrix.mul_assoc _ W.val,
      ← Matrix.mul_assoc W.val, ← Units.val_mul W, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc]
  intro Q hQ hp
  obtain ⟨a, v, ha, rfl⟩ := over_of_max (K := K) Q hQ hp
  obtain ⟨lo, hi, hR⟩ := hG K p ι n d P wt r τ _ _ a v hn hgood hwt hsph hat ha (hlev a ha) hτ hirr' hXY hint
  exact regAt_conj s W hconj hR

end NonPolarizableAndCovers.LocalRegularSummand
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.RegularGeometricOfLocal
open DworkFamily.St RegularReciprocity.St

variable {p d n : ℕ} [Fact p.Prime]

theorem regGeom_of_loc {K : Fld} [NumberField K] (k : Kind) (s : Prop) (hk : k = .pcr → s) (σ : Rep p d)
    (hrep : IsRep K σ) (hunr : IsUnramifiedAlmostEverywhere K σ)
    (hloc : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (s → ∀ j, Ind j Q → IsCrystallineRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ)) ∧
      (∀ j, Ind j Q → IsSemistableRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ)) ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, ∀ j, Ind j Q → IsDeRhamLocalRep (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) ∧
        HasHodgeTateWeightMultiset (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) 1 (M j) ∧ (M j).Nodup) :
    ∃ μ, RegGeom k K μ σ := by
  have key : ∀ j : Qb →+* Ql p, ∃ M : Multiset ℤ, M.card = d ∧ M.Nodup ∧
      ∀ Q, Ind j Q → HasHodgeTateWeightMultiset (localGaloisSubgroup j K Q) (pullbackToLocalGalois j σ) 1 M := fun j => by
    obtain ⟨Q, h1, h2, hj⟩ := (PadicHodge.trans p).ind j
    obtain ⟨-, -, M, hM⟩ := hloc Q h1 h2
    obtain ⟨hdr, hht, hnd⟩ := hM j hj
    obtain ⟨M', c, h'⟩ := ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hdr).2 1
    have e : M j = M' := Multiset.ext' fun i => (hht i).trans (h' i).symm
    refine ⟨M j, e ▸ c, hnd, fun Q' hj' => ?_⟩
    obtain rfl : Q' = Q := Ideal.ext fun x => (hj' x).trans (hj x).symm
    exact hht
  choose μ hc hnd hht using key
  refine ⟨μ, ⟨hrep, hunr, fun Q h1 h2 => ⟨?_, fun j hj => ⟨(((hloc Q h1 h2).2.2).choose_spec j hj).1, hht j Q hj⟩⟩,
    fun j => ⟨hnd j, hc j⟩⟩⟩
  cases k with
  | pcr => exact ⟨K, le_rfl, inferInstance, (hloc Q h1 h2).1 (hk rfl)⟩
  | pst => exact ⟨K, le_rfl, inferInstance, (hloc Q h1 h2).2.1⟩
  | dR => trivial

theorem unr_cut {F : Fld} {ρ : Rep p n} {σ : Rep p d} {A B} (hc : RegularReciprocity.SemistablePeriodInvariants.CutOut (Gal F : Set AbsGaloisRat) ρ σ A B)
    (h : IsUnramifiedAlmostEverywhere F ρ) : IsUnramifiedAlmostEverywhere F σ := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun P h1 h2 g hg => Units.ext ?_⟩
  rw [hc.eq hg.2, hS P h1 h2 g hg, Units.val_one, Matrix.mul_one, hc.one, Units.val_one]

end NonPolarizableAndCovers.RegularGeometricOfLocal
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.IrreducibleOverExtension
open DworkFamily.St RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.QuadraticBaseChangeMembers RegularReciprocity.AlmostEverywhereDual

variable {p n : ℕ} [Fact p.Prime]

theorem aut_small (k : Kind) (H : Hodge) (L : W0.Laws) (hFM : FontaineMazurBelowRank k n) {K : Fld} (hK : IsCMNumberField₂ K) (hKn : Nice K)
    (hKd : IsFiniteOverRat K) (ι : Ql p ≃+* ℂ) {m : ℕ} (τ : Rep p m) (μ : HTw p) (hm0 : 0 < m) (hlt : m < n)
    (h : RegGeom k K μ τ) (hirr : Irr K τ) : W0.Aut K ι μ τ := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | h2
  · exact L.char K hKn p ι μ τ ((H.kind p 1 k K μ τ hKd).2 (regGeom_iff.1 h).1)
  · exact hFM p m K ι μ τ hK hm0 h ⟨h2, hlt, hirr⟩

theorem irr_over (k : Kind) (hR : WorldLaws W0) (hFM : FontaineMazurBelowRank k n) {K : Fld} (hK : IsCMNumberField₂ K) (ι : Ql p ≃+* ℂ) (π' : W0.C K)
    (w : ℤ) (ρ : Rep p n) (hn : 0 < n) (hrep : IsRep K ρ) (hss : IsSemisimpleOver K ρ) (hunr : IsUnramifiedAlmostEverywhere K ρ) (ha : Alg {π'} w)
    (hmt : FrobeniusSatakeMatch ι {π'} w ρ)
    (hgeo : ∀ (m : ℕ) (σ : Rep p m) (A : Matrix (Fin m) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin m) (Ql p)),
      IsRep K σ → Irr K σ → RegularReciprocity.SemistablePeriodInvariants.CutOut (Gal K : Set AbsGaloisRat) ρ σ A B → ∃ μ, RegGeom k K μ σ) : Irr K ρ := by
  obtain ⟨B, H, -, L, Kc⟩ := hR
  have hKn : Nice K := by obtain ⟨i, c⟩ := hK; exact ⟨i, Or.inr c⟩
  have hKd := isFiniteOverRat_of_nice hKn
  obtain ⟨r, d, σ, hsum, hσ⟩ := (B.bn p n K ρ hKd hrep).2.2.2.1 hss
  have hsumI := (B.bn p n K ρ hKd hrep).2.2.2.2 (Fin r) d σ hsum
  by_contra hirr
  have hr1 : r ≠ 1 := by
    rintro rfl
    have hn' : d 0 = n := by rw [hsumI.2.1]; simp
    exact hirr (irr_of_trace B hKd hn' ρ (σ 0) hrep (hσ 0).2.1 (hσ 0).2.2 fun g hg => by
      simpa using (hsumI.2.2.1 g hg).1)
  have hlt : ∀ i, d i < n := by
    intro i
    have h2 : 1 < Fintype.card (Fin r) := by
      rw [Fintype.card_fin]
      rcases Nat.lt_or_ge 1 r with h | h
      · exact h
      · exfalso
        interval_cases r
        · rw [hsumI.2.1] at hn; simp at hn
        · exact hr1 rfl
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card h2 i
    rw [hsumI.2.1]
    exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hσ j).1 fun _ _ _ => Nat.zero_le _
  have hν : ∀ i, ∃ μ, RegGeom k K μ (σ i) := fun i => by
    obtain ⟨A, B', hc⟩ := RegularReciprocity.SemistablePeriodInvariants.cut_of_sum hsum i
    exact hgeo (d i) (σ i) A B' (hσ i).2.1 (hσ i).2.2 hc
  choose ν hν using hν
  have haut : ∀ i, W0.Aut K ι (ν i) (σ i) := fun i =>
    IrreducibleOverExtension.aut_small k H L hFM hK hKn hKd ι (σ i) (ν i) (hσ i).1 (hlt i) (hν i) (hσ i).2.2
  choose πs ws hmts hwts using haut
  have hw : ∀ i, ws i = w := weight_eq B L Kc hKn ι hsum hrep (fun i => ⟨(hσ i).1, (hσ i).2.1⟩) ha hmt hmts
    (fun i => alg_of_wt ι (hwts i))
  have hmtS : FrobeniusSatakeMatch ι (∑ i, ({πs i} : W0.I K)) w ρ := by
    refine (Kc.s K hKn p ι n w ρ (Fin r) d σ (fun i => {πs i}) hrep hunr fun i => ⟨(hσ i).2.1, (hν i).unr, ?_⟩).2
      fun g hg => (hsumI.2.2.1 g hg).1
    rw [← hw i]; exact hmts i
  have hπ : ({π'} : W0.I K) = ∑ i, ({πs i} : W0.I K) :=
    ((((Kc.m K hKn p ι n {π'} w ρ hrep hunr).2 hmt).2.2.1 _ w hmtS).1 rfl)
  have hr : r = 1 := by
    have := congrArg Multiset.card hπ
    rw [map_sum_card] at this; simpa using this.symm
  exact hr1 hr

end NonPolarizableAndCovers.IrreducibleOverExtension
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers.AutomorphicGeometricCM
open DworkFamily.St RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual NonPolarizableAndCovers.LocalRegularSummand NonPolarizableAndCovers.RegularGeometricOfLocal NonPolarizableAndCovers.IrreducibleOverExtension

theorem geometricInRank_main (k : Kind) (s : Prop) (hk : k = .pcr → s) (n : ℕ) (hR : WorldLaws W0) (hFM : FontaineMazurBelowRank k n) (hT : RegularAlgebraicBaseChange s)
    (hG : ConstituentsRegularOverGoodField s) : GeometricInRank k s n := by
  intro p _ F ι π w ρ hF hrk ha hreg hsph hrep hss hunr hmt
  obtain ⟨K, iK1, iK2, π', P, wt, r, hFK, hBC, hgood, hwt, hsphP, hat, hiso, hloc, hlev⟩ :=
    hT p F ι π w n ρ hF hrk ha hreg hsph hrep hss hunr hmt
  obtain ⟨B, H, hPc, L, Kc⟩ := hR
  have hK : IsCMNumberField₂ K := ⟨iK1, iK2⟩
  have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
  have hKn : Nice K := ⟨iK1, Or.inr iK2⟩
  have hFd := isFiniteOverRat_of_nice hFn
  have hKd := isFiniteOverRat_of_nice hKn
  have hn : 0 < n := hrk ▸ (L.bas F hFn π).1
  have hres := (B.ops p n F ρ hFd hrep).2.2.2.2.2 K hKd hFK
  have hrepK := hres.1
  have hssK := (B.bn p n F ρ hFd hrep).2.2.1 K hKd hFK hss
  have hunrK := hres.2.2.2.1 hunr
  have hmtK : FrobeniusSatakeMatch ι {π'} w ρ := (((Kc.m F hFn p ι n {π} w ρ hrep hunr).2 hmt).2.2.2.1 K {π'} hKn hFK).1 hBC
  have haK : Alg {π'} w := fun j z hz => ha j z (by rw [← L.baseChangeInput F K hFn hKn hFK {π} {π'} hBC j]; exact hz)
  have hgeo : ∀ (m : ℕ) (σ : Rep p m) (A : Matrix (Fin m) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin m) (Ql p)),
      IsRep K σ → Irr K σ → RegularReciprocity.SemistablePeriodInvariants.CutOut (Gal K : Set AbsGaloisRat) ρ σ A B → ∃ μ, RegGeom k K μ σ :=
    fun m σ A B hσr hσi hc => regGeom_of_loc k s hk σ hσr (unr_cut hc hunrK)
      (summand_loc s hG ι P wt r hn hgood hwt hsphP hat hlev ρ hiso σ hσr hσi hc)
  have hirrK := irr_over k ⟨B, H, hPc, L, Kc⟩ hFM hK ι π' w ρ hn hrepK hssK hunrK haK hmtK hgeo
  have hc1 : RegularReciprocity.SemistablePeriodInvariants.CutOut (Gal K : Set AbsGaloisRat) ρ ρ 1 1 :=
    ⟨Matrix.mul_one 1, fun g _ => by simp, fun g _ => by simp⟩
  have hlocρ := summand_loc s hG ι P wt r hn hgood hwt hsphP hat hlev ρ hiso ρ hrepK hirrK hc1
  obtain ⟨μ, hμ⟩ := regGeom_of_loc k s hk ρ hrepK hunrK hlocρ
  have hgF : Geo k F μ ρ := H.desc p n k F K μ ρ hKd hFK hrep (regGeom_iff.1 hμ).1
  refine ⟨μ, regGeom_iff.2 ⟨hgF, (regGeom_iff.1 hμ).2⟩, fun hs Q hQ hpQ j hj => ?_⟩
  have e : localGaloisSubgroup j F Q = localGaloisSubgroup j K Q := Subgroup.ext fun g =>
    ⟨fun hg => ⟨hg.1, hloc hs Q hQ hpQ hg⟩, fun hg => ⟨hg.1, IntermediateField.fixingSubgroup_antitone hFK hg.2⟩⟩
  rw [e]
  exact (hlocρ Q hQ hpQ).1 hs j hj

theorem finD_of_niceC' {F : Fld} (h : IsCMNumberField₂ F) : IsFiniteOverRat F := by
  obtain ⟨i, c⟩ := h; exact isFiniteOverRat_of_nice ⟨i, Or.inr c⟩

end NonPolarizableAndCovers.AutomorphicGeometricCM

namespace NonPolarizableAndCovers
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem geometricCrystallineInduction_holds : GeometricCrystallineInduction := fun n hR hFM hT hG => AutomorphicGeometricCM.geometricInRank_main .pcr True (fun _ => trivial) n hR hFM hT hG

theorem geometricSemistableInduction_holds : GeometricSemistableInduction := fun n hR hFM hT hG => by
  have h := AutomorphicGeometricCM.geometricInRank_main .pst False (fun h => by cases h) n hR hFM hT hG
  refine ⟨h, fun p _ F ι π w ρ hF hrk ha hreg hsph hrep hss hunr hmt => ?_⟩
  obtain ⟨μ, hμ, -⟩ := h p F ι π w ρ hF hrk ha hreg hsph hrep hss hunr hmt
  have hFd : IsFiniteOverRat F := AutomorphicGeometricCM.finD_of_niceC' hF
  exact ⟨μ, regGeom_iff.2 ⟨(hR.2.1.kind p n .pst F μ ρ hFd).2 (regGeom_iff.1 hμ).1, (regGeom_iff.1 hμ).2⟩,
    fun h => h.elim⟩

end NonPolarizableAndCovers
end
end
