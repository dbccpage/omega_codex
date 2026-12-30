import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.CocompactLattice
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.QuotientDatum
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
section cent
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
theorem lattice_discrete (g : Glob G Gf) : Disc (latticeImage g) := fun Q hQ =>
  ((g.disc (g.e.symm '' Q) (hQ.image g.e.symm.continuous)).image g.e).subset (by
    rintro x ⟨hx, γ, hγ, rfl⟩
    exact ⟨γ, ⟨⟨_, hx, g.e.toMulEquiv.symm_apply_apply γ⟩, hγ⟩, rfl⟩)
end cent
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem rat_inj : Function.Injective (rationalToAdelicUnitary₂ E) := fun a b h => by
  have e : a.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = b.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    congrArg (fun x : UUa E => x.1.val) h
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  exact (FaithfulSMul.algebraMap_injective E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (congrFun (congrFun e i) j)
theorem lattice_exists_rational_components {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (γ : latticeImage u.g) : ∃ b : UnitarySubgroupOfUnits u.𝔅, (∀ i, (γ.1.1 i).1 = u.A.gl i b.1) ∧ γ.1.2 = rationalUnitaryInclusion b := by
  obtain ⟨x, hx, e⟩ := γ.2
  obtain ⟨b, h1, h2⟩ := (u.set.mem x).1 hx
  have e' : u.g.e x = γ.1 := e
  rw [e'] at h1 h2
  exact ⟨b, h1, h2⟩
theorem lattice_snd_rational {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (γ : latticeImage u.g) : ∃ y, rationalToAdelicUnitary₂ E y = u.ef γ.1.2 := by
  obtain ⟨b, -, h⟩ := lattice_exists_rational_components u γ
  exact ⟨u.eq b, by rw [h, u.rat]⟩
def piL {l : UnitaryWeight E} (u : UnitaryGroupDatum l) : latticeImage u.g →* UUq E :=
  MonoidHom.mk' (fun γ => (lattice_snd_rational u γ).choose) fun a b => rat_inj (by
    rw [map_mul, (lattice_snd_rational u a).choose_spec, (lattice_snd_rational u b).choose_spec, (lattice_snd_rational u (a * b)).choose_spec]
    exact map_mul u.ef _ _)
theorem latticeToRational_spec {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (γ : latticeImage u.g) : rationalToAdelicUnitary₂ E (piL u γ) = u.ef γ.1.2 := (lattice_snd_rational u γ).choose_spec
theorem latticeToRational_surjective {l : UnitaryWeight E} (u : UnitaryGroupDatum l) : Function.Surjective (piL u) := fun y => by
  let b := u.eq.symm y
  have m : u.g.e.symm (UnitaryTraceFormula.AnisotropicLatticeDatum.gam u.A b) ∈ u.g.Γ := (u.set.mem _).2 ⟨b, fun i => by
    rw [ContinuousMulEquiv.apply_symm_apply]; rfl, by rw [ContinuousMulEquiv.apply_symm_apply]; rfl⟩
  refine ⟨⟨UnitaryTraceFormula.AnisotropicLatticeDatum.gam u.A b, _, m, ContinuousMulEquiv.apply_symm_apply _ _⟩, rat_inj ?_⟩
  rw [latticeToRational_spec]
  show u.ef (rationalUnitaryInclusion b) = _
  rw [u.rat]
  simp [b]
theorem latticeToRational_injective {l : UnitaryWeight E} (u : UnitaryGroupDatum l) : Function.Injective (piL u) := (injective_iff_map_eq_one _).2 fun γ h => by
  obtain ⟨b, h1, h2⟩ := lattice_exists_rational_components u γ
  have e2 : u.ef γ.1.2 = 1 := by rw [← latticeToRational_spec, h, map_one]
  have e3 : γ.1.2 = 1 := u.ef.injective (e2.trans (map_one _).symm)
  have e4 : b = 1 := by
    apply u.eq.injective
    apply rat_inj
    rw [← u.rat, ← h2, e2, map_one, map_one]
  refine Subtype.ext (Prod.ext (funext fun i => Subtype.ext ?_) e3)
  rw [h1, e4]
  simp
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
def wq0 (j : ℕ) (i : Fin Rank.r ⊕ Fin Rank.r) : ℤ :=
  if (Rank.r : ℤ) - j < SymplecticTransfer.wtB Rank.r i then 1 else if SymplecticTransfer.wtB Rank.r i < j - (Rank.r : ℤ) then -1 else 0
def wc0 (c a : Fin (2 * Rank.r)) : ℤ := if a ≤ c then 1 else 0
theorem blockIndex_inl_val₂ (i : Fin Rank.r) : (ix4 (.inl i : UnitaryLift.EvenUnitaryIndex Rank.r)).val = i.val := rfl
theorem blockIndex_inr_val₂ (i : Fin Rank.r) : (ix4 (.inr i : UnitaryLift.EvenUnitaryIndex Rank.r)).val = Rank.r + (Rank.r - (i.val + 1)) := rfl
theorem wt_a (c : Fin (2 * Rank.r)) (hc : c.val + 1 ≤ Rank.r) (p q : Fin Rank.r ⊕ Fin Rank.r)
    (h : wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q) : wc0 c (ix4 p) ≤ wc0 c (ix4 q) := by
  rcases p with i | i <;> rcases q with k | k <;>
    simp only [wq0, wc0, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr, Fin.le_def, blockIndex_inl_val₂, blockIndex_inr_val₂] at h ⊢ <;>
    push_cast at h <;> have hi := i.isLt <;> have hk := k.isLt <;> split_ifs at h ⊢ <;> omega
theorem wt_b (c : Fin (2 * Rank.r)) (hc : c.val + 1 ≤ Rank.r) (p q : Fin Rank.r ⊕ Fin Rank.r)
    (h : wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q) : wc0 c (ix4 q.swap) ≤ wc0 c (ix4 p.swap) := by
  rcases p with i | i <;> rcases q with k | k <;>
    simp only [wq0, wc0, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Fin.le_def, blockIndex_inl_val₂, blockIndex_inr_val₂] at h ⊢ <;>
    push_cast at h <;> have hi := i.isLt <;> have hk := k.isLt <;> split_ifs at h ⊢ <;> omega
section
variable {A : Type} [CommRing A]
theorem swapMatrix_mul_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b) : (UnitaryLift.EvenFormMatrix Rank.r A * M) a b = M a.swap b := by
  rcases a with a | a <;> simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
theorem mul_swapMatrix_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b) : (M * UnitaryLift.EvenFormMatrix Rank.r A) a b = M a b.swap := by
  rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
theorem adj_eq [StarRing A] {Y Yi : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A} (hY : Y * UnitaryLift.EvenFormMatrix Rank.r A * Yᴴ = UnitaryLift.EvenFormMatrix Rank.r A) (hi : Yi * Y = 1) (p q) :
    Y p q = star (Yi q.swap p.swap) := by
  have h1 : UnitaryLift.EvenFormMatrix Rank.r A * Yᴴ = Yi * UnitaryLift.EvenFormMatrix Rank.r A := by
    calc _ = Yi * (Y * UnitaryLift.EvenFormMatrix Rank.r A * Yᴴ) := by simp only [← Matrix.mul_assoc, hi, Matrix.one_mul]
      _ = _ := by rw [hY]
  have := congrFun (congrFun h1 q.swap) p
  rw [swapMatrix_mul_apply, mul_swapMatrix_apply, Sum.swap_swap, Matrix.conjTranspose_apply] at this
  rw [← this, star_star]
end
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ent (v : Pl E) (y : UUa E) (a b) : AutomorphicRepresentationsGL.ev v (y.1.val a b) = (unitaryLocalComponent v y).val (ix4 a) (ix4 b) := by
  show AutomorphicRepresentationsGL.ev v (y.1.val a b) = (y.1.val.map (AutomorphicRepresentationsGL.ev v)) (ix4.symm (ix4 a)) (ix4.symm (ix4 b))
  simp
theorem one_ent (v : Pl E) (p q : UnitaryLift.EvenUnitaryIndex Rank.r) :
    AutomorphicRepresentationsGL.ev v ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) p q) = (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E v)) (ix4 p) (ix4 q) := by
  by_cases e : p = q
  · subst e; simp
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun h => e (ix4.injective h)), map_zero]
theorem rad_of (y : UUa E) {w : Pl E} {c : Fin (2 * Rank.r)} (hc : c.val + 1 ≤ Rank.r) (hy : unitaryLocalComponent w y ∈ MaximalUnipotentRadical w c)
    (ho : ∀ v, v ≠ w → v ≠ cP w → unitaryLocalComponent v y = 1) (p q : UnitaryLift.EvenUnitaryIndex Rank.r) (h : wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q) :
    y.1.val p q = (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) p q := by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  rw [one_ent, ent]
  by_cases e : v = w
  · subst e
    exact SymplecticTransfer.mem_unipotentRadicalGL.1 hy _ _ (wt_a c hc p q h)
  by_cases e' : v = cP w
  · subst e'
    have hu : y.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := y.2
    have i1 : (y⁻¹).1.val * y.1.val = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    have e3 : ∀ t : AutomorphicRepresentationsGL.FiniteAdeles₄ E, AutomorphicRepresentationsGL.ev (cP w) (star t) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w t) := fun t => DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl t
    rw [← ent, adj_eq hu i1 p q, e3, ent, map_inv]
    have := SymplecticTransfer.mem_unipotentRadicalGL.1 (inv_mem hy) _ _ (wt_b c hc p q h)
    rw [show ((unitaryLocalComponent w y)⁻¹).val (ix4 q.swap) (ix4 p.swap) = _ from this]
    by_cases e2 : p = q
    · subst e2; simp
    · have n1 : ix4 q.swap ≠ ix4 p.swap := fun h' => e2 (Sum.swap_leftInverse.injective (ix4.injective h')).symm
      rw [Matrix.one_apply_ne n1, Matrix.one_apply_ne (fun h' => e2 (ix4.injective h')), map_zero]
  · rw [ho v e e']; rfl
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem re_one {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (x : u.g.H) (h1 : (u.g.e x).1 = 1) (i) :
    (reindexGL₃ (u.eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) = 1 := by
  have e := u.inf x i
  rw [h1] at e
  have e' : (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) = u.c.val * (reindexGL₃ (u.eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) * (u.c⁻¹).val := e
  have e2 := congrArg (fun M => (u.c⁻¹).val * M * u.c.val) e'
  simpa [Matrix.mul_assoc, ← Units.val_mul] using e2.symm
theorem mem_rad {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (x : u.g.H) (h1 : (u.g.e x).1 = 1) {w : Pl E} {c : Fin (2 * Rank.r)} (hc : c.val + 1 ≤ Rank.r)
    (hy : unitaryLocalComponent w (u.ef (u.g.e x).2) ∈ MaximalUnipotentRadical w c) (ho : ∀ v, v ≠ w → v ≠ cP w → unitaryLocalComponent v (u.ef (u.g.e x).2) = 1) :
    u.eH x ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ (c.val + 1)) := by
  refine UnitaryWhittaker.mem_unipotentRadical_iff.2 fun p q h => ?_
  have hf := u.fin x
  have e2 := rad_of _ hc hy ho p q h
  rw [hf] at e2
  refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) ?_
  · exact absurd v.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · have r := re_one u x h1 (u.pl.symm v)
    rw [Equiv.apply_symm_apply] at r
    have r2 := congrFun (congrFun r (ix4 p)) (ix4 q)
    have r3 : LocalHarmonicAnalysis.FlathNumberField.eC v (UnitaryLift.mat (u.eH x) p q) = (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) (ix4 p) (ix4 q) := by
      rw [← r2]
      show _ = LocalHarmonicAnalysis.FlathNumberField.eC v ((u.eH x).1.val (ix4.symm (ix4 p)) (ix4.symm (ix4 q)))
      simp [UnitaryLift.mat]
    refine r3.trans ?_
    by_cases e : p = q
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun h' => e (ix4.injective h'))]; rfl
  · refine e2.trans ?_
    by_cases e : p = q
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e]; rfl
theorem step_e {H G Gf : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group Gf] [TopologicalSpace Gf]
    (e : H ≃ₜ* G × Gf) {Y : H} {J : Gf} (eY : e Y = (1, J)) (a : H) : e (a * Y) = ((e a).1, (e a).2 * J) := by
  rw [map_mul, eY]
  exact Prod.ext (mul_one _) rfl
set_option maxHeartbeats 1000000 in
theorem cusp_lev {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {w : Pl E} (hT : TypeAt L w) : CuspLev (u.lev L) u.g := by
  obtain ⟨j, hj, hx⟩ := hT
  intro f hf hΓ hL U hU ν E' hq gg
  have lcU : LocallyCompactSpace U := (u.g.closed U hU).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨U', ⟨j', h1, h2, rfl⟩, rfl⟩ := (u.rad U).1 hU
  have h2' : j' ≤ Rank.r := h2
  let c : Fin (2 * Rank.r) := ⟨j' - 1, by omega⟩
  have hc : c.val + 1 ≤ Rank.r := by show j' - 1 + 1 ≤ Rank.r; omega
  have hcj : c.val + 1 = j' := by show j' - 1 + 1 = j'; omega
  obtain ⟨x, h, hxN, hne⟩ := hx (unitaryLocalComponent w (u.ef (u.g.e gg).2))⁻¹ c ⟨⟨2 * Rank.r - 1, by omega⟩, by show j' - 1 < 2 * Rank.r - 1; omega⟩
  rw [inv_inv] at hxN
  let J : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 := u.ef.symm (j x)
  have eJ : u.ef J = j x := u.ef.apply_symm_apply _
  let Y : u.g.H := u.g.e.symm (1, J)
  have eY : u.g.e Y = (1, J) := u.g.e.apply_symm_apply _
  let n : u.g.H := gg * Y * gg⁻¹
  have en : u.g.e n = u.g.e gg * (1, J) * (u.g.e gg)⁻¹ := by simp only [n, map_mul, map_inv, eY]
  have en1 : (u.g.e n).1 = 1 := by rw [en]; simp
  have en2 : u.ef (u.g.e n).2 = u.ef (u.g.e gg).2 * j x * (u.ef (u.g.e gg).2)⁻¹ := by
    rw [en]; simp [map_mul, map_inv, eJ]
  have hn : n ∈ (UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom := by
    have := mem_rad u n en1 (w := w) (c := c) hc (by
      rw [en2, map_mul, map_mul, map_inv, hj.self]; exact hxN) (fun v a b => by
      rw [en2, map_mul, map_mul, map_inv, hj.other x v a b]; simp)
    rwa [hcj] at this
  have hJ : J ∈ (u.lev L).K := by
    show u.ef J ∈ L.K
    rw [eJ]; exact h
  refine hq.integral_eq_zero (f := fun v => f (u.g.e (v.1 * gg))) (x := ⟨n, hn⟩)
    (c := ((u.lev L).χ ⟨J, hJ⟩ : ℂ)) (fun γ hγ v => ?_) ?_ (fun v => ?_)
  · have m : u.g.e γ.1 ∈ latticeImage u.g := ⟨γ.1, hγ, rfl⟩
    have := hΓ _ m (u.g.e (v.1 * gg))
    simpa only [Subgroup.coe_mul, mul_assoc, map_mul] using this
  · intro e1
    apply hne
    have e2 : (u.lev L).χ ⟨J, hJ⟩ = 1 := Units.ext e1
    have e3 : (⟨j x, h⟩ : L.K) = u.ef.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨J, hJ⟩ := Subtype.ext eJ.symm
    rw [e3]
    exact e2
  · have e5 : v.1 * n * gg = v.1 * gg * Y := by simp only [n, mul_assoc, inv_mul_cancel, mul_one]
    exact (congrArg f ((congrArg u.g.e e5).trans (step_e u.g.e eY _))).trans (hL ⟨J, hJ⟩ (u.g.e (v.1 * gg)))
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
section cont
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ent_c (y : UUa E) (w : Pl E) (a b : Fin (2 * Rank.r)) : (unitaryLocalComponent (cP w) y).val a b =
    UnitaryLift.cL rfl (((unitaryLocalComponent w y)⁻¹).val (ix4 (ix4.symm b).swap) (ix4 (ix4.symm a).swap)) := by
  have hu : y.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := y.2
  have i1 : (y⁻¹).1.val * y.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have e3 : ∀ t : AutomorphicRepresentationsGL.FiniteAdeles₄ E, AutomorphicRepresentationsGL.ev (cP w) (star t) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w t) := fun t => DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl t
  have := ent (cP w) y (ix4.symm a) (ix4.symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  rw [← this, adj_eq hu i1, e3, ent, map_inv]
theorem j_cont {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) : Continuous j := by
  have cG : Continuous fun g : GLv (Fin (2 * Rank.r)) w => unitaryLocalComponent (cP w) (j g) := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
    · show Continuous fun g => (unitaryLocalComponent (cP w) (j g)).val a b
      simp only [ent_c, hj.self]
      exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_coe_inv.matrix_elem _ _)
    · show Continuous fun g => (unitaryLocalComponent (cP w) (j g))⁻¹.val a b
      simp only [← map_inv, ent_c, hj.self, inv_inv]
      exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_val.matrix_elem _ _)
  have e : (fun g => rU (j g)) = fun g => (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g).2 * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL (cP w) (unitaryLocalComponent (cP w) (j g))).2 := funext fun g => by
    refine AutomorphicRepresentationsGL.Loc.gl_ext fun v => ?_
    rw [localComponent_unitaryEmbedding, map_mul]
    by_cases h1 : v = w
    · subst h1
      rw [hj.self, AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hw.symm, mul_one]
    by_cases h2 : v = cP w
    · subst h2
      rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h1, one_mul]
    · rw [hj.other g v h1 h2, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h1, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h2, one_mul]
  refine isClosedEmbedding_unitaryEmbedding.isInducing.continuous_iff.2 ?_
  show Continuous fun g => rU (j g)
  rw [e]
  exact (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)).mul ((continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (cP w))).comp cG)
end cont
theorem isMulRightInvariant_of_map {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y] (φ : X ≃ₜ* Y) (ν : Measure X)
    (h : (ν.map φ).IsMulRightInvariant) : ν.IsMulRightInvariant := ⟨fun g => by
  let m := φ.toHomeomorph.toMeasurableEquiv
  have e : (ν.map φ).map (· * φ g) = ν.map φ := Measure.IsMulRightInvariant.map_mul_right_eq_self (φ g)
  apply m.map_measurableEquiv_injective
  show Measure.map φ (ν.map (· * g)) = Measure.map φ ν
  have mφ : Measurable φ := m.measurable
  rw [Measure.map_map mφ (measurable_mul_const g)]
  have c : φ ∘ (· * g) = (· * φ g) ∘ φ := funext fun x => map_mul φ x g
  rw [c, ← Measure.map_map (measurable_mul_const _) mφ]
  exact e⟩
theorem parabolicWeight_swap (j : ℕ) (h1 : j ≤ Rank.r) (h2 : 1 ≤ j) : ∀ i : Fin Rank.r ⊕ Fin Rank.r, wq0 j i.swap = -wq0 j i := by
  intro i
  rcases i with i | i <;> simp only [wq0, SymplecticTransfer.wtB, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr] <;>
    have hi := i.isLt <;> split_ifs <;> omega
theorem parabolicWeight_mono (j : ℕ) (h1 : j ≤ Rank.r) (h2 : 1 ≤ j) :
    ∀ a b : Fin Rank.r ⊕ Fin Rank.r, SymplecticTransfer.wtB Rank.r a ≤ SymplecticTransfer.wtB Rank.r b → wq0 j a ≤ wq0 j b := by
  intro a b h
  simp only [wq0]
  split_ifs <;> omega
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem radicalEquiv_mem {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (R : Subgroup (AdelicUnitaryGroup E)) (y : R) : u.eH.symm y.1 ∈ R.comap u.eH.toMulEquiv.toMonoidHom := by
  show u.eH (u.eH.symm y.1) ∈ R
  rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2
def radicalEquiv {l : UnitaryWeight E} (u : UnitaryGroupDatum l) (R : Subgroup (AdelicUnitaryGroup E)) : (R.comap u.eH.toMulEquiv.toMonoidHom) ≃ₜ* R :=
  { toFun := fun x => ⟨u.eH x.1, x.2⟩
    invFun := fun y => ⟨u.eH.symm y.1, radicalEquiv_mem u R y⟩
    left_inv := fun x => Subtype.ext (u.eH.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (u.eH.apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul u.eH _ _)
    continuous_toFun := Continuous.subtype_mk (u.eH.continuous.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (u.eH.symm.continuous.comp continuous_subtype_val) _ }
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
section pull
variable {Gf 𝒢 : Type} [Group Gf] [Group 𝒢]
theorem monoidAlgebra_mapDomain_mul (f : 𝒢 →* Gf) (x y : MonoidAlgebra ℂ 𝒢) :
    MonoidAlgebra.mapDomain f (x * y) = MonoidAlgebra.mapDomain f x * MonoidAlgebra.mapDomain f y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, MonoidAlgebra.mapDomain_add, ha, hb]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add, MonoidAlgebra.mapDomain_add, ha, hb]
    | single h d => simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single]
theorem monoidAlgebra_mapDomain_sub (f : 𝒢 → Gf) (x y : MonoidAlgebra ℂ 𝒢) :
    MonoidAlgebra.mapDomain f (x - y) = MonoidAlgebra.mapDomain f x - MonoidAlgebra.mapDomain f y := by
  have h := MonoidAlgebra.mapDomain_add (R := ℂ) f (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
theorem mapDomain_mapDomain_of_leftInverse (f : 𝒢 → Gf) (g : Gf → 𝒢) (h : ∀ x, g (f x) = x) (x : MonoidAlgebra ℂ 𝒢) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb]
  | single a c => simp [MonoidAlgebra.mapDomain_single, h]
variable [TopologicalSpace Gf] [TopologicalSpace 𝒢] (e : Gf ≃ₜ* 𝒢) {L : ArithmeticGroupCohomology.Level ℂ 𝒢}
theorem mapDomain_symm_mem_pullLev_ideal {x : MonoidAlgebra ℂ 𝒢} (hx : x ∈ L.ideal) :
    MonoidAlgebra.mapDomain e.symm x ∈ (pullLev e.toMulEquiv.toMonoidHom L).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have m : e.symm k.1 ∈ (pullLev e.toMulEquiv.toMonoidHom L).K := by
      show e (e.symm k.1) ∈ L.K
      rw [ContinuousMulEquiv.apply_symm_apply]; exact k.2
    have c : e.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨_, m⟩ = k := Subtype.ext (e.apply_symm_apply _)
    refine Ideal.subset_span ⟨⟨_, m⟩, ?_⟩
    rw [monoidAlgebra_mapDomain_sub, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    show _ - MonoidAlgebra.single 1 ((L.χ (e.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨_, m⟩)).val) = _
    rw [c]
  | zero => simp
  | add x y _ _ hx hy => rw [MonoidAlgebra.mapDomain_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul]
    have := monoidAlgebra_mapDomain_mul e.symm.toMulEquiv.toMonoidHom a x
    exact (this ▸ Ideal.mul_mem_left _ _ hx)
theorem mapDomain_mem_ideal_of_mem_pullLev {x : MonoidAlgebra ℂ Gf} (hx : x ∈ (pullLev e.toMulEquiv.toMonoidHom L).ideal) :
    MonoidAlgebra.mapDomain e x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨e.toMulEquiv.toMonoidHom.subgroupComap L.K k, ?_⟩
    rw [monoidAlgebra_mapDomain_sub, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [MonoidAlgebra.mapDomain_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul]
    have := monoidAlgebra_mapDomain_mul e.toMulEquiv.toMonoidHom a x
    exact (this ▸ Ideal.mul_mem_left _ _ hx)
variable {T : Type} [CommRing T] [Algebra ℂ T]
def pullAct (a : L.Act T) : (pullLev e.toMulEquiv.toMonoidHom L).Act T where
  op t := MonoidAlgebra.mapDomain e.symm (a.op t)
  mem t x hx := by
    have h1 := mapDomain_symm_mem_pullLev_ideal e (a.mem t _ (mapDomain_mem_ideal_of_mem_pullLev e hx))
    have h2 := monoidAlgebra_mapDomain_mul e.symm.toMulEquiv.toMonoidHom (MonoidAlgebra.mapDomain e x) (a.op t)
    have h3 : MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e x) = x := mapDomain_mapDomain_of_leftInverse _ _ (fun y => e.symm_apply_apply y) x
    have h4 : MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e x * a.op t) = x * MonoidAlgebra.mapDomain e.symm (a.op t) :=
      h2.trans (congrArg (· * _) h3)
    exact h4 ▸ h1
  add s t := by
    have h1 := mapDomain_symm_mem_pullLev_ideal e (a.add s t)
    rwa [monoidAlgebra_mapDomain_sub, MonoidAlgebra.mapDomain_add] at h1
  mul s t := by
    have h1 := mapDomain_symm_mem_pullLev_ideal e (a.mul s t)
    rw [monoidAlgebra_mapDomain_sub] at h1
    have h2 := monoidAlgebra_mapDomain_mul e.symm.toMulEquiv.toMonoidHom (a.op s) (a.op t)
    exact (h2 ▸ h1)
  alg s := by
    have h1 := mapDomain_symm_mem_pullLev_ideal e (a.alg s)
    rw [monoidAlgebra_mapDomain_sub] at h1
    have h2 : MonoidAlgebra.mapDomain e.symm (algebraMap ℂ (MonoidAlgebra ℂ 𝒢) s) = algebraMap ℂ (MonoidAlgebra ℂ Gf) s := by
      simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.mapDomain_single]
    rwa [h2] at h1
theorem tr_lin {N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] (F : N →ₗ[ℂ] N')
    (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) : ArithmeticGroupCohomology.transl N' t (fun y => F (f y)) g = F (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
theorem tr_comp {N : Type} [AddCommGroup N] [Module ℂ N] (p : 𝒢 →* Gf) (t : MonoidAlgebra ℂ 𝒢) (f : Gf → N) (y : 𝒢) :
    ArithmeticGroupCohomology.transl N t (fun y => f (p y)) y = ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain p t) f (p y) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, MonoidAlgebra.mapDomain_add]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.mapDomain_single]
variable {δ D : Type} [Fintype δ] [DecidableEq δ] [Fintype D] [DecidableEq D]
  (P : Matrix δ D ℂ) (P' : Matrix D δ ℂ) (h1 : P * P' = 1) (h2 : P' * P = 1) (a : L.Act T)
include h1 h2
def fnE : ArithmeticGroupCohomology.Fn (pullAct e a) (δ → ℂ) ≃ₗ[T] ArithmeticGroupCohomology.Fn a (D → ℂ) where
  toFun f := ⟨fun g => P'.mulVecLin (f.val (e.symm g)), fun k g => by
    have m : e.symm k.1 ∈ (pullLev e.toMulEquiv.toMonoidHom L).K := by
      show e (e.symm k.1) ∈ L.K
      rw [ContinuousMulEquiv.apply_symm_apply]; exact k.2
    have c : e.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨_, m⟩ = k := Subtype.ext (e.apply_symm_apply _)
    have := f.2 ⟨_, m⟩ (e.symm g)
    show P'.mulVecLin (f.val (e.symm (g * k.1))) = _
    rw [map_mul]
    refine (congrArg P'.mulVecLin this).trans ?_
    show P'.mulVecLin ((L.χ (e.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨_, m⟩)).val • f.val (e.symm g)) = _
    rw [c, map_smul]⟩
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add P'.mulVecLin _ _
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show P'.mulVecLin (ArithmeticGroupCohomology.transl _ (MonoidAlgebra.mapDomain e.symm (a.op t)) f.val (e.symm g)) =
      ArithmeticGroupCohomology.transl _ (a.op t) (fun y => P'.mulVecLin (f.val (e.symm y))) g
    rw [tr_lin P'.mulVecLin (a.op t) (fun y => f.val (e.symm y)) g]
    exact congrArg _ (tr_comp e.symm.toMulEquiv.toMonoidHom (a.op t) f.val g).symm
  invFun f := ⟨fun y => P.mulVecLin (f.val (e y)), fun k y => by
    have := f.2 (e.toMulEquiv.toMonoidHom.subgroupComap L.K k) (e y)
    show P.mulVecLin (f.val (e (y * k.1))) = _
    rw [map_mul]
    refine (congrArg P.mulVecLin this).trans ?_
    rw [map_smul]
    rfl⟩
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun y => by
    show P.mulVecLin (P'.mulVecLin (f.val (e.symm (e y)))) = _
    rw [e.symm_apply_apply]
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1]
  right_inv f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show P'.mulVecLin (P.mulVecLin (f.val (e (e.symm g)))) = _
    rw [e.apply_symm_apply]
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2]
theorem coh_pull (hC : CohIso) {Γ Γ₀ : Type} [Group Γ] [Group Γ₀] (ι : Γ →* Gf) (ι₀ : Γ₀ →* 𝒢) (π : Γ ≃* Γ₀)
    (hι : ∀ γ, ι₀ (π γ) = e (ι γ)) (W : Γ →* Matrix δ δ ℂ) (W₀ : Γ₀ →* Matrix D D ℂ)
    (hW : ∀ γ, W γ * P = P * W₀ (π γ)) (k : ℕ) :
    Nonempty (coefficientCohomology (pullAct e a) (matRep W) ι k ≃ₗ[T] coefficientCohomology a (matRep W₀) ι₀ k) := by
  refine hC.1 T Γ Γ₀ π (coefficientModule (pullAct e a) (matRep W) ι) (coefficientModule a (matRep W₀) ι₀) (fnE e P P' h1 h2 a) (fun γ x => ?_) k
  have hP : P' * W γ = W₀ (π γ) * P' := by
    calc P' * W γ = P' * W γ * (P * P') := by rw [h1, Matrix.mul_one]
      _ = P' * (W γ * P) * P' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have key : ∀ x : ArithmeticGroupCohomology.Fn (pullAct e a) (δ → ℂ), fnE e P P' h1 h2 a (coefficientRepresentation (pullAct e a) (matRep W) ι γ x) =
      coefficientRepresentation a (matRep W₀) ι₀ (π γ) (fnE e P P' h1 h2 a x) := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
    show P' *ᵥ (W γ *ᵥ x.val ((ι γ)⁻¹ * e.symm g)) = W₀ (π γ) *ᵥ (P' *ᵥ x.val (e.symm ((ι₀ (π γ))⁻¹ * g)))
    rw [hι, map_mul, map_inv, e.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP]
  exact key x
end pull
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem coh_u (hC : CohIso) (u : UnitaryGroupDatum l) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (k : ℕ) :
    Nonempty (latticeCoefficientCohomology u.w (latticeImage u.g) (pullAct u.ef a) k ≃ₗ[T] coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k) := by
  refine Exists.elim u.cf fun P k1 => Exists.elim k1 fun P' k2 => ?_
  refine coh_pull u.ef P P' k2.1 k2.2.1 a hC _ _ (MulEquiv.ofBijective (piL u) ⟨latticeToRational_injective u, latticeToRational_surjective u⟩) (fun γ => latticeToRational_spec u γ) _ _ (fun γ => ?_) k
  obtain ⟨b, e1, e2⟩ := lattice_exists_rational_components u γ
  have e3 : piL u γ = u.eq b := rat_inj (by rw [latticeToRational_spec, ← u.rat, ← e2])
  show u.w.W γ.1.1 * P = P * l.ρ (piL u γ)
  rw [e3]
  exact k2.2.2 _ b e1
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryQuotientWeight
variable [IwahoriModel.Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
def weightOfDatum (u : UnitaryGroupDatum l) : UnitaryTraceFormula.AlgebraicWeight₂ u.A where
  a := l.a
  anti := l.anti
  cj := l.cj
  d := fun i => l.d (u.pl i)
  ξ := fun i => l.ξ (u.pl i)
  hw := fun i => by rw [u.emb.2 i]; exact l.hw (u.pl i)
theorem weightOfDatum_chi (u : UnitaryGroupDatum l) : (weightOfDatum u).χ = u.A.chi fun i x => (l.ξ (u.pl i) x).trace := rfl
theorem weightOfDatum_wt (u : UnitaryGroupDatum l) : UnitaryTraceFormula.wt (weightOfDatum u) = fun i => l.a (AutomorphicRepresentationsGL.coE i) := rfl
theorem s_eq (u : UnitaryGroupDatum l) (h : Nonempty u.ι) : u.S.s = 1 := by
  rcases u.S.hs with e | e
  · exact e
  exfalso
  obtain ⟨i⟩ := h
  have d := (hasDerivAt_pi.1 (u.S.act_Y i)) i
  have ev : ∀ t, u.S.ex (u.S.Y i) t = u.S.ex (u.S.Y i) (-t) := fun t => by
    have := u.S.θY i t
    rw [u.set.θ, e] at this
    simpa using this
  simp only [Pi.single_eq_same] at d
  have d' : HasDerivAt (fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i) 1 (-0) := by simpa using d
  have d2 := HasDerivAt.comp (0 : ℝ) d' (hasDerivAt_neg 0)
  have e3 : ((fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i) ∘ Neg.neg) = fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i :=
    funext fun t => by simp only [Function.comp, ← ev]
  rw [e3] at d2
  have := d.unique d2
  norm_num at this
theorem zero_of {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i : M.Y →ₗ[ℂ] (Finset u.ι × u.δ → u.g.π.E)}
    {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} (r : HarmonicRepresentatives u.w u.g i h) {y k} (hk : HasFormDegree k (h y)) (p : Finset u.ι × u.δ)
    (hp : p.1.card ≠ k) : i y p = 0 := by
  obtain ⟨φ, e, hφ⟩ := r.rep y p
  have : φ = 0 := Subtype.ext (funext fun x => (hφ x).trans (hk _ _ hp))
  rw [this, map_zero] at e
  exact e.symm
theorem sign_eq {u : UnitaryGroupDatum l} {M i I h} (H : u.IsHarmonicModule M i I h) (hne : Nonempty u.ι) (y k) (hk : HasFormDegree k (h y)) :
    I y = (-1 : ℂ) ^ k • y :=
  LocallySymmetricDeRham.ReindexWeightContinuity.sign_gen u.g u.w u.θ (s_eq u hne) u.one H.harm k y fun p hp => zero_of H.rep hk p hp
theorem endoscopicTerm_eq_zero_of_cuspLoc {N : ℕ} (h0 : UnitaryTraceFormula.LocalInputs₃) (hEu : UnitaryTraceFormula.OrbitalEulerProduct₂) (hT : UnitaryTraceFormula.TestFunctionTransfer) (hTr : UnitaryTraceFormula.Trans) (W : UnitaryTraceComparison.Half E) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : UnitaryTraceFormula.IsSplittingCharacter μ)
    (hB : UnitaryTraceFormula.Big E N) {a : ℕ} (ha : 0 < a) (hb : a < N) (l : UnitaryTraceFormula.Wt E N) (τ : UnitaryTraceFormula.ProductTestFunction₅ E N)
    (hr : ∃ u ∈ W.W, UnitaryTraceFormula.SupportedOnRegularSemisimple (τ.f u)) (hc : ∃ w ∈ W.W, CuspLoc (τ.f w)) : UnitaryTraceFormula.EndoscopicKappaSum W a l τ = 0 := by
  obtain ⟨b, hb', rfl⟩ : ∃ b, 0 < b ∧ N = a + b := ⟨N - a, by omega, by omega⟩
  exact LocallySymmetricDeRham.ReindexWeightContinuity.endoscopicTerm_eq_zero_of_regular_of_cuspidal h0 hEu hT hTr W hμ hB ha hb' l τ hr hc
theorem sum_range_eq_extreme_terms_mul {I : Type} [Fintype I] {N : ℕ} (hN : 0 < N) (p : I → ℕ) (f : ℕ → ℂ) (hf : ∀ a, 0 < a → a < N → f a = 0)
    (c : ℂ) (h0 : f 0 = c) (h4 : f N = c) :
    ∑ a ∈ Finset.range (N + 1), (∏ i, (UnitaryTraceFormula.cS N a (p i) : ℂ)) * f a =
      ((∏ i, (UnitaryTraceFormula.cS N 0 (p i) : ℂ)) + ∏ i, (UnitaryTraceFormula.cS N N (p i) : ℂ)) * c := by
  rw [Finset.sum_eq_add (a := 0) (b := N) hN.ne (fun a _ h => ?_) (by simp) (by simp), h0, h4]
  · ring
  · rw [hf a (by omega) (by have := Finset.mem_range.1 ‹_›; omega), mul_zero]
end UnitaryQuotientWeight
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open UnitaryQuotientWeight
theorem unitarySupertraceFormula_holds [IwahoriModel.Rank] : UnitarySupertraceFormula := by
  intro h1 hGeo hlef hOk hCoh hTM hLoc E _ _ bs l u M i I h H
  obtain ⟨h0, hHL, hTRF, hSEP, hBOX, hHCT, hEU, hLocalTraceProperties, hIND, hPOS, hFR, hGPK, hGD, hMU, hCnt, hTr, hHp, hSys, hStrongMultiplicityOneSplit, hTwi, -, -⟩ := h1
  have hU : UnitaryLift.Unr E := bs.1.1
  have hcard : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by have := bs.2.2; omega
  have hr : 0 < IwahoriModel.Rank.r := IwahoriModel.Rank.pos
  have hne : Nonempty u.ι := by
    apply Fintype.card_pos_iff.1
    rw [u.dim]
    exact Nat.mul_pos (Nat.mul_pos two_pos (pow_pos hr 2)) hcard
  refine ⟨sign_eq H hne, ((∏ i, (UnitaryTraceFormula.cS (2 * IwahoriModel.Rank.r) 0 (u.A.p i) : ℂ)) + ∏ i, (UnitaryTraceFormula.cS (2 * IwahoriModel.Rank.r) (2 * IwahoriModel.Rank.r) (u.A.p i) : ℂ)) / 2,
    fun W τ hreg hcu => ?_⟩
  have hN : 0 < 2 * IwahoriModel.Rank.r := by omega
  have hSo := h0.2.2.2.2.1
  have SA : SoftAt u.A := hSo E u.𝔅 (2 * IwahoriModel.Rank.r) u.A hN
  have hS : SimpleTraceFormula.Soft E (2 * IwahoriModel.Rank.r) := h0.2.2.2.1 E (2 * IwahoriModel.Rank.r)
  obtain ⟨-, -, lgH, lgF, -, lpF, -⟩ := id SA
  have := ConjSelfDualComponents.locallyCompactGroup_archLinear u.A
  obtain ⟨prp, fin⟩ := h0.2.2.2.2.2 h0.2.2.2.1 hSo E (2 * IwahoriModel.Rank.r) u.𝔅 u.A u.q hN
  obtain ⟨u0, hu0, hur⟩ := hreg
  have hlcc := LocallySymmetricDeRham.ReindexWeightContinuity.unitaryGroup_locallyCompact u.q hS SA W τ
  obtain ⟨V, hV, hKV, hgeo⟩ := (hGeo hlef hSo E u.𝔅 (2 * IwahoriModel.Rank.r) u.A hN prp fin _ u.ι u.κ u.δ).2 u.g u.S u.w _ u.set
    (fun x => UnitaryTraceFormula.fG W τ (u.q.e x)) hlcc (fun b x hb => UnitaryTraceFormula.DefiniteSpectralSide.reg_of u.q b x u0 (hur _ (UnitaryTraceFormula.DefiniteSpectralSide.local_ne_zero_of_productTestFunction_ne_zero₂ hS hu0 hb)))
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := H.tr V hV hKV
  have pk := eulerPoincare_continuous_hasCompactSupport u.w hΦ (1 : u.A.ArchimedeanUnitaryProduct)⁻¹
  have key := (hid _ hlcc (((hOk hCoh h0 hTM hLoc E hU l u).1 _ W τ pk.1 pk.2 hcu))).symm.trans (hgeo Φ hΦ hsupp)
  rw [key, ← weightOfDatum_chi u]
  have := u.g.hf
  rw [hCnt E (2 * IwahoriModel.Rank.r) u.𝔅 u.A u.q hN hU u.emb.1 (weightOfDatum u) u.g.μf inferInstance inferInstance W τ, weightOfDatum_wt]
  obtain ⟨μ, hμ⟩ := hMU E hU
  obtain ⟨s0, s4⟩ := (hTr E W).1 (2 * IwahoriModel.Rank.r) hU (fun i => l.a (AutomorphicRepresentationsGL.coE i)) τ
  rw [sum_range_eq_extreme_terms_mul hN u.A.p (fun a => UnitaryTraceFormula.EndoscopicKappaSum W a (fun i => l.a (AutomorphicRepresentationsGL.coE i)) τ)
    (fun a ha hb => endoscopicTerm_eq_zero_of_cuspLoc h0 hEU hTRF hTr W hμ bs.1 ha hb _ τ ⟨u0, hu0, hur⟩ hcu) _ s0 s4]
  ring
end AutomorphicCohomology
end
end
