import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SplitPairComponents
open UnitaryHarmonicStatements
open LocallySymmetricDeRham.InertSplitComponents (alg_tw alg_eq alg_up locVec)
variable [Rank]
section comp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {w : Pl E}
theorem reindex_val_apply {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b) : (IwahoriModel.VH.reindexGL₃ g).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = g.val a b := by
  simp [IwahoriModel.VH.reindexGL₃]
theorem cmp_val (x : UUa E) (a b) : (unitaryLocalComponent w x).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = AutomorphicRepresentationsGL.ev w (x.1.val a b) := by
  show (IwahoriModel.VH.reindexGL₃ (_root_.ArithmeticGroupCohomology.localComponentGL w x.1)).val _ _ = _
  rw [reindex_val_apply]; rfl
theorem adelicUnitary_ext₂ {x y : UUa E} (h : ∀ w, unitaryLocalComponent w x = unitaryLocalComponent w y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [← cmp_val, ← cmp_val, h w]))
theorem generalLinear_ext_blockIndex {A : Type} [CommRing A] {g g' : GL (Fin (2 * Rank.r)) A} (h : ∀ a b, g.val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = g'.val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)) :
    g = g' := Units.ext (Matrix.ext fun c d => by
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective c
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective d
  exact h a b)
theorem sh_conj {A : Type} [CommRing A] (H : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b) :
    (UnitaryLift.EvenFormMatrix Rank.r A * H * UnitaryLift.EvenFormMatrix Rank.r A) a b = H a.swap b.swap := by
  rw [← Matrix.fromBlocks_toBlocks H]
  rcases a with a | a <;> rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_multiply]
theorem inv_val (x : UUa E) (a b) : (x⁻¹).1.val a b = star (x.1.val b.swap a.swap) := by
  have h : x.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := x.2
  have e : x.1.val * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have e' : (x⁻¹).1.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    have : (x.1⁻¹).val * x.1.val = 1 := Units.inv_mul _
    calc (x⁻¹).1.val = (x.1⁻¹).val * (x.1.val * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by rw [e, Matrix.mul_one]; rfl
      _ = _ := by rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  rw [e', sh_conj]; rfl
theorem ev_star (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev (cP w) (star a) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl (AutomorphicRepresentationsGL.ev w a) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl a
theorem component_conjPlace_eq_one {x : UUa E} (h : unitaryLocalComponent w x = 1) : unitaryLocalComponent (cP w) x = 1 := by
  have h1 : ∀ a b, AutomorphicRepresentationsGL.ev w (x.1.val a b) = (1 : Matrix _ _ (Fv E w)) a b := fun a b => by
    rw [← cmp_val, h]; simp [Matrix.one_apply]
  have : unitaryLocalComponent (cP w) x⁻¹ = 1 := generalLinear_ext_blockIndex fun a b => by
    rw [cmp_val, inv_val, ev_star, h1]
    have e : (b.swap = a.swap) ↔ a = b := by
      rw [(Function.LeftInverse.injective Sum.swap_leftInverse).eq_iff, eq_comm]
    simp [Matrix.one_apply, apply_ite (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl), e]
  simpa using this
theorem component_conjPlace_inv_integral {x : UUa E} (h : SymplecticTransfer.IsIntegralMatrix₃ w (unitaryLocalComponent w x).val) : SymplecticTransfer.IsIntegralMatrix₃ (cP w) (unitaryLocalComponent (cP w) x⁻¹).val := fun c d => by
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective c
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective d
  rw [cmp_val, inv_val, ev_star]
  have := h (IwahoriModel.VH.ix4 b.swap) (IwahoriModel.VH.ix4 a.swap)
  rw [cmp_val] at this
  exact Valued.toNormedField.norm_le_one_iff.2 ((DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) rfl _).le.trans (Valued.toNormedField.norm_le_one_iff.1 this))
theorem component_conjPlace_mem_integralGL {x : UUa E} (h : unitaryLocalComponent w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : unitaryLocalComponent (cP w) x ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) := by
  obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 h
  have a' := component_conjPlace_inv_integral a
  have b' : SymplecticTransfer.IsIntegralMatrix₃ w (unitaryLocalComponent w x⁻¹).val := by rwa [map_inv]
  have := component_conjPlace_inv_integral b'
  rw [inv_inv] at this
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨this, ?_⟩
  rwa [← map_inv]
theorem loc_comm {j} (hj : IsLocalUnitaryEmbedding w j) {x : UUa E} (h : unitaryLocalComponent w x = 1) (z) : Commute (j z) x := adelicUnitary_ext₂ fun u => by
  by_cases e : u = w
  · subst e; simp [h]
  by_cases e' : u = cP w
  · subst e'; simp [component_conjPlace_eq_one h]
  · simp [hj.other z u e e']
end comp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {w : Pl E}
def pW (w : Pl E) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 →* GLv (Fin (2 * Rank.r)) w := MonoidHom.mk' (fun g => SimpleTraceFormula.cp w (u.q.e g.1)) fun a b => by
  show SimpleTraceFormula.cp w (u.q.e (a.1 * b.1)) = _
  simp [map_mul]
abbrev cW (w : Pl E) : GLv (Fin (2 * Rank.r)) w := SimpleTraceFormula.cp w u.q.x₀
theorem localProjection_eq_conj (g) : pW u w g = cW u w * unitaryLocalComponent w (u.ef g) * (cW u w)⁻¹ := u.qe g w
def splitPlaceEmbedding₂ (j : GLv (Fin (2 * Rank.r)) w →* UUa E) : GLv (Fin (2 * Rank.r)) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 :=
  (u.ef.symm.toMulEquiv.toMonoidHom).comp (j.comp (MulAut.conj (cW u w)⁻¹).toMonoidHom)
theorem localInclusion_eq_conj (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (z) : u.ef (splitPlaceEmbedding₂ u j z) = j ((cW u w)⁻¹ * z * cW u w) := by
  show u.ef (u.ef.symm (j (MulAut.conj (cW u w)⁻¹ z))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, MulAut.conj_apply, inv_inv]
theorem localProjection_localInclusion₃ {j} (hj : IsLocalUnitaryEmbedding w j) (z) : pW u w (splitPlaceEmbedding₂ u j z) = z := by
  rw [localProjection_eq_conj, localInclusion_eq_conj, hj.self]; group
theorem place_structure_top {j} (hj : IsLocalUnitaryEmbedding w j) : UnitaryBaseChange.InertHeckeOperators.IsLocalProductDecomposition (⊤ : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (⊤ : Subgroup (GLv (Fin (2 * Rank.r)) w)) (splitPlaceEmbedding₂ u j) (pW u w) where
  pi := localProjection_localInclusion₃ u hj
  comm s c hc := by
    rw [localProjection_eq_conj] at hc
    have h1 : unitaryLocalComponent w (u.ef c) = 1 := by
      have := congrArg (fun t => (cW u w)⁻¹ * t * cW u w) hc
      simpa [mul_assoc] using this
    refine u.ef.injective ?_
    rw [map_mul, map_mul, localInclusion_eq_conj]
    exact (loc_comm hj h1 _).eq
  iJ _ _ := Subgroup.mem_top _
  pJ _ _ := Subgroup.mem_top _
theorem localInclusion_component_eq_one {j} (hj : IsLocalUnitaryEmbedding w j) (z t) (h : t ≠ w) (h' : t ≠ cP w) : SimpleTraceFormula.cp t (u.q.e (splitPlaceEmbedding₂ u j z).1) = 1 := by
  have := localProjection_eq_conj u (w := t) (splitPlaceEmbedding₂ u j z)
  rw [localInclusion_eq_conj, hj.other _ _ h h'] at this
  show pW u t _ = 1
  rw [this]; simp
theorem mapDomain_localInclusion_conj {j} (T : MonoidAlgebra ℂ (GLv (Fin (2 * Rank.r)) w)) :
    MonoidAlgebra.mapDomain (splitPlaceEmbedding₂ u j) (MonoidAlgebra.mapDomain (MulAut.conj (cW u w)).toMonoidHom T) =
      lift u (MonoidAlgebra.mapDomain j T) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero => simp [lift]
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, lift] at *; rw [ha, hb]
  | single g c =>
    simp only [MonoidAlgebra.mapDomain_single, lift]
    congr 1
    show u.ef.symm (j (MulAut.conj (cW u w)⁻¹ (MulAut.conj (cW u w) g))) = _
    simp [MulAut.conj_apply, mul_assoc]
variable {u} in
theorem locEig {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {N : Submodule ℂ M.Y} {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} {j} (hj : IsLocalUnitaryEmbedding w j) (hl : UnitaryTraceFormula.IsSplitLocalComponent u.q M N w ρ)
    (hS : UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible ρ) (hN : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) {y : M.Y} (hy : y ∈ N) (y0 : y ≠ 0) :
    ∃ v : ρ.Y, v ≠ 0 ∧ ∀ (T : MonoidAlgebra ℂ (GLv (Fin (2 * Rank.r)) w)) (c : ℂ),
      M.π.asAlgebraHom (lift u (MonoidAlgebra.mapDomain j T)) y = c • y → ρ.π.asAlgebraHom T v = c • v := by
  obtain ⟨-, f, f0, fN, fe⟩ := hl
  have hf : f ∈ UnitaryBaseChange.UnitaryDescentAscent.IntertwinersAlong ρ M (splitPlaceEmbedding₂ u j) := fun a v => by
    have := fe (splitPlaceEmbedding₂ u j a) (fun t h h' => localInclusion_component_eq_one u hj a t h h') v
    rwa [show SimpleTraceFormula.cp w (u.q.e (splitPlaceEmbedding₂ u j a).1) = a from localProjection_localInclusion₃ u hj a] at this
  obtain ⟨v, v0, hv⟩ := locVec (place_structure_top u hj) hS hN hf f0 fN hy y0
  let c := cW u w
  refine ⟨ρ.π c⁻¹ v, fun e => v0 ?_, fun T s e => ?_⟩
  · have := congrArg (ρ.π c) e
    rw [← Module.End.mul_apply, ← map_mul] at this
    simpa using this
  have h1 := hv (MonoidAlgebra.mapDomain (MulAut.conj c).toMonoidHom T) s (by rw [mapDomain_localInclusion_conj]; exact e)
  have h2 := alg_tw (ρ := ρ) (ρ' := ρ) (MulAut.conj c).toMonoidHom (ρ.π c⁻¹) (fun g x => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp [MulAut.conj_apply, mul_assoc]) T v
  rw [← h2, h1, map_smul]
variable {L : Level ℂ (UUa E)}
variable {u} in
theorem isoK {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) (x : UUa E) (hx : x ∈ L.K) :
    M.π (u.ef.symm x) y = (L.χ ⟨x, hx⟩ : ℂ) • y := by
  have hg : u.ef.symm x ∈ (u.lev L).K := by
    show u.ef (u.ef.symm x) ∈ L.K
    rwa [ContinuousMulEquiv.apply_symm_apply]
  have := hy ⟨_, hg⟩
  have e : (u.lev L).χ ⟨_, hg⟩ = L.χ ⟨x, hx⟩ := by
    show L.χ ⟨u.ef (u.ef.symm x), _⟩ = _
    congr 1
    exact Subtype.ext (ContinuousMulEquiv.apply_symm_apply _ _)
  rw [e] at this
  exact this
theorem lift_sub (a b : MonoidAlgebra ℂ (UUa E)) : lift u (a - b) = lift u a - lift u b := by
  rw [lift, lift, lift, eq_sub_iff_add_eq, ← MonoidAlgebra.mapDomain_add, sub_add_cancel]
theorem lift_one (x : UUa E) (c : ℂ) : lift u (MonoidAlgebra.single x c) = MonoidAlgebra.single (u.ef.symm x) c := by
  simp [lift, MonoidAlgebra.mapDomain_single]
variable {u} in
theorem ideal_kill {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) {x} (hx : x ∈ L.ideal) :
    M.π.asAlgebraHom (lift u x) y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [lift_sub, lift_one, lift_one, map_sub, LinearMap.sub_apply, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, map_one]
    have := isoK hy k.1 k.2
    simp [this]
  | zero => simp [lift]
  | add a b _ _ ha hb =>
    rw [lift, MonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
  | smul c x _ h =>
    rw [smul_eq_mul, lift, MonoidAlgebra.mapDomain_mul u.ef.symm, map_mul, Module.End.mul_apply]
    exact (congrArg _ h).trans (map_zero _)
variable {u} in
theorem grp_eig {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} {j : GLv (Fin (2 * Rank.r)) w →* UUa E} {y : M.Y} {v : ρ.Y}
    (hv : ∀ (T : MonoidAlgebra ℂ (GLv (Fin (2 * Rank.r)) w)) (c : ℂ),
      M.π.asAlgebraHom (lift u (MonoidAlgebra.mapDomain j T)) y = c • y → ρ.π.asAlgebraHom T v = c • v)
    {z} {c : ℂ} (e : M.π (u.ef.symm (j z)) y = c • y) : ρ.π z v = c • v := by
  have := hv (MonoidAlgebra.single z 1) c (by
    rw [MonoidAlgebra.mapDomain_single, lift_one, Representation.asAlgebraHom_single, one_smul]; exact e)
  rwa [Representation.asAlgebraHom_single, one_smul] at this
theorem mem_loc {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {S : Finset (Pl E)} (hJ : ∀ t ∉ S, J t = SymplecticTransfer.IntegralGLSubgroup t (Fin (2 * Rank.r))) {j}
    (hj : IsLocalUnitaryEmbedding w j) (hw : w ∉ S) (hc : cP w ∉ S) {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : j k ∈ unitaryProductLevel₂ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryLocalComponent t (j k) ∈ J t
    by_cases e : t = w
    · subst e; rw [hj.self, hJ t hw]; exact hk
    by_cases e' : t = cP w
    · subst e'
      rw [hJ _ hc]
      exact component_conjPlace_mem_integralGL (by rw [hj.self]; exact hk)
    rw [hj.other k t e e']; exact one_mem _
theorem mem_inert {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {S : Finset (Pl E)} (hJ : ∀ t ∉ S, J t = SymplecticTransfer.IntegralGLSubgroup t (Fin (2 * Rank.r)))
    (hS : ∀ t ∈ S, cP t ≠ t ∧ cP t ∈ S) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)
    (hg : ∀ w, if cP w = w then SimpleTraceFormula.cp w (u.q.e g.1) ∈ UnitaryTraceFormula.Kw w (2 * Rank.r) else SimpleTraceFormula.cp w (u.q.e g.1) = 1) : u.ef g ∈ unitaryProductLevel₂ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryLocalComponent t (u.ef g) ∈ J t
    have e : unitaryLocalComponent t (u.ef g) = (cW u t)⁻¹ * pW u t g * cW u t := by rw [localProjection_eq_conj]; group
    have c0 : cW u t ∈ UnitaryTraceFormula.Kw t (2 * Rank.r) := u.x0 t
    by_cases ct : cP t = t
    · have := hg t
      rw [if_pos ct] at this
      have nS : t ∉ S := fun m => (hS t m).1 ct
      rw [hJ t nS, e]
      exact mul_mem (mul_mem (inv_mem c0) this) c0
    · have := hg t
      rw [if_neg ct] at this
      rw [e, show pW u t g = 1 from this]
      simp
end SplitPairComponents
end AutomorphicCohomology
