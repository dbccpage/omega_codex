import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace TraceDualBasis
variable (E : PadicCoeffField p)

abbrev dE : ℕ := Module.finrank ℤ_[p] (OE E)
def oE : OE E →ₗ[ℤ_[p]] E where
  toFun x := ⟨x.1, x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_integersEmbedding (x : OE E) : ((oE E x : E) : Qp p) = x := rfl

variable [FiniteDimensional ℚ_[p] E]
def bO : Module.Basis (Fin (dE E)) ℤ_[p] (OE E) := Module.finBasis ℤ_[p] (OE E)

theorem linearIndependent_integralBasis : LinearIndependent ℚ_[p] fun k => oE E (bO E k) :=
  (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1
    ((bO E).linearIndependent.map' (oE E) (LinearMap.ker_eq_bot.2 fun _ _ h => Subtype.ext (congrArg (fun z : E => (z : Qp p)) h)))

omit [FiniteDimensional ℚ_[p] E] in
theorem ex_pow (x : Qp p) : ∃ N : ℕ, ‖(p : Qp p) ^ N * x‖ ≤ 1 := by
  have hp : ‖(p : Qp p)‖ < 1 := by
    have := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at this
    rw [this, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) hp
  refine ⟨N, ?_⟩
  rw [norm_mul, norm_pow]
  calc ‖(p : Qp p)‖ ^ N * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hN.le h0.le
    _ = 1 := inv_mul_cancel₀ h0.ne'

theorem top_le_span_integralBasis : ⊤ ≤ Submodule.span ℚ_[p] (Set.range fun k => oE E (bO E k)) := by
  intro x _
  obtain ⟨N, hN⟩ := ex_pow (x : Qp p)
  let y : OE E := ⟨(p : Qp p) ^ N * x, E.mul_mem (pow_mem (E.natCast_mem p) N) x.2, hN⟩
  have hy : oE E y ∈ Submodule.span ℚ_[p] (Set.range fun k => oE E (bO E k)) := by
    rw [← (bO E).sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, ← algebraMap_smul ℚ_[p]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have : x = ((p : ℚ_[p]) ^ N)⁻¹ • oE E y := by
    have hp : ((p : ℚ_[p]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    rw [eq_inv_smul_iff₀ hp]
    apply Subtype.ext
    simp [oE, y, Algebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ hy

def bE : Module.Basis (Fin (dE E)) ℚ_[p] E := Module.Basis.mk (linearIndependent_integralBasis E) (top_le_span_integralBasis E)

theorem fieldBasis_apply (k) : bE E k = oE E (bO E k) := Module.Basis.mk_apply _ _ _

theorem lmul_eq (x : OE E) (k l : Fin (dE E)) :
    algebraMap ℤ_[p] ℚ_[p] (Algebra.leftMulMatrix (bO E) x k l) = (bE E).repr (oE E x * bE E l) k := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have h1 : oE E x * bE E l = ∑ m, algebraMap ℤ_[p] ℚ_[p] ((bO E).repr (x * bO E l) m) • bE E m := by
    conv_lhs => rw [fieldBasis_apply, show oE E x * oE E (bO E l) = oE E (x * bO E l) from rfl, ← (bO E).sum_repr (x * bO E l)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, ← algebraMap_smul ℚ_[p], fieldBasis_apply]
  rw [h1, (bE E).repr_sum_self]

def bD : Module.Basis (Fin (dE E)) ℚ_[p] E :=
  (Algebra.traceForm ℚ_[p] E).dualBasis (traceForm_nondegenerate ℚ_[p] E) (bE E)

theorem traceForm_traceDualBasis (w : E) (k) : Algebra.traceForm ℚ_[p] E w (bD E k) = (bE E).repr w k := by
  have hs : ∀ m, Algebra.traceForm ℚ_[p] E (bE E m) (bD E k) = if m = k then 1 else 0 := fun m => by
    rw [Algebra.traceForm_apply, mul_comm, ← Algebra.traceForm_apply, bD,
      LinearMap.BilinForm.apply_dualBasis_left]
  conv_lhs => rw [← (bE E).sum_repr w]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hs, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_repr_smul_traceDualBasis (x : E) (l) : ∑ k, (bE E).repr (x * bE E k) l • bD E k = x * bD E l := by
  conv_rhs => rw [← (bD E).sum_repr (x * bD E l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [bD, LinearMap.BilinForm.dualBasis_repr_apply, ← bD, ← traceForm_traceDualBasis, Algebra.traceForm_apply, Algebra.traceForm_apply]
  ring_nf

theorem sum_basis_mul_traceDualBasis : ∑ k, bE E k * bD E k = 1 := by
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate ℚ_[p] E).1 _ fun y => ?_
  rw [map_sub, LinearMap.sub_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul,
    Finset.sum_mul, map_sum, Algebra.trace_eq_matrix_trace (bE E), Matrix.trace, sub_eq_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceForm_traceDualBasis, Algebra.traceForm_apply]
  ring_nf

end TraceDualBasis
end
end PhiModuleTheory.X
end
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace RationalTraceDualBasis
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

abbrev bq (k : Fin (dE E)) : Qp p := ((bO E k : OE E) : Qp p)
abbrev traceDualBasisCoe (k : Fin (dE E)) : Qp p := ((bD E k : E) : Qp p)

theorem K1 (x : OE E) (l) : ∑ k, bq E k * algebraMap ℤ_[p] (Qp p) (Algebra.leftMulMatrix (bO E) x k l) =
    (x : Qp p) * bq E l := by
  have := congrArg Subtype.val ((bO E).sum_repr (x * bO E l))
  simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at this
  rw [show (x : Qp p) * bq E l = ((x * bO E l : OE E) : Qp p) from rfl, ← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
  rfl

theorem K2 (x : OE E) (k) : ∑ l, algebraMap ℤ_[p] (Qp p) (Algebra.leftMulMatrix (bO E) x k l) * traceDualBasisCoe E l =
    (x : Qp p) * traceDualBasisCoe E k := by
  have := congrArg (fun z : E => (z : Qp p)) (sum_repr_smul_traceDualBasis E (oE E x) k)
  simp only [IntermediateField.coe_sum, Algebra.smul_def] at this
  rw [show (x : Qp p) * traceDualBasisCoe E k = ((oE E x * bD E k : E) : Qp p) from rfl, ← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← lmul_eq, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem K3 : ∑ k, bq E k * traceDualBasisCoe E k = 1 := by
  have := congrArg (fun z : E => (z : Qp p)) (sum_basis_mul_traceDualBasis E)
  simpa only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_one, fieldBasis_apply, coe_integersEmbedding] using this

variable (n : ℕ)
def matrixRestrictScalars : Matrix (Fin n) (Fin n) (OE E) →+* Matrix (Fin n × Fin (dE E)) (Fin n × Fin (dE E)) ℤ_[p] :=
  (Matrix.compRingEquiv (Fin n) (Fin (dE E)) ℤ_[p]).toRingHom.comp
    (Algebra.leftMulMatrix (bO E)).toRingHom.mapMatrix

theorem matrixRestrictScalars_apply_pair (M : Matrix (Fin n) (Fin n) (OE E)) (i k j l) :
    matrixRestrictScalars E n M (i, k) (j, l) = Algebra.leftMulMatrix (bO E) (M i j) k l := rfl

def A0 : Matrix (Fin n) (Fin n × Fin (dE E)) (Qp p) := Matrix.of fun i jl => if i = jl.1 then bq E jl.2 else 0
def B0 : Matrix (Fin n × Fin (dE E)) (Fin n) (Qp p) := Matrix.of fun jk i => if jk.1 = i then traceDualBasisCoe E jk.2 else 0

theorem R1 (M : Matrix (Fin n) (Fin n) (OE E)) :
    A0 E n * (matrixRestrictScalars E n M).map (algebraMap ℤ_[p] (Qp p)) = M.map (fun x => (x : Qp p)) * A0 E n := by
  ext i ⟨j, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, A0, Matrix.of_apply, Matrix.map_apply, matrixRestrictScalars_apply_pair, ite_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact K1 E (M i j) l

theorem R2 (M : Matrix (Fin n) (Fin n) (OE E)) :
    (matrixRestrictScalars E n M).map (algebraMap ℤ_[p] (Qp p)) * B0 E n = B0 E n * M.map (fun x => (x : Qp p)) := by
  ext ⟨i, k⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, B0, Matrix.of_apply, Matrix.map_apply, matrixRestrictScalars_apply_pair, ite_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [K2, mul_comm]

theorem R3 : A0 E n * B0 E n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, A0, B0, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Matrix.one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h
  · exact K3 E
  · simp

end RationalTraceDualBasis
end
end PhiModuleTheory.X
end
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis RationalTraceDualBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace EmbeddingDeterminantNonzero
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem ex_lift (σ : Sg E) : ∃ δ : Γ p, ∀ x : E, δ (x : Qp p) = σ x := by
  let φ : Qp p →ₐ[ℚ_[p]] Qp p := σ.liftNormal (Qp p)
  refine ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), fun x => ?_⟩
  exact σ.liftNormal_commutes (Qp p) x

theorem card_embeddings_eq_degree : Fintype.card (Sg E) = dE E := by
  rw [AlgHom.card, Module.finrank_eq_card_basis (bE E), Fintype.card_fin]

def eS : Fin (dE E) ≃ Sg E := (Fintype.equivFinOfCardEq (card_embeddings_eq_degree E)).symm

theorem det_ne : (Matrix.of fun k m => eS E m (bD E k)).det ≠ 0 := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ_[p] (Qp p) (bD E) (eS E)
  have h0 : algebraMap ℚ_[p] (Qp p) (Algebra.discr ℚ_[p] (bD E)) ≠ 0 :=
    (map_ne_zero _).2 (Algebra.discr_not_zero_of_basis ℚ_[p] (bD E))
  rw [h] at h0
  have e1 : Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) (bD E) (eS E) = Matrix.of fun k m => eS E m (bD E k) := by
    ext k m
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  rw [e1] at h0
  exact fun h1 => h0 (by rw [h1]; ring)

end EmbeddingDeterminantNonzero
end
end PhiModuleTheory.X
end
section

open scoped Matrix TensorProduct Kronecker

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis RationalTraceDualBasis EmbeddingDeterminantNonzero
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace InvariantPeriodMatrix
variable {n : ℕ} (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem matrix_map_mul_algHom {A R S : Type} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) {l m o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m o R) :
    (X * Y).map f = X.map f * Y.map f := Matrix.map_mul (f := f.toRingHom)

theorem det_map_unit {m : Type} [Fintype m] [DecidableEq m] {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix m m R) (h : IsUnit M.det) : IsUnit (M.map f).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.map f

theorem nzA (δ : Γ p) (c : ℤ_[p]) :
    nz (fZ p) δ (algebraMap ℤ_[p] (Qp p ⊗[ℤ_[p]] BdR p) c) = algebraMap ℤ_[p] (BdR p) c :=
  AlgHom.commutes _ c

theorem inv_Y {H : Subgroup (Γ p)} (ρ' : Γ p → GL (Fin n) (OE E)) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p))
    (hW : ∀ g ∈ H, act σD (toL ρ') g W.val = W.val) (g) (hg : g ∈ H) :
    (matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p ⊗[ℤ_[p]] BdR p)) *
      ((B0 E n).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdR p)) * W.val).map (algClosureTensorMap (σD g)) =
    (B0 E n).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdR p)) * W.val := by
  let fT := algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdR p)
  have e1 : (matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p ⊗[ℤ_[p]] BdR p)) =
      ((matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p))).map fT := by
    ext; simp only [Matrix.map_apply, fT]; exact IsScalarTower.algebraMap_apply _ _ _ _
  have e2 : ((B0 E n).map fT * W.val).map (algClosureTensorMap (σD g)) = (B0 E n).map fT * W.val.map (algClosureTensorMap (σD g)) := by
    rw [matrix_map_mul_algHom]
    congr 1
    ext; simp only [Matrix.map_apply, fT]; exact AlgHom.commutes _ _
  have e3 : ((ρ' g).val.map fun x => (x : Qp p)).map fT * W.val.map (algClosureTensorMap (σD g)) = W.val := hW g hg
  rw [e2, e1, ← Matrix.mul_assoc, ← Matrix.map_mul, R2, Matrix.map_mul, Matrix.mul_assoc, e3]

theorem ex_P {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (ρ' : Γ p → GL (Fin n) (OE E))
    (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)) (hW : ∀ g ∈ H, act σD (toL ρ') g W.val = W.val) :
    ∃ H1 ≤ H, IsOpen (H1 : Set (Γ p)) ∧ ∃ P : GL (Fin n × Fin (dE E)) (BdR p),
      ∀ g ∈ H1, (matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (BdR p)) * P.val.map (σD g) = P.val := by
  set Y : Matrix (Fin n × Fin (dE E)) (Fin n) (Qp p ⊗[ℤ_[p]] BdR p) :=
    (B0 E n).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdR p)) * W.val with hYdef
  obtain ⟨U, hU, hU1⟩ := open_fin (ι := (Fin n × Fin (dE E)) × Fin n)
    (P := fun z u => ∀ δ, nz (fZ p) (δ * u) (Y z.1 z.2) = nz (fZ p) δ (Y z.1 z.2))
    fun z => (nz_spec (fZ p)).2.1 _
  choose δ hδ using fun m : Fin (dE E) => ex_lift E (eS E m)
  let H1 := H ⊓ ⨅ m, U.comap (MulAut.conj (δ m)⁻¹).toMonoidHom
  have h2 : IsOpen ((⨅ m, U.comap (MulAut.conj (δ m)⁻¹).toMonoidHom : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun m => hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hH1 : IsOpen (H1 : Set (Γ p)) := hH.inter h2
  let P0 : Matrix (Fin n × Fin (dE E)) (Fin n × Fin (dE E)) (BdR p) :=
    Matrix.of fun r c => nz (fZ p) (δ c.2) (Y r c.1)
  have inv : ∀ g ∈ H1, (matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (BdR p)) * P0.map (σD g) = P0 := by
    intro g hg
    have hY := inv_Y E ρ' W hW g hg.1
    rw [← hYdef] at hY
    ext r ⟨i, m⟩
    have hu : (δ m)⁻¹ * g * δ m ∈ U := by
      have := Subgroup.mem_iInf.1 hg.2 m
      simpa using this
    have e1 : ∀ y, σD g (nz (fZ p) (δ m) y) = nz (fZ p) (g * δ m) (algClosureTensorMap (σD g) y) := fun y => by
      rw [nz_tmap_eq_nz_inv_mul _ (fZ_σ g) (g * δ m) y, inv_mul_cancel_left]
    have e2 := congrFun (congrFun hY r) i
    have e3 : g * δ m = δ m * ((δ m)⁻¹ * g * δ m) := by group
    simp only [Matrix.mul_apply, Matrix.map_apply, P0, Matrix.of_apply, e1] at e2 ⊢
    rw [← hU1 _ hu (r, i) (δ m)]
    dsimp only
    rw [← e3, ← e2, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, nzA]
  have hP0 : P0 = ((1 : Matrix (Fin n) (Fin n) (BdR p)) ⊗ₖ (Matrix.of fun k m => fZ p (eS E m (bD E k)))) *
      Matrix.blockDiagonal fun m => W.val.map (nz (fZ p) (δ m)) := by
    ext ⟨j, k⟩ ⟨i, m⟩
    simp only [P0, Matrix.of_apply, hYdef, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, nz_alg,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, Matrix.one_apply, B0]
    simp only [apply_ite, ite_mul, one_mul, zero_mul, mul_zero, map_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hδ]
  have hdet : IsUnit P0.det := by
    rw [hP0, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Matrix.det_blockDiagonal]
    refine IsUnit.mul (IsUnit.pow _ ?_) (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun m _ => ?_)
    · have : (Matrix.of fun k m => fZ p (eS E m (bD E k))) = (Matrix.of fun k m => eS E m (bD E k)).map (fZ p) := rfl
      rw [this]
      exact det_map_unit (fZ p).toRingHom _ (Ne.isUnit (det_ne E))
    · exact det_map_unit _ _ (Matrix.isUnits_det_units W)
  exact ⟨H1, inf_le_left, hH1, ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit, inv⟩

end InvariantPeriodMatrix
end
end PhiModuleTheory.X
end
