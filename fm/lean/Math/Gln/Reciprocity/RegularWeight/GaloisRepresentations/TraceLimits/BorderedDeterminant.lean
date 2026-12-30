import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace MinorRepresentationProof
theorem minorRep_holds : MatricesFromTraceStatements.MinorRep := by
  intro p _ H _ E' K n a ι _ _ hcard hmin u x y
  have hc : Fintype.card (ι ⊕ Unit) = n + 1 := by simp [hcard]
  set e : ι ⊕ Unit ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hc
  set xs : Fin (n + 1) → H := fun i => Sum.elim u (fun _ => x) (e.symm i) with hxs
  set ys : Fin (n + 1) → H := fun i => Sum.elim u (fun _ => y) (e.symm i) with hys
  have h := hmin xs ys
  set A : Matrix ι ι (OE E') := Matrix.of fun k l => a (u k * u l) with hA
  set Bd := BorderedDeterminant.borderedMatrix₃ A (fun l => a (x * u l)) (fun k => a (u k * y)) (a (x * y)) with hBd
  have hB : (Matrix.of fun i j => (a (xs i * ys j) : Ql p)) =
      ((OE E').subtype.mapMatrix Bd).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hxs, hys]
    rcases e.symm i with k | k <;> rcases e.symm j with l | l <;> simp [hBd, BorderedDeterminant.borderedMatrix₃, hA]
  rw [hB, Matrix.det_submatrix_equiv_self, ← RingHom.map_det, hBd, BorderedDeterminant.det_borderedMatrix₂] at h
  unfold Cg at h ⊢
  simpa using h
end MinorRepresentationProof
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical Matrix
noncomputable section
namespace WeightedShifting
namespace MatrixUnitsFromGram
variable {R : Type} [CommRing R] {m : ℕ}
def entryColumnMatrix (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun ij k => Y k ij.1 ij.2
def transposeEntryRowMatrix (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun l ij => Y l ij.2 ij.1
theorem transposeEntryRowMatrix_mul_entryColumnMatrix (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    transposeEntryRowMatrix Y * entryColumnMatrix Y = Matrix.of fun l k => (Y l * Y k).trace := by
  ext l k
  simp only [transposeEntryRowMatrix, entryColumnMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
theorem entryColumnMatrix_adj_transposeEntryRowMatrix (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    entryColumnMatrix Y * (transposeEntryRowMatrix Y * entryColumnMatrix Y).adjugate * transposeEntryRowMatrix Y = (transposeEntryRowMatrix Y * entryColumnMatrix Y).det • (1 : Matrix _ _ R) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, Matrix.det_mul, mul_comm]
theorem units_key (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin m) R) :
    ∑ k, ((transposeEntryRowMatrix Y * entryColumnMatrix Y).adjugate *ᵥ (transposeEntryRowMatrix Y *ᵥ fun ij => X ij.1 ij.2)) k • Y k = (transposeEntryRowMatrix Y * entryColumnMatrix Y).det • X := by
  have h := congrArg (fun N => N *ᵥ (fun ij : Fin m × Fin m => X ij.1 ij.2)) (entryColumnMatrix_adj_transposeEntryRowMatrix Y)
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  ext i j
  have h2 := congrFun h (i, j)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Eq.trans ?_ h2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
theorem unitsA_holds : MatricesFromTraceStatements.UnitsA := by
  intro p _ H _ m a₀ E R' g₀ hG
  set Y : Fin m × Fin m → Matrix (Fin m) (Fin m) (OE E) := fun k => R' (g₀ k) with hY
  have hTe : transposeEntryRowMatrix Y * entryColumnMatrix Y = Matrix.of fun l k => (R' (g₀ l * g₀ k)).trace := by
    rw [transposeEntryRowMatrix_mul_entryColumnMatrix]
    ext l k
    simp [hY, map_mul]
  have hdet : (((transposeEntryRowMatrix Y * entryColumnMatrix Y).det : OE E) : Ql p) =
      (Matrix.of fun k l => (((R' (g₀ k * g₀ l)).trace : OE E) : Ql p)).det := by
    rw [hTe]
    exact RingHom.map_det (OE E).subtype (Matrix.of fun l k => (R' (g₀ l * g₀ k)).trace)
  have hpos : 0 < ‖(p : Ql p)‖ ^ a₀ := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _
  have hne : (((transposeEntryRowMatrix Y * entryColumnMatrix Y).det : OE E) : Ql p) ≠ 0 := by
    rw [hdet]
    exact norm_pos_iff.1 (lt_of_lt_of_le hpos hG)
  have hdvd : (transposeEntryRowMatrix Y * entryColumnMatrix Y).det ∣ (p : OE E) ^ a₀ := by
    refine LocalLiftingRing.dvd_of_norm hne ?_
    rw [hdet]
    refine le_trans (le_of_eq ?_) hG
    simp [norm_pow]
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨fun i j k => s * ((transposeEntryRowMatrix Y * entryColumnMatrix Y).adjugate *ᵥ (transposeEntryRowMatrix Y *ᵥ fun ij => (Matrix.single i j (1 : OE E)) ij.1 ij.2)) k,
    fun i j => ?_⟩
  show ∑ k, (s * _) • Y k = _
  simp only [mul_smul]
  rw [← Finset.smul_sum, units_key Y (Matrix.single i j 1), smul_smul, hs, mul_comm s, Matrix.smul_single, smul_eq_mul, mul_one]
end MatrixUnitsFromGram
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem defMat_holds (hD : MatricesFromTraceStatements.DefMatU) : DefMat := by
  intro p _ m a₀ hm
  obtain ⟨e, he⟩ := hD p m a₀ hm
  refine ⟨e, ?_⟩
  intro H _ E R' g₀ hG E' hE K M a heM hMK hT
  obtain ⟨c, hc⟩ := MatrixUnitsFromGram.unitsA_holds p H m a₀ E R' g₀ hG
  apply he H E R' g₀ hG c hc E' hE K M a heM hMK hT
  have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, sq]
  exact MinorRepresentationProof.minorRep_holds p H E' K (m ^ 2) a (Fin m × Fin m) hcard hT.2.2.1 g₀
end WeightedShifting
end
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace FactorialDivisibility

theorem fact_dvd (m i : ℕ) (hi : i ≤ m) : (m - i).factorial ∣ m.factorial ^ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · exact (Nat.factorial_dvd_factorial (Nat.sub_le m i)).trans (dvd_pow_self _ h.ne')

end FactorialDivisibility

theorem newtonPowerSumsCharpolyWithLoss_holds : NewtonPowerSumsCharpolyWithLoss := by
  intro A _ m Y Z hYZ i
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  by_cases hi : i ≤ m
  · have h := NewtonFactorialCoefficients.key_fact Y Z hYZ (m - i) (Nat.sub_le m i)
    rw [show m - (m - i) = i by omega] at h
    obtain ⟨q, hq⟩ := FactorialDivisibility.fact_dvd m i hi
    rw [← Nat.cast_pow, hq, Nat.cast_mul]
    linear_combination (q : A) * h
  · rw [NewtonFactorialCoefficients.coeff_big Y (by omega), NewtonFactorialCoefficients.coeff_big Z (by omega)]; ring

end WeightedShifting

end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BlockAlgebra
open BlockTraceLimitStatements
theorem blkAlg_main : BlkAlg := by
  intro hTay hDiv hPow hTT hTP K Γ _ _ _ _ m s t D Φ Yp hB
  obtain ⟨hId, h3, hInv, hΦ, g₀, u, v, hu, hv, hu0, hv0, hs0, hpw⟩ := hB
  have hR : ∀ i, ∃ R : Γ →* Matrix (Fin (2 * m)) (Fin (2 * m)) K,
      i ≤ 2 * m + 1 → (∀ g, (R g).trace = t i g) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep R := by
    intro i
    by_cases hi : i ≤ 2 * m + 1
    · obtain ⟨R, h1, h2⟩ := hTay K Γ (2 * m) (t i) (hId i hi)
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose R hR using hR
  have hse : ∀ e : ℕ, 0 < e → s ^ e ≠ 1 := by
    intro e he h
    apply hs0 e he
    have := congrArg (fun f : Γ →* Kˣ => ((f g₀ : Kˣ) : K)) h
    simpa using this
  obtain ⟨a'', b'', A, B, hab, hSA, hSB, htr, -, I, P, hPI, hI⟩ := hDiv K Γ (2 * m) s R hse
    (fun i hi => (hR i hi).2) (by
      intro i hi g
      rw [(hR 0 (by omega)).1, (hR i hi).1, (hR 1 (by omega)).1]
      exact h3 i hi g)
  refine ⟨b'', B, ?_, hSB, ?_, ?_⟩
  · obtain ⟨w, hwc, hw0, hwp⟩ := hTP K b'' (B g₀)
    have hunit : IsUnit (B g₀) := (Group.isUnit g₀).map B
    have key : ∀ k : ℕ, 0 < k → (w.map (· ^ k)).sum = (u.map (· ^ k)).sum := by
      intro k hk
      have e0 := htr 0 (by omega) (g₀ ^ k)
      have e1 := htr 1 (by omega) (g₀ ^ k)
      rw [(hR 0 (by omega)).1, hpw k hk 0 (by omega)] at e0
      rw [(hR 1 (by omega)).1, hpw k hk 1 le_rfl] at e1
      simp only [map_pow, Units.val_pow_eq_pow_val] at e0 e1
      rw [hwp k hk] at e0 e1
      simp only [pow_zero, pow_one, one_mul, zero_mul] at e0 e1
      have h : ((s g₀ : K) ^ k - 1) * ((w.map (· ^ k)).sum - (u.map (· ^ k)).sum) = 0 := by
        linear_combination e0 - e1
      rcases mul_eq_zero.1 h with h | h
      · exact absurd (sub_eq_zero.1 h) (hs0 k hk)
      · exact sub_eq_zero.1 h
    have hwu := hPow K w u (hw0 hunit) hu0 (fun j hj _ => key j (by omega))
    rw [← hwc, hwu, hu]
  · intro δ hδ
    have h0 := hTT K Γ (2 * m) (R 0) δ (hR 0 (by omega)).2 (fun g => by
      rw [(hR 0 (by omega)).1, (hR 0 (by omega)).1, hInv 0 (by omega) g δ hδ])
    calc B δ = (P * I) * B δ := by rw [hPI, Matrix.one_mul]
      _ = P * (R 0 δ * I) := by rw [Matrix.mul_assoc, hI]
      _ = 1 := by rw [h0, Matrix.one_mul, hPI]
  · intro g hg
    obtain ⟨hs1, Ym, hY⟩ := hΦ g hg
    have e0 := htr 0 (by omega) g
    have e1 := htr 1 (by omega) g
    rw [(hR 0 (by omega)).1, hY 0 (by omega)] at e0
    rw [(hR 1 (by omega)).1, hY 1 le_rfl] at e1
    simp only [pow_zero, pow_one, one_mul] at e0 e1
    have h : ((s g : K) - 1) * ((B g).trace - Yp g) = 0 := by linear_combination e0 - e1
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hs1
    · exact sub_eq_zero.1 h
end BlockAlgebra
end WeightedShifting
end
end
section
open scoped Classical
open Module
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TracesOfPowers
theorem trace_gen {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V)
    (μ : K) (k : ℕ) (h : ∀ x ∈ f.maxGenEigenspace μ, (f ^ k) x ∈ f.maxGenEigenspace μ) :
    LinearMap.trace K _ ((f ^ k).restrict h) = (finrank K (f.maxGenEigenspace μ) : K) * μ ^ k := by
  have h1 : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ :=
    fun x hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  have h2 : ∀ x ∈ f.maxGenEigenspace μ, (f - algebraMap K _ μ) x ∈ f.maxGenEigenspace μ :=
    fun x hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ hx
  have hN := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ h2
  set N := (f - algebraMap K _ μ).restrict h2 with hNdef
  have hg : f.restrict h1 = N + algebraMap K _ μ := by
    ext x
    simp [N, LinearMap.restrict_apply]
  have hc : Commute N (algebraMap K (Module.End K (f.maxGenEigenspace μ)) μ) := (Algebra.commutes μ N).symm
  rw [← Module.End.pow_restrict k h1 h, hg, hc.add_pow, map_sum, Finset.sum_range_succ']
  have hz : ∀ m ∈ Finset.range k, LinearMap.trace K _ (N ^ (m + 1) *
      (algebraMap K (Module.End K (f.maxGenEigenspace μ)) μ) ^ (k - (m + 1)) * ((k.choose (m + 1) : ℕ) : Module.End K _)) = 0 := by
    intro m _
    have e : (algebraMap K (Module.End K (f.maxGenEigenspace μ)) μ) ^ (k - (m + 1)) * ((k.choose (m + 1) : ℕ) : Module.End K _) =
        algebraMap K _ (μ ^ (k - (m + 1)) * (k.choose (m + 1) : K)) := by
      rw [map_mul, map_pow, map_natCast]
    rw [mul_assoc, e, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul,
      (LinearMap.isNilpotent_trace_of_isNilpotent (hN.pow_succ m)).eq_zero, mul_zero]
  rw [Finset.sum_eq_zero hz, zero_add]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Algebra.algebraMap_eq_smul_one]
  rw [smul_pow, one_pow, map_smul, LinearMap.trace_one, smul_eq_mul]
  ring
theorem trPow_main : BlockTraceLimitStatements.TrPow := by
  intro K _ _ _ n M
  set f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' M with hf
  have hind := Module.End.independent_maxGenEigenspace f
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
    (Module.End.iSup_maxGenEigenspace_eq_top f)
  have htr : ∀ k : ℕ, (M ^ k).trace = ∑ μ ∈ hfin.toFinset, (finrank K (f.maxGenEigenspace μ) : K) * μ ^ k := by
    intro k
    have hk : ∀ μ, Set.MapsTo (f ^ k) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
      fun μ => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.self_pow f k) μ
    have e1 : (M ^ k).trace = LinearMap.trace K _ (f ^ k) := by
      rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix', hf, ← map_pow]
      exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _).symm
    rw [e1, LinearMap.trace_eq_sum_trace_restrict' hint hfin hk]
    exact Finset.sum_congr rfl fun μ _ => trace_gen f μ k (fun x hx => hk μ hx)
  refine ⟨hfin.toFinset.val.bind fun μ => Multiset.replicate (finrank K (f.maxGenEigenspace μ)) μ, ?_, ?_, ?_⟩
  · have h0 := htr 0
    simp only [pow_zero, mul_one, Matrix.trace_one, Fintype.card_fin] at h0
    apply Nat.cast_injective (R := K)
    rw [h0]
    rw [← Nat.cast_sum, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    simp only [Multiset.card_replicate, Function.comp_def]
  · intro hu h0
    rw [Multiset.mem_bind] at h0
    obtain ⟨μ, hμ, hm⟩ := h0
    rw [Multiset.mem_replicate] at hm
    obtain ⟨_, rfl⟩ := hm
    have hμ' : f.maxGenEigenspace 0 ≠ ⊥ := by simpa using hμ
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ'
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    have hfu : IsUnit f := hu.map (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _)
    simp only [zero_smul, sub_zero] at hk
    exact hv0 (((Module.End.isUnit_iff _).1 (hfu.pow k)).1 (by rw [hk, map_zero]))
  · intro k hk
    rw [htr k]
    rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro μ _
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
end TracesOfPowers
end WeightedShifting
end
end
section
open scoped Matrix Classical
open WeilDeligneTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MinimalInvariantSubspaces
variable {E H : Type} [Field E] [Group H] {n : ℕ}
def Ivn (N : Subgroup H) (ρ : H →* Matrix (Fin n) (Fin n) E) (U : Submodule E (Fin n → E)) : Prop :=
  ∀ g ∈ N, ∀ v ∈ U, ρ g *ᵥ v ∈ U
def Mnn (N : Subgroup H) (ρ : H →* Matrix (Fin n) (Fin n) E) (U : Submodule E (Fin n → E)) : Prop :=
  Ivn N ρ U ∧ U ≠ ⊥ ∧ ∀ T ≤ U, Ivn N ρ T → T = ⊥ ∨ T = U
variable {N : Subgroup H} {ρ : H →* Matrix (Fin n) (Fin n) E}
theorem invariantSubmodule_inf {U W} (h : Ivn N ρ U) (h' : Ivn N ρ W) : Ivn N ρ (U ⊓ W) :=
  fun g hg v hv => ⟨h g hg v hv.1, h' g hg v hv.2⟩
theorem invariantSubmodule_sup {U W} (h : Ivn N ρ U) (h' : Ivn N ρ W) : Ivn N ρ (U ⊔ W) := fun g hg v hv => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]; exact Submodule.add_mem_sup (h g hg a ha) (h' g hg b hb)
theorem ex_min {W} (h : Ivn N ρ W) (h0 : W ≠ ⊥) : ∃ U ≤ W, Mnn N ρ U := by
  obtain ⟨U, ⟨a, b, c⟩, m⟩ := exists_minimal_of_wellFoundedLT (fun U => U ≤ W ∧ Ivn N ρ U ∧ U ≠ ⊥) ⟨W, le_rfl, h, h0⟩
  exact ⟨U, a, b, c, fun T t i => or_iff_not_imp_left.2 fun e => le_antisymm t (m ⟨t.trans a, i, e⟩ t)⟩
theorem minimalInvariant_map_of_normal (nm : N.Normal) {U} (h : Mnn N ρ U) (g : H) : Mnn N ρ (U.map (ρ g).mulVecLin) := by
  have c : ∀ g : H, ∀ v, ρ g⁻¹ *ᵥ (ρ g *ᵥ v) = v := fun g v => by
    rw [Matrix.mulVec_mulVec, ← map_mul]; simp
  have iv : ∀ g : H, ∀ U, Ivn N ρ U → Ivn N ρ (U.map (ρ g).mulVecLin) := fun g U h u hu => by
    rintro _ ⟨v, hv, rfl⟩
    have hu' : g⁻¹ * u * g ∈ N := by simpa using nm.conj_mem u hu g⁻¹
    refine ⟨_, h _ hu' v hv, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul]
    simp [mul_assoc]
  refine ⟨iv g U h.1, fun e => h.2.1 (eq_bot_iff.2 fun v hv => ?_), fun T t i => ?_⟩
  · have : ρ g *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
    rw [← c g v, (Submodule.mem_bot _).1 this]; simp
  · have c' := c g⁻¹
    rw [inv_inv] at c'
    refine (h.2.2 (T.map (ρ g⁻¹).mulVecLin) ?_ (iv _ T i)).imp (fun e => ?_) fun e => ?_
    · rintro _ ⟨_, hv, rfl⟩
      obtain ⟨v, hv', rfl⟩ := t hv
      simpa [c g, -Matrix.mulVec_mulVec] using hv'
    · refine eq_bot_iff.2 fun v hv => ?_
      have : ρ g⁻¹ *ᵥ v ∈ (⊥ : Submodule E _) := e ▸ ⟨v, hv, rfl⟩
      rw [← c' v, (Submodule.mem_bot _).1 this]; simp
    · refine le_antisymm t ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ : v ∈ T.map (ρ g⁻¹).mulVecLin := e ▸ hv
      simpa [c', -Matrix.mulVec_mulVec] using hw
theorem exists_invariant_isCompl_of_normal (nm : N.Normal) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ) (U) (hU : Ivn N ρ U) : ∃ W, Ivn N ρ W ∧ IsCompl U W := by
  have top : sSup {U | Mnn N ρ U} = ⊤ := by
    obtain ⟨W, w1, w2⟩ := h (sSup {U | Mnn N ρ U}) fun g v hv => by
      have : sSup {U | Mnn N ρ U} ≤ (sSup {U | Mnn N ρ U}).comap (ρ g).mulVecLin :=
        sSup_le fun T hT => Submodule.map_le_iff_le_comap.1 (le_sSup (minimalInvariant_map_of_normal nm hT g))
      exact this hv
    by_cases e : W = ⊥
    · simpa [e] using w2.2.eq_top
    · obtain ⟨T, t, m⟩ := ex_min (N := N) (fun g hg => w1 g) e
      exact absurd (le_bot_iff.1 (w2.1 (le_sSup m) t)) m.2.1
  obtain ⟨C, ⟨a, b⟩, m⟩ := exists_maximal_of_wellFoundedGT (fun C => Ivn N ρ C ∧ Disjoint U C)
    ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot _).1 hv], disjoint_bot_right⟩
  refine ⟨C, a, b, codisjoint_iff.2 (eq_top_iff.2 (top ▸ sSup_le fun T hT => ?_))⟩
  rcases hT.2.2 (T ⊓ (U ⊔ C)) inf_le_left (invariantSubmodule_inf hT.1 (invariantSubmodule_sup hU a)) with e | e
  · have d : Disjoint (U ⊔ C) T := (disjoint_iff.2 e).symm
    exact (le_sup_right.trans (m ⟨invariantSubmodule_sup a hT.1, b.disjoint_sup_right_of_disjoint_sup_left d⟩ le_sup_left)).trans
      le_sup_right
  · exact inf_eq_left.1 e
theorem trTriv_main : BlockTraceLimitStatements.TrTriv := by
  intro K Γ _ _ _ _ n ρ δ hS hδ
  let N : Subgroup Γ :=
    { carrier := {h | ∀ g, (ρ (g * h)).trace = (ρ g).trace}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb g => by
        show (ρ (g * (a * b))).trace = (ρ g).trace
        rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        show (ρ (g * a⁻¹)).trace = (ρ g).trace
        have := ha (g * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have nm : N.Normal := ⟨fun h hh k g => by
    show (ρ (g * (k * h * k⁻¹))).trace = (ρ g).trace
    have e1 : (ρ (g * (k * h * k⁻¹))).trace = (ρ (k⁻¹ * g * k * h)).trace := by
      rw [show g * (k * h * k⁻¹) = (g * k * h) * k⁻¹ by group, map_mul, Matrix.trace_mul_comm, ← map_mul]
      congr 2; group
    rw [e1, hh (k⁻¹ * g * k), show k⁻¹ * g * k = k⁻¹ * (g * k) by group, map_mul, Matrix.trace_mul_comm,
      ← map_mul]
    congr 2; group⟩
  have hss : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (ρ.comp N.subtype) := fun U hU => by
    obtain ⟨W, hW, hc⟩ := exists_invariant_isCompl_of_normal nm hS U (fun g hg v hv => hU ⟨g, hg⟩ v hv)
    exact ⟨W, fun g v hv => hW g g.2 v hv, hc⟩
  have h1 : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (1 : N →* Matrix (Fin n) (Fin n) K) := fun U _ => by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    exact ⟨W, fun g v hv => by simpa using hv, hW⟩
  have htr : trc (ρ.comp N.subtype) = trc (1 : N →* Matrix (Fin n) (Fin n) K) := by
    funext h
    have := h.2 1
    simp only [one_mul, map_one] at this
    simpa [trc] using this
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ hss h1 htr
  have e := hX ⟨δ, hδ⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply, Matrix.one_mul] at e
  calc ρ δ = (X⁻¹ : GL (Fin n) K).val * (X.val * ρ δ) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = 1 := by rw [e, ← Units.val_mul, inv_mul_cancel, Units.val_one]
end MinimalInvariantSubspaces
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open BlockTraceLimitStatements
theorem leviLim_of (hLT : LimTr) : LeviLimOf := by
  have hTT := MinimalInvariantSubspaces.trTriv_main
  have hBA := BlockAlgebra.blkAlg_main
  have hTP := TracesOfPowers.trPow_main
  intro hFr hCyc hTay hUO hDiv hPow a b F _ _ p _ ι E₀ c j₀ S U _ E E' hE Kn k x J₁ J₂ i₁ i₂ X₁ X₂ ha hb hBase hBig hfin hS
    hU hK hLin hKill
  obtain ⟨hcz, s, N, t₁, t₂, Y₁, Y₂, hN, hB₁, hB₂, hsum⟩ :=
    hLT hFr hCyc hUO a b F p ι E₀ c j₀ S U E E' hE Kn k x J₁ J₂ i₁ i₂ X₁ X₂ ha hb hBase hBig hfin hS hU hK hLin hKill
  have := hcz
  obtain ⟨a', A₁, ha', hS₁, hD₁, hΦ₁⟩ := hBA hTay hDiv hPow hTT hTP (UltraproductAlgebraicClosure p U) (ℕ → Gal F) a s t₁ _ _ Y₁ hB₁
  obtain ⟨b', A₂, hb', hS₂, hD₂, hΦ₂⟩ := hBA hTay hDiv hPow hTT hTP (UltraproductAlgebraicClosure p U) (ℕ → Gal F) b s t₂ _ _ Y₂ hB₂
  refine ⟨a', b', A₁, A₂, N, ha', hb', hS₁, hS₂, hN, fun δ hδ => ⟨hD₁ δ hδ, hD₂ δ hδ⟩, ?_⟩
  intro w P φ o h
  have hφ : φ⁻¹ ∈ InverseFrobeniusSequences p c E₀ S := ⟨w, P, φ, fun n => ⟨(h n).1, (h n).2.1, (h n).2.2.1⟩, rfl⟩
  rw [hΦ₁ _ hφ, hΦ₂ _ hφ]
  exact hsum w P φ o h
theorem leviLimOf_holds (hLT : LimTr) : LeviLimOf := leviLim_of hLT
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UltrafilterLimitHom
variable {p : ℕ} [Fact p.Prime]

def IsUltralimitHom (U : Ultrafilter ℕ) {K : Type} [Field K] (ψ : (ℕ → Ol p) →+* K) : Prop :=
  (∀ f, ψ f = 0 ↔ f ∈ ultrafilterNullSequences p U) ∧ ∀ (X : ℕ → Type) (f : ∀ n, X n → Ol p), (∀ n, Nonempty (X n)) →
    (∀ γ : ∀ n, X n, ψ (fun n => f n (γ n)) = 0) →
    ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ x, ‖((f n x : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k

theorem exists_isUltralimitHom (hL : LosUniformVanishing) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ∃ ψ : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U, (∀ f, ψ f = ultraproductClass U f) ∧ IsUltralimitHom U ψ ∧ CharZero (UltraproductAlgebraicClosure p U) := by
  obtain ⟨⟨ψ, hψ⟩, hk, hc, hl⟩ := hL p U hU
  refine ⟨ψ, hψ, ⟨fun f => by rw [hψ]; exact hk f, fun X f hX h => hl X f hX fun γ => by rw [← hψ]; exact h γ⟩, hc⟩

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne

theorem pow_lt {a b : ℕ} (h : a < b) : ‖(p : Ql p)‖ ^ b < ‖(p : Ql p)‖ ^ a :=
  pow_lt_pow_right_of_lt_one₀ norm_p_pos LocalLiftingRing.norm_l h

variable {U : Ultrafilter ℕ} {K : Type} [Field K] {ψ : (ℕ → Ol p) →+* K}

theorem eq_of (h : IsUltralimitHom U ψ) (f g : ℕ → Ol p) (hfg : ∀ k, ∀ᶠ n in (U : Filter ℕ), Cg p k (f n) (g n)) : ψ f = ψ g := by
  rw [← sub_eq_zero, ← map_sub, h.1]
  intro k
  filter_upwards [hfg k] with n hn
  simpa [Cg] using hn

theorem eq_of_ev (h : IsUltralimitHom U ψ) (f g : ℕ → Ol p) (hfg : ∀ᶠ n in (U : Filter ℕ), f n = g n) : ψ f = ψ g :=
  eq_of h f g fun k => by
    filter_upwards [hfg] with n hn
    simp [Cg, hn]

theorem ne_of (h : IsUltralimitHom U ψ) (f : ℕ → Ol p) (a : ℕ) (hf : ∀ᶠ n in (U : Filter ℕ), ‖(p : Ql p)‖ ^ a ≤ ‖((f n : Ol p) : Ql p)‖) :
    ψ f ≠ 0 := by
  intro h0
  obtain ⟨n, h1, h2⟩ := (hf.and ((h.1 f).1 h0 (a + 1))).exists
  exact absurd (h1.trans h2) (not_le.2 (pow_lt (Nat.lt_succ_self a)))

theorem los (h : IsUltralimitHom U ψ) (X : ℕ → Type) (f g : ∀ n, X n → Ol p) (hX : ∀ n, Nonempty (X n))
    (hfg : ∀ γ : ∀ n, X n, ψ (fun n => f n (γ n)) = ψ (fun n => g n (γ n))) :
    ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ x, Cg p k (f n x) (g n x) := by
  intro k
  have := h.2 X (fun n x => f n x - g n x) hX (fun γ => by
    have e : (fun n => f n (γ n) - g n (γ n)) = (fun n => f n (γ n)) - (fun n => g n (γ n)) := rfl
    rw [e, map_sub, hfg, sub_self]) k
  filter_upwards [this] with n hn x
  simpa [Cg] using hn x

def toL (z : Ql p) : Ol p := if h : z ∈ Ol p then ⟨z, h⟩ else 0

theorem coe_toIntegral_of_mem {z : Ql p} (h : z ∈ Ol p) : ((toL z : Ol p) : Ql p) = z := by rw [toL, dif_pos h]

theorem mem_padicClosureIntegers_iff_norm_le_one (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem mem_padicClosureIntegers_of_mem_integers {E : Cf p} {x : Ql p} (h : x ∈ OE E) : x ∈ Ol p := (mem_padicClosureIntegers_iff_norm_le_one x).2 (LocalLiftingRing.mem_coefficientRing_iff.1 h).2

def sO {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : Ol p :=
  ⟨sQ s g, (mem_padicClosureIntegers_iff_norm_le_one _).2 (by rw [CharacterSquareKernel.norm_sQ])⟩

theorem coe_integralCharacter {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ((sO s g : Ol p) : Ql p) = sQ s g := rfl

theorem integralCharacter_mul {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (x y : H) : sO s (x * y) = sO s x * sO s y :=
  Subtype.ext (CharacterSquareKernel.sQ_mul s x y)

theorem integralCharacter_one {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) : sO s 1 = 1 :=
  Subtype.ext (CharacterSquareKernel.sQ_ker s (map_one s))

end UltrafilterLimitHom
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PadicScalarCancellation
variable {p : ℕ} [Fact p.Prime]

lemma padicInt_smul_eq_coe_mul (a : ℤ_[p]) (x : Ql p) : a • x = (a : Ql p) * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p)]; rfl

lemma norm_coe_padicInt_le_one₂ (a : ℤ_[p]) : ‖(a : Ql p)‖ ≤ 1 := by
  have h : ‖algebraMap ℚ_[p] (Ql p) (a : ℚ_[p])‖ = ‖(a : ℚ_[p])‖ := by simp
  exact h.trans_le (PadicInt.norm_le_one a)

lemma norm_coe_integers_le_one₆ {E' : Cf p} (t : OE E') : ‖(t : Ql p)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 t.2).2

lemma coe_integers_mem_field {E' : Cf p} (t : OE E') : (t : Ql p) ∈ E' := (Subring.mem_inf.1 t.2).1

lemma mem_integers_of_mem_of_norm_le_one {E' : Cf p} (x : Ql p) (h1 : x ∈ E') (h2 : ‖x‖ ≤ 1) : x ∈ OE E' :=
  Subring.mem_inf.2 ⟨h1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 h2⟩

def padicIntToIntegers₂ (E' : Cf p) : ℤ_[p] →+* OE E' where
  toFun a := ⟨(a : Ql p), mem_integers_of_mem_of_norm_le_one _ (E'.algebraMap_mem _) (norm_coe_padicInt_le_one₂ a)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp] lemma coe_padicIntToIntegers₂ (E' : Cf p) (a : ℤ_[p]) : ((padicIntToIntegers₂ E' a : OE E') : Ql p) = (a : Ql p) := rfl

lemma p_ne : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma norm_p_pos : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 p_ne

lemma mk_zero {E' : Cf p} (K : ℕ) (o : OE E') (h : ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) : NormFunctor.mkT E' K o = 0 := by
  have hpK : ((p : Ql p) ^ K) ≠ 0 := pow_ne_zero _ p_ne
  have htE : (o : Ql p) / (p : Ql p) ^ K ∈ E' :=
    E'.div_mem (coe_integers_mem_field o) (pow_mem (E'.natCast_mem p) K)
  have htO : ‖(o : Ql p) / (p : Ql p) ^ K‖ ≤ 1 := by
    rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  apply Ideal.Quotient.eq_zero_iff_mem.2
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, mem_integers_of_mem_of_norm_le_one _ htE htO⟩, ?_⟩
  apply Subtype.ext
  simp [hpK]

lemma mk_small {E' : Cf p} (K : ℕ) (o : OE E') (h : NormFunctor.mkT E' K o = 0) : ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have e : (o : Ql p) = (t : Ql p) * (p : Ql p) ^ K := by rw [← ht]; simp
  rw [e, norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_coe_integers_le_one₆ t)

lemma cancel_p {E' : Cf p} (K a : ℕ) (z : OE E') (h : (p : FramedDeformation.Trc E' K) ^ a * NormFunctor.mkT E' K z = 0) :
    NormFunctor.mkT E' (K - a) z = 0 := by
  apply mk_zero
  have h2 : NormFunctor.mkT E' K ((p : OE E') ^ a * z) = 0 := by simpa using h
  have h3 := mk_small K _ h2
  rw [show (((p : OE E') ^ a * z : OE E') : Ql p) = (p : Ql p) ^ a * z by simp, norm_mul, norm_pow] at h3
  rcases le_or_gt a K with hak | hak
  · rw [← pow_sub_mul_pow _ hak] at h3
    exact le_of_mul_le_mul_left (by rw [mul_comm] at h3; linarith [h3]) (pow_pos norm_p_pos a) |>.trans le_rfl
  · rw [Nat.sub_eq_zero_of_le hak.le, pow_zero]; exact norm_coe_integers_le_one₆ z

end PadicScalarCancellation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistCharacterConstancy
open PadicScalarCancellation
variable {p : ℕ} [Fact p.Prime]

def th (E' : Cf p) (K : ℕ) : ℤ_[p] →+* FramedDeformation.Trc E' K := (NormFunctor.mkT E' K).comp (padicIntToIntegers₂ E')

lemma sQ_eq (χ : G →* ℤ_[p]ˣ) (g : G) : sQ χ g = ((χ g : ℤ_[p]) : Ql p) := rfl

lemma kap_eq {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (g : G) :
    κ g = Units.map (th E' K).toMonoidHom (χ g) := by
  obtain ⟨o, h1, h2⟩ := hk g
  ext
  rw [h1, Units.coe_map]
  change NormFunctor.mkT E' K o = NormFunctor.mkT E' K (padicIntToIntegers₂ E' (χ g : ℤ_[p]))
  congr 1; exact Subtype.ext h2

lemma kap_zpow {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (g h : G) (n : ℤ) :
    κ (g * h) ^ n = κ g ^ n * κ h ^ n := by
  rw [kap_eq χ κ hk, kap_eq χ κ hk g, kap_eq χ κ hk h, map_mul, map_mul]; exact mul_zpow (α := (FramedDeformation.Trc E' K)ˣ) _ _ _

lemma hpoly_coeff (m q : ℕ) {A : Type} [CommRing A] (t : ℕ → A) (hm : 0 < m) :
    (UnitarySimilitudeShimura.hpoly m q t).coeff (m - 1) = - t 1 := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
  · rw [Polynomial.coeff_monomial, if_pos (by omega)]; simp
  · intro b hb hb1
    rw [Polynomial.coeff_monomial, if_neg]
    have := Finset.mem_range.1 hb; omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma tr_cmp (m q : ℕ) {A : Type} [CommRing A] (t : ℕ → A) (hm : 0 < m) :
    (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m q t)).trace = t 1 := by
  unfold Matrix.trace
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp only [Matrix.diag, companionMatrix₂, Matrix.of_apply]
    rw [if_pos (by show m - 1 + 1 = m; omega), hpoly_coeff m q t hm, neg_neg]
  · intro b _ hb
    simp only [Matrix.diag, companionMatrix₂, Matrix.of_apply]
    rw [if_neg, if_neg (by omega)]
    intro h; apply hb; ext; simp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma gal_sup_left (M N : Fld) : Gal (M ⊔ N) ≤ Gal M := IntermediateField.fixingSubgroup_antitone le_sup_left

lemma gal_sup_right (M N : Fld) : Gal (M ⊔ N) ≤ Gal N := IntermediateField.fixingSubgroup_antitone le_sup_right

lemma hom_const {Q : Type} [Monoid Q] {F N : Fld} (ρ : G → Q) (hρ : IsHom (Gal F) ρ)
    (h1 : ∀ g ∈ Gal F, g ∈ Gal N → ρ g = 1) (x y : G) (hx : x ∈ Gal F) (hy : y ∈ Gal F) (hyN : y ∈ Gal N) :
    ρ (x * y) = ρ x := by rw [hρ x hx y hy, h1 y hy hyN, mul_one]

end TwistCharacterConstancy
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistedTraceExtension
open PadicScalarCancellation TwistCharacterConstancy
variable {p : ℕ} [Fact p.Prime]

def tT {E' : Cf p} {K m : ℕ} (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ)
    (h : G) : FramedDeformation.Trc E' K :=
  (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) * (ρ h).trace + (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) * (ρ₂ h).trace

lemma kap_one {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (g : G)
    (hg : Cg p K (sQ χ g) 1) : κ g = 1 := by
  rw [kap_eq χ κ hk g]
  ext
  rw [Units.coe_map, Units.val_one]
  change NormFunctor.mkT E' K (padicIntToIntegers₂ E' (χ g : ℤ_[p])) = 1
  rw [← sub_eq_zero, ← map_one (NormFunctor.mkT E' K), ← map_sub]
  apply mk_zero
  simpa [Cg, sQ] using hg

variable {F : Fld} [NumberField F] [IsCMField F]

lemma frob_val {m K : ℕ} (hm : 0 < m) (E₀ : Fld) (S : Finset (Pl F)) {E E' : Cf p} (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (hS : OkS p S) (hT : Trip F χ ρ ρ₂ κ)
    (hTr : TrId E₀ S (fun w => xv x w true 1) (fun w => xv x (cP w) false 1) ρ ρ₂ κ j) (τ : Gal F → OE E')
    (hfr : ∀ (w : Pl F) (P : Ideal Zb) (φ : Gal F) (u : (FramedDeformation.Trc E' K)ˣ) (k : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P →
      IsFrob F P φ → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → NormFunctor.mkT E' K (τ (φ⁻¹ ^ k)) =
        (u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    (w : Pl F) (P : Ideal Zb) (φ : Gal F) (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hOv : TameTaylorWilesSystems.Ov w P) (hFr : IsFrob F P φ) :
    NormFunctor.mkT E' K (τ φ⁻¹) = tT ρ ρ₂ κ j ((φ : G)⁻¹) := by
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hw (hS.2 h)
  have hq := hχ.frob w P φ hpw hOv hFr
  have hu : (κ ((φ : G)⁻¹) : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) := by
    rw [kap_eq χ κ hT.hk, Units.coe_map]
    change th E' K (χ (φ : G)⁻¹ : ℤ_[p]) = _
    rw [hq, map_natCast]
  have e := hfr w P φ _ 1 hw hsp hOv hFr hu
  simp only [pow_one, Nat.cast_one, one_mul, tr_cmp _ _ _ hm] at e
  rw [e]
  have t := hTr w P (φ : G) hw hsp hOv hFr
  simp only at t
  unfold tT
  linear_combination t


lemma tT_mul {E' : Cf p} {K m : ℕ} (F : Fld) (χ : G →* ℤ_[p]ˣ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) (hT : Trip F χ ρ ρ₂ κ) (N : Fld) (hN1 : ∀ g ∈ Gal F, g ∈ Gal N → ρ g = 1)
    (hN2 : ∀ g ∈ Gal F, g ∈ Gal N → ρ₂ g = 1) (hN3 : ∀ g ∈ Gal N, Cg p K (sQ χ g) 1)
    (x y : G) (hx : x ∈ Gal F) (hy : y ∈ Gal F) (hyN : y ∈ Gal N) : tT ρ ρ₂ κ j (x * y) = tT ρ ρ₂ κ j x := by
  unfold tT
  rw [hom_const ρ hT.h1.1 hN1 x y hx hy hyN, hom_const ρ₂ hT.h2.1 hN2 x y hx hy hyN,
    kap_zpow χ κ hT.hk, kap_zpow χ κ hT.hk, kap_one χ κ hT.hk y (hN3 y hyN), one_zpow, one_zpow, mul_one, mul_one]

lemma ext_all (hFA : FrobAp) {m K : ℕ} (hm : 0 < m) (E₀ : Fld) (hB : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) {E E' : Cf p}
    (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (hS : OkS p S) (hT : Trip F χ ρ ρ₂ κ)
    (hTr : TrId E₀ S (fun w => xv x w true 1) (fun w => xv x (cP w) false 1) ρ ρ₂ κ j) (τ : Gal F → OE E')
    (hM : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g g' : Gal F, ((g⁻¹ * g' : Gal F) : G) ∈ Gal M → Cg p K (τ g) (τ g'))
    (hfr : ∀ (w : Pl F) (P : Ideal Zb) (φ : Gal F) (u : (FramedDeformation.Trc E' K)ˣ) (k : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P →
      IsFrob F P φ → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → NormFunctor.mkT E' K (τ (φ⁻¹ ^ k)) =
        (u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    (g : Gal F) : NormFunctor.mkT E' K (τ g) = tT ρ ρ₂ κ j (g : G) := by
  obtain ⟨M, hMf, hM⟩ := hM
  obtain ⟨N₁, hN₁f, hN₁⟩ := hT.h1.2.2
  obtain ⟨N₂, hN₂f, hN₂⟩ := hT.h2.2.2
  obtain ⟨N₃, hN₃f, hN₃⟩ := hχ.lc K
  have := hMf; have := hN₁f; have := hN₂f; have := hN₃f
  have hLf : FiniteDimensional ℚ (M ⊔ (N₁ ⊔ (N₂ ⊔ N₃)) : Fld) := inferInstance
  obtain ⟨w, P, φ, hw, -, -, hsp, -, hOv, hFr, hφg⟩ := hFA F E₀ (M ⊔ (N₁ ⊔ (N₂ ⊔ N₃))) S g hB hLf g.2
  have hφF : φ ∈ Gal F := hFr.1
  have e1 := frob_val hm E₀ S χ hχ x j ρ ρ₂ κ hS hT hTr τ hfr w P ⟨φ, hφF⟩ hw hsp hOv hFr
  have hLM := gal_sup_left M (N₁ ⊔ (N₂ ⊔ N₃))
  have hL1 := (gal_sup_right M (N₁ ⊔ (N₂ ⊔ N₃))).trans (gal_sup_left N₁ (N₂ ⊔ N₃))
  have hL2 := (gal_sup_right M (N₁ ⊔ (N₂ ⊔ N₃))).trans ((gal_sup_right N₁ (N₂ ⊔ N₃)).trans (gal_sup_left N₂ N₃))
  have hL3 := (gal_sup_right M (N₁ ⊔ (N₂ ⊔ N₃))).trans ((gal_sup_right N₁ (N₂ ⊔ N₃)).trans (gal_sup_right N₂ N₃))
  have e2 : NormFunctor.mkT E' K (τ g) = NormFunctor.mkT E' K (τ (⟨φ, hφF⟩ : Gal F)⁻¹) := by
    have c := hM (⟨φ, hφF⟩ : Gal F)⁻¹ g (by simpa using hLM hφg)
    rw [← sub_eq_zero, ← map_sub]; apply mk_zero
    have : ‖((τ g : Ql p) - τ (⟨φ, hφF⟩ : Gal F)⁻¹)‖ ≤ ‖(p : Ql p)‖ ^ K := by rw [norm_sub_rev]; exact c
    simpa using this
  have hφgF : φ * g ∈ Gal F := mul_mem hφF g.2
  have e3 : tT ρ ρ₂ κ j (g : G) = tT ρ ρ₂ κ j φ⁻¹ := by
    have := tT_mul F χ ρ ρ₂ κ j hT _ (fun h hF hL => hN₁ h hF (hL1 hL)) (fun h hF hL => hN₂ h hF (hL2 hL))
      (fun h hL => hN₃ h (hL3 hL)) φ⁻¹ (φ * g) (inv_mem hφF) hφgF hφg
    rwa [inv_mul_cancel_left] at this
  rw [e2, e1, e3]

end TwistedTraceExtension
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TranslatedTraceSums
open PadicScalarCancellation TwistCharacterConstancy TwistedTraceExtension
variable {p : ℕ} [Fact p.Prime]

lemma algebraMap_padicInt_eq_coe₂ (a : ℤ_[p]) : algebraMap ℤ_[p] (Ql p) a = (a : Ql p) := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Ql p)]; rfl

lemma chi_zpow (χ : G →* ℤ_[p]ˣ) (χ' : G → (Ol p)ˣ) (hχ' : ∀ g, ((χ' g : Ol p) : Ql p) = sQ χ g) (g : G) (e : ℤ) :
    (((χ' g ^ e : (Ol p)ˣ) : Ol p) : Ql p) = (((χ g ^ e : ℤ_[p]ˣ) : ℤ_[p]) : Ql p) := by
  have h1 : Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (χ' g) =
      Units.map (algebraMap ℤ_[p] (Ql p)).toMonoidHom (χ g) := by
    ext; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]; rw [algebraMap_padicInt_eq_coe₂]; exact hχ' g
  have h2 : ((Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (χ' g) ^ e : (Ql p)ˣ) : Ql p) =
      ((Units.map (algebraMap ℤ_[p] (Ql p)).toMonoidHom (χ g) ^ e : (Ql p)ˣ) : Ql p) := by rw [h1]
  rw [← map_zpow, ← map_zpow, Units.coe_map, Units.coe_map] at h2
  rw [← algebraMap_padicInt_eq_coe₂]; exact h2

def weightedTranslate (F : Fld) (c : G →₀ ℤ_[p]) (wt : G → ℤ_[p]) (h : G) (hh : h ∈ Gal F) : Gal F →₀ ℤ_[p] :=
  c.sum fun g a => if hg : g ∈ Gal F then Finsupp.single ⟨g * h, mul_mem hg hh⟩ (a * wt g) else 0

lemma sum_weightedTranslate {M : Type} [AddCommMonoid M] (F : Fld) (c : G →₀ ℤ_[p]) (hc : ∀ g ∈ c.support, g ∈ Gal F)
    (wt : G → ℤ_[p]) (h : G) (hh : h ∈ Gal F) (f : Gal F → ℤ_[p] → M) (h0 : ∀ g, f g 0 = 0)
    (hadd : ∀ g a b, f g (a + b) = f g a + f g b) (f' : G → ℤ_[p] → M)
    (hf : ∀ g (hg : g ∈ Gal F) a, f ⟨g * h, mul_mem hg hh⟩ a = f' g a) :
    (weightedTranslate F c wt h hh).sum f = c.sum fun g a => f' g (a * wt g) := by
  unfold weightedTranslate
  rw [Finsupp.sum_sum_index h0 hadd]
  refine Finsupp.sum_congr fun g hg => ?_
  rw [dif_pos (hc g hg), Finsupp.sum_single_index (h0 _), hf g (hc g hg)]

end TranslatedTraceSums
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GenericFibreRelation
open PadicScalarCancellation TwistCharacterConstancy TwistedTraceExtension TranslatedTraceSums
variable {p : ℕ} [Fact p.Prime] {F : Fld}

lemma gen_val_mul_of_isHom {N : ℕ} (r : AutomorphyLiftingStatement.Rep N (Ol p)) (hr : IsHom (Gal F) r) (g : G) (hg : g ∈ Gal F) (h : G) (hh : h ∈ Gal F) :
    (AutomorphyLiftingStatement.gen r (g * h)).val = (AutomorphyLiftingStatement.gen r g).val * (AutomorphyLiftingStatement.gen r h).val := by
  simp only [AutomorphyLiftingStatement.gen, hr g hg h hh, map_mul, Units.val_mul]

lemma rel_tau {N : ℕ} {E' : Cf p} {K : ℕ} {J : Type} (r : J → AutomorphyLiftingStatement.Rep N (Ol p)) (hr : ∀ i, IsHom (Gal F) (r i))
    (χ : G →* ℤ_[p]ˣ) (χ' : G → (Ol p)ˣ) (hχ' : ∀ g, ((χ' g : Ol p) : Ql p) = sQ χ g) (e : ℤ) (τ : Gal F → OE E')
    (τ' : G → OE E') (hτ' : ∀ g (hg : g ∈ Gal F), τ' g = τ ⟨g, hg⟩)
    (hτ : ∀ y : Gal F →₀ ℤ_[p], (∀ i, (y.sum fun g a => a • (AutomorphyLiftingStatement.gen (r i) g).val.trace) = 0) →
      Cg p K (y.sum fun g a => a • (τ g : Ql p)) 0)
    (c : G →₀ ℤ_[p]) (hc : ∀ g ∈ c.support, g ∈ Gal F)
    (hrel : ∀ i, (c.sum fun g a => (a : Ql p) • (((χ' g ^ e : (Ol p)ˣ) : Ol p) : Ql p) • (AutomorphyLiftingStatement.gen (r i) g).val) = 0)
    (h : G) (hh : h ∈ Gal F) :
    NormFunctor.mkT E' K (c.sum fun g a => padicIntToIntegers₂ E' (a * ((χ g ^ e : ℤ_[p]ˣ) : ℤ_[p])) * τ' (g * h)) = 0 := by
  have H1 : ∀ i, ((weightedTranslate F c (fun g => ((χ g ^ e : ℤ_[p]ˣ) : ℤ_[p])) h hh).sum
      fun g a => a • (AutomorphyLiftingStatement.gen (r i) g).val.trace) = 0 := by
    intro i
    rw [sum_weightedTranslate (M := Ql p) F c hc _ h hh _ (fun g => zero_smul _ _) (fun g a b => add_smul _ _ _)
      (fun (g : G) (a : ℤ_[p]) => a • (AutomorphyLiftingStatement.gen (r i) (g * h)).val.trace) (fun g hg a => rfl)]
    have := congrArg (fun Z => (Z * (AutomorphyLiftingStatement.gen (r i) h).val).trace) (hrel i)
    simp only [Matrix.zero_mul, Matrix.trace_zero] at this
    rw [← this, Finsupp.sum, Finsupp.sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [gen_val_mul_of_isHom (r i) (hr i) g (hc g hg) h hh, padicInt_smul_eq_coe_mul]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, chi_zpow χ χ' hχ' g e]
    rw [← algebraMap_padicInt_eq_coe₂ (c g * _), map_mul, algebraMap_padicInt_eq_coe₂, algebraMap_padicInt_eq_coe₂]; ring
  have H2 := hτ _ H1
  rw [sum_weightedTranslate (M := Ql p) F c hc _ h hh _ (fun g => zero_smul _ _) (fun g a b => add_smul _ _ _)
    (fun (g : G) (a : ℤ_[p]) => a • (τ' (g * h) : Ql p)) (fun g hg a => by rw [hτ' _ (mul_mem hg hh)])] at H2
  apply mk_zero
  have eo : ((c.sum fun g a => padicIntToIntegers₂ E' (a * ((χ g ^ e : ℤ_[p]ˣ) : ℤ_[p])) * τ' (g * h) : OE E') : Ql p) =
      c.sum fun g a => (a * ((χ g ^ e : ℤ_[p]ˣ) : ℤ_[p])) • (τ' (g * h) : Ql p) := by
    simp only [Finsupp.sum, padicInt_smul_eq_coe_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_padicIntToIntegers₂]
  rw [eo]; simpa [Cg] using H2

end GenericFibreRelation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TracePairingLinearity
open PadicScalarCancellation TwistCharacterConstancy TwistedTraceExtension
variable {p : ℕ} [Fact p.Prime] {F : Fld}

lemma v_form {m K : ℕ} {E' : Cf p} (χ : G →* ℤ_[p]ˣ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) (hT : Trip F χ ρ ρ₂ κ) (τ' : G → OE E')
    (hext : ∀ g ∈ Gal F, NormFunctor.mkT E' K (τ' g) = tT ρ ρ₂ κ j g) (c : G →₀ ℤ_[p]) (hc : ∀ g ∈ c.support, g ∈ Gal F)
    (h : G) (hh : h ∈ Gal F) :
    NormFunctor.mkT E' K (c.sum fun g a => padicIntToIntegers₂ E' (a * ((χ g ^ (-((m : ℤ) + j)) : ℤ_[p]ˣ) : ℤ_[p])) * τ' (g * h)) =
      (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) * ((c.sum fun g a => th E' K a • ρ g) * ρ h).trace +
      (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) * ((c.sum fun g a =>
        (th E' K a * (κ g ^ (-((m : ℤ) + j) + -j) : (FramedDeformation.Trc E' K)ˣ)) • ρ₂ g) * ρ₂ h).trace := by
  rw [map_finsuppSum]
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgF := hc g hg
  rw [map_mul, hext _ (mul_mem hgF hh)]
  have hw : NormFunctor.mkT E' K (padicIntToIntegers₂ E' (c g * ((χ g ^ (-((m : ℤ) + j)) : ℤ_[p]ˣ) : ℤ_[p]))) =
      th E' K (c g) * (κ g ^ (-((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) := by
    have key : ∀ (u : ℤ_[p]ˣ) (n : ℤ), ((Units.map (th E' K).toMonoidHom u ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) =
        th E' K ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) := fun u n => by rw [← map_zpow]; rfl
    change th E' K _ = _; rw [map_mul, kap_eq χ κ hT.hk g, key]
  rw [hw]
  unfold tT
  rw [hT.h1.1 g hgF h hh, hT.h2.1 g hgF h hh, kap_zpow χ κ hT.hk, kap_zpow χ κ hT.hk]
  have u1 : ((κ g ^ (-((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have u2 : ((κ g ^ (-((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) =
      (κ g ^ (-((m : ℤ) + j) + -j) : (FramedDeformation.Trc E' K)ˣ) := by
    rw [← Units.val_mul, ← zpow_add]
  simp only [Units.val_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linear_combination (th E' K (c g) * (ρ g * ρ h).trace * ((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) * u1 +
    (th E' K (c g) * (ρ₂ g * ρ₂ h).trace * ((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) * u2

lemma pair_lin {m K : ℕ} {E' : Cf p} (y : G →₀ FramedDeformation.Trc E' K) (u₁ u₂ : G → FramedDeformation.Trc E' K)
    (Z₁ Z₂ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (A B : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) :
    (y.sum fun h b => b * (u₁ h * (Z₁ * A h).trace + u₂ h * (Z₂ * B h).trace)) =
      (Z₁ * (y.sum fun h b => (b * u₁ h) • A h)).trace + (Z₂ * (y.sum fun h b => (b * u₂ h) • B h)).trace := by
  simp only [Finsupp.sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ => by ring

end TracePairingLinearity
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open PadicScalarCancellation TwistCharacterConstancy TwistedTraceExtension

theorem lGb_of : LocalGlobalConditionOfInputs := by
  intro hFA hFO m F _ _ p _ ι E₀ C χ χ' a S K E E' hE x J _ Y j ρ ρ₂ κ P hm hB hEf hχ hχ' hS hx hC hK hT hTr hPairStatement
  obtain ⟨τ, -, hM, hτ, hfr⟩ := hFO m F p ι E₀ S E E' hE K x J Y j hm hB hEf hS hx hK
  let τ' : G → OE E' := fun g => if hg : g ∈ Gal F then τ ⟨g, hg⟩ else 0
  have hτ' : ∀ g (hg : g ∈ Gal F), τ' g = τ ⟨g, hg⟩ := fun g hg => by simp [τ', hg]
  have hext : ∀ g ∈ Gal F, NormFunctor.mkT E' K (τ' g) = tT ρ ρ₂ κ j g := fun g hg => by
    rw [hτ' g hg]; exact ext_all hFA hm E₀ hB S χ hχ x j ρ ρ₂ κ hS hT hTr τ hM hfr ⟨g, hg⟩
  refine ⟨J, inferInstance, fun i => (Y i).r, (AutomorphyLiftingStatement.loc F P : Set G), subset_rfl, subset_closure, hC, ?_⟩
  intro c hc hrel ρ' hρ'
  have hcF : ∀ g ∈ c.support, g ∈ Gal F := fun g hg => (Subgroup.mem_inf.1 (SetLike.mem_coe.1 (hc g hg))).2
  let Z₁ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) := c.sum fun g b => th E' K b • ρ g
  let Z₂ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) :=
    c.sum fun g b => (th E' K b * (κ g ^ (-((m : ℤ) + j) + -j) : (FramedDeformation.Trc E' K)ˣ)) • ρ₂ g
  have hV : ∀ h ∈ Gal F, ((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (Z₁ * ρ h).trace +
      ((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (Z₂ * ρ₂ h).trace = 0 := by
    intro h hh
    rw [← TracePairingLinearity.v_form χ ρ ρ₂ κ j hT τ' hext c hcF h hh]
    exact GenericFibreRelation.rel_tau (fun i => (Y i).r) (fun i => (Y i).at'.1.1) χ χ' hχ' _ τ τ' hτ' hτ c hcF hrel h hh
  have hZ : ∀ X, (p : FramedDeformation.Trc E' K) ^ a * (Z₁ * X).trace = 0 := by
    intro X
    obtain ⟨y, hy, h1, h2⟩ := hPairStatement X 0
    have e := TracePairingLinearity.pair_lin y (fun h => ((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K))
      (fun h => ((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) Z₁ Z₂ ρ ρ₂
    rw [h1, h2] at e
    have e0 : (y.sum fun h b => b * (((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (Z₁ * ρ h).trace +
        ((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * (Z₂ * ρ₂ h).trace)) = 0 := by
      apply Finset.sum_eq_zero; intro h hh'; show _ * _ = 0; rw [hV h (hy h hh'), mul_zero]
    rw [e0] at e
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_zero, Matrix.mul_zero, Matrix.trace_zero, add_zero,
      smul_eq_mul] at e
    exact e.symm
  have hE1 : ∀ i i', (p : FramedDeformation.Trc E' K) ^ a * Z₁ i i' = 0 := by
    intro i i'
    have := hZ (Matrix.single i' i 1)
    rwa [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at this
  intro i i'
  have eo : ((c.sum fun g b => padicIntToIntegers₂ E' b * ρ' g i i' : OE E') : Ql p) =
      (c.sum fun g b => (b : Ql p) • (ρ' g).map ((↑) : OE E' → Ql p)) i i' := by
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_padicIntToIntegers₂]
  rw [← eo]; apply mk_small
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Z₁ i i')
  have hz0 := cancel_p K a z (by rw [show NormFunctor.mkT E' K z = Z₁ i i' from hz]; exact hE1 i i')
  rw [← hz0]
  have e1 : NormFunctor.mkT E' (K - a) z = truncationReduction₂ E' (Nat.sub_le K a) (Z₁ i i') := by
    rw [← hz]; rfl
  rw [e1]
  simp only [Z₁, Finsupp.sum, map_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hl := congrFun (congrFun (hρ' g (hc g hg)) i) i'
  simp only [Matrix.map_apply] at hl
  rw [hl]; rfl

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralSpanDeterminant
open PadicScalarCancellation GramAdjugateSpan
variable {p : ℕ} [Fact p.Prime]

lemma mem_span_prime_pow_of_norm_le (N : ℕ) (x : Ol p) (h : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N) : x ∈ Ideal.span {(p : Ol p) ^ N} := by
  have hpN : ((p : Ql p) ^ N) ≠ 0 := pow_ne_zero _ p_ne
  have ht : ‖(x : Ql p) / (p : Ql p) ^ N‖ ≤ 1 := by
    rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 ht⟩, ?_⟩
  apply Subtype.ext; simp [hpN]

lemma norm_le_of_mem_span_prime_pow (N : ℕ) (x : Ol p) (h : x ∈ Ideal.span {(p : Ol p) ^ N}) : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h
  have e : (x : Ql p) = (t : Ql p) * (p : Ql p) ^ N := by rw [← ht]; simp
  rw [e, norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 t.2)

lemma det_close {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (L R : Matrix ι ι (Ol p))
    (h : ∀ k l, ‖((L k l : Ol p) : Ql p) - (R k l : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N) :
    ‖((L.det : Ol p) : Ql p) - (R.det : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N := by
  have e : Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ N}) L.det = Ideal.Quotient.mk _ R.det := by
    rw [RingHom.map_det, RingHom.map_det]; congr 1; ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact Ideal.Quotient.eq.2 (mem_span_prime_pow_of_norm_le N _ (by simpa using h k l))
  have := norm_le_of_mem_span_prime_pow N _ (Ideal.Quotient.eq.1 e)
  simpa using this

lemma norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  have h0 : ∀ a : ℚ_[p], ‖algebraMap ℚ_[p] (Ql p) a‖ = ‖a‖ := fun a => by simp
  have h := h0 p
  rw [map_natCast] at h; rw [h]; exact Padic.norm_p_lt_one

lemma coe_det_padicClosureIntegers (ι : Type) [Fintype ι] [DecidableEq ι] (L : Matrix ι ι (Ol p)) :
    ((L.det : Ol p) : Ql p) = (L.map ((↑) : Ol p → Ql p)).det :=
  RingHom.map_det (algebraMap (Ol p) (Ql p)) L

lemma coe_det_integers {E' : Cf p} (ι : Type) [Fintype ι] [DecidableEq ι] (L : Matrix ι ι (OE E')) :
    ((L.det : OE E') : Ql p) = (L.map ((↑) : OE E' → Ql p)).det :=
  RingHom.map_det (OE E').subtype L

end IntegralSpanDeterminant
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramDeterminantDividesPrimePower
open PadicScalarCancellation GramAdjugateSpan IntegralSpanDeterminant
variable {p : ℕ} [Fact p.Prime] {F : Fld}

lemma gram_unit {m K a₀ : ℕ} {E' : Cf p} (R' : Rep m (Ol p)) (g : Fin m × Fin m → G)
    (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hρ : IsHom (Gal F) ρ) (hG : RepGramDetValuationLe F R' a₀ g)
    (hN : RepCongruentModPrimePow F (a₀ + 1) ρ R') :
    ∃ t : FramedDeformation.Trc E' K, (p : FramedDeformation.Trc E' K) ^ a₀ = (traceGramMatrix₂ fun k => ρ (g k)).det * t := by
  have hgF : ∀ k, g k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG.1 k)).1
  choose o ho using fun (k l : Fin m × Fin m) => hN (g k * g l) (mul_mem (hgF k) (hgF l))
  let L : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') := Matrix.of fun k l => ∑ i, o k l i i
  have hL : L.map (NormFunctor.mkT E' K) = traceGramMatrix₂ fun k => ρ (g k) := by
    ext k l
    simp only [Matrix.map_apply, L, Matrix.of_apply, map_sum, traceGramMatrix₂]
    rw [← hρ _ (hgF k) _ (hgF l)]
    exact Finset.sum_congr rfl fun i _ => (ho k l i i).1
  have hD : NormFunctor.mkT E' K L.det = (traceGramMatrix₂ fun k => ρ (g k)).det := by rw [← hL, RingHom.map_det]; rfl
  let Lo : Matrix (Fin m × Fin m) (Fin m × Fin m) (Ol p) :=
    Matrix.of fun k l => ⟨(L k l : Ql p), AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_coe_integers_le_one₆ _)⟩
  let Ro : Matrix (Fin m × Fin m) (Fin m × Fin m) (Ol p) := Matrix.of fun k l => (R' (g k * g l)).val.trace
  have hcl := det_close (a₀ + 1) Lo Ro (fun k l => by
    have e : ((Lo k l : Ol p) : Ql p) - (Ro k l : Ql p) = ∑ i, ((o k l i i : Ql p) - (AutomorphyLiftingStatement.gen R' (g k * g l)).val i i) := by
      simp only [Lo, Ro, L, Matrix.of_apply, Matrix.trace, Matrix.diag, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_sub_distrib]
      rfl
    rw [e]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => (ho k l i i).2)
  have hLo : ((Lo.det : Ol p) : Ql p) = ((L.det : OE E') : Ql p) := by
    rw [coe_det_padicClosureIntegers, coe_det_integers]; rfl
  have hRo : ((Ro.det : Ol p) : Ql p) = (Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g k * g l)).val.trace).det := by
    rw [coe_det_padicClosureIntegers]; congr 1; ext k l
    simp only [Ro, Matrix.map_apply, Matrix.of_apply, Matrix.trace, Matrix.diag]
    change algebraMap (Ol p) (Ql p) (∑ i, _) = _
    rw [map_sum]; rfl
  have hDn : ‖(p : Ql p)‖ ^ a₀ ≤ ‖((L.det : OE E') : Ql p)‖ := by
    by_contra hlt
    push Not at hlt
    have h2 := hG.2
    rw [← hRo] at h2
    have h3 := IsUltrametricDist.norm_add_le_max (((L.det : OE E') : Ql p)) (((Ro.det : Ol p) : Ql p) - (L.det : OE E'))
    rw [add_sub_cancel, ← hLo] at h3
    rw [norm_sub_rev] at hcl
    have h4 : ‖(p : Ql p)‖ ^ (a₀ + 1) < ‖(p : Ql p)‖ ^ a₀ :=
      pow_lt_pow_right_of_lt_one₀ norm_p_pos norm_p_lt (Nat.lt_succ_self a₀)
    rw [← hLo] at hlt
    have h5 := h2.trans h3
    rcases le_max_iff.1 h5 with h6 | h6 <;> linarith
  have hD0 : ((L.det : OE E') : Ql p) ≠ 0 := fun h => by
    rw [h, norm_zero] at hDn; exact absurd hDn (not_le.2 (pow_pos norm_p_pos _))
  have htO : (p : Ql p) ^ a₀ / ((L.det : OE E') : Ql p) ∈ OE E' :=
    mem_integers_of_mem_of_norm_le_one _ (E'.div_mem (pow_mem (E'.natCast_mem p) a₀) (coe_integers_mem_field _))
      (by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hDn (norm_nonneg _))
  refine ⟨NormFunctor.mkT E' K ⟨_, htO⟩, ?_⟩
  rw [← hD, ← map_mul, ← map_natCast (NormFunctor.mkT E' K), ← map_pow]
  congr 1; apply Subtype.ext; simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; push_cast
  field_simp

end GramDeterminantDividesPrimePower
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceAlgebraLinearCombination
open TwistCharacterConstancy
variable {p : ℕ} [Fact p.Prime] {F : Fld}

def aT {E' : Cf p} {K m : ℕ} (κ : G → (FramedDeformation.Trc E' K)ˣ) (n : ℤ) (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (h : G) :
    Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) := ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) • σ h

lemma aT_mul {E' : Cf p} {K m : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (n : ℤ)
    (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hσ : IsHom (Gal F) σ) (x y : G) (hx : x ∈ Gal F)
    (hy : y ∈ Gal F) : aT κ n σ (x * y) = aT κ n σ x * aT κ n σ y := by
  unfold aT
  rw [kap_zpow χ κ hk, hσ x hx y hy, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma aT_pow {E' : Cf p} {K m : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (n : ℤ)
    (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hσ : IsHom (Gal F) σ) (g h : G) (hg : g ∈ Gal F)
    (hh : h ∈ Gal F) (i : ℕ) : aT κ n σ (g ^ i * h) = aT κ n σ g ^ i * aT κ n σ h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, aT_mul χ κ hk n σ hσ g _ hg (mul_mem (pow_mem hg i) hh), ih, pow_succ', mul_assoc]

def yP {E' : Cf p} {K : ℕ} (Q : Polynomial (FramedDeformation.Trc E' K)) (g h : G) : G →₀ FramedDeformation.Trc E' K :=
  Q.sum fun i q => Finsupp.single (g ^ i * h) q

lemma yP_mem_supported {E' : Cf p} {K : ℕ} (Q : Polynomial (FramedDeformation.Trc E' K)) (g h : G) (hg : g ∈ Gal F) (hh : h ∈ Gal F) :
    yP Q g h ∈ Finsupp.supported (FramedDeformation.Trc E' K) (FramedDeformation.Trc E' K) (Gal F : Set G) :=
  Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported _ _ (mul_mem (pow_mem hg i) hh)

lemma linearCombination_eq_aeval_mul {E' : Cf p} {K m : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (n : ℤ)
    (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hσ : IsHom (Gal F) σ) (Q : Polynomial (FramedDeformation.Trc E' K))
    (g h : G) (hg : g ∈ Gal F) (hh : h ∈ Gal F) :
    Finsupp.linearCombination (FramedDeformation.Trc E' K) (aT κ n σ) (yP Q g h) = Polynomial.aeval (aT κ n σ g) Q * aT κ n σ h := by
  unfold yP
  rw [Polynomial.sum_def, map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.linearCombination_single, aT_pow χ κ hk n σ hσ g h hg hh, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

end TraceAlgebraLinearCombination
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BlockConstruction
open TwistCharacterConstancy GramAdjugateSpan TraceAlgebraLinearCombination
variable {p : ℕ} [Fact p.Prime]

lemma block {m K a₀ a₂ : ℕ} {E' : Cf p} (κ : G → (FramedDeformation.Trc E' K)ˣ) (n : ℤ) (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (g₁ : Fin m × Fin m → G) (t : FramedDeformation.Trc E' K) (ht : (p : FramedDeformation.Trc E' K) ^ a₀ = (traceGramMatrix₂ fun k => σ (g₁ k)).det * t)
    (X : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (c : Fin m × Fin m → FramedDeformation.Trc E' K)
    (hc : (traceGramMatrix₂ fun k => σ (g₁ k)).det • X = ∑ k, c k • σ (g₁ k)) :
    (∑ k, (t * c k * ((κ (g₁ k) ^ (-n) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) •
      (((p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))) * aT κ n σ (g₁ k))) =
      ((p : FramedDeformation.Trc E' K) ^ (a₀ + a₂)) • X := by
  have s : ∀ k, (t * c k * ((κ (g₁ k) ^ (-n) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) •
      (((p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))) * aT κ n σ (g₁ k)) =
      ((p : FramedDeformation.Trc E' K) ^ a₂ * t) • (c k • σ (g₁ k)) := by
    intro k
    have u : ((κ (g₁ k) ^ (-n) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * ((κ (g₁ k) ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    simp only [aT, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    linear_combination (t * c k * (p : FramedDeformation.Trc E' K) ^ a₂) * u
  rw [Finset.sum_congr rfl fun k _ => s k, ← Finset.smul_sum, ← hc, smul_smul, pow_add, ht]
  congr 1; ring

end BlockConstruction
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open TwistCharacterConstancy GramAdjugateSpan TraceAlgebraLinearCombination

theorem pairRes_holds : PairRes := by
  intro m F p _ χ a₀ a₂ K E' R' R₂ g₁ g₂ ρ ρ₂ κ j g hT hG1 hG2 hN1 hN2 hg hAB
  obtain ⟨A, B, hAB⟩ := hAB
  have hAB' : A * (aT κ ((m : ℤ) + j) ρ g).charpoly + B * (aT κ (-j) ρ₂ g).charpoly =
      Polynomial.C ((p : FramedDeformation.Trc E' K) ^ a₂) := hAB
  have hg1 : ∀ k, g₁ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG1.1 k)).1
  have hg2 : ∀ k, g₂ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG2.1 k)).1
  have CH1 := Matrix.aeval_self_charpoly (aT κ ((m : ℤ) + j) ρ g)
  have CH2 := Matrix.aeval_self_charpoly (aT κ (-j) ρ₂ g)
  have e1 : Polynomial.aeval (aT κ ((m : ℤ) + j) ρ g) (B * (aT κ (-j) ρ₂ g).charpoly) =
      (p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) := by
    have := congrArg (Polynomial.aeval (aT κ ((m : ℤ) + j) ρ g)) hAB'
    rw [map_add, map_mul, map_mul, CH1, mul_zero, zero_add, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at this
    rw [map_mul]; exact this
  have e2 : Polynomial.aeval (aT κ (-j) ρ₂ g) (B * (aT κ (-j) ρ₂ g).charpoly) = 0 := by
    rw [map_mul, CH2, mul_zero]
  have e3 : Polynomial.aeval (aT κ (-j) ρ₂ g) (A * (aT κ ((m : ℤ) + j) ρ g).charpoly) =
      (p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) := by
    have := congrArg (Polynomial.aeval (aT κ (-j) ρ₂ g)) hAB'
    rw [map_add, map_mul, map_mul, CH2, mul_zero, add_zero, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at this
    rw [map_mul]; exact this
  have e4 : Polynomial.aeval (aT κ ((m : ℤ) + j) ρ g) (A * (aT κ ((m : ℤ) + j) ρ g).charpoly) = 0 := by
    rw [map_mul, CH1, mul_zero]
  obtain ⟨t₁, ht₁⟩ := GramDeterminantDividesPrimePower.gram_unit R' g₁ ρ hT.h1.1 hG1 hN1
  obtain ⟨t₂, ht₂⟩ := GramDeterminantDividesPrimePower.gram_unit R₂ g₂ ρ₂ hT.h2.1 hG2 hN2
  intro X Y
  obtain ⟨c, hc⟩ := span_gram (fun k => ρ (g₁ k)) X
  obtain ⟨d, hd⟩ := span_gram (fun k => ρ₂ (g₂ k)) Y
  let Q₁ := B * (aT κ (-j) ρ₂ g).charpoly
  let Q₂ := A * (aT κ ((m : ℤ) + j) ρ g).charpoly
  let y : G →₀ FramedDeformation.Trc E' K :=
    (∑ k, (t₁ * c k * ((κ (g₁ k) ^ (-((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) • yP Q₁ g (g₁ k)) +
      ∑ k, (t₂ * d k * ((κ (g₂ k) ^ (-(-j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) • yP Q₂ g (g₂ k)
  have hy : y ∈ Finsupp.supported (FramedDeformation.Trc E' K) (FramedDeformation.Trc E' K) (Gal F : Set G) :=
    add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (yP_mem_supported Q₁ g _ hg (hg1 k)))
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (yP_mem_supported Q₂ g _ hg (hg2 k)))
  have L1 : ∀ (n : ℤ) (σ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)),
      (y.sum fun h b => (b * (κ h ^ n : (FramedDeformation.Trc E' K)ˣ)) • σ h) = Finsupp.linearCombination _ (aT κ n σ) y :=
    fun n σ => by simp only [Finsupp.linearCombination_apply, aT, smul_smul]
  have s1 : ∀ k, Finsupp.linearCombination (FramedDeformation.Trc E' K) (aT κ ((m : ℤ) + j) ρ) (yP Q₁ g (g₁ k)) =
      ((p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))) * aT κ ((m : ℤ) + j) ρ (g₁ k) :=
    fun k => by rw [linearCombination_eq_aeval_mul χ κ hT.hk _ ρ hT.h1.1 Q₁ g (g₁ k) hg (hg1 k), e1]
  have s2 : ∀ k, Finsupp.linearCombination (FramedDeformation.Trc E' K) (aT κ ((m : ℤ) + j) ρ) (yP Q₂ g (g₂ k)) = 0 :=
    fun k => by rw [linearCombination_eq_aeval_mul χ κ hT.hk _ ρ hT.h1.1 Q₂ g (g₂ k) hg (hg2 k), e4, Matrix.zero_mul]
  have s3 : ∀ k, Finsupp.linearCombination (FramedDeformation.Trc E' K) (aT κ (-j) ρ₂) (yP Q₁ g (g₁ k)) = 0 :=
    fun k => by rw [linearCombination_eq_aeval_mul χ κ hT.hk _ ρ₂ hT.h2.1 Q₁ g (g₁ k) hg (hg1 k), e2, Matrix.zero_mul]
  have s4 : ∀ k, Finsupp.linearCombination (FramedDeformation.Trc E' K) (aT κ (-j) ρ₂) (yP Q₂ g (g₂ k)) =
      ((p : FramedDeformation.Trc E' K) ^ a₂ • (1 : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))) * aT κ (-j) ρ₂ (g₂ k) :=
    fun k => by rw [linearCombination_eq_aeval_mul χ κ hT.hk _ ρ₂ hT.h2.1 Q₂ g (g₂ k) hg (hg2 k), e3]
  refine ⟨y, fun h hh => hy hh, ?_, ?_⟩
  · rw [L1, map_add, map_sum, map_sum]
    simp only [map_smul, s1, s2, smul_zero, Finset.sum_const_zero, add_zero]
    exact BlockConstruction.block κ _ ρ g₁ t₁ ht₁ X c hc
  · rw [L1, map_add, map_sum, map_sum]
    simp only [map_smul, s3, s4, smul_zero, Finset.sum_const_zero, zero_add]
    exact BlockConstruction.block κ _ ρ₂ g₂ t₂ ht₂ Y d hd

end WeightedShifting
end
end
section
end
section
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegerNormCongruence
variable {p : ℕ} [Fact p.Prime]

theorem mem_closureIntegers_iff_norm_le_one (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_coe_padicClosureIntegers_le_one (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := (mem_closureIntegers_iff_norm_le_one _).1 x.2

theorem norm_p_eq : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends p (p : ℚ_[p]), map_natCast]

theorem norm_p_lt_one : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p_eq]; exact Padic.norm_p_lt_one

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_p_eq, Padic.norm_p]; have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

theorem pow_succ_lt (a : ℕ) : ‖(p : Ql p)‖ ^ (a + 1) < ‖(p : Ql p)‖ ^ a := by
  rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos norm_p_pos _) norm_p_lt_one

abbrev PrimePowIdeal₂ (p : ℕ) [Fact p.Prime] (K : ℕ) : Ideal (Ol p) := Ideal.span {(p : Ol p) ^ K}

theorem coe_p_pow (K : ℕ) : (((p : Ol p) ^ K : Ol p) : Ql p) = (p : Ql p) ^ K := by push_cast; rfl

theorem cg_iff (K : ℕ) (x y : Ol p) :
    Cg p K x y ↔ Ideal.Quotient.mk (PrimePowIdeal₂ p K) x = Ideal.Quotient.mk (PrimePowIdeal₂ p K) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  unfold Cg
  constructor
  · intro h
    have hp : (p : Ql p) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hz : ((x : Ql p) - y) / (p : Ql p) ^ K ∈ Ol p := by
      rw [mem_closureIntegers_iff_norm_le_one, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
    show ((x - y : Ol p) : Ql p) = (((p : Ol p) ^ K : Ol p) : Ql p) * (((x : Ql p) - y) / (p : Ql p) ^ K)
    rw [coe_p_pow, mul_div_cancel₀ _ hp]; push_cast; rfl
  · rintro ⟨z, hz⟩
    have : ((x : Ql p) - y) = (p : Ql p) ^ K * (z : Ql p) := by
      rw [← coe_p_pow]; exact_mod_cast congrArg Subtype.val hz
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_coe_padicClosureIntegers_le_one z)

theorem cg_det {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (A B : Matrix ι ι (Ol p)) (h : ∀ i j, Cg p K (A i j) (B i j)) :
    Cg p K A.det B.det := by
  rw [cg_iff, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j; exact (cg_iff K _ _).1 (h i j)

theorem cg_trace_mul {m : ℕ} (K : ℕ) (X Y : Matrix (Fin m) (Fin m) (Ol p))
    (h : ∀ i j, Cg p K (Y i j) ((1 : Matrix (Fin m) (Fin m) (Ol p)) i j)) : Cg p K (X * Y).trace X.trace := by
  rw [cg_iff]
  have hY : (Ideal.Quotient.mk (PrimePowIdeal₂ p K)).mapMatrix Y = 1 := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, (cg_iff K _ _).1 (h i j)]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have e : ∀ Z : Matrix (Fin m) (Fin m) (Ol p),
      Ideal.Quotient.mk (PrimePowIdeal₂ p K) Z.trace = ((Ideal.Quotient.mk (PrimePowIdeal₂ p K)).mapMatrix Z).trace := by
    intro Z; simp [Matrix.trace, map_sum]
  rw [e, e, map_mul, hY, mul_one]

theorem cg_trans {K : ℕ} {x y z : Ql p} (h1 : Cg p K x y) (h2 : Cg p K y z) : Cg p K x z := by
  unfold Cg at *
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem cg_symm {K : ℕ} {x y : Ql p} (h : Cg p K x y) : Cg p K y x := by
  unfold Cg at *; rwa [norm_sub_rev]

theorem not_small {a : ℕ} {o t : Ql p} (ht : ‖(p : Ql p)‖ ^ a ≤ ‖t‖) (h : Cg p (a + 1) o t) :
    ¬ ‖o‖ ≤ ‖(p : Ql p)‖ ^ (a + 1) := by
  intro ho
  have : ‖t‖ ≤ ‖(p : Ql p)‖ ^ (a + 1) := by
    have e : t = (t - o) + o := by ring
    rw [e]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ho)
    rw [norm_sub_rev]; exact h
  exact absurd (ht.trans this) (not_le.2 (pow_succ_lt a))

end IntegerNormCongruence
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GramNormCoordinates
variable {R : Type} [CommRing R] {m : ℕ}

def coordW (V : Fin m × Fin m → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun k x => V k x.1 x.2

def swapBlockMatrix (S : Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  (Matrix.kroneckerMap (fun x y => x * y) (1 : Matrix (Fin m) (Fin m) R) S.transpose).submatrix
    (Equiv.prodComm (Fin m) (Fin m)) id

theorem swapBlockMatrix_apply (S : Matrix (Fin m) (Fin m) R) (x y : Fin m × Fin m) :
    swapBlockMatrix S x y = if x.2 = y.1 then S y.2 x.1 else 0 := by
  simp [swapBlockMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem gram_eq (S : Matrix (Fin m) (Fin m) R) (V : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    (Matrix.of fun k l => (S * V k * V l).trace) = coordW V * swapBlockMatrix S * (coordW V).transpose := by
  ext k l
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, coordW, swapBlockMatrix_apply, Matrix.trace,
    Matrix.diag, Fintype.sum_prod_type, mul_ite, mul_zero]
  simp only [Finset.sum_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem det_swapBlockMatrix (S : Matrix (Fin m) (Fin m) R) :
    (swapBlockMatrix S).det = ((Equiv.Perm.sign (Equiv.prodComm (Fin m) (Fin m)) : ℤ) : R) * S.det ^ m := by
  rw [swapBlockMatrix, Matrix.det_permute, Matrix.det_kronecker]; simp [Matrix.det_transpose]

theorem norm_det_swapBlockMatrix {p : ℕ} [Fact p.Prime] (S : Matrix (Fin m) (Fin m) (Ql p)) :
    ‖(swapBlockMatrix S).det‖ = ‖S.det‖ ^ m := by
  rw [det_swapBlockMatrix, norm_mul, norm_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm (Fin m) (Fin m))) with h | h <;> simp [h]

theorem gram_norm {p : ℕ} [Fact p.Prime] (S : Matrix (Fin m) (Fin m) (Ql p)) (V : Fin m × Fin m → Matrix (Fin m) (Fin m) (Ql p))
    (hS : ‖S.det‖ = 1) :
    ‖(Matrix.of fun k l => (S * V k * V l).trace).det‖ = ‖(Matrix.of fun k l => (V k * V l).trace).det‖ := by
  have e1 : (Matrix.of fun k l => (V k * V l).trace) = Matrix.of fun k l => ((1 : Matrix (Fin m) (Fin m) (Ql p)) * V k * V l).trace := by
    simp
  rw [e1, gram_eq, gram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_det_swapBlockMatrix, norm_det_swapBlockMatrix, hS, Matrix.det_one, norm_one]

end GramNormCoordinates
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace IdempotentLifting
def idempotentLiftingIterate : ℕ → Polynomial ℤ
  | 0 => X
  | n + 1 => 3 * idempotentLiftingIterate n ^ 2 - 2 * idempotentLiftingIterate n ^ 3
theorem idempotentLiftingIterate_sq_sub_self (n : ℕ) : ∃ u v : Polynomial ℤ, idempotentLiftingIterate n ^ 2 - idempotentLiftingIterate n = (X ^ 2 - X) ^ (2 ^ n) * u ∧
    idempotentLiftingIterate n - X = (X ^ 2 - X) * v := by
  induction n with
  | zero => exact ⟨1, 0, by simp [idempotentLiftingIterate], by simp [idempotentLiftingIterate]⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    refine ⟨u ^ 2 * (4 * idempotentLiftingIterate n ^ 2 - 4 * idempotentLiftingIterate n - 3), v + (X ^ 2 - X) ^ (2 ^ n - 1) * u * (1 - 2 * idempotentLiftingIterate n), ?_, ?_⟩
    · have h1 : idempotentLiftingIterate (n + 1) ^ 2 - idempotentLiftingIterate (n + 1) = (idempotentLiftingIterate n ^ 2 - idempotentLiftingIterate n) ^ 2 * (4 * idempotentLiftingIterate n ^ 2 - 4 * idempotentLiftingIterate n - 3) := by
        simp only [idempotentLiftingIterate]; ring
      rw [h1, hu, pow_succ 2 n, pow_mul]; ring
    · have h1 : idempotentLiftingIterate (n + 1) - X = (idempotentLiftingIterate n - X) + (idempotentLiftingIterate n ^ 2 - idempotentLiftingIterate n) * (1 - 2 * idempotentLiftingIterate n) := by
        simp only [idempotentLiftingIterate]; ring
      have h2 : (X ^ 2 - X : Polynomial ℤ) ^ (2 ^ n) = (X ^ 2 - X) * (X ^ 2 - X) ^ (2 ^ n - 1) := by
        rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := n); omega
      rw [h1, hv, hu, h2]; ring
theorem idemLift_holds : MatricesFromTraceStatements.IdemLift := by
  intro S _ q n hn
  obtain ⟨u, v, hu, hv⟩ := idempotentLiftingIterate_sq_sub_self n
  have hz : aeval q (X ^ 2 - X : Polynomial ℤ) = q * q - q := by simp [pow_two]
  have h0 : (q * q - q) ^ (2 ^ n) = 0 := by
    have hle : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    rw [← Nat.add_sub_cancel' hle, pow_add, hn, zero_mul]
  refine ⟨idempotentLiftingIterate n, v, ?_, ?_⟩
  · have h := congrArg (aeval q) hu
    rw [map_sub, map_pow, map_mul, map_pow, hz, h0, zero_mul, sub_eq_zero] at h
    rw [← pow_two]; exact h
  · have h := congrArg (aeval q) hv
    rw [map_sub, map_mul, hz, aeval_X] at h
    exact h
end IdempotentLifting
end WeightedShifting
end
end
