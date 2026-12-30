import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.WeightedBounds
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.CoordinateChangeMatrices
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {R : Type} [CommRing R] {m : ℕ}

def trMat (b a : ChangeOfWeight.PositiveRoot m → R) (z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R) :
    Matrix (Fin m) (Fin m) (MvPowerSeries (ChangeOfWeight.PositiveRoot m) R) :=
  (UnitriangularOfCoords b).map MvPowerSeries.C * UnitriangularOfCoords (fun q => MvPowerSeries.C (a q) + z q)

def trCst (b a : ChangeOfWeight.PositiveRoot m → R) (z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R) : ChangeOfWeight.PositiveRoot m → R :=
  fun q => MvPowerSeries.constantCoeff (trMat b a z q.1.1 q.1.2)

def trSer (b a : ChangeOfWeight.PositiveRoot m → R) (z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R) :
    ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R :=
  fun q => trMat b a z q.1.1 q.1.2 - MvPowerSeries.C (trCst b a z q)

variable {ϖ : R}

theorem hasWeightedBound_unitriangularOfCoords {a : ChangeOfWeight.PositiveRoot m → R} {z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R}
    (hz : ∀ q, HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht q) (z q)) {k j : Fin m} {d : ℕ} (hd : (j : ℕ) - k ≤ d) :
    HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht d (UnitriangularOfCoords (fun q => MvPowerSeries.C (a q) + z q) k j) := by
  simp only [UnitriangularOfCoords, of_apply]
  split_ifs with h1 h2
  · exact hasWeightedBound_mono hd (hasWeightedBound_add (hasWeightedBound_C _ _) (hz ⟨(k, j), h1⟩))
  · exact hasWeightedBound_C _ _
  · exact hasWeightedBound_zero _

theorem hasWeightedBound_trSer (b a : ChangeOfWeight.PositiveRoot m → R) {z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R}
    (hz : ∀ q, HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht q) (z q)) (q : ChangeOfWeight.PositiveRoot m) :
    HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht q) (trSer b a z q) ∧ MvPowerSeries.constantCoeff (trSer b a z q) = 0 := by
  refine ⟨hasWeightedBound_sub ?_ (hasWeightedBound_C _ _), by simp [trSer, trCst]⟩
  simp only [trMat, mul_apply]
  refine hasWeightedBound_sum _ fun k _ => ?_
  rw [map_apply]
  by_cases hk : k < q.1.1
  · have : UnitriangularOfCoords b q.1.1 k = 0 := (isUni_unitriangularOfCoords b).1 hk
    rw [this, map_zero, zero_mul]; exact hasWeightedBound_zero _
  · refine hasWeightedBound_C_mul _ (hasWeightedBound_unitriangularOfCoords hz ?_)
    unfold ChangeOfWeight.PositiveRoot.ht
    rw [not_lt] at hk
    have : (k : ℕ) ≥ q.1.1 := hk
    omega

variable [IsAdicComplete (Ideal.span {ϖ}) R]

theorem evF_unitriangularOfCoords {a : ChangeOfWeight.PositiveRoot m → R} {z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R}
    (hz : ∀ q, IsRes (Ideal.span {ϖ}) (z q)) (x : ChangeOfWeight.PositiveRoot m → R) (k j : Fin m) :
    IsRes (Ideal.span {ϖ}) (UnitriangularOfCoords (fun q => MvPowerSeries.C (a q) + z q) k j) ∧
      evF (Ideal.span {ϖ}) (UnitriangularOfCoords (fun q => MvPowerSeries.C (a q) + z q) k j) x =
        UnitriangularOfCoords (fun q => a q + evF (Ideal.span {ϖ}) (z q) x) k j := by
  simp only [UnitriangularOfCoords, of_apply]
  split_ifs with h1 h2
  · exact ⟨(isRes_C _).add (hz _), by rw [restricted_eval_add (isRes_C _) (hz _), restricted_eval_C]⟩
  · exact ⟨isRes_C 1, by rw [← map_one MvPowerSeries.C, restricted_eval_C]⟩
  · rw [← map_zero (MvPowerSeries.C (σ := ChangeOfWeight.PositiveRoot m) (R := R))]
    exact ⟨isRes_C 0, restricted_eval_C 0 x⟩

theorem evF_trMat (b a : ChangeOfWeight.PositiveRoot m → R) {z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R}
    (hz : ∀ q, IsRes (Ideal.span {ϖ}) (z q)) (x : ChangeOfWeight.PositiveRoot m → R) (i j : Fin m) :
    IsRes (Ideal.span {ϖ}) (trMat b a z i j) ∧ evF (Ideal.span {ϖ}) (trMat b a z i j) x =
      (UnitriangularOfCoords b * UnitriangularOfCoords (fun q => a q + evF (Ideal.span {ϖ}) (z q) x)) i j := by
  simp only [trMat, mul_apply, map_apply]
  have hr : ∀ k ∈ (Finset.univ : Finset (Fin m)), IsRes (Ideal.span {ϖ})
      (MvPowerSeries.C (UnitriangularOfCoords b i k) * UnitriangularOfCoords (fun q => MvPowerSeries.C (a q) + z q) k j) :=
    fun k _ => (isRes_C _).mul (evF_unitriangularOfCoords hz x k j).1
  refine ⟨isRes_sum _ hr, ?_⟩
  rw [evF_sum _ hr]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [restricted_eval_mul (isRes_C _) (evF_unitriangularOfCoords hz x k j).1, restricted_eval_C, (evF_unitriangularOfCoords hz x k j).2]

theorem evF_trSer (b a : ChangeOfWeight.PositiveRoot m → R) {z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) R}
    (hz : ∀ q, IsRes (Ideal.span {ϖ}) (z q)) (x : ChangeOfWeight.PositiveRoot m → R) (q : ChangeOfWeight.PositiveRoot m) :
    trCst b a z q + evF (Ideal.span {ϖ}) (trSer b a z q) x =
      (UnitriangularOfCoords b * UnitriangularOfCoords (fun q => a q + evF (Ideal.span {ϖ}) (z q) x)) q.1.1 q.1.2 := by
  have hf := evF_trMat b a hz x q.1.1 q.1.2
  have e1 : trSer b a z q = trMat b a z q.1.1 q.1.2 + MvPowerSeries.C (-(trCst b a z q)) := by
    simp [trSer, sub_eq_add_neg]
  rw [e1, restricted_eval_add hf.1 (isRes_C _), restricted_eval_C, hf.2]
  ring

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {O : Type} [CommRing O] {m : ℕ}

theorem hasWeightedBound_of_mem_span {ϖ ϖ₀ : O} (h : ϖ ∈ Ideal.span {ϖ₀}) {ι : Type} {w : ι → ℕ} {d : ℕ}
    {f : MvPowerSeries ι O} (hf : HasWeightedBound ϖ w d f) : HasWeightedBound ϖ₀ w d f := fun j => by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  have h1 : ϖ ^ (weightedDegree w j - d) ∈ Ideal.span {ϖ₀ ^ (weightedDegree w j - d)} :=
    Ideal.mem_span_singleton'.2 ⟨r ^ (weightedDegree w j - d), by rw [← hr, mul_pow]⟩
  exact (Ideal.span_singleton_le_iff_mem _).2 h1 (hf j)

theorem ht_pos (q : ChangeOfWeight.PositiveRoot m) : 0 < ChangeOfWeight.PositiveRoot.ht q := by
  unfold ChangeOfWeight.PositiveRoot.ht
  have := q.2
  have : (q.1.1 : ℕ) < q.1.2 := this
  omega

theorem uS_apply {R : Type} [CommRing R] [Algebra O R] (ϖ : O) (s : ℕ) (y : ChangeOfWeight.PositiveRoot m → R) (i j : Fin m) :
    uS ϖ s y i j = if i = j then 1 else if h : i < j then
      algebraMap O R (ϖ ^ (s * ((j : ℕ) - i))) * y ⟨(i, j), h⟩ else 0 := rfl

theorem isUni_uS {R : Type} [CommRing R] [Algebra O R] (ϖ : O) (s : ℕ) (y : ChangeOfWeight.PositiveRoot m → R) :
    IsUni (uS ϖ s y) := by
  refine ⟨fun i j h => ?_, fun i => by rw [uS_apply, if_pos rfl]⟩
  have h1 : i ≠ j := fun h' => by subst h'; exact lt_irrefl _ h
  have h2 : ¬ i < j := not_lt.2 (le_of_lt h)
  rw [uS_apply, if_neg h1, dif_neg h2]

variable {J : Ideal O} [IsAdicComplete J O]

theorem isRes_and_evF_uS (ϖ : O) (s : ℕ) {y : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) O}
    (hy : ∀ q, IsRes J (y q)) (x : ChangeOfWeight.PositiveRoot m → O) (i j : Fin m) :
    IsRes J (uS ϖ s y i j) ∧ evF J (uS ϖ s y i j) x = ScaledUnipotentMatrix ϖ s (fun q => evF J (y q) x) i j := by
  rw [uS_apply]
  split_ifs with h1 h2
  · subst h1
    rw [(isUni_umat _ _ _).2, ← map_one (MvPowerSeries.C (σ := ChangeOfWeight.PositiveRoot m) (R := O))]
    exact ⟨isRes_C 1, restricted_eval_C 1 x⟩
  · rw [umat_apply_of_lt _ _ _ h2]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    refine ⟨(isRes_C _).mul (hy _), ?_⟩
    rw [restricted_eval_mul (isRes_C _) (hy _), restricted_eval_C, mul_comm]
  · have h3 : j < i := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
    rw [(isUni_umat _ _ _).1 h3, ← map_zero (MvPowerSeries.C (σ := ChangeOfWeight.PositiveRoot m) (R := O))]
    exact ⟨isRes_C 0, restricted_eval_C 0 x⟩

def toRestrictedMatrix (M : Matrix (Fin m) (Fin m) (MvPowerSeries (ChangeOfWeight.PositiveRoot m) O)) (h : ∀ i j, IsRes J (M i j)) :
    Matrix (Fin m) (Fin m) (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)) := Matrix.of fun i j => ⟨M i j, h i j⟩

def restrictedMatrixVal : Matrix (Fin m) (Fin m) (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)) →+*
    Matrix (Fin m) (Fin m) (MvPowerSeries (ChangeOfWeight.PositiveRoot m) O) :=
  (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)).val.toRingHom.mapMatrix

theorem restrictedMatrixVal_toRestrictedMatrix (M : Matrix (Fin m) (Fin m) (MvPowerSeries (ChangeOfWeight.PositiveRoot m) O)) (h : ∀ i j, IsRes J (M i j)) :
    restrictedMatrixVal (toRestrictedMatrix M h) = M := by ext i j; rfl

theorem restrictedMatrixVal_inj {M N : Matrix (Fin m) (Fin m) (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m))} (h : restrictedMatrixVal M = restrictedMatrixVal N) : M = N :=
  Matrix.map_injective Subtype.val_injective h

theorem restrictedMatrixVal_map_algebraMap (M : Matrix (Fin m) (Fin m) O) :
    restrictedMatrixVal (M.map (algebraMap O (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)))) = M.map MvPowerSeries.C := by
  ext i j; rfl

def evMat (x : ChangeOfWeight.PositiveRoot m → O) : Matrix (Fin m) (Fin m) (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)) →+* Matrix (Fin m) (Fin m) O :=
  (evI J x).toRingHom.mapMatrix

theorem evMat_apply (x : ChangeOfWeight.PositiveRoot m → O) (M : Matrix (Fin m) (Fin m) (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m))) (i j : Fin m) :
    evMat x M i j = evF J (restrictedMatrixVal M i j) x := rfl

theorem evMat_map_algebraMap (x : ChangeOfWeight.PositiveRoot m → O) (M : Matrix (Fin m) (Fin m) O) :
    evMat x (M.map (algebraMap O (RestrictedSeriesSubalgebra J (ChangeOfWeight.PositiveRoot m)))) = M := by
  ext i j
  exact (evI J x).commutes (M i j)

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {O : Type} [CommRing O] {m : ℕ}

theorem evF_zero_series {J : Ideal O} [IsAdicComplete J O] {ι : Type} (x : ι → O) :
    evF J (0 : MvPowerSeries ι O) x = 0 := by
  rw [← map_zero (MvPowerSeries.C (σ := ι) (R := O))]; exact restricted_eval_C 0 x

theorem evMat_liftR_uS_eq_umat {J : Ideal O} [IsAdicComplete J O] (ϖ : O) (s : ℕ)
    {y : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) O} (hy : ∀ q, IsRes J (y q)) (x : ChangeOfWeight.PositiveRoot m → O) :
    evMat x (toRestrictedMatrix (uS ϖ s y) (fun i j => (isRes_and_evF_uS ϖ s hy 0 i j).1)) = ScaledUnipotentMatrix ϖ s (fun q => evF J (y q) x) := by
  ext i j
  rw [evMat_apply, restrictedMatrixVal_toRestrictedMatrix]
  exact (isRes_and_evF_uS ϖ s hy x i j).2

theorem claim_pt (hCM : T.ClaimMat) [IsLocalRing O] {s : ℕ} {ϖ ϖ₀ : O}
    [IsAdicComplete (Ideal.span {ϖ₀}) O] (hc : IsAdicComplete (Ideal.span {ϖ}) O)
    (hm : ϖ ∈ IsLocalRing.maximalIdeal O) (hs : 1 ≤ s) (h0 : ϖ ∈ Ideal.span {ϖ₀})
    {γ n₀ : Matrix (Fin m) (Fin m) O} (hγ : IsUnit γ.det) (hγl : ∀ i j, j < i → γ i j ∈ Ideal.span {ϖ})
    (hn : IsUni n₀) :
    ∃ (n₁ : Matrix (Fin m) (Fin m) O) (a : ChangeOfWeight.PositiveRoot m → O) (z : ChangeOfWeight.PositiveRoot m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) O)
      (u : Fin m → Oˣ) (v : Fin m → MvPowerSeries (ChangeOfWeight.PositiveRoot m) O),
      IsUni n₁ ∧ (∀ α, HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht α) (z α) ∧ MvPowerSeries.constantCoeff (z α) = 0) ∧
      (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧
        ∀ j, MvPowerSeries.coeff j (v i) ∈ Ideal.span {ϖ ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)}) ∧
      ∀ x : ChangeOfWeight.PositiveRoot m → O, ∃ B : Matrix (Fin m) (Fin m) O, B.IsLowerTriangular ∧
        (∀ i, B i i = u i * (1 + evF (Ideal.span {ϖ₀}) (v i) x)) ∧
        γ * n₀ * ScaledUnipotentMatrix ϖ s x = n₁ * ScaledUnipotentMatrix ϖ s (fun α => a α + evF (Ideal.span {ϖ₀}) (z α) x) * B := by
  obtain ⟨n₁, a, z, b, u, v, hn1u, hn1d, hz, hbl, hbd, hv, hid⟩ :=
    hCM O m ϖ s hc hm hs γ n₀ hγ hγl hn.1 hn.2
  have hzR : ∀ α, IsRes (Ideal.span {ϖ₀}) (z α) := fun α =>
    isRes_of_hasWeightedBound ht_pos (hasWeightedBound_of_mem_span h0 (hz α).1)
  have hvR : ∀ i, IsRes (Ideal.span {ϖ₀}) (v i) := fun i => by
    refine isRes_of_hasWeightedBound (d := 0) ht_pos (hasWeightedBound_of_mem_span h0 fun j => span_pow_le ?_ ((hv i).2 j))
    exact (Nat.sub_zero _).le.trans (Nat.le_mul_of_pos_left _ hs)
  have hX : ∀ α, IsRes (Ideal.span {ϖ₀}) (MvPowerSeries.X α : MvPowerSeries (ChangeOfWeight.PositiveRoot m) O) :=
    fun α => isRes_X α
  have hY : ∀ α, IsRes (Ideal.span {ϖ₀}) (MvPowerSeries.C (a α) + z α) :=
    fun α => (isRes_C _).add (hzR α)
  set U' := toRestrictedMatrix (uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (ChangeOfWeight.PositiveRoot m) O)))
    (fun i j => (isRes_and_evF_uS ϖ s hX 0 i j).1) with hU'
  set Y' := toRestrictedMatrix (uS ϖ s (fun α => MvPowerSeries.C (a α) + z α)) (fun i j => (isRes_and_evF_uS ϖ s hY 0 i j).1)
    with hY'
  set N' := n₁.map (algebraMap O (RestrictedSeriesSubalgebra (Ideal.span {ϖ₀}) (ChangeOfWeight.PositiveRoot m))) * Y' with hN'
  set G' := γ.map (algebraMap O (RestrictedSeriesSubalgebra (Ideal.span {ϖ₀}) (ChangeOfWeight.PositiveRoot m))) *
    n₀.map (algebraMap O (RestrictedSeriesSubalgebra (Ideal.span {ϖ₀}) (ChangeOfWeight.PositiveRoot m))) * U' with hG'
  have hN : restrictedMatrixVal N' = n₁.map MvPowerSeries.C * uS ϖ s (fun α => MvPowerSeries.C (a α) + z α) := by
    rw [hN', map_mul, restrictedMatrixVal_map_algebraMap, restrictedMatrixVal_toRestrictedMatrix]
  have hGv : restrictedMatrixVal G' = γ.map MvPowerSeries.C * n₀.map MvPowerSeries.C *
      uS ϖ s (fun α => (MvPowerSeries.X α : MvPowerSeries (ChangeOfWeight.PositiveRoot m) O)) := by
    rw [hG', map_mul, map_mul, restrictedMatrixVal_map_algebraMap, restrictedMatrixVal_map_algebraMap, restrictedMatrixVal_toRestrictedMatrix]
  have hdetv : (restrictedMatrixVal N').det = 1 := by
    rw [hN']
    exact det_uni (uni_mul (uni_map' MvPowerSeries.C ⟨hn1u, hn1d⟩) (isUni_uS _ _ _)) |>.trans rfl
      |> fun h => by rw [← hN']; rw [hN]; exact h
  have hdet : N'.det = 1 := by
    apply Subtype.val_injective
    have := RingHom.map_det ((RestrictedSeriesSubalgebra (Ideal.span {ϖ₀}) (ChangeOfWeight.PositiveRoot m)).val.toRingHom) N'
    exact this.trans hdetv
  set b' := N'.adjugate * G' with hb'
  have hG : G' = N' * b' := by
    rw [hb', ← Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, Matrix.one_mul]
  have hbv : restrictedMatrixVal b' = b := by
    have h1 : restrictedMatrixVal b' = (restrictedMatrixVal N').adjugate * restrictedMatrixVal G' := by
      rw [hb', map_mul]
      congr 1
      exact RingHom.map_adjugate _ _
    rw [h1, hGv, hid, ← hN, ← Matrix.mul_assoc, Matrix.adjugate_mul, hdetv, one_smul, Matrix.one_mul]
  refine ⟨n₁, a, z, u, v, ⟨hn1u, hn1d⟩, hz, hv, fun x => ⟨evMat x b', fun i j hij => ?_, fun i => ?_, ?_⟩⟩
  · rw [evMat_apply, hbv, hbl hij, evF_zero_series]
  · rw [evMat_apply, hbv, hbd i, show (1 : MvPowerSeries (ChangeOfWeight.PositiveRoot m) O) = MvPowerSeries.C 1 from (map_one _).symm,
      restricted_eval_mul (isRes_C _) ((isRes_C 1).add (hvR i)), restricted_eval_C, restricted_eval_add (isRes_C 1) (hvR i), restricted_eval_C]
  · have e1 : evMat x G' = γ * n₀ * ScaledUnipotentMatrix ϖ s x := by
      have hx : (fun q : ChangeOfWeight.PositiveRoot m => evF (Ideal.span {ϖ₀})
          (MvPowerSeries.X q : MvPowerSeries (ChangeOfWeight.PositiveRoot m) O) x) = x := funext fun q => restricted_eval_X q x
      rw [hG', map_mul, map_mul, evMat_map_algebraMap, evMat_map_algebraMap, hU', evMat_liftR_uS_eq_umat ϖ s hX x]
      exact congrArg (fun y => γ * n₀ * ScaledUnipotentMatrix ϖ s y) hx
    have e2 : evMat x N' = n₁ * ScaledUnipotentMatrix ϖ s (fun α => a α + evF (Ideal.span {ϖ₀}) (z α) x) := by
      have hx : (fun q : ChangeOfWeight.PositiveRoot m => evF (Ideal.span {ϖ₀}) (MvPowerSeries.C (a q) + z q) x) =
          fun α => a α + evF (Ideal.span {ϖ₀}) (z α) x :=
        funext fun q => by rw [restricted_eval_add (isRes_C _) (hzR q), restricted_eval_C]
      rw [hN', map_mul, evMat_map_algebraMap, hY', evMat_liftR_uS_eq_umat ϖ s hY x]
      exact congrArg (fun y => n₁ * ScaledUnipotentMatrix ϖ s y) hx
    rw [← e1, ← e2, ← map_mul, ← hG]

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn

theorem evF_mem_of_coeff {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R] {ι : Type}
    {f : MvPowerSeries ι R} (hf : IsRes I f) (h : ∀ j, MvPowerSeries.coeff j f ∈ I) (x : ι → R) :
    evF I f x ∈ I := by
  have := nsum_mem_pow (hf.isNull_terms x) (k := 1) fun j => by rw [pow_one]; exact Ideal.mul_mem_right _ _ (h j)
  rwa [pow_one] at this

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

structure LocalBaseHypotheses (L : LocalDataAtP O) (ϖ₀ : O) [IsLocalRing O] : Prop where
  jacP : ∀ y, IsUnit (L.ϖp * y + 1)
  uniformizer_mem_nonZeroDivisors : L.ϖp ∈ nonZeroDivisors L.Op
  tauNe : ∀ e, L.τ e L.ϖp ≠ 0
  tauNu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)
  isAdicComplete_emb : ∀ e, IsAdicComplete (Ideal.span {L.τ e L.ϖp}) O
  inSpan : ∀ e, L.τ e L.ϖp ∈ Ideal.span {ϖ₀}
  inMax : ϖ₀ ∈ IsLocalRing.maximalIdeal O
  tauDiv : ∀ (e : L.Emb) (x : L.Op) (k : ℕ), x ∣ L.ϖp ^ k → ∃ u : Oˣ, ∃ j : ℕ, L.τ e x = u * L.τ e L.ϖp ^ j

def mkPt {s : ℕ} {S : Finset L.Emb} (c : Cos L s) (x : S → UnipotentCoordinates.PositiveRoot L.m → O) : Pt L s S := (c, x)

section
variable [IsLocalRing O] {ϖ₀ : O} [IsAdicComplete (Ideal.span {ϖ₀}) O]

theorem LocalBaseHypotheses.mem_max (hH : LocalBaseHypotheses L ϖ₀) (e : L.Emb) : L.τ e L.ϖp ∈ IsLocalRing.maximalIdeal O :=
  (IsLocalRing.mem_maximalIdeal _).2 (hH.tauNu e)

theorem LocalBaseHypotheses.emb_uniformizer_mem_nonZeroDivisors (hH : LocalBaseHypotheses L ϖ₀) (e : L.Emb) : L.τ e L.ϖp ∈ nonZeroDivisors O :=
  mem_nonZeroDivisors_of_ne_zero (hH.tauNe e)

theorem pointMatrix_lowB_eq_of_factorization (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) (e : S) {N B : Matrix (Fin L.m) (Fin L.m) O} (hN : IsUni N)
    (hB : B.IsLowerTriangular) (hBd : ∀ i, IsUnit (B i i))
    (h : (L.τ e).mapMatrix γ * ((L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)) = N * B) :
    PointMatrix (ptAct γ p) e = omap O L.m N ∧ lowB γ p e = omap O L.m B := by
  have hk := pointMatrix_key hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu hγ p e
  have hg : embeddedMatrix γ e * PointMatrix p e = omap O L.m N * omap O L.m B := by
    rw [← map_mul, ← h, embeddedMatrix, PointMatrix, map_mul, map_mul, map_mul]
  have hB' : IsRegularLowerTriangular (omap O L.m B) := by
    refine isRegularLowerTriangular_of_isUnit (fun i j hij => ?_) fun i => ?_
    · simp [omap, hB hij]
    · exact isUnit_iff_ne_zero.2 fun h0 => by
        have := (hBd i).map O.subtype
        simp only [omap, RingHom.mapMatrix_apply, map_apply] at h0
        exact this.ne_zero h0
  obtain ⟨h1, h2⟩ := upper_lower_factors_eq_of_eq_mul (uni_map' O.subtype hN) hB' hg
  exact ⟨hk.2.2.trans h1, h2⟩

theorem inv_rep_mul_umat_eq_umat_ptAct {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (p : Pt L s S) (e : S)
    {n₁ : Matrix (Fin L.m) (Fin L.m) O} {y : UnipotentCoordinates.PositiveRoot L.m → O}
    (hP : PointMatrix (ptAct γ p) e = omap O L.m (n₁ * ScaledUnipotentMatrix (L.τ e L.ϖp) s y)) :
    ((L.τ e).mapMatrix (ptAct γ p).1.rep)⁻¹ * n₁ * ScaledUnipotentMatrix (L.τ e L.ϖp) s y =
      ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e) := by
  have h1 : (L.τ e).mapMatrix (ptAct γ p).1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e) =
      n₁ * ScaledUnipotentMatrix (L.τ e L.ϖp) s y := mapIntegers_inj hP
  rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, uni_inv_mul (uni_map' _ (ptAct γ p).1.rep_uni),
    Matrix.one_mul]

end

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}
variable [IsLocalRing O] {ϖ₀ : O} [IsAdicComplete (Ideal.span {ϖ₀}) O]

omit [IsAdicComplete (Ideal.span {ϖ₀}) O] in
theorem unit_one_add {y : O} (hy : y ∈ IsLocalRing.maximalIdeal O) : IsUnit (1 + y) := by
  by_contra hn
  have h1 : 1 + y ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hn
  have h2 := Ideal.sub_mem _ h1 hy
  rw [add_sub_cancel_right] at h2
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h2)

theorem iwahori_ptAct_coord_eq_add_evF (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} (hs : 1 ≤ s) {S : Finset L.Emb}
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : Cos L s) (e : S) :
    ∃ (a' : ChangeOfWeight.PositiveRoot L.m → O) (z' : ChangeOfWeight.PositiveRoot L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O)
      (u : Fin L.m → Oˣ) (v : Fin L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O),
      (∀ α, HasWeightedBound (L.τ e L.ϖp) ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht α) (z' α) ∧
        MvPowerSeries.constantCoeff (z' α) = 0) ∧
      (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧
        ∀ j, MvPowerSeries.coeff j (v i) ∈ Ideal.span {(L.τ e L.ϖp) ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)}) ∧
      ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O,
        (∀ q : ChangeOfWeight.PositiveRoot L.m, (ptAct γ (mkPt c x)).2 e q = a' q + evF (Ideal.span {ϖ₀}) (z' q) (x e)) ∧
        ∀ i, lowB γ (mkPt c x) e i i =
          ((u i : O) : F) * ((1 + evF (Ideal.span {ϖ₀}) (v i) (x e) : O) : F) := by
  have hγm : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  set f := L.τ e with hf
  have hdet : IsUnit (f.mapMatrix γ).det := by rw [← RingHom.map_det]; exact hγ.1.map f
  have hlow : ∀ i j, j < i → f.mapMatrix γ i j ∈ Ideal.span {f L.ϖp} := fun i j h => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hγ.2 i j h)
    exact Ideal.mem_span_singleton'.2 ⟨f r, by rw [RingHom.mapMatrix_apply, map_apply, ← hr, map_mul]⟩
  obtain ⟨n₁, a, z, u, v, hn1, hz, hv, hpt⟩ := claim_pt (ϖ₀ := ϖ₀) hCM (hH.isAdicComplete_emb e) (hH.mem_max e) hs
    (hH.inSpan e) hdet hlow (uni_map' f (Cos.rep_uni c))
  have hzR : ∀ q, IsRes (Ideal.span {ϖ₀}) (z q) := fun q =>
    isRes_of_hasWeightedBound ht_pos (hasWeightedBound_of_mem_span (hH.inSpan e) (hz q).1)
  have hvR : ∀ i, IsRes (Ideal.span {ϖ₀}) (v i) := fun i => by
    refine isRes_of_hasWeightedBound (d := 0) ht_pos (hasWeightedBound_of_mem_span (hH.inSpan e) fun j => span_pow_le ?_ ((hv i).2 j))
    exact (Nat.sub_zero _).le.trans (Nat.le_mul_of_pos_left _ hs)
  have key : ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O,
      PointMatrix (ptAct γ (mkPt c x)) e = omap O L.m (n₁ * ScaledUnipotentMatrix (f L.ϖp) s
        (fun α => a α + evF (Ideal.span {ϖ₀}) (z α) (x e))) ∧
      ∃ B : Matrix (Fin L.m) (Fin L.m) O, lowB γ (mkPt c x) e = omap O L.m B ∧
        ∀ i, B i i = u i * (1 + evF (Ideal.span {ϖ₀}) (v i) (x e)) := fun x => by
    obtain ⟨B, hBl, hBd, hB⟩ := hpt (x e)
    have hunit : ∀ i, IsUnit (B i i) := fun i => by
      rw [hBd i]
      refine (u i).isUnit.mul ?_
      have hm : evF (Ideal.span {ϖ₀}) (v i) (x e) ∈ IsLocalRing.maximalIdeal O := by
        refine (Ideal.span_singleton_le_iff_mem _).2 hH.inMax (evF_mem_of_coeff (hvR i) (fun j => ?_) _)
        refine (Ideal.span_singleton_le_iff_mem _).2 (hH.inSpan e) ?_
        by_cases hj : j = 0
        · subst hj
          rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, (hv i).1]; exact Ideal.zero_mem _
        · have h1 : 1 ≤ s * weightedDegree ChangeOfWeight.PositiveRoot.ht j := by
            obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hj
            have := le_weightedDegree (fun q => ht_pos q) j k
            have h2 : 1 ≤ j k := Nat.one_le_iff_ne_zero.2 (by simpa using hk)
            nlinarith
          have h3 := span_pow_le (ϖ := f L.ϖp) (a := 1) h1 ((hv i).2 j)
          rwa [pow_one] at h3
      exact unit_one_add hm
    have hfac : f.mapMatrix γ * (f.mapMatrix (mkPt c x : Pt L s S).1.rep *
        ScaledUnipotentMatrix (f L.ϖp) s ((mkPt c x : Pt L s S).2 e)) =
        (n₁ * ScaledUnipotentMatrix (f L.ϖp) s (fun α => a α + evF (Ideal.span {ϖ₀}) (z α) (x e))) * B := by
      rw [← Matrix.mul_assoc]; exact hB
    obtain ⟨h1, h2⟩ := pointMatrix_lowB_eq_of_factorization hH hγm (mkPt c x) e (uni_mul hn1 (isUni_umat _ _ _)) hBl hunit hfac
    exact ⟨h1, B, h2, hBd⟩
  have hW0 := inv_rep_mul_umat_eq_umat_ptAct (mkPt c (fun _ _ => 0)) e (key fun _ _ => 0).1
  obtain ⟨b', hb'⟩ := exists_eq_umat_of_mul_umat_eq (hH.emb_uniformizer_mem_nonZeroDivisors e) hW0
  refine ⟨trCst b' a z, trSer b' a z, u, v, fun α => hasWeightedBound_trSer b' a (fun q => (hz q).1) α, hv,
    fun x => ⟨fun q => ?_, fun i => ?_⟩⟩
  · have hx := inv_rep_mul_umat_eq_umat_ptAct (mkPt c x) e (key x).1
    have hx' : ScaledUnipotentMatrix (f L.ϖp) s b' * ScaledUnipotentMatrix (f L.ϖp) s
        (fun α => a α + evF (Ideal.span {ϖ₀}) (z α) (x e)) =
        ScaledUnipotentMatrix (f L.ϖp) s ((ptAct γ (mkPt c x)).2 e) := by
      rw [← hb']; exact hx
    rw [coord_of_mul (hH.emb_uniformizer_mem_nonZeroDivisors e) hx' q, ← evF_trSer b' a hzR (x e) q]
  · obtain ⟨B, hBe, hBd⟩ := (key x).2
    rw [hBe]
    simp only [omap, RingHom.mapMatrix_apply, map_apply, Subring.coe_subtype, hBd i]
    push_cast
    rfl

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def torusContraction {m : ℕ} (lam : ChangeOfWeight.PositiveRoot m → O) (y : ChangeOfWeight.PositiveRoot m → O) : ChangeOfWeight.PositiveRoot m → O :=
  fun q => y q * lam q

theorem hasWeightedBound_X {R : Type} [CommRing R] {m : ℕ} (ϖ : R) (q : ChangeOfWeight.PositiveRoot m) :
    HasWeightedBound ϖ ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht q) (MvPowerSeries.X q : MvPowerSeries (ChangeOfWeight.PositiveRoot m) R) := fun j => by
  classical
  rw [MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    have : weightedDegree ChangeOfWeight.PositiveRoot.ht (Finsupp.single q 1) = ChangeOfWeight.PositiveRoot.ht q := by simp [weightedDegree]
    rw [this, Nat.sub_self, pow_zero, Ideal.span_singleton_one]; trivial
  · exact Ideal.zero_mem _

variable [IsLocalRing O] {ϖ₀ : O} [IsAdicComplete (Ideal.span {ϖ₀}) O]

theorem tor_coord (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} {S : Finset L.Emb} {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (c : Cos L s) (e : S) :
    ∃ (a' : ChangeOfWeight.PositiveRoot L.m → O) (z' : ChangeOfWeight.PositiveRoot L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O),
      (∀ α, HasWeightedBound (L.τ e L.ϖp) ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht α) (z' α) ∧
        MvPowerSeries.constantCoeff (z' α) = 0) ∧
      ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O,
        (∀ q : ChangeOfWeight.PositiveRoot L.m, (ptAct (diagonal d) (mkPt c x)).2 e q =
          a' q + evF (Ideal.span {ϖ₀}) (z' q)
            (torusContraction (fun α : ChangeOfWeight.PositiveRoot L.m => L.τ e (diagonalQuotient d hd α.1.1 α.1.2)) (x e))) ∧
        ∀ i, lowB (diagonal d) (mkPt c x) e i i = ((L.τ e (d i) : O) : F) := by
  set f := L.τ e with hf
  set lam : ChangeOfWeight.PositiveRoot L.m → O := fun α => f (diagonalQuotient d hd α.1.1 α.1.2) with hlam
  have key := fun x : S → UnipotentCoordinates.PositiveRoot L.m → O =>
    ptAct_tor hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu hd hk (mkPt c x) e
  have hW0 := inv_rep_mul_umat_eq_umat_ptAct (mkPt c (fun _ _ => 0)) e (key fun _ _ => 0).2.2
  obtain ⟨b', hb'⟩ := exists_eq_umat_of_mul_umat_eq (hH.emb_uniformizer_mem_nonZeroDivisors e) hW0
  have hXR : ∀ q : ChangeOfWeight.PositiveRoot L.m, IsRes (Ideal.span {ϖ₀})
      (MvPowerSeries.X q : MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O) := fun q => isRes_X q
  refine ⟨trCst b' 0 (fun q => MvPowerSeries.X q), trSer b' 0 (fun q => MvPowerSeries.X q),
    fun α => hasWeightedBound_trSer b' 0 (fun q => hasWeightedBound_X _ q) α, fun x => ⟨fun q => ?_, fun i => ?_⟩⟩
  · have hx := inv_rep_mul_umat_eq_umat_ptAct (mkPt c x) e (key x).2.2
    have hev : (fun α : ChangeOfWeight.PositiveRoot L.m => (0 : ChangeOfWeight.PositiveRoot L.m → O) α + evF (Ideal.span {ϖ₀})
        (MvPowerSeries.X α : MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O) (torusContraction lam (x e))) =
        torusContraction lam (x e) := funext fun α => by rw [restricted_eval_X, Pi.zero_apply, zero_add]
    have hx' : ScaledUnipotentMatrix (f L.ϖp) s b' * ScaledUnipotentMatrix (f L.ϖp) s (fun α : ChangeOfWeight.PositiveRoot L.m => (0 : ChangeOfWeight.PositiveRoot L.m → O) α +
        evF (Ideal.span {ϖ₀}) (MvPowerSeries.X α : MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O)
          (torusContraction lam (x e))) = ScaledUnipotentMatrix (f L.ϖp) s ((ptAct (diagonal d) (mkPt c x)).2 e) := by
      rw [hev, ← hb']; exact hx
    rw [coord_of_mul (hH.emb_uniformizer_mem_nonZeroDivisors e) hx' q]
    exact (evF_trSer b' 0 hXR (torusContraction lam (x e)) q).symm
  · rw [(key x).2.1, embeddedMatrix]
    simp [omap, hf]

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]

def ptVal [Algebra O A] {S : Finset L.Emb} (x : S → UnipotentCoordinates.PositiveRoot L.m → O) : S × ChangeOfWeight.PositiveRoot L.m → A :=
  fun q => algebraMap O A (x q.1 q.2)

def wtS {S : Finset L.Emb} : S × ChangeOfWeight.PositiveRoot L.m → ℕ := fun q => ChangeOfWeight.PositiveRoot.ht q.2

def IsAnalyticWith [IsLocalRing A] [Algebra O A] {s : ℕ} {S : Finset L.Emb}
    (P : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A → Prop) (f : PointFunctionSpace L s S A) : Prop :=
  ∀ c : Cos L s, ∃ g : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A, IsRes (IsLocalRing.maximalIdeal A) g ∧ P g ∧
    ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O, f (mkPt c x) = evF (IsLocalRing.maximalIdeal A) g (ptVal x)

def IsAnalyticFunction [IsLocalRing A] [Algebra O A] {s : ℕ} {S : Finset L.Emb} (f : PointFunctionSpace L s S A) : Prop :=
  IsAnalyticWith (fun _ => True) f

def IsAnalyticWeightedBound [IsLocalRing A] [Algebra O A] {s : ℕ} {S : Finset L.Emb} (ϖ₀ : O) (d : ℕ)
    (f : PointFunctionSpace L s S A) : Prop :=
  IsAnalyticWith (fun g => HasWeightedBound (algebraMap O A ϖ₀) wtS d g) f

section scale
variable {ι : Type}

def rescaleSeries (μ : ι → A) (g : MvPowerSeries ι A) : MvPowerSeries ι A :=
  fun j => monomialValue₄ μ j * MvPowerSeries.coeff j g

theorem coeff_rescaleSeries (μ : ι → A) (g : MvPowerSeries ι A) (j : ι →₀ ℕ) :
    MvPowerSeries.coeff j (rescaleSeries μ g) = monomialValue₄ μ j * MvPowerSeries.coeff j g := rfl

theorem isRes_rescaleSeries {I : Ideal A} (μ : ι → A) {g : MvPowerSeries ι A} (hg : IsRes I g) : IsRes I (rescaleSeries μ g) :=
  IsNull.mono hg fun k j h => by rw [coeff_rescaleSeries]; exact Ideal.mul_mem_left _ _ h

theorem mval_mul_eq_mul_mval (μ x : ι → A) (j : ι →₀ ℕ) : monomialValue₄ (fun i => μ i * x i) j = monomialValue₄ μ j * monomialValue₄ x j := by
  unfold monomialValue₄
  rw [← Finsupp.prod_mul]
  congr 1
  funext i k
  exact mul_pow _ _ _

theorem evF_rescaleSeries (I : Ideal A) (μ : ι → A) (g : MvPowerSeries ι A) (x : ι → A) :
    evF I (rescaleSeries μ g) x = evF I g (fun i => μ i * x i) := by
  unfold evF
  congr 1
  funext j
  rw [coeff_rescaleSeries, mval_mul_eq_mul_mval]
  ring

end scale
end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn

theorem span_pow_change {R : Type} [CommRing R] {ϖ ϖ₀ : R} (h : ϖ ∈ Ideal.span {ϖ₀}) (n : ℕ) :
    Ideal.span {ϖ ^ n} ≤ Ideal.span {ϖ₀ ^ n} := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨r ^ n, by rw [← hr, mul_pow]⟩)

theorem one_le_wdeg_height {m : ℕ} {j : ChangeOfWeight.PositiveRoot m →₀ ℕ} (hj : j ≠ 0) : 1 ≤ weightedDegree ChangeOfWeight.PositiveRoot.ht j := by
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hj
  have := le_weightedDegree (fun q => ht_pos q) j k
  have h2 : 1 ≤ j k := Nat.one_le_iff_ne_zero.2 (by simpa using hk)
  omega

theorem v_props {R : Type} [CommRing R] {m s c : ℕ} {ϖ ϖ₀ : R} (h0 : ϖ ∈ Ideal.span {ϖ₀}) (hs : c + 1 ≤ s)
    {v : MvPowerSeries (ChangeOfWeight.PositiveRoot m) R} (hv0 : MvPowerSeries.constantCoeff v = 0)
    (hv : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)}) :
    IsRes (Ideal.span {ϖ₀}) v ∧
      (∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ₀ ^ (weightedDegree ChangeOfWeight.PositiveRoot.ht j + c)}) ∧
      ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ₀} ^ s := by
  have hv' : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ₀ ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)} :=
    fun j => span_pow_change h0 _ (hv j)
  have hz : ∀ j, j = 0 → MvPowerSeries.coeff j v = 0 := fun j hj => by
    subst hj; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv0]
  refine ⟨isRes_of_hasWeightedBound (d := 0) ht_pos fun j => span_pow_le ?_ (hv' j), fun j => ?_, fun j => ?_⟩
  · have : 1 ≤ s := by omega
    exact (Nat.sub_zero _).le.trans (Nat.le_mul_of_pos_left _ this)
  · by_cases hj : j = 0
    · rw [hz j hj]; exact Ideal.zero_mem _
    · refine span_pow_le ?_ (hv' j)
      have := one_le_wdeg_height hj
      nlinarith
  · rw [Ideal.span_singleton_pow]
    by_cases hj : j = 0
    · rw [hz j hj]; exact Ideal.zero_mem _
    · refine span_pow_le ?_ (hv' j)
      have := one_le_wdeg_height hj
      nlinarith

theorem evF_mem_pow {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R] {ι : Type}
    {f : MvPowerSeries ι R} (hf : IsRes I f) {k : ℕ} (h : ∀ j, MvPowerSeries.coeff j f ∈ I ^ k) (x : ι → R) :
    evF I f x ∈ I ^ k :=
  nsum_mem_pow (hf.isNull_terms x) fun j => Ideal.mul_mem_right _ _ (h j)

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]
variable [IsLocalRing O] {ϖ₀ : O}

theorem comp_core (hEv : T.EvSub) [IsLocalRing A] [Algebra O A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsAdicComplete (Ideal.span {ϖ₀}) O]
    (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A) (hH : LocalBaseHypotheses L ϖ₀) {S : Finset L.Emb}
    (a' : S → ChangeOfWeight.PositiveRoot L.m → O) (z' : S → ChangeOfWeight.PositiveRoot L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O)
    (hz : ∀ (e : S) α, HasWeightedBound (L.τ e L.ϖp) ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht α) (z' e α) ∧
      MvPowerSeries.constantCoeff (z' e α) = 0)
    (d : ℕ) {f : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A} (hf : IsRes (IsLocalRing.maximalIdeal A) f) :
    ∃ g : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A, IsRes (IsLocalRing.maximalIdeal A) g ∧
      (HasWeightedBound (algebraMap O A ϖ₀) wtS d f → HasWeightedBound (algebraMap O A ϖ₀) wtS d g) ∧
      ∀ y : S → UnipotentCoordinates.PositiveRoot L.m → O, evF (IsLocalRing.maximalIdeal A) g (ptVal y) =
        evF (IsLocalRing.maximalIdeal A) f
          (ptVal (L := L) (fun e (q : ChangeOfWeight.PositiveRoot L.m) => a' e q + evF (Ideal.span {ϖ₀}) (z' e q) (y e))) := by
  have hinj : ∀ e : S, Function.Injective (fun β : ChangeOfWeight.PositiveRoot L.m => (e, β)) :=
    fun e β β' h => (Prod.mk.inj h).2
  obtain ⟨g, hg, hgw, hge⟩ := hEv O A (S × ChangeOfWeight.PositiveRoot L.m) ϖ₀ wtS d f (fun q => a' q.1 q.2)
    (fun q => renameSeries (fun β => (q.1, β)) (z' q.1 q.2)) inferInstance inferInstance hϖA
    (fun q => ht_pos q.2) hf
    (fun q => ⟨wtB_renS_of_injective (hinj q.1) (hasWeightedBound_of_mem_span (hH.inSpan q.1) (hz q.1 q.2).1),
      (constantCoeff_renS_of_injective (hinj q.1) _).trans (hz q.1 q.2).2⟩)
  refine ⟨g, hg, hgw, fun y => ?_⟩
  have := hge (fun q => y q.1 q.2)
  refine this.trans ?_
  congr 1
  funext q
  simp only [ptVal]
  rw [evF_renS_eq_evF_comp (hinj q.1) (isRes_of_hasWeightedBound ht_pos (hasWeightedBound_of_mem_span (hH.inSpan q.1) (hz q.1 q.2).1))]
  rfl

end ChangeOfWeight.LoFn
end
end
