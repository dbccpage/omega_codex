import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.TranslatedCoordinates
section

noncomputable section
open Matrix ChangeOfWeight ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.LoFn

namespace PhiModuleTheory.D.IwahoriCoordinates
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} [IsLocalRing O]

theorem upper_lower_factorisation_point_action {s : ℕ} (hH : Hyp L s) {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) (e : S) {N B : Matrix (Fin L.m) (Fin L.m) O} (hN : IsUni N)
    (hB : B.IsLowerTriangular) (hBd : ∀ i, IsUnit (B i i))
    (h : (L.τ e).mapMatrix γ * ((L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)) = N * B) :
    PointMatrix (ptAct γ p) e = omap O L.m N ∧ lowB γ p e = omap O L.m B := by
  have hk := pointMatrix_key hH.hJ hH.hϖ hH.hτ hH.hτu hγ p e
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

theorem iwahori_action_coordinates (hCM : T.ClaimMat) {s : ℕ} (hH : Hyp L s) {S : Finset L.Emb}
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : Cos L s) (e : S) :
    ∃ (a' : ChangeOfWeight.PositiveRoot L.m → O) (z' : ChangeOfWeight.PositiveRoot L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O)
      (u : Fin L.m → Oˣ) (v : Fin L.m → MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O),
      (∀ α, HasWeightedBound (L.τ e L.ϖp) ChangeOfWeight.PositiveRoot.ht (ChangeOfWeight.PositiveRoot.ht α) (z' α) ∧
        MvPowerSeries.constantCoeff (z' α) = 0) ∧
      (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧
        ∀ j, MvPowerSeries.coeff j (v i) ∈ Ideal.span {(L.τ e L.ϖp) ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)}) ∧
      ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O,
        (∀ q : ChangeOfWeight.PositiveRoot L.m, (ptAct γ (mkPt c x)).2 e q =
          a' q + evF (Ideal.span {L.τ e L.ϖp}) (z' q) (x e)) ∧
        ∀ i, lowB γ (mkPt c x) e i i =
          ((u i : O) : F) * ((1 + evF (Ideal.span {L.τ e L.ϖp}) (v i) (x e) : O) : F) := by
  have hγm : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  set f := L.τ e with hf
  have : IsAdicComplete (Ideal.span {f L.ϖp}) O := hH.cpl e
  have h0 : f L.ϖp ∈ Ideal.span {f L.ϖp} := Ideal.mem_span_singleton_self _
  have hmax : f L.ϖp ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 (hH.hτu e)
  have hnzd : f L.ϖp ∈ nonZeroDivisors O := mem_nonZeroDivisors_of_ne_zero (hH.hτ e)
  have hdet : IsUnit (f.mapMatrix γ).det := by rw [← RingHom.map_det]; exact hγ.1.map f
  have hlow : ∀ i j, j < i → f.mapMatrix γ i j ∈ Ideal.span {f L.ϖp} := fun i j h => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hγ.2 i j h)
    exact Ideal.mem_span_singleton'.2 ⟨f r, by rw [RingHom.mapMatrix_apply, map_apply, ← hr, map_mul]⟩
  obtain ⟨n₁, a, z, u, v, hn1, hz, hv, hpt⟩ := claim_pt (ϖ₀ := f L.ϖp) hCM (hH.cpl e) hmax hH.one
    h0 hdet hlow (uni_map' f (Cos.rep_uni c))
  have hzR : ∀ q, IsRes (Ideal.span {f L.ϖp}) (z q) := fun q =>
    isRes_of_hasWeightedBound ht_pos (hz q).1
  have hvR : ∀ i, IsRes (Ideal.span {f L.ϖp}) (v i) := fun i => by
    refine isRes_of_hasWeightedBound (d := 0) ht_pos (fun j => span_pow_le ?_ ((hv i).2 j))
    exact (Nat.sub_zero _).le.trans (Nat.le_mul_of_pos_left _ hH.one)
  have key : ∀ x : S → UnipotentCoordinates.PositiveRoot L.m → O,
      PointMatrix (ptAct γ (mkPt c x)) e = omap O L.m (n₁ * ScaledUnipotentMatrix (f L.ϖp) s
        (fun α => a α + evF (Ideal.span {f L.ϖp}) (z α) (x e))) ∧
      ∃ B : Matrix (Fin L.m) (Fin L.m) O, lowB γ (mkPt c x) e = omap O L.m B ∧
        ∀ i, B i i = u i * (1 + evF (Ideal.span {f L.ϖp}) (v i) (x e)) := fun x => by
    obtain ⟨B, hBl, hBd, hB⟩ := hpt (x e)
    have hunit : ∀ i, IsUnit (B i i) := fun i => by
      rw [hBd i]
      refine (u i).isUnit.mul ?_
      have hm : evF (Ideal.span {f L.ϖp}) (v i) (x e) ∈ IsLocalRing.maximalIdeal O := by
        refine (Ideal.span_singleton_le_iff_mem _).2 hmax (evF_mem_of_coeff (hvR i) (fun j => ?_) _)
        by_cases hj : j = 0
        · subst hj
          rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, (hv i).1]; exact Ideal.zero_mem _
        · have h1 : 1 ≤ s * weightedDegree ChangeOfWeight.PositiveRoot.ht j := by
            obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hj
            have := le_weightedDegree (fun q => ht_pos q) j k
            have h2 : 1 ≤ j k := Nat.one_le_iff_ne_zero.2 (by simpa using hk)
            have h3 := hH.one
            nlinarith
          have h3 := span_pow_le (ϖ := f L.ϖp) (a := 1) h1 ((hv i).2 j)
          rwa [pow_one] at h3
      exact unit_one_add hm
    have hfac : f.mapMatrix γ * (f.mapMatrix (mkPt c x : Pt L s S).1.rep *
        ScaledUnipotentMatrix (f L.ϖp) s ((mkPt c x : Pt L s S).2 e)) =
        (n₁ * ScaledUnipotentMatrix (f L.ϖp) s (fun α => a α + evF (Ideal.span {f L.ϖp}) (z α) (x e))) * B := by
      rw [← Matrix.mul_assoc]; exact hB
    obtain ⟨h1, h2⟩ := upper_lower_factorisation_point_action hH hγm (mkPt c x) e (uni_mul hn1 (isUni_umat _ _ _)) hBl hunit hfac
    exact ⟨h1, B, h2, hBd⟩
  have hW0 := inv_rep_mul_umat_eq_umat_ptAct (mkPt c (fun _ _ => 0)) e (key fun _ _ => 0).1
  obtain ⟨b', hb'⟩ := exists_eq_umat_of_mul_umat_eq hnzd hW0
  refine ⟨trCst b' a z, trSer b' a z, u, v, fun α => hasWeightedBound_trSer b' a (fun q => (hz q).1) α, hv,
    fun x => ⟨fun q => ?_, fun i => ?_⟩⟩
  · have hx := inv_rep_mul_umat_eq_umat_ptAct (mkPt c x) e (key x).1
    have hx' : ScaledUnipotentMatrix (f L.ϖp) s b' * ScaledUnipotentMatrix (f L.ϖp) s
        (fun α => a α + evF (Ideal.span {f L.ϖp}) (z α) (x e)) =
        ScaledUnipotentMatrix (f L.ϖp) s ((ptAct γ (mkPt c x)).2 e) := by
      rw [← hb']; exact hx
    rw [coord_of_mul hnzd hx' q, ← evF_trSer b' a hzR (x e) q]
  · obtain ⟨B, hBe, hBd⟩ := (key x).2
    rw [hBe]
    simp only [omap, RingHom.mapMatrix_apply, map_apply, Subring.coe_subtype, hBd i]
    push_cast
    rfl

end PhiModuleTheory.D.IwahoriCoordinates
end
end
section

noncomputable section
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.LoFn

namespace PhiModuleTheory.D

theorem iwahoriCosetAnalyticAction_holds : IwahoriCosetAnalyticAction := by
  intro F _ O _ L s S hH hCM γ hγ c e
  have : IsAdicComplete (Ideal.span {L.τ e L.ϖp}) O := hH.cpl e
  obtain ⟨a', z', u, v, hz, hv, hx⟩ := IwahoriCoordinates.iwahori_action_coordinates hCM hH hγ c e
  refine ⟨cosAct L s γ c, fun α => MvPowerSeries.C (σ := ChangeOfWeight.PositiveRoot L.m) (a' α) + z' α, u, v,
    fun α => hasWeightedBound_add (hasWeightedBound_C _ _) (hz α).1, hv, ?_⟩
  intro p hp
  subst hp
  refine ⟨rfl, fun α => ?_, fun i => ?_⟩
  · have h1 : (ptAct γ p).2 e α = _ := (hx p.2).1 α
    have h3 : ∀ (β : ChangeOfWeight.PositiveRoot L.m) (w : ChangeOfWeight.PositiveRoot L.m → O),
        evF (Ideal.span {L.τ e L.ϖp}) (MvPowerSeries.C (a' β) + z' β) w =
          a' β + evF (Ideal.span {L.τ e L.ϖp}) (z' β) w := fun β w => by
      rw [restricted_eval_add (isRes_C _) (isRes_of_hasWeightedBound ht_pos (hz β).1), restricted_eval_C]
    exact h1.trans (h3 α (p.2 e)).symm
  · have h2 : lowB γ p e i i = _ := (hx p.2).2 i
    rw [h2]
    push_cast
    rfl

end PhiModuleTheory.D
end
end
