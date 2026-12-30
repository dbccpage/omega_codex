import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.TranslatedCoordinates
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.Uniformizer
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]
variable [IsLocalRing O] {ϖ₀ : O}

theorem exists_restrictedSeries_of_mem_iwahori (hCM : T.ClaimMat) (hEv : T.EvSub) [IsLocalRing A] [Algebra O A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsAdicComplete (Ideal.span {ϖ₀}) O]
    (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A) (hH : LocalBaseHypotheses L ϖ₀) {cK s : ℕ}
    (hs : cK + 1 ≤ s) {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
    (hK : IsAnalyticJointWeight O A ϖ₀ cK H κ) (hW : LowerDiagonalUnitsMem L s S H) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂)
    (f : PointFunctionSpace L s S A) (d : ℕ) (c : Cos L s) {g : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A}
    (hg : IsRes (IsLocalRing.maximalIdeal A) g)
    (hfg : ∀ x, f (mkPt (cosAct L s γ c) x) = evF (IsLocalRing.maximalIdeal A) g (ptVal x)) :
    ∃ G : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A, IsRes (IsLocalRing.maximalIdeal A) G ∧
      (HasWeightedBound (algebraMap O A ϖ₀) wtS d g → HasWeightedBound (algebraMap O A ϖ₀) wtS d G) ∧
      ∀ x, actF H κ γ f (mkPt c x) = evF (IsLocalRing.maximalIdeal A) G (ptVal x) := by
  have hγm : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  have hco := fun e : S => iwahori_ptAct_coord_eq_add_evF (ϖ₀ := ϖ₀) hCM hH (by omega : 1 ≤ s) hγ c e
  choose a' z' u v hz hv hx using hco
  obtain ⟨g', hg', hgw', hge'⟩ := comp_core hEv hϖA hH a' z' hz d hg
  have hinj : ∀ e : S, Function.Injective (fun β : ChangeOfWeight.PositiveRoot L.m => (e, β)) :=
    fun e β β' h => (Prod.mk.inj h).2
  have hvp := fun (e : S) (i : Fin L.m) => v_props (hH.inSpan e) hs (hv e i).1 (hv e i).2
  obtain ⟨k, hk, hkw, hke⟩ := hK (S × ChangeOfWeight.PositiveRoot L.m) wtS (fun q => u q.1 q.2)
    (fun q => renameSeries (fun β => (q.1, β)) (v q.1 q.2)) (fun q => ht_pos q.2)
    (fun q l => coeff_renS_mem_ideal (hinj q.1) (P := fun J => Ideal.span {ϖ₀ ^ (weightedDegree wtS J + cK)})
      (fun j => by rw [wdeg_mapDomain]; exact (hvp q.1 q.2).2.1 j) l)
  refine ⟨k * g', hk.mul hg', fun hw => by simpa using hasWeightedBound_mul hkw (hgw' hw), fun x => ?_⟩
  have hym : ∀ q : S × Fin L.m, evF (Ideal.span {ϖ₀}) (v q.1 q.2) (x q.1) ∈
      IsLocalRing.maximalIdeal O := fun q => by
    have h1 := evF_mem_pow (hvp q.1 q.2).1 (hvp q.1 q.2).2.2 (x q.1)
    have h2 : Ideal.span {ϖ₀} ^ s ≤ IsLocalRing.maximalIdeal O :=
      (Ideal.pow_le_self (by omega)).trans ((Ideal.span_singleton_le_iff_mem _).2 hH.inMax)
    exact h2 h1
  set y : S × Fin L.m → Oˣ := fun q => (unit_one_add (hym q)).unit with hy
  have hwv : lowerDiagonalUnits γ (mkPt c x) = (fun q => u q.1 q.2) * y := by
    funext q
    have hϖF : ((L.τ q.1 L.ϖp : O) : F) ≠ 0 := fun h0 => hH.tauNe q.1 (Subtype.ext h0)
    simp only [lowerDiagonalUnits, Pi.mul_apply]
    rw [(hx q.1 x).2 q.2]
    have : ((u q.1 q.2 : O) : F) * ((1 + evF (Ideal.span {ϖ₀}) (v q.1 q.2) (x q.1) : O) : F) =
        (((u q.1 q.2 * y q : Oˣ) : O) : F) * ((L.τ q.1 L.ϖp : O) : F) ^ 0 := by
      simp [hy]
    rw [this, upart_eq hϖF (hH.tauNu q.1)]
  have hmem := hW γ hγm (mkPt c x)
  have hmem' : (fun q => u q.1 q.2) * y ∈ H := hwv ▸ hmem
  have hke' := hke (fun q => x q.1 q.2) y (fun q => by
    rw [evF_renS_eq_evF_comp (hinj q.1) (hvp q.1 q.2).1]
    simp [hy]
    rfl) hmem'
  have e1 : (⟨lowerDiagonalUnits γ (mkPt c x), hmem⟩ : H) = ⟨_, hmem'⟩ := Subtype.ext hwv
  have e2 : f (ptAct γ (mkPt c x)) = evF (IsLocalRing.maximalIdeal A) g'
      (ptVal x) := by
    rw [hge' x]
    have h1 : ptAct γ (mkPt c x) = mkPt (cosAct L s γ c) (fun e (q : UnipotentCoordinates.PositiveRoot L.m) =>
        a' e q + evF (Ideal.span {ϖ₀}) (z' e q) (show ChangeOfWeight.PositiveRoot L.m → O from x e)) := by
      show (cosAct L s γ c, xNew γ (mkPt c x)) = _
      congr 1
      funext e q
      exact (hx e x).1 q
    rw [h1, hfg]
    rfl
  simp only [actF, wtFac]
  rw [dif_pos hmem, e1, restricted_eval_mul hk hg', e2]
  congr 1
  exact hke'.symm

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]

theorem rescaleSeries_C_mul {ι : Type} (μ : ι → A) (w : A) (g : MvPowerSeries ι A) :
    rescaleSeries μ (MvPowerSeries.C w * g) = MvPowerSeries.C w * rescaleSeries μ g := by
  ext j
  rw [coeff_rescaleSeries, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, coeff_rescaleSeries]
  ring

theorem wtFac_congr {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
    {γ γ' : L.IntegralMatrix₂} {p p' : Pt L s S} (h : lowerDiagonalUnits γ p = lowerDiagonalUnits γ' p') : wtFac H κ γ p = wtFac H κ γ' p' := by
  unfold wtFac
  by_cases hm : lowerDiagonalUnits γ p ∈ H
  · rw [dif_pos hm, dif_pos (h ▸ hm)]
    congr 1
    exact Subtype.ext h
  · rw [dif_neg hm, dif_neg (h ▸ hm)]

def torMu [Algebra O A] {S : Finset L.Emb} (d : Fin L.m → L.Op) (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) :
    S × ChangeOfWeight.PositiveRoot L.m → A :=
  fun q => algebraMap O A (L.τ q.1 (diagonalQuotient d hd q.2.1.1 q.2.1.2))

variable [IsLocalRing O] {ϖ₀ : O}

theorem tor_core (hEv : T.EvSub) [IsLocalRing A] [Algebra O A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsAdicComplete (Ideal.span {ϖ₀}) O]
    (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ}
    {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k)
    (f : PointFunctionSpace L s S A) (dd : ℕ) (c : Cos L s) {g : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A}
    (hg : IsRes (IsLocalRing.maximalIdeal A) g)
    (hfg : ∀ x, f (mkPt (cosAct L s (diagonal d) c) x) = evF (IsLocalRing.maximalIdeal A) g (ptVal x)) :
    ∃ G : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A, IsRes (IsLocalRing.maximalIdeal A) G ∧
      (HasWeightedBound (algebraMap O A ϖ₀) wtS dd g → HasWeightedBound (algebraMap O A ϖ₀) wtS dd G) ∧
      ∀ x, actF H κ (diagonal d) f (mkPt c x) =
        evF (IsLocalRing.maximalIdeal A) (rescaleSeries (torMu d hd) G) (ptVal x) := by
  have hco := fun e : S => tor_coord (ϖ₀ := ϖ₀) hH hd hk c e
  choose a' z' hz hx using hco
  obtain ⟨g', hg', hgw', hge'⟩ := comp_core hEv hϖA hH a' z' hz dd hg
  set w : A := (wtFac H κ (diagonal d) (mkPt c (fun _ _ => 0)) : A) with hw
  refine ⟨MvPowerSeries.C w * g', (isRes_C w).mul hg', fun h => hasWeightedBound_C_mul w (hgw' h), fun x => ?_⟩
  have hwv : lowerDiagonalUnits (diagonal d) (mkPt c x) = lowerDiagonalUnits (diagonal d) (mkPt c (fun _ _ => 0)) := by
    funext q
    simp only [lowerDiagonalUnits]
    rw [(hx q.1 x).2 q.2, (hx q.1 (fun _ _ => 0)).2 q.2]
  set y : S → UnipotentCoordinates.PositiveRoot L.m → O := fun e => torusContraction (fun α : ChangeOfWeight.PositiveRoot L.m =>
    L.τ e (diagonalQuotient d hd α.1.1 α.1.2)) (x e) with hy
  have h1 : ptAct (diagonal d) (mkPt c x) = mkPt (cosAct L s (diagonal d) c) (fun e (q : ChangeOfWeight.PositiveRoot L.m) =>
      a' e q + evF (Ideal.span {ϖ₀}) (z' e q) (y e)) := by
    show (cosAct L s (diagonal d) c, xNew (diagonal d) (mkPt c x)) = _
    congr 1
    funext e q
    exact (hx e x).1 q
  have h2 : ptVal (A := A) y = fun q => torMu d hd q * ptVal x q := by
    funext q
    simp only [ptVal, hy, torusContraction, torMu, map_mul]
    ring
  simp only [actF]
  rw [wtFac_congr H κ hwv, ← hw, h1]
  refine (congrArg (fun t => w * t) ((hfg _).trans (hge' y).symm)).trans ?_
  rw [h2, ← evF_rescaleSeries, rescaleSeries_C_mul, restricted_eval_mul (isRes_C w) (isRes_rescaleSeries _ hg'), restricted_eval_C]

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}
variable [IsLocalRing O] {ϖ₀ : O}

theorem mkPt_eta {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) : mkPt p.1 p.2 = p := rfl

theorem v_unit [IsAdicComplete (Ideal.span {ϖ₀}) O] (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} (hs : 1 ≤ s) (e : L.Emb)
    {v : MvPowerSeries (ChangeOfWeight.PositiveRoot L.m) O} (hv0 : MvPowerSeries.constantCoeff v = 0)
    (hv : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {(L.τ e L.ϖp) ^ (s * weightedDegree ChangeOfWeight.PositiveRoot.ht j)})
    (x : ChangeOfWeight.PositiveRoot L.m → O) :
    evF (Ideal.span {ϖ₀}) v x ∈ Ideal.span {ϖ₀} ^ s ∧
      IsUnit (1 + evF (Ideal.span {ϖ₀}) v x) := by
  have hvp := v_props (c := 0) (hH.inSpan e) (by omega) hv0 hv
  have h1 := evF_mem_pow hvp.1 hvp.2.2 x
  refine ⟨h1, unit_one_add ?_⟩
  have h2 : Ideal.span {ϖ₀} ^ s ≤ IsLocalRing.maximalIdeal O :=
    (Ideal.pow_le_self (by omega)).trans ((Ideal.span_singleton_le_iff_mem _).2 hH.inMax)
  exact h2 h1

theorem upForm_lowB_diag_of_mem_iwahori [IsAdicComplete (Ideal.span {ϖ₀}) O] (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ}
    (hs : 1 ≤ s) {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S) (i : Fin L.m) :
    UpForm (L.τ e L.ϖp) (lowB γ p e i i) := by
  obtain ⟨a', z', u, v, -, hv, hx⟩ := iwahori_ptAct_coord_eq_add_evF (ϖ₀ := ϖ₀) hCM hH hs hγ p.1 e
  have hu := (v_unit hH hs e (hv i).1 (hv i).2 (p.2 e)).2
  refine ⟨u i * hu.unit, 0, ((hx p.2).2 i).trans ?_⟩
  simp

theorem lowUp_tor (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} {S : Finset L.Emb} {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) (e : S)
    (i : Fin L.m) : UpForm (L.τ e L.ϖp) (lowB (diagonal d) p e i i) := by
  rw [(ptAct_tor hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu hd hk p e).2.1, embeddedMatrix]
  obtain ⟨u, j, hj⟩ := hH.tauDiv e (d i) k (hk i)
  refine ⟨u, j, ?_⟩
  simp [omap, hj]

theorem lowUp_of [IsAdicComplete (Ideal.span {ϖ₀}) O] (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ}
    (hs : 1 ≤ s) (S : Finset L.Emb) : LowUp L s S := by
  intro γ hγ
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · exact fun p e i => upForm_lowB_diag_of_mem_iwahori hCM hH hs hx p e i
    · exact fun p e i => lowUp_tor hH hd hk p e i
  | one =>
    intro p e i
    rw [lowB_one_diag hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu p e i]
    exact upForm_one _
  | mul x y hx hy ihx ihy =>
    intro p e i
    rw [(((monoid_action_lower_cocycle hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu (S := S)).2.1 x hx y hy p).2 e).2 i]
    exact upForm_mul (ihx _ e i) (ihy p e i)

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def ContainsUnitParts (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (ϖ₀ : O) (H : Subgroup (S × Fin L.m → Oˣ)) : Prop :=
  ∀ b : Fin L.m → L.Op, (∀ i, ∃ k : ℕ, b i ∣ L.ϖp ^ k) → ∀ y : S × Fin L.m → Oˣ,
    (∀ q, (y q : O) - 1 ∈ Ideal.span {ϖ₀} ^ s) →
    (fun q => upart (L.τ q.1 L.ϖp) ((L.τ q.1 (b q.2) : O) : F) * y q) ∈ H

theorem evF_zero_eq_constantCoeff {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R] {ι : Type}
    (f : MvPowerSeries ι R) : evF I f 0 = MvPowerSeries.constantCoeff f := by
  classical
  unfold evF
  rw [nsum_eq_sum_of_support_subset {0} (fun j hj => ?_), Finset.sum_singleton, monomialValue₄]
  · simp
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Finset.notMem_singleton.1 hj)
    have : monomialValue₄ (0 : ι → R) j = 0 := by
      unfold monomialValue₄ Finsupp.prod
      apply Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 (by simpa using hi))
      simp only [Pi.zero_apply]
      exact zero_pow (by simpa using hi)
    rw [this, mul_zero]

theorem umat_zero_eq_one {R : Type} [CommRing R] {m : ℕ} (ϖ : R) (s : ℕ) :
    ScaledUnipotentMatrix ϖ s (0 : UnipotentCoordinates.PositiveRoot m → R) = 1 := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [umat_apply_of_lt _ _ _ h, Matrix.one_apply_ne (ne_of_lt h)]
    exact zero_mul _
  · subst h; rw [(isUni_umat _ _ _).2, Matrix.one_apply_eq]
  · rw [(isUni_umat _ _ _).1 h, Matrix.one_apply_ne (ne_of_gt h)]

variable [IsLocalRing O] {ϖ₀ : O}

theorem lowB_diag_mkPt_zero (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s) :
    ∃ B : L.IntegralMatrix₂, IsGoodLowerTriangular L.ϖp B ∧
      ∀ (e : S) i, lowB γ (mkPt c (fun _ _ => 0)) e i i = ((L.τ e (B i i) : O) : F) := by
  obtain ⟨B, hB, he⟩ := exists_eq_upperUnitriangularFactor_mul hH.jacP hH.uniformizer_mem_nonZeroDivisors hγ c.rep_uni
  refine ⟨B, hB, fun e i => ?_⟩
  set f := L.τ e with hf
  have hk := pointMatrix_key hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu hγ (mkPt c (fun _ _ => 0)) e
  have hg : embeddedMatrix γ e * PointMatrix (mkPt c (fun _ _ => 0)) e =
      omap O L.m (f.mapMatrix (upperUnitriangularFactor (γ * c.rep))) * omap O L.m (f.mapMatrix B) := by
    show omap O L.m (f.mapMatrix γ) * omap O L.m (f.mapMatrix c.rep * ScaledUnipotentMatrix (f L.ϖp) s 0) = _
    rw [umat_zero_eq_one, Matrix.mul_one]
    simp only [← map_mul]
    conv_lhs => rw [he]
  have hϖF : ((f L.ϖp : O) : F) ≠ 0 := fun h0 => hH.tauNe e (Subtype.ext h0)
  have hB' : IsRegularLowerTriangular (omap O L.m (f.mapMatrix B)) :=
    isRegularLowerTriangular_of_isGoodLowerTriangular (mem_nonZeroDivisors_of_ne_zero hϖF) (isGoodLowerTriangular_mapMatrix O.subtype (isGoodLowerTriangular_mapMatrix f hB))
  obtain ⟨-, h2⟩ := upper_lower_factors_eq_of_eq_mul (uni_map' O.subtype (uni_map' f (isUni_upperUnitriangularFactor _))) hB' hg
  show lowerTriangularFactor _ i i = _
  rw [h2]
  simp [omap]

theorem lowerDiagonalUnits_mem_of_mem_iwahori [IsAdicComplete (Ideal.span {ϖ₀}) O] (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ}
    (hs : 1 ≤ s) {S : Finset L.Emb} {H : Subgroup (S × Fin L.m → Oˣ)} (hHH : ContainsUnitParts L s S ϖ₀ H)
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) : lowerDiagonalUnits γ p ∈ H := by
  have hγm : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  have hco := fun e : S => iwahori_ptAct_coord_eq_add_evF (ϖ₀ := ϖ₀) hCM hH hs hγ p.1 e
  choose a' z' u v hz hv hx using hco
  obtain ⟨B, hB, hBe⟩ := lowB_diag_mkPt_zero (S := S) hH hγm p.1
  have hvu := fun (q : S × Fin L.m) => v_unit hH hs q.1 (hv q.1 q.2).1 (hv q.1 q.2).2 (p.2 q.1)
  set y : S × Fin L.m → Oˣ := fun q => (hvu q).2.unit with hy
  have hu : ∀ (e : S) i, ((L.τ e (B i i) : O) : F) = ((u e i : O) : F) := fun e i => by
    rw [← hBe e i, ((hx e (fun _ _ => 0)).2 i)]
    have : evF (Ideal.span {ϖ₀}) (v e i) (fun _ : UnipotentCoordinates.PositiveRoot L.m => (0 : O)) = 0 := by
      exact (evF_zero_eq_constantCoeff (I := Ideal.span {ϖ₀}) (v e i)).trans (hv e i).1
    simp [this]
  have hwv : lowerDiagonalUnits γ p = fun q => upart (L.τ q.1 L.ϖp) ((L.τ q.1 (B q.2 q.2) : O) : F) * y q := by
    funext q
    have hϖF : ((L.τ q.1 L.ϖp : O) : F) ≠ 0 := fun h0 => hH.tauNe q.1 (Subtype.ext h0)
    simp only [lowerDiagonalUnits]
    have hl : lowB γ p q.1 q.2 q.2 = ((u q.1 q.2 : O) : F) *
        ((1 + evF (Ideal.span {ϖ₀}) (v q.1 q.2) (p.2 q.1) : O) : F) := (hx q.1 p.2).2 q.2
    rw [hl, hu q.1 q.2]
    have e1 : ((u q.1 q.2 : O) : F) * ((1 + evF (Ideal.span {ϖ₀}) (v q.1 q.2) (p.2 q.1) : O) : F) =
        (((u q.1 q.2 * y q : Oˣ) : O) : F) * ((L.τ q.1 L.ϖp : O) : F) ^ 0 := by
      simp [hy]
    have e2 : ((u q.1 q.2 : O) : F) = (((u q.1 q.2 : Oˣ) : O) : F) * ((L.τ q.1 L.ϖp : O) : F) ^ 0 := by
      simp
    rw [e1, upart_eq hϖF (hH.tauNu q.1), e2, upart_eq hϖF (hH.tauNu q.1)]
  rw [hwv]
  refine hHH (fun i => B i i) (fun i => hB.2 i) y fun q => ?_
  simp only [hy, IsUnit.unit_spec, add_sub_cancel_left]
  exact (hvu q).1

theorem lowerDiagonalUnitsMem_tor (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} {S : Finset L.Emb} {H : Subgroup (S × Fin L.m → Oˣ)}
    (hHH : ContainsUnitParts L s S ϖ₀ H) {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) : lowerDiagonalUnits (diagonal d) p ∈ H := by
  have hwv : lowerDiagonalUnits (diagonal d) p = fun q => upart (L.τ q.1 L.ϖp) ((L.τ q.1 (d q.2) : O) : F) * 1 := by
    funext q
    simp only [lowerDiagonalUnits, mul_one]
    rw [(ptAct_tor hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu hd hk p q.1).2.1, embeddedMatrix]
    simp [omap]
  rw [hwv]
  exact hHH d (fun i => ⟨k, hk i⟩) 1 fun q => by simp

theorem lowerDiagonalUnitsMem_of [IsAdicComplete (Ideal.span {ϖ₀}) O] (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ}
    (hs : 1 ≤ s) {S : Finset L.Emb} {H : Subgroup (S × Fin L.m → Oˣ)} (hHH : ContainsUnitParts L s S ϖ₀ H) :
    LowerDiagonalUnitsMem L s S H := by
  intro γ hγ
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · exact fun p => lowerDiagonalUnits_mem_of_mem_iwahori hCM hH hs hHH hx p
    · exact fun p => lowerDiagonalUnitsMem_tor hH hHH hd hk p
  | one =>
    intro p
    rw [lowerDiagonalUnits_one hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu p]
    exact H.one_mem
  | mul x y hx hy ihx ihy =>
    intro p
    rw [lowerDiagonalUnits_mul hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu (lowUp_of hCM hH hs S) hx hy p]
    exact H.mul_mem (ihx _) (ihy p)

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries

namespace ChangeOfWeight.LoFn
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]
variable [IsLocalRing O] {ϖ₀ : O} [IsAdicComplete (Ideal.span {ϖ₀}) O]

theorem fnAct (hCM : T.ClaimMat) (hH : LocalBaseHypotheses L ϖ₀) {s : ℕ} (hs : 1 ≤ s) {S : Finset L.Emb}
    (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) (hHH : ContainsUnitParts L s S ϖ₀ H) :
    (∀ f : PointFunctionSpace L s S A, actF H κ 1 f = f) ∧
    (∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ f : PointFunctionSpace L s S A,
      actF H κ γ' (actF H κ γ f) = actF H κ (γ * γ') f) :=
  actF_one_and_actF_mul hH.jacP hH.uniformizer_mem_nonZeroDivisors hH.tauNe hH.tauNu H κ (lowUp_of hCM hH hs S) (lowerDiagonalUnitsMem_of hCM hH hs hHH)

variable [IsLocalRing A] [Algebra O A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

theorem analytic_weightedBound_actF_of_mem_iwahori (hCM : T.ClaimMat) (hEv : T.EvSub) (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A)
    (hH : LocalBaseHypotheses L ϖ₀) {cK s : ℕ} (hs : cK + 1 ≤ s) {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ))
    (κ : H →* Aˣ) (hK : IsAnalyticJointWeight O A ϖ₀ cK H κ) (hHH : ContainsUnitParts L s S ϖ₀ H) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂)
    (f : PointFunctionSpace L s S A) :
    (IsAnalyticFunction f → IsAnalyticFunction (actF H κ γ f)) ∧ ∀ d, IsAnalyticWeightedBound ϖ₀ d f → IsAnalyticWeightedBound ϖ₀ d (actF H κ γ f) := by
  have hW := lowerDiagonalUnitsMem_of hCM hH (by omega : 1 ≤ s) hHH
  refine ⟨fun hf c => ?_, fun d hf c => ?_⟩
  · obtain ⟨g, hg, -, hfg⟩ := hf (cosAct L s γ c)
    obtain ⟨G, hG, -, hGe⟩ := exists_restrictedSeries_of_mem_iwahori hCM hEv hϖA hH hs H κ hK hW hγ f 0 c hg hfg
    exact ⟨G, hG, trivial, hGe⟩
  · obtain ⟨g, hg, hgw, hfg⟩ := hf (cosAct L s γ c)
    obtain ⟨G, hG, hGw, hGe⟩ := exists_restrictedSeries_of_mem_iwahori hCM hEv hϖA hH hs H κ hK hW hγ f d c hg hfg
    exact ⟨G, hG, hGw hgw, hGe⟩

theorem exists_series_actF_diagonal (hEv : T.EvSub) (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A) (hH : LocalBaseHypotheses L ϖ₀)
    {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) {d : Fin L.m → L.Op}
    {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (f : PointFunctionSpace L s S A)
    (dd : ℕ) (c : Cos L s) {g : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A}
    (hg : IsRes (IsLocalRing.maximalIdeal A) g)
    (hfg : ∀ x, f (mkPt (cosAct L s (diagonal d) c) x) = evF (IsLocalRing.maximalIdeal A) g (ptVal x)) :
    ∃ G : MvPowerSeries (S × ChangeOfWeight.PositiveRoot L.m) A, IsRes (IsLocalRing.maximalIdeal A) G ∧
      (HasWeightedBound (algebraMap O A ϖ₀) wtS dd g → HasWeightedBound (algebraMap O A ϖ₀) wtS dd G) ∧
      (∀ j, MvPowerSeries.coeff j (rescaleSeries (torMu d hd) G) = monomialValue₄ (torMu d hd) j * MvPowerSeries.coeff j G) ∧
      ∀ x, actF H κ (diagonal d) f (mkPt c x) =
        evF (IsLocalRing.maximalIdeal A) (rescaleSeries (torMu d hd) G) (ptVal x) := by
  obtain ⟨G, hG, hGw, hGe⟩ := tor_core hEv hϖA hH H κ hd hk f dd c hg hfg
  exact ⟨G, hG, hGw, fun j => coeff_rescaleSeries _ _ j, hGe⟩

theorem hasWeightedBound_rescaleSeries {ι : Type} {ϖ : A} {w : ι → ℕ} {dd : ℕ} (μ : ι → A) {g : MvPowerSeries ι A}
    (hg : HasWeightedBound ϖ w dd g) : HasWeightedBound ϖ w dd (rescaleSeries μ g) := fun j => by
  rw [coeff_rescaleSeries]; exact Ideal.mul_mem_left _ _ (hg j)

theorem isAnalytic_and_weightedBound_actF_diagonal (hEv : T.EvSub) (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A) (hH : LocalBaseHypotheses L ϖ₀)
    {s : ℕ} {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ) {d : Fin L.m → L.Op}
    {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (f : PointFunctionSpace L s S A) :
    (IsAnalyticFunction f → IsAnalyticFunction (actF H κ (diagonal d) f)) ∧
      ∀ dd, IsAnalyticWeightedBound ϖ₀ dd f → IsAnalyticWeightedBound ϖ₀ dd (actF H κ (diagonal d) f) := by
  refine ⟨fun hf c => ?_, fun dd hf c => ?_⟩
  · obtain ⟨g, hg, -, hfg⟩ := hf (cosAct L s (diagonal d) c)
    obtain ⟨G, hG, -, hGe⟩ := tor_core hEv hϖA hH H κ hd hk f 0 c hg hfg
    exact ⟨_, isRes_rescaleSeries _ hG, trivial, hGe⟩
  · obtain ⟨g, hg, hgw, hfg⟩ := hf (cosAct L s (diagonal d) c)
    obtain ⟨G, hG, hGw, hGe⟩ := tor_core hEv hϖA hH H κ hd hk f dd c hg hfg
    exact ⟨_, isRes_rescaleSeries _ hG, hasWeightedBound_rescaleSeries _ (hGw hgw), hGe⟩

theorem isAnalytic_and_weightedBound_actF (hCM : T.ClaimMat) (hEv : T.EvSub) (hϖA : algebraMap O A ϖ₀ ∈ IsLocalRing.maximalIdeal A)
    (hH : LocalBaseHypotheses L ϖ₀) {cK s : ℕ} (hs : cK + 1 ≤ s) {S : Finset L.Emb} (H : Subgroup (S × Fin L.m → Oˣ))
    (κ : H →* Aˣ) (hK : IsAnalyticJointWeight O A ϖ₀ cK H κ) (hHH : ContainsUnitParts L s S ϖ₀ H) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) :
    ∀ f : PointFunctionSpace L s S A, (IsAnalyticFunction f → IsAnalyticFunction (actF H κ γ f)) ∧
      ∀ dd, IsAnalyticWeightedBound ϖ₀ dd f → IsAnalyticWeightedBound ϖ₀ dd (actF H κ γ f) := by
  have hA := fnAct (A := A) hCM hH (by omega : 1 ≤ s) H κ hHH
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · exact fun f => analytic_weightedBound_actF_of_mem_iwahori hCM hEv hϖA hH hs H κ hK hHH hx f
    · exact fun f => isAnalytic_and_weightedBound_actF_diagonal hEv hϖA hH H κ hd hk f
  | one => exact fun f => by rw [hA.1 f]; exact ⟨id, fun _ => id⟩
  | mul x y hx hy ihx ihy =>
    intro f
    rw [← hA.2 x hx y hy f]
    exact ⟨fun h => (ihy _).1 ((ihx f).1 h), fun dd h => (ihy _).2 dd ((ihx f).2 dd h)⟩

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
open IsLocalRing

namespace ChangeOfWeight.LoLb

section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] (LC : Classicality.LocalDataAtPrime p O E) (m : ℕ) (hi : Function.Injective (algebraMap O E))
  {ϖ : O} (hϖ : Irreducible ϖ)

def embeddingOnValuationRing₂ (e : LC.Emb) : LC.Ov (LC.pl e) →+* imageSubring O E :=
  ((LC.τ e).toRingHom.comp (LC.Ov (LC.pl e)).subtype).codRestrict _ (fun x => LC.τint e _ x.2)

theorem jacB (y : (localBaseOfDatum LC m).Op) : IsUnit ((localBaseOfDatum LC m).ϖp * y + 1) :=
  Pi.isUnit_iff.2 fun v => one_add_unit (LC.Ov v) (LC.ϖ v) (LC.mem v) (y v)

theorem locB_uniformizer_mem_nonZeroDivisors : (localBaseOfDatum LC m).ϖp ∈ nonZeroDivisors (localBaseOfDatum LC m).Op := by
  have key : ∀ x : (localBaseOfDatum LC m).Op, x * (localBaseOfDatum LC m).ϖp = 0 → x = 0 := by
    intro x hx
    funext v
    have h1 := congrArg (fun z : (localBaseOfDatum LC m).Op => ((z v : LC.Ov v) : LC.K v)) hx
    change ((x v : LC.Ov v) : LC.K v) * (LC.ϖ v : LC.K v) = 0 at h1
    exact Subtype.ext ((mul_eq_zero.1 h1).resolve_right (uniformizer_ne_zero₁₂ LC v))
  exact mem_nonZeroDivisors_iff.2 ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

theorem tauNeB (e : (localBaseOfDatum LC m).Emb) : (localBaseOfDatum LC m).τ e (localBaseOfDatum LC m).ϖp ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : imageSubring O E => (z : E)) h
  change LC.τ e (LC.ϖ (LC.pl e) : LC.K (LC.pl e)) = 0 at h1
  exact uniformizer_ne_zero₁₂ LC _ ((map_eq_zero_iff (LC.τ e).toRingHom (LC.τ e).toRingHom.injective).1 h1)

include hi in
theorem tauNuB (e : (localBaseOfDatum LC m).Emb) : ¬ IsUnit ((localBaseOfDatum LC m).τ e (localBaseOfDatum LC m).ϖp) := by
  intro h
  apply LC.τϖ e ((equivRangeRing hi).symm ((localBaseOfDatum LC m).τ e (localBaseOfDatum LC m).ϖp))
  · rw [← equivRangeRing_val hi, RingEquiv.apply_symm_apply]
    rfl
  · exact (isUnit_map_iff (equivRangeRing hi).symm _).2 h

variable [IsLocalRing (imageSubring O E)]

theorem tauDivB (e : (localBaseOfDatum LC m).Emb) (x : (localBaseOfDatum LC m).Op) (k : ℕ) (h : x ∣ (localBaseOfDatum LC m).ϖp ^ k) :
    ∃ u : (imageSubring O E)ˣ, ∃ j : ℕ, (localBaseOfDatum LC m).τ e x = u * (localBaseOfDatum LC m).τ e (localBaseOfDatum LC m).ϖp ^ j := by
  obtain ⟨a, w, hw⟩ := exists_eq_uniformizer_pow_mul_unit (LC.Ov (LC.pl e)) (LC.ϖ (LC.pl e)) (LC.mem _) (LC.fac _) (x (LC.pl e))
    (comp_ne LC h _)
  refine ⟨Units.map (embeddingOnValuationRing₂ LC e).toMonoidHom w, a, ?_⟩
  have h1 : (localBaseOfDatum LC m).τ e x = embeddingOnValuationRing₂ LC e (x (LC.pl e)) := rfl
  have h2 : (localBaseOfDatum LC m).τ e (localBaseOfDatum LC m).ϖp = embeddingOnValuationRing₂ LC e (uniformizerInteger (LC.Ov (LC.pl e)) (LC.ϖ (LC.pl e)) (LC.mem _)) := rfl
  rw [h1, h2, hw, map_mul, map_pow, mul_comm]
  rfl

include hi hϖ in
theorem locH_B [IsAdicComplete (maximalIdeal O) O] : ChangeOfWeight.LoFn.LocalBaseHypotheses (localBaseOfDatum LC m) (equivRangeRing hi ϖ) where
  jacP := jacB LC m
  uniformizer_mem_nonZeroDivisors := locB_uniformizer_mem_nonZeroDivisors LC m
  tauNe := tauNeB LC m
  tauNu := tauNuB LC m hi
  isAdicComplete_emb e := isAdicComplete_span_singleton (equivRangeRing hi) hϖ _ (tauNeB LC m e) (tauNuB LC m hi e)
  inSpan e := mem_span (equivRangeRing hi) hϖ _ (tauNuB LC m hi e)
  inMax := (mem_maximalIdeal _).2 (not_unit (equivRangeRing hi) hϖ)
  tauDiv := tauDivB LC m
end

end ChangeOfWeight.LoLb
end
end
