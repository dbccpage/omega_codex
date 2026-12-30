import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Derivatives
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.CartanHomotopy
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {ι : Type} (ϖ : B) (w : ι → ℕ)

theorem weightedDegree_add_eq₂ (a b : ι →₀ ℕ) : weightedDegree w (a + b) = weightedDegree w a + weightedDegree w b := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem weightedDegree_single₂ (i : ι) (k : ℕ) : weightedDegree w (Finsupp.single i k) = w i * k := by
  unfold weightedDegree; simp

def WtOf (d : ℤ) (f : MvPowerSeries ι B) : Prop :=
  ∀ m, ϖ ^ ((weightedDegree w m : ℤ) - d).toNat ∣ MvPowerSeries.coeff m f

variable {ϖ w}

theorem WtOf.mono {d e : ℤ} {f : MvPowerSeries ι B} (h : d ≤ e) (hf : WtOf ϖ w d f) : WtOf ϖ w e f :=
  fun m => (pow_dvd_pow _ (by omega)).trans (hf m)

theorem WtOf.zero (d : ℤ) : WtOf ϖ w d (0 : MvPowerSeries ι B) := fun m => by simp

theorem WtOf.add {d : ℤ} {f g : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (hg : WtOf ϖ w d g) :
    WtOf ϖ w d (f + g) := fun m => by rw [map_add]; exact dvd_add (hf m) (hg m)

theorem WtOf.sum {κ : Type} {s : Finset κ} {d : ℤ} {f : κ → MvPowerSeries ι B}
    (h : ∀ i ∈ s, WtOf ϖ w d (f i)) : WtOf ϖ w d (∑ i ∈ s, f i) := fun m => by
  rw [map_sum]; exact Finset.dvd_sum fun i hi => h i hi m

theorem WtOf.zsmul {d : ℤ} {f : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (z : ℤ) : WtOf ϖ w d (z • f) :=
  fun m => by rw [map_zsmul, zsmul_eq_mul]; exact Dvd.dvd.mul_left (hf m) _

theorem WtOf.C_mul {d : ℤ} {f : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (r : B) :
    WtOf ϖ w d (MvPowerSeries.C r * f) :=
  fun m => by rw [MvPowerSeries.coeff_C_mul]; exact Dvd.dvd.mul_left (hf m) _

theorem WtOf.mul {d e : ℤ} {f g : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (hg : WtOf ϖ w e g) :
    WtOf ϖ w (d + e) (f * g) := fun m => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  have hpm := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := mul_dvd_mul (hf p.1) (hg p.2)
  rw [← pow_add] at h1
  refine (pow_dvd_pow _ ?_).trans h1
  rw [← hpm, weightedDegree_add_eq₂]; omega

theorem WtOf.one : WtOf ϖ w 0 (1 : MvPowerSeries ι B) := fun m => by
  classical
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [weightedDegree]
  · simp

theorem WtOf.prod {κ : Type} (s : Finset κ) (d : κ → ℤ) (f : κ → MvPowerSeries ι B)
    (h : ∀ i ∈ s, WtOf ϖ w (d i) (f i)) : WtOf ϖ w (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WtOf.one (ϖ := ϖ) (w := w) (ι := ι))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem WtOf.pow {d : ℤ} {f : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (n : ℕ) :
    WtOf ϖ w (n * d) (f ^ n) := by
  induction n with
  | zero => simpa using (WtOf.one (ϖ := ϖ) (w := w) (ι := ι))
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hf
    refine this.mono (le_of_eq ?_)
    push_cast; ring

theorem WtOf.pderiv {d : ℤ} {f : MvPowerSeries ι B} (hf : WtOf ϖ w d f) (i : ι) :
    WtOf ϖ w (d - w i) (MvPowerSeries.pderiv i f) := fun m => by
  classical
  rw [MvPowerSeries.coeff_pderiv]
  refine Dvd.dvd.mul_right ((pow_dvd_pow _ ?_).trans (hf _)) _
  rw [weightedDegree_add_eq₂, weightedDegree_single₂]; omega

theorem of_wtB {d : ℕ} {f : MvPowerSeries ι B} (h : HasWeightedBound ϖ w d f) : WtOf ϖ w d f := fun m => by
  have := Ideal.mem_span_singleton.mp (h m)
  refine (pow_dvd_pow _ ?_).trans this
  omega

theorem wtB_of_wtOf {d : ℕ} {f : MvPowerSeries ι B} (h : WtOf ϖ w d f) : HasWeightedBound ϖ w d f := fun m => by
  refine Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ ?_).trans (h m))
  omega
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} {ϖ : B} {w : ι → ℕ}

theorem sum_emb [LinearOrder ι] {n : ℕ} (K : Finset ι) (h : K.card = n) (g : ι → ℤ) :
    ∑ p : Fin n, g (K.orderEmbOfFin h p) = ∑ v ∈ K, g v := by
  classical
  conv_rhs => rw [← K.image_orderEmbOfFin_univ h]
  rw [Finset.sum_image (fun x _ y _ hxy => (K.orderEmbOfFin h).injective hxy)]

theorem wtOf_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPowerSeries ι B)) (a b : Fin n → ℤ)
    (h : ∀ p q, WtOf ϖ w (a p - b q) (M p q)) : WtOf ϖ w (∑ p, a p - ∑ q, b q) M.det := by
  rw [Matrix.det_apply]
  refine WtOf.sum fun σ _ => ?_
  rw [Units.smul_def]
  refine WtOf.zsmul ?_ _
  have := WtOf.prod Finset.univ (fun i => a (σ i) - b i) (fun i => M (σ i) i) (fun i _ => h _ _)
  rwa [Finset.sum_sub_distrib, Equiv.sum_comp σ a] at this

theorem wtOf_jacobian_minor [LinearOrder ι] (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ k, WtOf ϖ w (w k) (y k : MvPowerSeries ι B)) (K L : Finset ι) :
    WtOf ϖ w (∑ v ∈ K, (w v : ℤ) - ∑ v ∈ L, (w v : ℤ))
      ((finsetMinor (jac I y) K L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) := by
  unfold finsetMinor
  split_ifs with h
  · rw [show ∀ x : RestrictedSeriesSubalgebra I ι, (x : MvPowerSeries ι B) = (RestrictedSeriesSubalgebra I ι).val x from fun _ => rfl,
      AlgHom.map_det, ← sum_emb K h, ← sum_emb L rfl]
    refine wtOf_det _ _ _ fun p q => ?_
    exact (hy _).pderiv _
  · exact WtOf.zero _

variable [IsAdicComplete I B]

theorem substA_mono [Fintype ι] (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ k, WtOf ϖ w (w k) (y k : MvPowerSeries ι B)) (l : ι →₀ ℕ) :
    WtOf ϖ w (weightedDegree w l) ((substA I y ⟨((MvPolynomial.monomial l (1 : B) : MvPolynomial ι B) :
      MvPowerSeries ι B), isRes_coe _⟩ : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) := by
  rw [coe_substA]
  show WtOf ϖ w _ (substF I _ ((MvPolynomial.monomial l (1 : B) : MvPolynomial ι B) : MvPowerSeries ι B))
  rw [substF_coe, MvPolynomial.aeval_monomial, map_one, one_mul]
  unfold Finsupp.prod
  have := WtOf.prod l.support (fun i => (l i : ℤ) * w i) (fun i => (y i : MvPowerSeries ι B) ^ l i)
    (fun i _ => (hy i).pow (l i))
  refine this.mono (le_of_eq ?_)
  unfold weightedDegree Finsupp.sum
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pullback_single₂ [LinearOrder ι] [Fintype ι] (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι)
    (K : Finset ι) (hω : ∀ K', K' ≠ K → ω K' = 0) (L : Finset ι) :
    pbR I y ω L = substA I y (ω K) * finsetMinor (jac I y) K L := by
  rw [pbR_apply_minor, Finset.sum_eq_single K (fun K' _ h => by rw [hω K' h, map_zero, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]

theorem pullback_coeff_dvd [LinearOrder ι] [Fintype ι] (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ k, WtOf ϖ w (w k) (y k : MvPowerSeries ι B)) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (l : ι →₀ ℕ)
    (K : Finset ι) (hK : ω K = ⟨((MvPolynomial.monomial l (1 : B) : MvPolynomial ι B) :
      MvPowerSeries ι B), isRes_coe _⟩) (hω : ∀ K', K' ≠ K → ω K' = 0) (L : Finset ι) (m : ι →₀ ℕ) :
    ϖ ^ ((weightedDegree w m + ∑ v ∈ L, w v) - (weightedDegree w l + ∑ v ∈ K, w v)) ∣
      MvPowerSeries.coeff m ((pbR I y ω L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) := by
  rw [pullback_single₂ y ω K hω L, hK]
  have := (substA_mono y hy l).mul (wtOf_jacobian_minor y hy K L) m
  refine (pow_dvd_pow _ ?_).trans this
  have e1 : ((∑ v ∈ L, w v : ℕ) : ℤ) = ∑ v ∈ L, (w v : ℤ) := Nat.cast_sum _ _
  have e2 : ((∑ v ∈ K, w v : ℕ) : ℤ) = ∑ v ∈ K, (w v : ℤ) := Nat.cast_sum _ _
  omega
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B}

theorem IsLimSum.of_eq {J : Type} {g g' : J → B} {L : B} (h : IsLimSum I g L) (hg : ∀ j, g j = g' j) :
    IsLimSum I g' L := by
  have : g = g' := funext hg
  rwa [← this]

theorem isLimSum_mul_right {J : Type} {g : J → B} {L : B} (h : IsLimSum I g L) (r : B) :
    IsLimSum I (fun j => g j * r) (L * r) :=
  IsLimSum.of_eq (by simpa only [mul_comm r] using h.mul_left r) fun j => mul_comm _ _

theorem isLimSum_finsum {J κ : Type} (s : Finset κ) (g : κ → J → B) (L : κ → B)
    (h : ∀ i ∈ s, IsLimSum I (g i) (L i)) : IsLimSum I (fun j => ∑ i ∈ s, g i j) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using (isLimSum_of_support (I := I) (g := fun _ : J => (0 : B)) ∅ fun _ _ => rfl)
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    exact IsLimSum.of_eq h1 fun j => by simp [Finset.sum_insert ha]

theorem isLimSum_prod_fin {J κ : Type} [Fintype κ] {g : J × κ → B} {L : κ → B}
    (h : ∀ K, IsLimSum I (fun m => g (m, K)) (L K)) : IsLimSum I g (∑ K, L K) := by
  classical
  intro k
  choose S hS _ using fun K => h K k
  refine ⟨(Finset.univ.biUnion S) ×ˢ Finset.univ, fun j hj => ?_, ?_⟩
  · refine hS j.2 j.1 fun hm => hj ?_
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨j.2, Finset.mem_univ _, hm⟩, Finset.mem_univ _⟩
  · rw [Finset.sum_product_right, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun K _ => (h K).sub_mem fun m hm => hS K m fun hm' => hm ?_
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, hm'⟩

theorem isLimSum_fiber {α J : Type} (a₀ : α) {g : α × J → B} {L : B}
    (h0 : ∀ a m, a ≠ a₀ → g (a, m) = 0) (h : IsLimSum I (fun m => g (a₀, m)) L) : IsLimSum I g L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map ⟨fun m => (a₀, m), fun x y hxy => by simpa using hxy⟩, fun j hj => ?_, ?_⟩
  · by_cases ha : j.1 = a₀
    · refine (show g j = g (a₀, j.2) by rw [← ha]) ▸ hS j.2 fun hm => hj ?_
      exact Finset.mem_map.mpr ⟨j.2, hm, by simp [← ha]⟩
    · rw [show g j = g (j.1, j.2) from rfl, h0 _ _ ha]; exact zero_mem _
  · rwa [Finset.sum_map]
end

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B] {ι : Type} [LinearOrder ι]
  [Fintype ι]

def restrictedMonomial₂ (m : ι →₀ ℕ) : RestrictedSeriesSubalgebra I ι :=
  ⟨((MvPolynomial.monomial m (1 : B) : MvPolynomial ι B) : MvPowerSeries ι B), isRes_coe _⟩

omit [LinearOrder ι] [Fintype ι] in
theorem coeff_substA_mono (y : ι → RestrictedSeriesSubalgebra I ι) (m p : ι →₀ ℕ) :
    MvPowerSeries.coeff p ((substA I y (restrictedMonomial₂ m) : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      MvPowerSeries.coeff p (seriesMonomial₂ (fun i => (y i : MvPowerSeries ι B)) m) := by
  rw [coe_substA]
  show MvPowerSeries.coeff p (substF I _ ((MvPolynomial.monomial m (1 : B) : MvPolynomial ι B) :
    MvPowerSeries ι B)) = _
  rw [substF_coe, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl

theorem pullback_coeff_limit_sum (y : ι → RestrictedSeriesSubalgebra I ι) (η : Finset ι → RestrictedSeriesSubalgebra I ι)
    (bF : (ι →₀ ℕ) → Finset ι → Finset ι → RestrictedSeriesSubalgebra I ι) (hbK : ∀ m K, bF m K K = restrictedMonomial₂ m)
    (hb0 : ∀ m K K', K' ≠ K → bF m K K' = 0) (L : Finset ι) (n : ι →₀ ℕ) :
    IsLimSum I (fun q : (ι →₀ ℕ) × Finset ι => MvPowerSeries.coeff q.1 (η q.2 : MvPowerSeries ι B) *
      MvPowerSeries.coeff n ((pbR I y (bF q.1 q.2) L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B))
      (MvPowerSeries.coeff n ((pbR I y η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)) := by
  classical
  set Jm : Finset ι → MvPowerSeries ι B := fun K => ((finsetMinor (jac I y) K L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)
  have e1 : ∀ m K, MvPowerSeries.coeff n ((pbR I y (bF m K) L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n, MvPowerSeries.coeff pq.1 (seriesMonomial₂ (fun i => (y i : MvPowerSeries ι B)) m) *
        MvPowerSeries.coeff pq.2 (Jm K) := by
    intro m K
    rw [pullback_single₂ y _ K (hb0 m K) L, hbK, MulMemClass.coe_mul, MvPowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun pq _ => by rw [coeff_substA_mono]
  have e2 : MvPowerSeries.coeff n ((pbR I y η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ∑ K, ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n, MvPowerSeries.coeff pq.1 ((substA I y (η K) : RestrictedSeriesSubalgebra I ι) :
        MvPowerSeries ι B) * MvPowerSeries.coeff pq.2 (Jm K) := by
    rw [pbR_apply_minor, AddSubmonoidClass.coe_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun K _ => by rw [MulMemClass.coe_mul, MvPowerSeries.coeff_mul]
  rw [e2]
  refine IsLimSum.of_eq (isLimSum_prod_fin (g := fun q : (ι →₀ ℕ) × Finset ι =>
    ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n, MvPowerSeries.coeff q.1 (η q.2 : MvPowerSeries ι B) *
      MvPowerSeries.coeff pq.1 (seriesMonomial₂ (fun i => (y i : MvPowerSeries ι B)) q.1) *
        MvPowerSeries.coeff pq.2 (Jm q.2)) fun K => ?_) fun q => ?_
  · refine isLimSum_finsum _ (fun (pq : (ι →₀ ℕ) × (ι →₀ ℕ)) (m : ι →₀ ℕ) => MvPowerSeries.coeff m (η K : MvPowerSeries ι B) *
      MvPowerSeries.coeff pq.1 (seriesMonomial₂ (fun i => (y i : MvPowerSeries ι B)) m) *
        MvPowerSeries.coeff pq.2 (Jm K)) _ fun pq _ => ?_
    refine isLimSum_mul_right ?_ _
    rw [coe_substA, coeff_substF]
    exact isLimSum_nsum (isNull_subst_terms (η K).2 _ pq.1)
  · rw [e1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

namespace PhiModuleTheory.O.BasisFormRows
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι] [Fintype ι]

open Classical in
noncomputable def basisRestrictedForm (l : ι →₀ ℕ) (K : Finset ι) : Finset ι → RestrictedSeriesSubalgebra I ι :=
  fun K' => if K' = K then
    ⟨((MvPolynomial.monomial l (1 : B) : MvPolynomial ι B) : MvPowerSeries ι B), isRes_coe _⟩ else 0

theorem coeffs_basisRestrictedForm (l : ι →₀ ℕ) (K : Finset ι) : coeffs (basisRestrictedForm (I := I) l K) = basisCoeffForm K l := by
  classical
  funext K' j
  simp only [coeffs, basisRestrictedForm, basisCoeffForm]
  split_ifs with h1 h2
  · subst h2
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_pos rfl]
  · rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_neg (Ne.symm h2)]
  · simp

theorem coeffs_sum {X : Type} (t : Finset X) (c : X → B) (ω : X → Finset ι → RestrictedSeriesSubalgebra I ι) :
    coeffs (∑ x ∈ t, c x • ω x) = ∑ x ∈ t, c x • coeffs (ω x) := by
  funext K j
  simp only [coeffs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Subalgebra.coe_smul, MvPowerSeries.coeff_smul]

theorem expandR {k : ℕ} {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (hω : IsDegRes k ω) {s : Finset (ι →₀ ℕ)}
    (hs : ∀ K j, j ∉ s → coeffs ω K j = 0) :
    ω = ∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = k}),
      coeffs ω x.2.1 x.1 • basisRestrictedForm x.1 x.2.1 := by
  apply coeffs_injective
  rw [coeffs_sum]
  simp only [coeffs_basisRestrictedForm]
  exact expandC (isDeg_coeffs hω) hs

theorem adicSum_eq_sum_image [IsAdicComplete I B] {J X : Type} (g : J → B) (s : Finset X) (h : X → J)
    (hi : Set.InjOn h s) (hz : ∀ j, g j ≠ 0 → ∃ x ∈ s, h x = j) :
    adicSum₂ I g = ∑ x ∈ s, g (h x) := by
  classical
  rw [nsum_eq_sum_of_support_subset (s.image h), Finset.sum_image (fun x hx y hy e => hi hx hy e)]
  intro j hj
  by_contra hne
  obtain ⟨x, hx, rfl⟩ := hz j hne
  exact hj (Finset.mem_image_of_mem h hx)

variable [IsAdicComplete I B]

theorem pullback_zero (y : ι → RestrictedSeriesSubalgebra I ι) : pbR I y (0 : Finset ι → RestrictedSeriesSubalgebra I ι) = 0 := by
  have h := pbR_smul y (0 : B) (0 : Finset ι → RestrictedSeriesSubalgebra I ι)
  rwa [zero_smul, zero_smul] at h

theorem pullback_sum_smul {X : Type} (y : ι → RestrictedSeriesSubalgebra I ι) (s : Finset X) (c : X → B)
    (ω : X → Finset ι → RestrictedSeriesSubalgebra I ι) :
    pbR I y (∑ x ∈ s, c x • ω x) = ∑ x ∈ s, c x • pbR I y (ω x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact pullback_zero y
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pbR_add, pbR_smul, ih]
end

section
variable {B : Type} [CommRing B] (I : Ideal B) (ι : Type)

def PolynomialRestrictedSeries : Subalgebra B (RestrictedSeriesSubalgebra I ι) where
  carrier := {f | ∃ q : MvPolynomial ι B, (f : MvPowerSeries ι B) = q}
  mul_mem' := by
    rintro a b ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q * q', by rw [Subalgebra.coe_mul, hq, hq', MvPolynomial.coe_mul]⟩
  add_mem' := by
    rintro a b ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q + q', by rw [Subalgebra.coe_add, hq, hq', MvPolynomial.coe_add]⟩
  algebraMap_mem' r := ⟨MvPolynomial.C r, by rw [MvPolynomial.coe_C]; rfl⟩

variable {I ι}

theorem aeval_poly {vals : ι → MvPowerSeries ι B} (h : ∀ i, ∃ q : MvPolynomial ι B, vals i = q)
    (q : MvPolynomial ι B) : ∃ r : MvPolynomial ι B, MvPolynomial.aeval vals q = r := by
  choose qi hqi using h
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    exact ⟨r + r', by rw [map_add, hr, hr', MvPolynomial.coe_add]⟩
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    exact ⟨r * qi i, by rw [map_mul, MvPolynomial.aeval_X, hr, hqi, MvPolynomial.coe_mul]⟩

variable [LinearOrder ι] [Fintype ι] [IsAdicComplete I B]

theorem substA_mem {y : ι → RestrictedSeriesSubalgebra I ι} (hy : ∀ i, y i ∈ PolynomialRestrictedSeries I ι) {f : RestrictedSeriesSubalgebra I ι} (hf : f ∈ PolynomialRestrictedSeries I ι) :
    substA I y f ∈ PolynomialRestrictedSeries I ι := by
  obtain ⟨q, hq⟩ := hf
  show ∃ r : MvPolynomial ι B, substF I (fun i => (y i : MvPowerSeries ι B)) (f : MvPowerSeries ι B) = r
  rw [hq, substF_coe]
  exact aeval_poly hy q

theorem pderiv_mem_polynomialRestrictedSeries {f : RestrictedSeriesSubalgebra I ι} (hf : f ∈ PolynomialRestrictedSeries I ι) (i : ι) : pdR I i f ∈ PolynomialRestrictedSeries I ι := by
  obtain ⟨q, hq⟩ := hf
  exact ⟨MvPolynomial.pderiv i q, by rw [coe_pdR_eq_pderiv, hq, MvPowerSeries.pderiv_coe]⟩

theorem finsetMinor_mem {a : ι → ι → RestrictedSeriesSubalgebra I ι} (ha : ∀ k i, a k i ∈ PolynomialRestrictedSeries I ι) (K L : Finset ι) :
    finsetMinor a K L ∈ PolynomialRestrictedSeries I ι := by
  unfold finsetMinor
  split_ifs with h
  · rw [Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    rw [Units.smul_def]
    refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun q _ => ha _ _) _
  · exact Subalgebra.zero_mem _

theorem pullback_mem_polynomialRestrictedSeries {y : ι → RestrictedSeriesSubalgebra I ι} (hy : ∀ i, y i ∈ PolynomialRestrictedSeries I ι) {ω : Finset ι → RestrictedSeriesSubalgebra I ι}
    (hω : ∀ K, ω K ∈ PolynomialRestrictedSeries I ι) (L : Finset ι) : pbR I y ω L ∈ PolynomialRestrictedSeries I ι := by
  rw [pbR_apply_minor]
  exact Subalgebra.sum_mem _ fun K _ => Subalgebra.mul_mem _ (substA_mem hy (hω K))
    (finsetMinor_mem (fun k i => pderiv_mem_polynomialRestrictedSeries (hy k) i) K L)

theorem hasFinitelyManyExponents_of_mem {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (hω : ∀ K, ω K ∈ PolynomialRestrictedSeries I ι) : HasFinitelyManyExponents (coeffs ω) := by
  classical
  choose q hq using hω
  refine ⟨Finset.univ.biUnion fun K => (q K).support, fun K j hj => ?_⟩
  have : j ∉ (q K).support := fun h => hj (Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, h⟩)
  simp only [coeffs]
  rw [hq K, MvPolynomial.coeff_coe]
  exact MvPolynomial.notMem_support_iff.mp this

theorem basisRestrictedForm_mem (l : ι →₀ ℕ) (K K' : Finset ι) : basisRestrictedForm (I := I) l K K' ∈ PolynomialRestrictedSeries I ι := by
  classical
  simp only [basisRestrictedForm]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact Subalgebra.zero_mem _
end

end PhiModuleTheory.O.BasisFormRows
end
section

namespace PhiModuleTheory.O.BasisFormRows
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type} [LinearOrder ι] [Fintype ι]

noncomputable def uniformizerRescaling (ϖ : B) : ι → RestrictedSeriesSubalgebra I ι :=
  fun i => ⟨MvPowerSeries.C ϖ * MvPowerSeries.X i, (isRes_C ϖ).mul (isRes_X i)⟩

noncomputable def affineSeriesMap (k₀ : ι → B) (M' : ι → ι → B) : ι → RestrictedSeriesSubalgebra I ι :=
  fun v => algebraMap B (RestrictedSeriesSubalgebra I ι) (k₀ v) + ∑ w, M' v w • identityCoordinates w

theorem idc_mem_polS (w : ι) : identityCoordinates (I := I) w ∈ PolynomialRestrictedSeries I ι := ⟨MvPolynomial.X w, (MvPolynomial.coe_X w).symm⟩

theorem aff_mem (k₀ : ι → B) (M' : ι → ι → B) (v : ι) : affineSeriesMap (I := I) k₀ M' v ∈ PolynomialRestrictedSeries I ι :=
  Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (idc_mem_polS w) _)

theorem prod_X_pow_eq_monomial₂ (j : ι →₀ ℕ) :
    (j.prod fun i e => (MvPowerSeries.X i : MvPowerSeries ι B) ^ e) = MvPowerSeries.monomial j 1 := by
  rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_finsuppProd (MvPolynomial.coeToMvPowerSeries.ringHom (σ := ι) (R := B))]
  simp only [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

theorem mpow_uniformizerRescaling (ϖ : B) (j : ι →₀ ℕ) :
    seriesMonomial₂ (fun i => ((uniformizerRescaling (I := I) ϖ i : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)) j =
      MvPowerSeries.C (ϖ ^ (∑ i, j i)) * MvPowerSeries.monomial j 1 := by
  classical
  simp only [seriesMonomial₂, uniformizerRescaling]
  simp_rw [mul_pow, ← map_pow]
  rw [Finsupp.prod_mul, ← map_finsuppProd MvPowerSeries.C j (fun _ e => ϖ ^ e), Finsupp.prod_pow,
    Finset.prod_pow_eq_pow_sum, prod_X_pow_eq_monomial₂]

variable [IsAdicComplete I B]

theorem coeff_subst_uniformizerRescaling (ϖ : B) (f : RestrictedSeriesSubalgebra I ι) (j : ι →₀ ℕ) :
    MvPowerSeries.coeff j ((substA I (uniformizerRescaling ϖ) f : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ϖ ^ (∑ i, j i) * MvPowerSeries.coeff j (f : MvPowerSeries ι B) := by
  classical
  show MvPowerSeries.coeff j (substF I (fun i => ((uniformizerRescaling (I := I) ϖ i : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B))
    (f : MvPowerSeries ι B)) = _
  rw [coeff_substF, nsum_eq_sum_of_support_subset {j}]
  · rw [Finset.sum_singleton, mpow_uniformizerRescaling, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      if_pos rfl]
    ring
  · intro j' hj'
    rw [mpow_uniformizerRescaling, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
      if_neg (fun e => hj' (by rw [e]; exact Finset.mem_singleton_self _))]
    ring

theorem jacobian_uniformizerRescaling (ϖ : B) : jac I (uniformizerRescaling (I := I) ϖ) = fun k i => ϖ • (kron k i : RestrictedSeriesSubalgebra I ι) := by
  funext k i
  have h0 : jac I (identityCoordinates (I := I) (ι := ι)) = (kron : ι → ι → RestrictedSeriesSubalgebra I ι) := jac_identityCoordinates
  have h := congrFun (congrFun h0 k) i
  have e : uniformizerRescaling (I := I) ϖ k = ϖ • identityCoordinates k := by
    apply Subtype.ext
    rw [Subalgebra.coe_smul, MvPowerSeries.smul_eq_C_mul]
    rfl
  rw [← h, jac, jac, e, Derivation.map_smul]

theorem finsetMinor_smul_kron (ϖ : B) (K L : Finset ι) :
    finsetMinor (fun k i => ϖ • (kron k i : RestrictedSeriesSubalgebra I ι)) K L =
      if L = K then algebraMap B (RestrictedSeriesSubalgebra I ι) ϖ ^ L.card else 0 := by
  have h1 : finsetMinor (fun k i => ϖ • (kron k i : RestrictedSeriesSubalgebra I ι)) K L =
      algebraMap B (RestrictedSeriesSubalgebra I ι) ϖ ^ L.card * finsetMinor kron K L := by
    unfold finsetMinor
    split_ifs with h
    · have : (Matrix.of fun p q : Fin L.card => ϖ • (kron (K.orderEmbOfFin h p) (L.orderEmbOfFin rfl q) : RestrictedSeriesSubalgebra I ι)) =
          algebraMap B (RestrictedSeriesSubalgebra I ι) ϖ • Matrix.of fun p q : Fin L.card =>
            (kron (K.orderEmbOfFin h p) (L.orderEmbOfFin rfl q) : RestrictedSeriesSubalgebra I ι) := by
        ext p q
        simp [Algebra.smul_def]
      rw [this, Matrix.det_smul, Fintype.card_fin]
    · rw [mul_zero]
  rw [h1, ← sortedWedge_eq_finsetMinor, sortedWedge_kron]
  simp only [ChangeOfWeight.RestrictedSeriesDerivative.eK]
  split_ifs <;> simp

theorem pullback_uniformizerRescaling (ϖ : B) (η : Finset ι → RestrictedSeriesSubalgebra I ι) : pbR I (uniformizerRescaling ϖ) η = rhoRes ϖ η := by
  classical
  apply coeffs_injective
  funext L j
  show MvPowerSeries.coeff j ((pbR I (uniformizerRescaling ϖ) η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
    ϖ ^ (wt L j) * MvPowerSeries.coeff j ((η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B)
  rw [pbR_apply_minor, jacobian_uniformizerRescaling, Finset.sum_eq_single L]
  · rw [finsetMinor_smul_kron, if_pos rfl, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    rw [show (algebraMap B (MvPowerSeries ι B) ϖ) = MvPowerSeries.C ϖ from rfl, ← map_pow,
      MvPowerSeries.coeff_mul_C, coeff_subst_uniformizerRescaling, wt, pow_add]
    ring
  · intro K _ hK
    rw [finsetMinor_smul_kron, if_neg (Ne.symm hK), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ L) h

theorem subst_uniformizerRescaling_affineSeriesMap (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (v : ι) :
    ((substA I (uniformizerRescaling ϖ) (affineSeriesMap k₀ M' v) : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (ϖ * M' v w) * MvPowerSeries.X w := by
  have hx : ∀ w : ι, substA I (uniformizerRescaling (I := I) ϖ) (identityCoordinates w) = uniformizerRescaling ϖ w := fun w =>
    Subtype.ext (substF_X _ w)
  simp only [affineSeriesMap, map_add, AlgHom.commutes, map_sum, map_smul, hx]
  rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap, AddSubmonoidClass.coe_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Subalgebra.coe_smul, MvPowerSeries.smul_eq_C_mul]
  simp only [uniformizerRescaling, map_mul]
  ring

theorem pullback_affine_chart (ϖ : B) (k₀ : ι → B) (M' : ι → ι → B) (y : ι → RestrictedSeriesSubalgebra I ι)
    (hy : ∀ v, (y v : MvPowerSeries ι B) =
      MvPowerSeries.C (k₀ v) + ∑ w, MvPowerSeries.C (ϖ * M' v w) * MvPowerSeries.X w)
    (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : pbR I y ω = rhoRes ϖ (pbR I (affineSeriesMap k₀ M') ω) := by
  have e : y = fun v => substA I (uniformizerRescaling ϖ) (affineSeriesMap k₀ M' v) := by
    funext v
    apply Subtype.ext
    rw [hy, subst_uniformizerRescaling_affineSeriesMap]
  rw [e, ← pbR_comp, pullback_uniformizerRescaling]
end

end PhiModuleTheory.O.BasisFormRows
end
section

namespace PhiModuleTheory.O.BasisFormRows
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

abbrev DegreeFormIndex (C ι β : Type) (n : ℕ) : Type := (C × (ι →₀ ℕ)) × (β × {K : Finset ι // K.card = n})

section
variable {B : Type} [CommRing B] {ι : Type} [LinearOrder ι] [Fintype ι] {C β : Type}

open Classical in
noncomputable def GmMat (tgt : C → C) (Rm : Matrix β β B) (Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B)
    {n m : ℕ} (j : DegreeFormIndex C ι β n) (l : DegreeFormIndex C ι β m) : B :=
  if tgt l.1.1 = j.1.1 then Rm l.2.1 j.2.1 * Φ l.1.1 j.1.2 j.2.2.1 l.2.2.1 l.1.2 else 0

open Classical in
noncomputable def deRhamMatrixEntry {n : ℕ} (j : DegreeFormIndex C ι β n) (i : DegreeFormIndex C ι β (n + 1)) : B :=
  if i.1.1 = j.1.1 ∧ i.2.1 = j.2.1 then deRhamDifferential₂ (basisCoeffForm (B := B) j.2.2.1 j.1.2) i.2.2.1 i.1.2 else 0

theorem Gm_supp [Fintype C] [Fintype β] (tgt : C → C) (Rm : Matrix β β B)
    (Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B) {n m : ℕ} (j : DegreeFormIndex C ι β n)
    (hΦ : ∀ c, HasFinitelyManyExponents (Φ c j.1.2 j.2.2.1)) : ∃ S : Finset (DegreeFormIndex C ι β m), ∀ l ∉ S, GmMat tgt Rm Φ j l = 0 := by
  classical
  choose s hs using hΦ
  refine ⟨(Finset.univ.biUnion fun c => ({c} : Finset C) ×ˢ s c) ×ˢ Finset.univ, fun l hl => ?_⟩
  unfold GmMat
  split_ifs
  · rw [hs l.1.1 _ _ ?_, mul_zero]
    intro hm
    apply hl
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨l.1.1, Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hm⟩⟩, Finset.mem_univ _⟩
  · rfl

theorem deRhamMatrixEntry_finite_support {n : ℕ} (j : DegreeFormIndex C ι β n) : ∃ S : Finset (DegreeFormIndex C ι β (n + 1)), ∀ i ∉ S, deRhamMatrixEntry (B := B) j i = 0 := by
  classical
  obtain ⟨s, hs⟩ := (hasFinitelyManyExponents_bC (B := B) j.2.2.1 j.1.2).deRhamDifferential₃
  refine ⟨(({j.1.1} : Finset C) ×ˢ s) ×ˢ (({j.2.1} : Finset β) ×ˢ Finset.univ), fun i hi => ?_⟩
  unfold deRhamMatrixEntry
  split_ifs with h
  · refine hs _ _ fun hm => hi ?_
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := i
    simp only at h hm
    obtain ⟨rfl, rfl⟩ := h
    simp [hm]
  · rfl

theorem isDeg_basisForm {n : ℕ} (K : Finset ι) (hK : K.card = n) (l : ι →₀ ℕ) : IsDeg n (basisCoeffForm (B := B) K l) := by
  classical
  intro K' hK'
  funext j
  have : K' ≠ K := fun e => hK' (e ▸ hK)
  simp [basisCoeffForm, this]

theorem isDegRes_of_coeffs {I : Ideal B} {k : ℕ} {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (h : IsDeg k (coeffs ω)) :
    IsDegRes k ω := by
  intro K hK
  apply Subtype.ext
  ext j
  have := congrFun (h K hK) j
  simpa [coeffs] using this

theorem coeffs_dRes {I : Ideal B} (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : coeffs (dRes ω) = deRhamDifferential₂ (coeffs ω) := rfl

theorem coeff_dRes' {I : Ideal B} (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (K : Finset ι) (j : ι →₀ ℕ) :
    MvPowerSeries.coeff j ((dRes ω K : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) = deRhamDifferential₂ (coeffs ω) K j := rfl

theorem coeff_rhoRes {I : Ideal B} (ϖ : B) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (K : Finset ι) (j : ι →₀ ℕ) :
    MvPowerSeries.coeff j ((rhoRes ϖ ω K : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) = rho ϖ (coeffs ω) K j := rfl

variable {I : Ideal B} [IsAdicComplete I B]

theorem isDeg_theta (y : ι → RestrictedSeriesSubalgebra I ι) {n : ℕ} (K : Finset ι) (hK : K.card = n) (l : ι →₀ ℕ) :
    IsDeg n (coeffs (pbR I y (basisRestrictedForm l K))) := by
  have h1 : IsDegRes n (basisRestrictedForm (I := I) l K) := isDegRes_of_coeffs (by rw [coeffs_basisRestrictedForm]; exact isDeg_basisForm K hK l)
  exact isDeg_coeffs (ChangeOfWeight.RestrictedSeriesDerivative.IsDegRes.pbR h1 y)

theorem hasFinitelyManyExponents_theta (y : ι → RestrictedSeriesSubalgebra I ι) (hy : ∀ v, y v ∈ PolynomialRestrictedSeries I ι) (l : ι →₀ ℕ) (K : Finset ι) :
    HasFinitelyManyExponents (coeffs (pbR I y (basisRestrictedForm l K))) :=
  hasFinitelyManyExponents_of_mem fun K' => pullback_mem_polynomialRestrictedSeries hy (fun K'' => basisRestrictedForm_mem l K K'') K'

theorem deRhamMatrix_mul_homotopy (tgt : C → C) (Rm : Matrix β β B) (affM : C → ι → RestrictedSeriesSubalgebra I ι) (Q : ℕ → B) {n : ℕ}
    (j' l : DegreeFormIndex C ι β n) :
    adicSum₂ I (fun i : DegreeFormIndex C ι β (n + 1) => deRhamMatrixEntry j' i *
      GmMat tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) i l) =
    GmMat tgt Rm (fun c l K => hmt Q (deRhamDifferential₂ (coeffs (pbR I (affM c) (basisRestrictedForm l K))))) j' l := by
  classical
  obtain ⟨s, hs⟩ := (hasFinitelyManyExponents_bC (B := B) j'.2.2.1 j'.1.2).deRhamDifferential₃
  have hdeg : IsDegRes (n + 1) (dRes (basisRestrictedForm (I := I) j'.1.2 j'.2.2.1)) :=
    isDegRes_of_coeffs (by rw [coeffs_dRes, coeffs_basisRestrictedForm]; exact (isDeg_basisForm _ j'.2.2.2 _).deRhamDifferential_isDeg_succ)
  have hexp := expandR hdeg (s := s) (fun K j hj => by rw [coeffs_dRes, coeffs_basisRestrictedForm]; exact hs K j hj)
  rw [adicSum_eq_sum_image _ (s ×ˢ Finset.univ) (fun x => ((j'.1.1, x.1), (j'.2.1, x.2)))]
  · by_cases hc : tgt l.1.1 = j'.1.1
    · have key : deRhamDifferential₂ (coeffs (pbR I (affM l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) =
          ∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = n + 1}),
            deRhamDifferential₂ (basisCoeffForm (B := B) j'.2.2.1 j'.1.2) x.2.1 x.1 • coeffs (pbR I (affM l.1.1) (basisRestrictedForm x.1 x.2.1)) := by
        rw [← coeffs_dRes, dRes_pbR_comm, hexp, pullback_sum_smul, coeffs_sum]
        simp only [coeffs_dRes, coeffs_basisRestrictedForm]
      have hk := congrArg (fun θ => homotopyLinearMap (B := B) Q θ l.2.2.1 l.1.2) key
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [GmMat, deRhamMatrixEntry, hc, if_true, and_self]
      rw [show hmt Q (deRhamDifferential₂ (coeffs (pbR I (affM l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1)))) l.2.2.1 l.1.2 =
        homotopyLinearMap Q (deRhamDifferential₂ (coeffs (pbR I (affM l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1)))) l.2.2.1 l.1.2 from rfl, hk,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      show _ = Rm l.2.1 j'.2.1 * (_ * hmt Q _ _ _)
      ring
    · simp [GmMat, hc]
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2.2
  · intro i hi
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := i
    have h1 : deRhamMatrixEntry j' ((c, mo), (b, K)) ≠ (0 : B) := left_ne_zero_of_mul hi
    unfold deRhamMatrixEntry at h1
    split_ifs at h1 with h
    simp only at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(mo, K), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    by_contra hm
    exact h1 (hs _ _ hm)
    exact absurd rfl h1

theorem homotopy_mul_deRhamMatrix (tgt : C → C) (Rm : Matrix β β B) (affM : C → ι → RestrictedSeriesSubalgebra I ι) (isAffineOpen_coverInter : ∀ c v, affM c v ∈ PolynomialRestrictedSeries I ι)
    (Q : ℕ → B) {n : ℕ} (j' l : DegreeFormIndex C ι β (n + 1)) :
    adicSum₂ I (fun m : DegreeFormIndex C ι β n =>
      GmMat tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) j' m * deRhamMatrixEntry m l) =
    GmMat tgt Rm (fun c l K => deRhamDifferential₂ (hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K))))) j' l := by
  classical
  have hdeg : IsDeg n (hmt Q (coeffs (pbR I (affM l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1)))) :=
    (isDeg_theta _ _ j'.2.2.2 _).hmt Q
  obtain ⟨s, hs⟩ := (hasFinitelyManyExponents_theta _ (isAffineOpen_coverInter l.1.1) j'.1.2 j'.2.2.1).hmt Q
  rw [adicSum_eq_sum_image _ (s ×ˢ Finset.univ) (fun x => ((l.1.1, x.1), (l.2.1, x.2)))]
  · by_cases hc : tgt l.1.1 = j'.1.1
    · simp only [GmMat, deRhamMatrixEntry, hc, if_true, and_self]
      rw [dR_eq_sum_dR_basC hdeg hs l.2.2.1 l.1.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · simp [GmMat, hc]
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2.2
  · intro i hi
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := i
    have h1 : deRhamMatrixEntry ((c, mo), (b, K)) l ≠ (0 : B) := right_ne_zero_of_mul hi
    have h2 := left_ne_zero_of_mul hi
    unfold deRhamMatrixEntry at h1
    split_ifs at h1 with h
    simp only at h
    obtain ⟨hc1, hb1⟩ := h
    subst hc1 hb1
    refine ⟨(mo, K), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    by_contra hm
    apply h2
    unfold GmMat
    split_ifs
    · simp only
      rw [hs _ _ hm, mul_zero]
    · rfl
    exact absurd rfl h1
end

end PhiModuleTheory.O.BasisFormRows
end
section

namespace PhiModuleTheory.O.BasisFormRows
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B]

theorem adicSum_finset_sum₂ {J X : Type} (S : Finset X) {F : X → J → B} (hF : ∀ i ∈ S, IsNull I (F i)) :
    adicSum₂ I (fun l => ∑ i ∈ S, F i l) = ∑ i ∈ S, adicSum₂ I (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [nsum_eq_sum_of_support_subset (∅ : Finset J) (fun _ _ => rfl), Finset.sum_empty]
  | insert a S ha ih =>
    have hS : IsNull I (fun l => ∑ i ∈ S, F i l) :=
      isNull_sum S fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have hA := hF a (Finset.mem_insert_self a S)
    have e : (fun l => ∑ i ∈ insert a S, F i l) = F a + fun l => ∑ i ∈ S, F i l := by
      funext l
      simp [Finset.sum_insert ha]
    rw [e, nsum_add_of_isNull hA hS, ih fun b hb => hF b (Finset.mem_insert_of_mem hb), Finset.sum_insert ha]

theorem isNull_row {J : Type} (g μ : J → B) (h : ∃ S : Finset J, ∀ l ∉ S, g l = 0) :
    IsNull I (fun l => g l * μ l) := by
  obtain ⟨S, hS⟩ := h
  exact IsNull.of_support S fun l hl => by rw [hS l hl, zero_mul]

theorem adicSum_matrix_assoc {J2 J3 : Type} (D : J2 → B) (H : J2 → J3 → B) (μ : J3 → B) (S2 : Finset J2)
    (hD : ∀ i ∉ S2, D i = 0) (hH : ∀ i ∈ S2, IsNull I (fun l => H i l * μ l)) :
    adicSum₂ I (fun i => D i * adicSum₂ I (fun l => H i l * μ l)) =
      adicSum₂ I (fun l => adicSum₂ I (fun i => D i * H i l) * μ l) := by
  rw [nsum_eq_sum_of_support_subset S2 (fun i hi => by rw [hD i hi, zero_mul])]
  have e : (fun l => adicSum₂ I (fun i => D i * H i l) * μ l) =
      fun l => ∑ i ∈ S2, D i * (H i l * μ l) := by
    funext l
    rw [nsum_eq_sum_of_support_subset S2 (fun i hi => by rw [hD i hi, zero_mul]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, adicSum_finset_sum₂ S2 (fun i hi => (hH i hi).mul_left (D i))]
  exact Finset.sum_congr rfl fun i hi => (nsum_mul_left_of_isNull (hH i hi) (D i)).symm
end

section
variable {B : Type} [CommRing B] {ι : Type} [LinearOrder ι] [Fintype ι]

theorem cartan_hmt_dR_add_dR_hmt_of_wt_pos {Q : ℕ → B} {ϖ pc : B} (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc)
    (θ : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) (h : 0 < wt K j) :
    hmt Q (deRhamDifferential₂ θ) K j + deRhamDifferential₂ (hmt Q θ) K j = pc * rho ϖ θ K j := by
  rw [add_comm, homotopy_cartan_formula]
  obtain ⟨m, hm⟩ : ∃ m, wt K j = m + 1 := ⟨wt K j - 1, by omega⟩
  simp only [rho, ChangeOfWeight.NullFamilyForms.scale₃]
  rw [hm, Nat.add_sub_cancel]
  push_cast
  linear_combination θ K j * hQ m

theorem cartan_hmt_dR_empty_of_ne_zero {Q : ℕ → B} {ϖ pc : B} (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc)
    (θ : FormCoefficients ι B) (j : ι →₀ ℕ) (h : j ≠ 0) :
    hmt Q (deRhamDifferential₂ θ) ∅ j = pc * rho ϖ θ ∅ j := by
  have hw : 0 < wt (∅ : Finset ι) j := by
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := by
      by_contra hn
      exact h (Finsupp.ext fun i => by by_contra h'; exact hn ⟨i, h'⟩)
    unfold wt
    have := Finset.single_le_sum (f := fun i => j i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [← cartan_hmt_dR_add_dR_hmt_of_wt_pos hQ θ ∅ j hw, dR_apply_empty, add_zero]
end

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B] {ι : Type} [LinearOrder ι]
  [Fintype ι] {C β : Type} [Fintype C] [Fintype β]

theorem homotopy_formula_succ (tgt : C → C) (Rm : Matrix β β B) (affM : C → ι → RestrictedSeriesSubalgebra I ι)
    (isAffineOpen_coverInter : ∀ c v, affM c v ∈ PolynomialRestrictedSeries I ι) {Q : ℕ → B} {ϖ pc : B}
    (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc) {k : ℕ} (μ : DegreeFormIndex C ι β (k + 1) → B)
    (hker : ∀ m : DegreeFormIndex C ι β k, adicSum₂ I (fun l => deRhamMatrixEntry m l * μ l) = 0) (j' : DegreeFormIndex C ι β (k + 1)) :
    adicSum₂ I (fun i : DegreeFormIndex C ι β (k + 1 + 1) => deRhamMatrixEntry j' i *
      adicSum₂ I (fun l => GmMat tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) i l * μ l)) =
    pc * adicSum₂ I (fun l => GmMat tgt Rm (fun c l K => rho ϖ (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) j' l * μ l) := by
  classical
  have hPF := fun c (l : ι →₀ ℕ) (K : Finset ι) => hasFinitelyManyExponents_theta _ (isAffineOpen_coverInter c) l K
  obtain ⟨S2, hS2⟩ := deRhamMatrixEntry_finite_support (B := B) j'
  rw [adicSum_matrix_assoc _ _ μ S2 hS2 fun i _ => isNull_row _ μ (Gm_supp _ _ _ i fun c => (hPF c _ _).hmt Q)]
  simp_rw [deRhamMatrix_mul_homotopy]
  obtain ⟨S3, hS3⟩ := Gm_supp tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) (m := k) j'
    fun c => (hPF c _ _).hmt Q
  have hzero := adicSum_matrix_assoc (I := I) (fun m => GmMat tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) j' m)
    (fun m l => deRhamMatrixEntry m l) μ S3 hS3 fun m _ => isNull_row _ μ (deRhamMatrixEntry_finite_support m)
  simp_rw [hker, mul_zero, homotopy_mul_deRhamMatrix tgt Rm affM isAffineOpen_coverInter Q] at hzero
  rw [nsum_eq_sum_of_support_subset (∅ : Finset (DegreeFormIndex C ι β k)) (fun _ _ => rfl), Finset.sum_empty] at hzero
  have nA := isNull_row (I := I) _ μ (Gm_supp tgt Rm (fun c l K => hmt Q (deRhamDifferential₂ (coeffs (pbR I (affM c) (basisRestrictedForm l K)))))
    (m := k + 1) j' fun c => ((hPF c _ _).deRhamDifferential₃).hmt Q)
  have nB := isNull_row (I := I) _ μ (Gm_supp tgt Rm (fun c l K => deRhamDifferential₂ (hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))))
    (m := k + 1) j' fun c => ((hPF c _ _).hmt Q).deRhamDifferential₃)
  have nR := isNull_row (I := I) _ μ (Gm_supp tgt Rm (fun c l K => rho ϖ (coeffs (pbR I (affM c) (basisRestrictedForm l K))))
    (m := k + 1) j' fun c => (hPF c _ _).rho ϖ)
  have hsum := nsum_add_of_isNull nA nB
  rw [← hzero, add_zero] at hsum
  rw [← hsum, ← nsum_mul_left_of_isNull nR]
  congr 1
  funext l
  simp only [Pi.add_apply, GmMat]
  split_ifs
  · have hw : 0 < wt l.2.2.1 l.1.2 := by
      unfold wt
      have := l.2.2.2
      omega
    have hc := cartan_hmt_dR_add_dR_hmt_of_wt_pos hQ (coeffs (pbR I (affM l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) _ _ hw
    linear_combination Rm l.2.1 j'.2.1 * μ l * hc
  · ring

theorem hom0 (tgt : C → C) (Rm : Matrix β β B) (affM : C → ι → RestrictedSeriesSubalgebra I ι)
    (isAffineOpen_coverInter : ∀ c v, affM c v ∈ PolynomialRestrictedSeries I ι) {Q : ℕ → B} {ϖ pc : B}
    (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc) (μ : DegreeFormIndex C ι β 0 → B)
    (h0 : ∀ l : DegreeFormIndex C ι β 0, l.1.2 = 0 → μ l = 0) (j' : DegreeFormIndex C ι β 0) :
    adicSum₂ I (fun i : DegreeFormIndex C ι β 1 => deRhamMatrixEntry j' i *
      adicSum₂ I (fun l => GmMat tgt Rm (fun c l K => hmt Q (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) i l * μ l)) =
    pc * adicSum₂ I (fun l => GmMat tgt Rm (fun c l K => rho ϖ (coeffs (pbR I (affM c) (basisRestrictedForm l K)))) j' l * μ l) := by
  classical
  have hPF := fun c (l : ι →₀ ℕ) (K : Finset ι) => hasFinitelyManyExponents_theta _ (isAffineOpen_coverInter c) l K
  obtain ⟨S2, hS2⟩ := deRhamMatrixEntry_finite_support (B := B) j'
  rw [adicSum_matrix_assoc _ _ μ S2 hS2 fun i _ => isNull_row _ μ (Gm_supp _ _ _ i fun c => (hPF c _ _).hmt Q)]
  simp_rw [deRhamMatrix_mul_homotopy]
  have nR := isNull_row (I := I) _ μ (Gm_supp tgt Rm (fun c l K => rho ϖ (coeffs (pbR I (affM c) (basisRestrictedForm l K))))
    (m := 0) j' fun c => (hPF c _ _).rho ϖ)
  rw [← nsum_mul_left_of_isNull nR]
  congr 1
  funext l
  by_cases hl : l.1.2 = 0
  · rw [h0 l hl]
    ring
  · have hK : l.2.2.1 = ∅ := Finset.card_eq_zero.mp l.2.2.2
    simp only [GmMat]
    split_ifs
    · rw [hK, cartan_hmt_dR_empty_of_ne_zero hQ _ _ hl]
      ring
    · ring
end

end PhiModuleTheory.O.BasisFormRows
end
