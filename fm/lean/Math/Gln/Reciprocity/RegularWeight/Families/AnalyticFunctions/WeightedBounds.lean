import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.AnalyticWeight
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.SeriesEvaluation
import Mathlib.FieldTheory.Finite.Basic
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
section

noncomputable section
namespace ChangeOfWeight.LoFn

variable {R : Type} [CommRing R] {ι : Type}

theorem weightedDegree_add₂ (w : ι → ℕ) (j k : ι →₀ ℕ) : weightedDegree w (j + k) = weightedDegree w j + weightedDegree w k := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem weightedDegree_zero₂ (w : ι → ℕ) : weightedDegree w (0 : ι →₀ ℕ) = 0 := by simp [weightedDegree]

theorem span_pow_le {ϖ : R} {a b : ℕ} (h : a ≤ b) :
    Ideal.span {ϖ ^ b} ≤ Ideal.span {ϖ ^ a} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ h)

variable {ϖ : R} {w : ι → ℕ}

theorem hasWeightedBound_mono {d d' : ℕ} (h : d ≤ d') {f : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d f) : HasWeightedBound ϖ w d' f :=
  fun j => span_pow_le (by omega) (hf j)

theorem hasWeightedBound_zero (d : ℕ) : HasWeightedBound ϖ w d (0 : MvPowerSeries ι R) := fun j => by simp

theorem hasWeightedBound_add {d : ℕ} {f g : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d f) (hg : HasWeightedBound ϖ w d g) :
    HasWeightedBound ϖ w d (f + g) := fun j => by rw [map_add]; exact Ideal.add_mem _ (hf j) (hg j)

theorem hasWeightedBound_sub {d : ℕ} {f g : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d f) (hg : HasWeightedBound ϖ w d g) :
    HasWeightedBound ϖ w d (f - g) := fun j => by rw [map_sub]; exact Ideal.sub_mem _ (hf j) (hg j)

theorem hasWeightedBound_C_mul {d : ℕ} (r : R) {f : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d f) :
    HasWeightedBound ϖ w d (MvPowerSeries.C r * f) := fun j => by
  rw [MvPowerSeries.coeff_C_mul]; exact Ideal.mul_mem_left _ _ (hf j)

theorem hasWeightedBound_C (d : ℕ) (r : R) : HasWeightedBound ϖ w d (MvPowerSeries.C r : MvPowerSeries ι R) := fun j => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; rw [weightedDegree_zero₂, Nat.zero_sub, pow_zero, Ideal.span_singleton_one]; trivial
  · exact Ideal.zero_mem _

theorem hasWeightedBound_sum {d : ℕ} {κ : Type} (T : Finset κ) {f : κ → MvPowerSeries ι R}
    (hf : ∀ k ∈ T, HasWeightedBound ϖ w d (f k)) : HasWeightedBound ϖ w d (∑ k ∈ T, f k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hasWeightedBound_zero d
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeightedBound_add (hf a (Finset.mem_insert_self a T)) (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem hasWeightedBound_mul {d₁ d₂ : ℕ} {f g : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d₁ f) (hg : HasWeightedBound ϖ w d₂ g) :
    HasWeightedBound ϖ w (d₁ + d₂) (f * g) := fun n => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hn : n = p.1 + p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
  have h1 := Ideal.mul_mem_mul (hf p.1) (hg p.2)
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add] at h1
  refine span_pow_le ?_ h1
  rw [hn, weightedDegree_add₂]
  omega

theorem finite_bdd [Finite ι] (N : ℕ) : {j : ι →₀ ℕ | ∀ i, j i < N}.Finite := by
  refine (Set.finite_range fun f : ι → Fin N => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)).subset ?_
  intro j hj
  refine ⟨fun i => ⟨j i, hj i⟩, ?_⟩
  ext i
  simp

theorem le_weightedDegree (hw : ∀ i, 0 < w i) (j : ι →₀ ℕ) (i : ι) : j i ≤ weightedDegree w j := by
  classical
  by_cases hi : i ∈ j.support
  · unfold weightedDegree Finsupp.sum
    have := Finset.single_le_sum (f := fun i => w i * j i) (fun _ _ => Nat.zero_le _) hi
    have h2 : j i ≤ w i * j i := Nat.le_mul_of_pos_left _ (hw i)
    exact h2.trans this
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

theorem isRes_of_hasWeightedBound [Finite ι] (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPowerSeries ι R} (hf : HasWeightedBound ϖ w d f) :
    TateRestrictedSeries.IsRes (Ideal.span {ϖ}) f := by
  intro k
  refine (finite_bdd (ι := ι) (k + d + 1)).subset fun j hj => ?_
  simp only [Set.mem_ofPred_eq] at hj ⊢
  intro i
  by_contra hk
  apply hj
  rw [Ideal.span_singleton_pow]
  refine span_pow_le ?_ (hf j)
  have := le_weightedDegree hw j i
  omega

end ChangeOfWeight.LoFn
end
end
section

noncomputable section
namespace ChangeOfWeight.LoFn
open ChangeOfWeight.TateRestrictedSeries

variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def renameSeries (g : ι' → ι) (f : MvPowerSeries ι' R) : MvPowerSeries ι R :=
  fun J => if h : ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J then MvPowerSeries.coeff h.choose f else 0

variable {g : ι' → ι}

open Classical in
theorem coeff_mapDomain_renS (hg : Function.Injective g) (f : MvPowerSeries ι' R) (j : ι' →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain g j) (renameSeries g f) = MvPowerSeries.coeff j f := by
  have h : ∃ j' : ι' →₀ ℕ, Finsupp.mapDomain g j' = Finsupp.mapDomain g j := ⟨j, rfl⟩
  show (if h : _ then _ else _) = _
  rw [dif_pos h, Finsupp.mapDomain_injective hg h.choose_spec]

open Classical in
theorem coeff_renS_eq_zero_of_not_mem_range (f : MvPowerSeries ι' R) {J : ι →₀ ℕ}
    (h : ¬ ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J) : MvPowerSeries.coeff J (renameSeries g f) = 0 := by
  show (if h : _ then _ else _) = _
  rw [dif_neg h]

theorem wdeg_mapDomain (w : ι → ℕ) (j : ι' →₀ ℕ) : weightedDegree w (Finsupp.mapDomain g j) = weightedDegree (w ∘ g) j := by
  unfold weightedDegree
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

theorem wtB_renS_of_injective (hg : Function.Injective g) {ϖ : R} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι' R}
    (hf : HasWeightedBound ϖ (w ∘ g) d f) : HasWeightedBound ϖ w d (renameSeries g f) := fun J => by
  by_cases h : ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_mapDomain_renS hg, wdeg_mapDomain]; exact hf j
  · rw [coeff_renS_eq_zero_of_not_mem_range f h]; exact Ideal.zero_mem _

theorem coeff_renS_mem_ideal (hg : Function.Injective g) {f : MvPowerSeries ι' R} {P : (ι →₀ ℕ) → Ideal R}
    (hf : ∀ j, MvPowerSeries.coeff j f ∈ P (Finsupp.mapDomain g j)) (J : ι →₀ ℕ) :
    MvPowerSeries.coeff J (renameSeries g f) ∈ P J := by
  by_cases h : ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_mapDomain_renS hg]; exact hf j
  · rw [coeff_renS_eq_zero_of_not_mem_range f h]; exact Ideal.zero_mem _

theorem constantCoeff_renS_of_injective (hg : Function.Injective g) (f : MvPowerSeries ι' R) :
    MvPowerSeries.constantCoeff (renameSeries g f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← Finsupp.mapDomain_zero (f := g), coeff_mapDomain_renS hg]

variable {I : Ideal R}

theorem isRes_renS_of_injective (hg : Function.Injective g) {f : MvPowerSeries ι' R} (hf : IsRes I f) :
    IsRes I (renameSeries g f) := by
  intro k
  refine ((hf k).image (Finsupp.mapDomain g)).subset fun J hJ => ?_
  by_cases h : ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J
  · obtain ⟨j, rfl⟩ := h
    refine ⟨j, ?_, rfl⟩
    have : MvPowerSeries.coeff (Finsupp.mapDomain g j) (renameSeries g f) ∉ I ^ k := hJ
    rw [coeff_mapDomain_renS hg] at this
    exact this
  · exact absurd (show MvPowerSeries.coeff J (renameSeries g f) ∈ I ^ k by
      rw [coeff_renS_eq_zero_of_not_mem_range f h]; exact Ideal.zero_mem _) hJ

theorem mval_mapDomain₂ (x : ι → R) (j : ι' →₀ ℕ) : monomialValue₄ x (Finsupp.mapDomain g j) = monomialValue₄ (x ∘ g) j := by
  unfold monomialValue₄
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem evF_renS_eq_evF_comp [IsAdicComplete I R] (hg : Function.Injective g) {f : MvPowerSeries ι' R}
    (hf : IsRes I f) (x : ι → R) : evF I (renameSeries g f) x = evF I f (x ∘ g) := by
  classical
  have hL : IsLimSum I (fun j => MvPowerSeries.coeff j f * monomialValue₄ (x ∘ g) j) (evF I f (x ∘ g)) :=
    isLimSum_nsum (hf.isNull_terms _)
  have hL' : IsLimSum I (fun J => MvPowerSeries.coeff J (renameSeries g f) * monomialValue₄ x J) (evF I f (x ∘ g)) := by
    intro k
    obtain ⟨T, hT, hs⟩ := hL k
    refine ⟨T.map ⟨Finsupp.mapDomain g, Finsupp.mapDomain_injective hg⟩, fun J hJ => ?_, ?_⟩
    · by_cases h : ∃ j : ι' →₀ ℕ, Finsupp.mapDomain g j = J
      · obtain ⟨j, rfl⟩ := h
        have hj : j ∉ T := fun hj => hJ (Finset.mem_map_of_mem _ hj)
        simp only
        rw [coeff_mapDomain_renS hg, mval_mapDomain₂]; exact hT j hj
      · simp only
        rw [coeff_renS_eq_zero_of_not_mem_range f h, zero_mul]; exact Ideal.zero_mem _
    · rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      simp_rw [coeff_mapDomain_renS hg, mval_mapDomain₂]
      exact hs
  exact IsLimSum.unique (isLimSum_nsum ((isRes_renS_of_injective hg hf).isNull_terms x)) hL'

theorem isRes_prod {κ : Type} (T : Finset κ) {f : κ → MvPowerSeries ι R} (hf : ∀ k ∈ T, IsRes I (f k)) :
    IsRes I (∏ k ∈ T, f k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isRes_C (I := I) (ι := ι) (1 : R)
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).mul (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem isRes_sum {κ : Type} (T : Finset κ) {f : κ → MvPowerSeries ι R} (hf : ∀ k ∈ T, IsRes I (f k)) :
    IsRes I (∑ k ∈ T, f k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isRes_C (I := I) (ι := ι) (0 : R)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem evF_prod [IsAdicComplete I R] {κ : Type} (T : Finset κ) {f : κ → MvPowerSeries ι R}
    (hf : ∀ k ∈ T, IsRes I (f k)) (a : ι → R) : evF I (∏ k ∈ T, f k) a = ∏ k ∈ T, evF I (f k) a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have := restricted_eval_C (I := I) (1 : R) a
    simpa using this
  | insert b T hb ih =>
    have hT : ∀ k ∈ T, IsRes I (f k) := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hb, Finset.prod_insert hb, restricted_eval_mul (hf b (Finset.mem_insert_self b T))
      (isRes_prod T hT), ih hT]

theorem evF_sum [IsAdicComplete I R] {κ : Type} (T : Finset κ) {f : κ → MvPowerSeries ι R}
    (hf : ∀ k ∈ T, IsRes I (f k)) (a : ι → R) : evF I (∑ k ∈ T, f k) a = ∑ k ∈ T, evF I (f k) a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have := restricted_eval_C (I := I) (0 : R) a
    simpa using this
  | insert b T hb ih =>
    have hT : ∀ k ∈ T, IsRes I (f k) := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hb, Finset.sum_insert hb, restricted_eval_add (hf b (Finset.mem_insert_self b T))
      (isRes_sum T hT), ih hT]

end ChangeOfWeight.LoFn
end
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {σ ι : Type*}

variable (I) in
def Cong (k : ℕ) (f g : MvPowerSeries σ A) : Prop :=
  ∀ j, MvPowerSeries.coeff j f - MvPowerSeries.coeff j g ∈ I ^ k

theorem Cong.symm {k : ℕ} {f g : MvPowerSeries σ A} (h : Cong I k f g) : Cong I k g f := fun j => by
  rw [← neg_sub]; exact neg_mem (h j)

theorem Cong.trans {k : ℕ} {f g h : MvPowerSeries σ A} (h1 : Cong I k f g) (h2 : Cong I k g h) :
    Cong I k f h := fun j => by
  have := add_mem (h1 j) (h2 j)
  rwa [sub_add_sub_cancel] at this

noncomputable def truncationPoly {f : MvPowerSeries σ A} (hf : IsRes I f) (k : ℕ) : MvPolynomial σ A :=
  ∑ j ∈ (hf k).toFinset, MvPolynomial.monomial j (MvPowerSeries.coeff j f)

theorem cong_truncationPoly {f : MvPowerSeries σ A} (hf : IsRes I f) (k : ℕ) :
    Cong I k f (truncationPoly hf k : MvPowerSeries σ A) := by
  classical
  intro j
  rw [MvPolynomial.coeff_coe, truncationPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · simp
  · simpa using hj

theorem isRes_coe (p : MvPolynomial σ A) : IsRes I (p : MvPowerSeries σ A) :=
  IsNull.of_support p.support fun j hj => by
    rw [MvPolynomial.coeff_coe]; exact MvPolynomial.notMem_support_iff.mp hj

theorem isRes_of_cong {g : MvPowerSeries σ A}
    (h : ∀ k, ∃ f, IsRes I f ∧ Cong I k g f) : IsRes I g := by
  intro k
  obtain ⟨f, hf, hc⟩ := h k
  refine (hf k).subset fun l hl => ?_
  intro hfl
  apply hl
  have := add_mem (hc l) hfl
  rwa [sub_add_cancel] at this

theorem dense_eq [IsAdicComplete I A] {φ ψ : MvPowerSeries σ A → A}
    (hφ : ∀ k f g, IsRes I f → IsRes I g → Cong I k f g → φ f - φ g ∈ I ^ k)
    (hψ : ∀ k f g, IsRes I f → IsRes I g → Cong I k f g → ψ f - ψ g ∈ I ^ k)
    (hp : ∀ p : MvPolynomial σ A, φ p = ψ p) {f : MvPowerSeries σ A} (hf : IsRes I f) :
    φ f = ψ f := by
  refine eq_of_forall_sub_mem I fun k => ?_
  have h1 := hφ k _ _ hf (isRes_coe _) (cong_truncationPoly hf k)
  have h2 := hψ k _ _ hf (isRes_coe _) (cong_truncationPoly hf k)
  rw [hp] at h1
  have := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at this

noncomputable def seriesMonomial₂ (y : σ → MvPowerSeries ι A) (j : σ →₀ ℕ) : MvPowerSeries ι A := j.prod fun i e => y i ^ e

variable (I) in
noncomputable def substF (y : σ → MvPowerSeries ι A) (f : MvPowerSeries σ A) : MvPowerSeries ι A :=
  fun l => adicSum₂ I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (seriesMonomial₂ y j))

theorem coeff_substF (y : σ → MvPowerSeries ι A) (f : MvPowerSeries σ A) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (substF I y f) =
      adicSum₂ I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (seriesMonomial₂ y j)) := rfl

theorem isNull_subst_terms {f : MvPowerSeries σ A} (hf : IsRes I f) (y : σ → MvPowerSeries ι A)
    (l : ι →₀ ℕ) : IsNull I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (seriesMonomial₂ y j)) :=
  IsNull.mono hf fun _ _ h => Ideal.mul_mem_right _ _ h

variable [IsAdicComplete I A]

theorem substF_cong (y : σ → MvPowerSeries ι A) {k : ℕ} {f g : MvPowerSeries σ A} (hf : IsRes I f)
    (hg : IsRes I g) (h : Cong I k f g) : Cong I k (substF I y f) (substF I y g) := fun l =>
  nsum_sub_nsum_mem_pow (isNull_subst_terms hf y l) (isNull_subst_terms hg y l) fun j => by
    rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (h j)

theorem substF_coe (y : σ → MvPowerSeries ι A) (p : MvPolynomial σ A) :
    substF I y (p : MvPowerSeries σ A) = MvPolynomial.aeval y p := by
  ext l
  rw [coeff_substF, nsum_eq_sum_of_support_subset p.support fun j hj => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hj, zero_mul]]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_coe]
  rfl

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {σ ι : Type*}

theorem Cong.mul_right {k : ℕ} {f f' : MvPowerSeries σ A} (h : Cong I k f f') (g : MvPowerSeries σ A) :
    Cong I k (f * g) (f' * g) := fun j => by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  exact sum_mem fun x _ => by rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (h x.1)

theorem Cong.mul_left {k : ℕ} {f f' : MvPowerSeries σ A} (h : Cong I k f f') (g : MvPowerSeries σ A) :
    Cong I k (g * f) (g * f') := by
  rw [mul_comm g, mul_comm g]; exact h.mul_right g

theorem Cong.refl (k : ℕ) (f : MvPowerSeries σ A) : Cong I k f f := fun j => by
  rw [sub_self]; exact zero_mem _

theorem isRes_aeval {y : σ → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i)) (p : MvPolynomial σ A) :
    IsRes I (MvPolynomial.aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]; exact isRes_C a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hy i)

variable [IsAdicComplete I A]

theorem isRes_substF {y : σ → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i)) {f : MvPowerSeries σ A}
    (hf : IsRes I f) : IsRes I (substF I y f) :=
  isRes_of_cong fun k => ⟨_, isRes_aeval hy (truncationPoly hf k), by
    rw [← substF_coe (I := I)]; exact substF_cong y hf (isRes_coe _) (cong_truncationPoly hf k)⟩

theorem substF_add (y : σ → MvPowerSeries ι A) {f g : MvPowerSeries σ A} (hf : IsRes I f)
    (hg : IsRes I g) : substF I y (f + g) = substF I y f + substF I y g := by
  ext l
  rw [map_add, coeff_substF, coeff_substF, coeff_substF,
    ← nsum_add_of_isNull (isNull_subst_terms hf y l) (isNull_subst_terms hg y l)]
  congr 1
  funext j
  simp [add_mul]

theorem substF_coe_mul_coe (y : σ → MvPowerSeries ι A) (p q : MvPolynomial σ A) :
    substF I y ((p : MvPowerSeries σ A) * q) = substF I y p * substF I y q := by
  rw [← MvPolynomial.coe_mul, substF_coe, substF_coe, substF_coe, map_mul]

theorem substF_coe_mul (y : σ → MvPowerSeries ι A) (p : MvPolynomial σ A) {g : MvPowerSeries σ A}
    (hg : IsRes I g) : substF I y ((p : MvPowerSeries σ A) * g) = substF I y p * substF I y g := by
  ext l
  refine dense_eq (φ := fun g => MvPowerSeries.coeff l (substF I y ((p : MvPowerSeries σ A) * g)))
    (ψ := fun g => MvPowerSeries.coeff l (substF I y p * substF I y g)) ?_ ?_
    (fun q => by simp only [substF_coe_mul_coe]) hg
  · intro k g g' hg hg' h
    exact substF_cong y ((isRes_coe p).mul hg) ((isRes_coe p).mul hg') (h.mul_left _) l
  · intro k g g' hg hg' h
    exact (substF_cong y hg hg' h).mul_left _ l

theorem substF_mul (y : σ → MvPowerSeries ι A) {f g : MvPowerSeries σ A} (hf : IsRes I f)
    (hg : IsRes I g) : substF I y (f * g) = substF I y f * substF I y g := by
  ext l
  refine dense_eq (φ := fun f => MvPowerSeries.coeff l (substF I y (f * g)))
    (ψ := fun f => MvPowerSeries.coeff l (substF I y f * substF I y g)) ?_ ?_
    (fun p => by simp only [substF_coe_mul y p hg]) hf
  · intro k f f' hf hf' h
    exact substF_cong y (hf.mul hg) (hf'.mul hg) (h.mul_right _) l
  · intro k f f' hf hf' h
    exact (substF_cong y hf hf' h).mul_right _ l

theorem substF_C (y : σ → MvPowerSeries ι A) (a : A) :
    substF I y (MvPowerSeries.C a) = MvPowerSeries.C a := by
  rw [← MvPolynomial.coe_C, substF_coe, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem substF_one (y : σ → MvPowerSeries ι A) : substF I y (1 : MvPowerSeries σ A) = 1 := by
  rw [← map_one (MvPowerSeries.C (σ := σ) (R := A)), substF_C, map_one]

theorem substF_X (y : σ → MvPowerSeries ι A) (i : σ) : substF I y (MvPowerSeries.X i) = y i := by
  rw [← MvPolynomial.coe_X, substF_coe, MvPolynomial.aeval_X]

variable (I) in
noncomputable def substA (y : σ → RestrictedSeriesSubalgebra I ι) : RestrictedSeriesSubalgebra I σ →ₐ[A] RestrictedSeriesSubalgebra I ι where
  toFun f := ⟨substF I (fun i => (y i : MvPowerSeries ι A)) f, isRes_substF (fun i => (y i).2) f.2⟩
  map_one' := Subtype.ext (substF_one _)
  map_mul' f g := Subtype.ext (substF_mul _ f.2 g.2)
  map_zero' := Subtype.ext (by
    show substF I _ (0 : MvPowerSeries σ A) = 0
    rw [← map_zero (MvPowerSeries.C (σ := σ) (R := A)), substF_C, map_zero])
  map_add' f g := Subtype.ext (substF_add _ f.2 g.2)
  commutes' r := Subtype.ext (by
    show substF I _ (algebraMap A (MvPowerSeries σ A) r) = algebraMap A (MvPowerSeries ι A) r
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, substF_C,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply])

theorem coe_substA (y : σ → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I σ) :
    (substA I y f : MvPowerSeries ι A) = substF I (fun i => (y i : MvPowerSeries ι A)) f := rfl

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {σ κ ι : Type*}

theorem algebraMap_mvPowerSeries_eq_C (a : A) : algebraMap A (MvPowerSeries σ A) a = MvPowerSeries.C a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem aeval_X_coe (p : MvPolynomial σ A) :
    MvPolynomial.aeval (MvPowerSeries.X (R := A)) p = (p : MvPowerSeries σ A) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, algebraMap_mvPowerSeries_eq_C, MvPolynomial.coe_C]
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p i hp => rw [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]

variable [IsAdicComplete I A]

theorem evF_sub_mem_pow_of_cong {k : ℕ} {f g : MvPowerSeries σ A} (hf : IsRes I f) (hg : IsRes I g)
    (h : Cong I k f g) (a : σ → A) : evF I f a - evF I g a ∈ I ^ k :=
  nsum_sub_nsum_mem_pow (hf.isNull_terms a) (hg.isNull_terms a) fun j => by
    rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (h j)

theorem evF_aeval {y : σ → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i)) (p : MvPolynomial σ A)
    (x : ι → A) : evF I (MvPolynomial.aeval y p) x = MvPolynomial.aeval (fun i => evF I (y i) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_mvPowerSeries_eq_C, restricted_eval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add p q hp hq => rw [map_add, map_add, restricted_eval_add (isRes_aeval hy p) (isRes_aeval hy q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      restricted_eval_mul (isRes_aeval hy p) (hy i), hp]

theorem evF_coe_mvPolynomial (p : MvPolynomial σ A) (b : σ → A) :
    evF I (p : MvPowerSeries σ A) b = MvPolynomial.aeval b p := by
  rw [← aeval_X_coe, evF_aeval (fun i => isRes_X i)]
  simp only [restricted_eval_X]

theorem evF_substF {y : σ → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i)) {f : MvPowerSeries σ A}
    (hf : IsRes I f) (x : ι → A) : evF I (substF I y f) x = evF I f (fun i => evF I (y i) x) :=
  dense_eq (φ := fun f => evF I (substF I y f) x) (ψ := fun f => evF I f (fun i => evF I (y i) x))
    (fun _ _ _ hf hg h => evF_sub_mem_pow_of_cong (isRes_substF hy hf) (isRes_substF hy hg) (substF_cong y hf hg h) x)
    (fun _ _ _ hf hg h => evF_sub_mem_pow_of_cong hf hg h _)
    (fun p => by simp only [substF_coe, evF_aeval hy, evF_coe_mvPolynomial]) hf

theorem substF_aeval {y : σ → MvPowerSeries κ A} (hy : ∀ i, IsRes I (y i))
    (y' : κ → MvPowerSeries ι A) (p : MvPolynomial σ A) :
    substF I y' (MvPolynomial.aeval y p) = MvPolynomial.aeval (fun i => substF I y' (y i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_mvPowerSeries_eq_C, algebraMap_mvPowerSeries_eq_C, substF_C]
  | add p q hp hq => rw [map_add, map_add, substF_add y' (isRes_aeval hy p) (isRes_aeval hy q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      substF_mul y' (isRes_aeval hy p) (hy i), hp]

theorem substF_substF {y : σ → MvPowerSeries κ A} (hy : ∀ i, IsRes I (y i))
    (y' : κ → MvPowerSeries ι A) {f : MvPowerSeries σ A} (hf : IsRes I f) :
    substF I y' (substF I y f) = substF I (fun i => substF I y' (y i)) f := by
  ext l
  exact dense_eq (φ := fun f => MvPowerSeries.coeff l (substF I y' (substF I y f)))
    (ψ := fun f => MvPowerSeries.coeff l (substF I (fun i => substF I y' (y i)) f))
    (fun _ _ _ hf hg h => substF_cong y' (isRes_substF hy hf) (isRes_substF hy hg)
      (substF_cong y hf hg h) l)
    (fun _ _ _ hf hg h => substF_cong _ hf hg h l)
    (fun p => by simp only [substF_coe, substF_aeval hy]) hf

theorem substF_X_left {f : MvPowerSeries σ A} (hf : IsRes I f) :
    substF I (MvPowerSeries.X (R := A)) f = f := by
  ext l
  exact dense_eq (φ := fun f => MvPowerSeries.coeff l (substF I (MvPowerSeries.X (R := A)) f))
    (ψ := fun f => MvPowerSeries.coeff l f)
    (fun _ _ _ hf hg h => substF_cong _ hf hg h l) (fun _ _ _ _ _ h => h l)
    (fun p => by simp only [substF_coe, aeval_X_coe]) hf

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open IsLocalRing

theorem alg_mem_max {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [IsLocalRing O] [IsLocalRing A]
    [Finite (A ⧸ maximalIdeal A)] {x : O} (hx : x ∈ maximalIdeal O) : algebraMap O A x ∈ maximalIdeal A := by
  classical
  by_contra h
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let _ : Fintype (A ⧸ maximalIdeal A) := Fintype.ofFinite _
  set y := Ideal.Quotient.mk (maximalIdeal A) (algebraMap O A x) with hy
  have hy0 : y ≠ 0 := fun h0 => h (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h1 := FiniteField.pow_card_sub_one_eq_one y hy0
  have hq : 1 ≤ Fintype.card (A ⧸ maximalIdeal A) - 1 := by
    have := Fintype.one_lt_card (α := A ⧸ maximalIdeal A); omega
  have hxq : x ^ (Fintype.card (A ⧸ maximalIdeal A) - 1) ∈ maximalIdeal O := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
    rw [hk, add_comm, pow_add, pow_one]; exact Ideal.mul_mem_left _ _ hx
  have hu : IsUnit (1 - x ^ (Fintype.card (A ⧸ maximalIdeal A) - 1)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hxq
  have hmem : algebraMap O A (1 - x ^ (Fintype.card (A ⧸ maximalIdeal A) - 1)) ∈ maximalIdeal A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_one, map_one, map_pow, map_pow, ← hy, h1,
      sub_self]
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem (hu.map _)

theorem map_pow_mem {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) {I : Ideal R} {J : Ideal B}
    (h : ∀ x ∈ I, φ x ∈ J) (k : ℕ) {x : R} (hx : x ∈ I ^ k) : φ x ∈ J ^ k := by
  have hle : I.map φ ≤ J := Ideal.map_le_iff_le_comap.mpr h
  have : φ x ∈ (I ^ k).map φ := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

section
variable {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) {I : Ideal R} {J : Ideal B} (h : ∀ x ∈ I, φ x ∈ J)
include h

theorem isNull_map {ι : Type} {g : ι → R} (hg : TateRestrictedSeries.IsNull I g) : TateRestrictedSeries.IsNull J (fun j => φ (g j)) :=
  fun k => (hg k).subset fun _ hj hgj => hj (map_pow_mem φ h k hgj)

theorem isLimSum_map {ι : Type} {g : ι → R} {L : R} (hg : TateRestrictedSeries.IsLimSum I g L) :
    TateRestrictedSeries.IsLimSum J (fun j => φ (g j)) (φ L) := by
  intro k
  obtain ⟨S, hS, hL⟩ := hg k
  refine ⟨S, fun j hj => map_pow_mem φ h k (hS j hj), ?_⟩
  rw [← map_sum, ← map_sub]; exact map_pow_mem φ h k hL

theorem isRes_map {ι : Type} {K : MvPowerSeries ι R} (hK : TateRestrictedSeries.IsRes I K) :
    TateRestrictedSeries.IsRes J (MvPowerSeries.map φ K) := by
  have := isNull_map φ h hK
  simpa [TateRestrictedSeries.IsRes, MvPowerSeries.coeff_map] using this
end

theorem hasWeightedBound_map {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) {ι : Type} {ϖ : R} {w : ι → ℕ} {d : ℕ}
    {K : MvPowerSeries ι R} (hK : HasWeightedBound ϖ w d K) : HasWeightedBound (φ ϖ) w d (MvPowerSeries.map φ K) := by
  intro j
  rw [MvPowerSeries.coeff_map, Ideal.mem_span_singleton, ← map_pow]
  exact map_dvd φ (Ideal.mem_span_singleton.mp (hK j))

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [IsLocalRing O] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] {σ : A} (hσ : σ ∈ maximalIdeal A)

theorem evSer_max [Finite (A ⧸ maximalIdeal A)] (f : PowerSeries O) (hf : f ∈ maximalIdeal (PowerSeries O)) :
    evSer (maximalIdeal A) hσ f ∈ maximalIdeal A := by
  have h1 := evSer_sub_mem (maximalIdeal A) hσ f 1
  rw [trVal_eq, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1
  have h0 : PowerSeries.coeff 0 f ∈ maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
    rwa [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf
  have := Ideal.add_mem _ h1 (alg_mem_max (A := A) h0)
  rwa [sub_add_cancel] at this

end ChangeOfWeight.BinomialWeightCongruence
end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation

variable {O : Type} [CommRing O] {ι : Type}

def ShiftB (ϖ : O) (w : ι → ℕ) (s : ℕ) (f : MvPowerSeries ι O) : Prop :=
  ∀ j, ϖ ^ (weightedDegree w j + s) ∣ MvPowerSeries.coeff j f

def UniformlyDivisible (ϖ : O) (M : ℕ) (f : MvPowerSeries ι O) : Prop :=
  ∀ j, ϖ ^ M ∣ MvPowerSeries.coeff j f

theorem weightedDegree_add_eq (w : ι → ℕ) (j1 j2 : ι →₀ ℕ) : weightedDegree w (j1 + j2) = weightedDegree w j1 + weightedDegree w j2 := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem weightedDegree_zero_eq_zero (w : ι → ℕ) : weightedDegree w 0 = 0 := by simp [weightedDegree]

theorem apply_le_weightedDegree (w : ι → ℕ) (hw : ∀ i, 0 < w i) (j : ι →₀ ℕ) (i : ι) : j i ≤ weightedDegree w j := by
  by_cases hi : i ∈ j.support
  · unfold weightedDegree Finsupp.sum
    calc j i ≤ w i * j i := Nat.le_mul_of_pos_left _ (hw i)
      _ ≤ ∑ x ∈ j.support, w x * j x :=
        Finset.single_le_sum (f := fun x => w x * j x) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

theorem finite_setOf_wdeg_lt [Finite ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) (K : ℕ) :
    {j : ι →₀ ℕ | weightedDegree w j < K}.Finite := by
  let f : (ι →₀ ℕ) → ι → Fin (K + 1) := fun j i => ⟨min (j i) K, by omega⟩
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) (fun j1 h1 j2 h2 h => ?_)
  ext i
  have := congrArg Fin.val (congrFun h i)
  have a1 := apply_le_weightedDegree w hw j1 i
  have a2 := apply_le_weightedDegree w hw j2 i
  simp only [Set.mem_ofPred_eq] at h1 h2
  simp only [f] at this
  omega

variable {ϖ : O} {w : ι → ℕ}

theorem ShiftB.mul {a b : ℕ} {f g : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) (hg : ShiftB ϖ w b g) :
    ShiftB ϖ w (a + b) (f * g) := by
  classical
  intro j
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : weightedDegree w j + (a + b) = (weightedDegree w p.1 + a) + (weightedDegree w p.2 + b) := by
    rw [← hp, weightedDegree_add_eq]; ring
  rw [e, pow_add]
  exact mul_dvd_mul (hf p.1) (hg p.2)

theorem ShiftB.add {a : ℕ} {f g : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) (hg : ShiftB ϖ w a g) :
    ShiftB ϖ w a (f + g) := by intro j; rw [map_add]; exact dvd_add (hf j) (hg j)

theorem ShiftB.neg {a : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) : ShiftB ϖ w a (-f) := by
  intro j; rw [map_neg]; exact (hf j).neg_right

theorem ShiftB.sub {a : ℕ} {f g : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) (hg : ShiftB ϖ w a g) :
    ShiftB ϖ w a (f - g) := by intro j; rw [map_sub]; exact dvd_sub (hf j) (hg j)

theorem ShiftB.mono {a b : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) (hab : b ≤ a) : ShiftB ϖ w b f := by
  intro j; exact (pow_dvd_pow ϖ (by omega)).trans (hf j)

theorem ShiftB.zero (a : ℕ) : ShiftB ϖ w a (0 : MvPowerSeries ι O) := by intro j; simp

theorem ShiftB.C {a : ℕ} {r : O} (hr : ϖ ^ a ∣ r) : ShiftB ϖ w a (MvPowerSeries.C r : MvPowerSeries ι O) := by
  classical
  unfold ShiftB
  intro j
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; rw [weightedDegree_zero_eq_zero, zero_add]; exact hr
  · exact dvd_zero _

theorem ShiftB.one : ShiftB ϖ w 0 (1 : MvPowerSeries ι O) := by
  have := ShiftB.C (ϖ := ϖ) (w := w) (ι := ι) (a := 0) (r := 1) (by simp)
  rwa [map_one] at this

theorem ShiftB.pow {a : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) (k : ℕ) : ShiftB ϖ w (a * k) (f ^ k) := by
  induction k with
  | zero => simpa using (ShiftB.one (ϖ := ϖ) (w := w) (ι := ι))
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hf

theorem ShiftB.dv {a : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) : UniformlyDivisible ϖ a f := by
  intro j; exact (pow_dvd_pow ϖ (by omega)).trans (hf j)

theorem UniformlyDivisible.mul_right {M : ℕ} {f : MvPowerSeries ι O} (hf : UniformlyDivisible ϖ M f) (g : MvPowerSeries ι O) :
    UniformlyDivisible ϖ M (f * g) := by
  classical
  intro j
  rw [MvPowerSeries.coeff_mul]
  exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left (hf p.1) _)

theorem UniformlyDivisible.pow {M : ℕ} {f : MvPowerSeries ι O} (hf : UniformlyDivisible ϖ M f) (k : ℕ) : UniformlyDivisible ϖ (M * k) (f ^ k) := by
  classical
  induction k with
  | zero =>
    intro j
    simp
  | succ k ih =>
    intro j
    rw [pow_succ, MvPowerSeries.coeff_mul, mul_add, mul_one, pow_add]
    exact Finset.dvd_sum (fun p _ => mul_dvd_mul (ih p.1) (hf p.2))

theorem dvd_pow_iff_mem (r : O) (k : ℕ) : ϖ ^ k ∣ r ↔ r ∈ (Ideal.span {ϖ}) ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem ShiftB.isRes [Finite ι] (hw : ∀ i, 0 < w i) {a : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f) :
    TateRestrictedSeries.IsRes (Ideal.span {ϖ}) f := by
  intro k
  refine (finite_setOf_wdeg_lt w hw k).subset (fun j hj => ?_)
  simp only [Set.mem_ofPred_eq] at hj ⊢
  by_contra h
  exact hj ((dvd_pow_iff_mem _ k).mp ((pow_dvd_pow ϖ (by omega)).trans (hf j)))

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation

variable {O : Type} [CommRing O] {ι : Type} {ϖ : O} {w : ι → ℕ}

theorem ShiftB.sum {a : ℕ} {s : Finset ℕ} {f : ℕ → MvPowerSeries ι O} (hf : ∀ k ∈ s, ShiftB ϖ w a (f k)) :
    ShiftB ϖ w a (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ShiftB.zero (ϖ := ϖ) (w := w) (ι := ι) a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem geom_id {v g : MvPowerSeries ι O} (hg : g * (1 + v) = 1) (K : ℕ) :
    g = (∑ k ∈ Finset.range K, (-v) ^ k) + (-v) ^ K * g := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : g = 1 - v * g := by rw [← hg]; ring
    rw [Finset.sum_range_succ, pow_succ]
    conv_lhs => rw [ih]
    conv_lhs => rw [e]
    ring

theorem inv_sh {c : ℕ} (hc : 1 ≤ c) {v g : MvPowerSeries ι O} (hv : ShiftB ϖ w c v) (hg : g * (1 + v) = 1) :
    ShiftB ϖ w 0 g := by
  intro j
  rw [geom_id hg (weightedDegree w j), map_add]
  refine dvd_add ((ShiftB.sum (fun k _ => ((hv.neg).pow k).mono (Nat.zero_le _))) j) ?_
  have h := (((hv.neg).dv.pow (weightedDegree w j)).mul_right g) j
  exact (pow_dvd_pow ϖ (by nlinarith)).trans h

theorem zpow_sh {c : ℕ} (hc : 1 ≤ c) (V : (MvPowerSeries ι O)ˣ) (hV : ShiftB ϖ w c ((V : MvPowerSeries ι O) - 1))
    (z : ℤ) : ShiftB ϖ w c (((V ^ z : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) ∧
      ShiftB ϖ w 0 ((V ^ z : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) := by
  have hV0 : ShiftB ϖ w 0 (V : MvPowerSeries ι O) := by
    have : (V : MvPowerSeries ι O) = 1 + ((V : MvPowerSeries ι O) - 1) := by ring
    rw [this]; exact ShiftB.one.add (hV.mono (Nat.zero_le _))
  have hVi : ShiftB ϖ w 0 ((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) := by
    refine inv_sh hc hV ?_
    rw [add_sub_cancel, Units.inv_mul]
  have hVi1 : ShiftB ϖ w c (((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
    have : ((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1 =
        -(((V : MvPowerSeries ι O) - 1) * ((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)) := by
      rw [sub_mul, Units.mul_inv, one_mul]; ring
    rw [this]; simpa using (hV.mul hVi).neg
  induction z using Int.induction_on with
  | zero => simpa using ⟨ShiftB.zero (ϖ := ϖ) (w := w) (ι := ι) c, ShiftB.one (ϖ := ϖ) (w := w) (ι := ι)⟩
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    refine ⟨?_, by simpa using ih.2.mul hV0⟩
    have : ((V ^ (n : ℤ) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) * V - 1 =
        (((V ^ (n : ℤ) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) * V + ((V : MvPowerSeries ι O) - 1) := by
      ring
    rw [this]; simpa using (ih.1.mul hV0).add hV
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    refine ⟨?_, by simpa using ih.2.mul hVi⟩
    have : ((V ^ (-(n : ℤ)) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) * ((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1 =
        (((V ^ (-(n : ℤ)) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) * ((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) +
          (((V⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
      ring
    rw [this]; simpa using (ih.1.mul hVi).add hVi1

def quotSh (ϖ : O) (w : ι → ℕ) (c : ℕ) (Z : MvPowerSeries ι O) : MvPowerSeries ι O :=
  open Classical in
  fun j => if h : ϖ ^ (weightedDegree w j + c) ∣ MvPowerSeries.coeff j Z then ϖ ^ weightedDegree w j * h.choose else 0

theorem quotSh_spec {c : ℕ} {Z : MvPowerSeries ι O} (hZ : ShiftB ϖ w c Z) :
    MvPowerSeries.C (ϖ ^ c) * quotSh ϖ w c Z = Z ∧ ShiftB ϖ w 0 (quotSh ϖ w c Z) := by
  refine ⟨?_, ?_⟩
  · ext j
    rw [MvPowerSeries.coeff_C_mul]
    show ϖ ^ c * quotSh ϖ w c Z j = _
    rw [quotSh, dif_pos (hZ j)]
    conv_rhs => rw [(hZ j).choose_spec]
    ring
  · intro j
    show ϖ ^ (weightedDegree w j + 0) ∣ quotSh ϖ w c Z j
    rw [quotSh, dif_pos (hZ j), add_zero]
    exact dvd_mul_right _ _

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
