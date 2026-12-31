import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.WeightedBounds
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PoincareLemma
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {σ ι : Type*}

theorem isRes_pderiv {f : MvPowerSeries σ A} (hf : IsRes I f) (i : σ) :
    IsRes I (CompatibilityTheory.MvPowerSeries.pderiv A i f) :=
  ChangeOfWeight.NullFamilyForms.isNull_of_shift hf i fun k j h => by
    show MvPowerSeries.coeff j (CompatibilityTheory.MvPowerSeries.pderiv A i f) ∈ I ^ k
    rw [MvPowerSeries.coeff_pderiv]; exact Ideal.mul_mem_right _ _ h

theorem pderiv_cong {k : ℕ} {f g : MvPowerSeries σ A} (h : Cong I k f g) (i : σ) :
    Cong I k (CompatibilityTheory.MvPowerSeries.pderiv A i f) (CompatibilityTheory.MvPowerSeries.pderiv A i g) := fun j => by
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (h _)

theorem Cong.sum {κ : Type*} (s : Finset κ) {k : ℕ} {F G : κ → MvPowerSeries σ A}
    (h : ∀ m ∈ s, Cong I k (F m) (G m)) : Cong I k (∑ m ∈ s, F m) (∑ m ∈ s, G m) := fun j => by
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun m hm => h m hm j

theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ A) :
    CompatibilityTheory.MvPowerSeries.pderiv A i (CompatibilityTheory.MvPowerSeries.pderiv A j f) =
      CompatibilityTheory.MvPowerSeries.pderiv A j (CompatibilityTheory.MvPowerSeries.pderiv A i f) := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  ext n
  simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg hij,
    if_neg (Ne.symm hij), add_zero]
  rw [add_right_comm n (Finsupp.single i 1)]
  ring

theorem pderiv_aeval [Fintype σ] (y : σ → MvPowerSeries ι A) (i : ι) (p : MvPolynomial σ A) :
    CompatibilityTheory.MvPowerSeries.pderiv A i (MvPolynomial.aeval y p) =
      ∑ k, MvPolynomial.aeval y (MvPolynomial.pderiv k p) * CompatibilityTheory.MvPowerSeries.pderiv A i (y k) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_mvPowerSeries_eq_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have e : ∀ k, MvPolynomial.pderiv k (p * MvPolynomial.X j) = MvPolynomial.pderiv k p *
        MvPolynomial.X j + p * Pi.single (M := fun _ => MvPolynomial σ A) k 1 j := fun k => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]; ring
    have h1 : ∑ k, MvPolynomial.aeval y (p * Pi.single (M := fun _ => MvPolynomial σ A) k 1 j) *
        CompatibilityTheory.MvPowerSeries.pderiv A i (y k) = MvPolynomial.aeval y p * CompatibilityTheory.MvPowerSeries.pderiv A i (y j) := by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    simp only [e, map_add, add_mul, Finset.sum_add_distrib, h1]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.aeval_X]
    ring

variable [IsAdicComplete I A]

theorem pderiv_substF [Fintype σ] {y : σ → MvPowerSeries ι A} {f : MvPowerSeries σ A} (hf : IsRes I f)
    (i : ι) : CompatibilityTheory.MvPowerSeries.pderiv A i (substF I y f) =
      ∑ k, substF I y (CompatibilityTheory.MvPowerSeries.pderiv A k f) * CompatibilityTheory.MvPowerSeries.pderiv A i (y k) := by
  ext l
  exact dense_eq (φ := fun f => MvPowerSeries.coeff l (CompatibilityTheory.MvPowerSeries.pderiv A i (substF I y f)))
    (ψ := fun f => MvPowerSeries.coeff l
      (∑ k, substF I y (CompatibilityTheory.MvPowerSeries.pderiv A k f) * CompatibilityTheory.MvPowerSeries.pderiv A i (y k)))
    (fun _ _ _ hf hg h => pderiv_cong (substF_cong y hf hg h) i l)
    (fun _ _ _ hf hg h => Cong.sum _ (fun k _ => (substF_cong y (isRes_pderiv hf k)
      (isRes_pderiv hg k) (pderiv_cong h k)).mul_right _) l)
    (fun p => by simp only [substF_coe, pderiv_aeval, MvPowerSeries.pderiv_coe]) hf

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*}

variable (I) in
noncomputable def pdR (i : ι) : Derivation A (RestrictedSeriesSubalgebra I ι) (RestrictedSeriesSubalgebra I ι) where
  toFun f := ⟨CompatibilityTheory.MvPowerSeries.pderiv A i f, isRes_pderiv f.2 i⟩
  map_add' f g := Subtype.ext (by
    show CompatibilityTheory.MvPowerSeries.pderiv A i ((f : MvPowerSeries ι A) + g) = CompatibilityTheory.MvPowerSeries.pderiv A i
      (f : MvPowerSeries ι A) + CompatibilityTheory.MvPowerSeries.pderiv A i (g : MvPowerSeries ι A)
    exact map_add _ _ _)
  map_smul' r f := Subtype.ext (by
    show CompatibilityTheory.MvPowerSeries.pderiv A i (r • (f : MvPowerSeries ι A)) =
      r • CompatibilityTheory.MvPowerSeries.pderiv A i (f : MvPowerSeries ι A)
    exact Derivation.map_smul _ _ _)
  map_one_eq_zero' := Subtype.ext MvPowerSeries.pderiv_one
  leibniz' f g := Subtype.ext (by
    show CompatibilityTheory.MvPowerSeries.pderiv A i ((f : MvPowerSeries ι A) * g) =
      (f : MvPowerSeries ι A) * CompatibilityTheory.MvPowerSeries.pderiv A i (g : MvPowerSeries ι A) +
        (g : MvPowerSeries ι A) * CompatibilityTheory.MvPowerSeries.pderiv A i (f : MvPowerSeries ι A)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])

theorem coe_pdR_eq_pderiv (i : ι) (f : RestrictedSeriesSubalgebra I ι) :
    (pdR I i f : MvPowerSeries ι A) = CompatibilityTheory.MvPowerSeries.pderiv A i (f : MvPowerSeries ι A) := rfl

theorem pdR_comm (i l : ι) (f : RestrictedSeriesSubalgebra I ι) : pdR I i (pdR I l f) = pdR I l (pdR I i f) :=
  Subtype.ext (pderiv_comm i l _)

variable (I) in
noncomputable def jac (y : ι → RestrictedSeriesSubalgebra I ι) (k i : ι) : RestrictedSeriesSubalgebra I ι := pdR I i (y k)

noncomputable def identityCoordinates : ι → RestrictedSeriesSubalgebra I ι := fun i => ⟨MvPowerSeries.X i, isRes_X i⟩

theorem jac_identityCoordinates [LinearOrder ι] : jac I (identityCoordinates (I := I) (ι := ι)) = kron := by
  funext k i
  apply Subtype.ext
  rw [jac, coe_pdR_eq_pderiv]
  show CompatibilityTheory.MvPowerSeries.pderiv A i (MvPowerSeries.X k) = _
  rw [MvPowerSeries.pderiv_X, kron]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

variable [IsAdicComplete I A]

theorem pdR_substA_chain_rule [Fintype ι] (y : ι → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I ι) (i : ι) :
    pdR I i (substA I y f) = ∑ k, substA I y (pdR I k f) * jac I y k i := by
  apply Subtype.ext
  rw [coe_pdR_eq_pderiv, coe_substA, pderiv_substF f.2, AddSubmonoidClass.coe_finsetSum]
  rfl

theorem substA_comp (y y' : ι → RestrictedSeriesSubalgebra I ι) :
    (substA I y').comp (substA I y) = substA I (fun k => substA I y' (y k)) := by
  ext f : 1
  exact Subtype.ext (substF_substF (fun i => (y i).2) _ f.2)

theorem substA_identityCoordinates : substA I (identityCoordinates (I := I) (ι := ι)) = AlgHom.id A (RestrictedSeriesSubalgebra I ι) := by
  ext f : 1
  exact Subtype.ext (substF_X_left f.2)

theorem evI_substA (y : ι → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I ι) (x : ι → A) :
    evI I x (substA I y f) = evI I (fun k => evI I x (y k)) f :=
  evF_substF (fun i => (y i).2) f.2 x


end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms

section
variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

theorem sortedWedge_eq_zero (a : ι → ι → R) (K : Finset ι) :
    ∀ L : Finset ι, L.card ≠ K.card → sortedWedge a K L = 0 := by
  induction K using Finset.induction_on_min with
  | empty =>
    intro L hL
    rw [sortedWedge_empty, eK, if_neg (fun h => hL (by rw [h]))]
  | insert c s hc ih =>
    intro L hL
    have hcs : c ∉ s := fun h => lt_irrefl c (hc c h)
    rw [Finset.card_insert_of_notMem hcs] at hL
    rw [sortedWedge_insert_min _ hc]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 := Finset.card_pos.mpr ⟨i, hi⟩
    have h2 := Finset.card_erase_of_mem hi
    rw [ih (L.erase i) (by omega), mul_zero, mul_zero]
end

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
theorem coe_psign (i : ι) (K : Finset ι) :
    ((insertionSign₂ i K : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A) = MvPowerSeries.C (insertionSign₂ i K) := by
  unfold insertionSign₂; simp

omit [Fintype ι] in
theorem dRes_eq_dF (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : dRes ω = dF (pdR I) ω := by
  funext K
  apply Subtype.ext
  ext j
  show deRhamDifferential₂ (coeffs ω) K j = MvPowerSeries.coeff j ((dF (pdR I) ω K : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A)
  simp only [deRhamDifferential₂, coeffs, dF, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MulMemClass.coe_mul, coe_psign, MvPowerSeries.coeff_C_mul, coe_pdR_eq_pderiv, MvPowerSeries.coeff_pderiv]
  ring

variable (I) in
noncomputable def pbR [IsAdicComplete I A] (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    Finset ι → RestrictedSeriesSubalgebra I ι :=
  pb (substA I y).toRingHom (jac I y) ω

variable [IsAdicComplete I A]

theorem pbR_apply (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (L : Finset ι) :
    pbR I y ω L = ∑ K : Finset ι, substA I y (ω K) * sortedWedge (jac I y) K L :=
  formPullback_apply _ _ _ _

theorem dRes_pbR_comm (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    dRes (pbR I y ω) = pbR I y (dRes ω) := by
  have hφ : ∀ i f, pdR I i ((substA I y).toRingHom f) =
      ∑ k, (substA I y).toRingHom (pdR I k f) * jac I y k i := fun i f => pdR_substA_chain_rule y f i
  have hj : jac I y = fun k => grad (pdR I) (y k) := by
    funext k i; rfl
  have hda : ∀ K, dF (pdR I) (sortedWedge (jac I y) K) = 0 := fun K => by
    rw [hj]; exact dF_sortedWedge_grad (A := A) (R := RestrictedSeriesSubalgebra I ι) (pdR I) pdR_comm y K
  rw [dRes_eq_dF, dRes_eq_dF]
  exact dF_pullback_comm (pdR I) _ (jac I y) hφ hda ω

theorem pbR_comp (y y' : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    pbR I y' (pbR I y ω) = pbR I (fun k => substA I y' (y k)) ω := by
  have h1 : (substA I y').toRingHom.comp (substA I y).toRingHom =
      (substA I (fun k => substA I y' (y k))).toRingHom := by
    rw [← substA_comp]; rfl
  have h2 : (fun k i => ∑ m, (substA I y').toRingHom (jac I y k m) * jac I y' m i) =
      jac I (fun k => substA I y' (y k)) := by
    funext k i
    exact (pdR_substA_chain_rule y' (y k) i).symm
  unfold pbR
  rw [formPullback_comp, h1, h2]

theorem pbR_identityCoordinates (ω : Finset ι → RestrictedSeriesSubalgebra I ι) : pbR I identityCoordinates ω = ω := by
  unfold pbR
  rw [substA_identityCoordinates, jac_identityCoordinates]
  exact formPullback_id ω

theorem pbR_add (y : ι → RestrictedSeriesSubalgebra I ι) (ω ω' : Finset ι → RestrictedSeriesSubalgebra I ι) :
    pbR I y (ω + ω') = pbR I y ω + pbR I y ω' :=
  formPullback_add _ _ _ _

theorem pbR_smul (y : ι → RestrictedSeriesSubalgebra I ι) (c : A) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) :
    pbR I y (c • ω) = c • pbR I y ω := by
  have e : ∀ η : Finset ι → RestrictedSeriesSubalgebra I ι, c • η = (algebraMap A (RestrictedSeriesSubalgebra I ι) c) • η :=
    fun η => funext fun K => (algebraMap_smul (RestrictedSeriesSubalgebra I ι) c (η K)).symm
  unfold pbR
  rw [e ω, formPullback_smul, e]
  congr 1
  exact (substA I y).commutes c

theorem IsDegRes.pbR {k : ℕ} {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (h : IsDegRes k ω) (y : ι → RestrictedSeriesSubalgebra I ι) :
    IsDegRes k (pbR I y ω) := by
  intro L hL
  rw [pbR_apply]
  refine Finset.sum_eq_zero fun K _ => ?_
  by_cases hK : K.card = k
  · rw [sortedWedge_eq_zero _ K L (by omega), mul_zero]
  · rw [h K hK, map_zero, zero_mul]

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.RestrictedSeriesDerivative

open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms

section
variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

noncomputable def finsetMinor (a : ι → ι → R) (K L : Finset ι) : R :=
  if h : K.card = L.card then
    (Matrix.of fun p q : Fin L.card => a (K.orderEmbOfFin h p) (L.orderEmbOfFin rfl q)).det
  else 0

theorem sortedWedge_eq_finsetMinor (a : ι → ι → R) (K L : Finset ι) : sortedWedge a K L = finsetMinor a K L := by
  unfold finsetMinor
  split_ifs with h
  · exact sortedWedge_eq_det a L.card K L h rfl
  · exact sortedWedge_eq_zero a K L (Ne.symm h)
end

variable {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {ι : Type*} [LinearOrder ι]
  [Fintype ι]

theorem pbR_apply_minor (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (L : Finset ι) :
    pbR I y ω L = ∑ K : Finset ι, substA I y (ω K) * finsetMinor (jac I y) K L := by
  rw [pbR_apply]
  simp only [sortedWedge_eq_finsetMinor]

theorem pullback_laws :
    (∀ (y : ι → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I ι) (i : ι),
      pdR I i (substA I y f) = ∑ k, substA I y (pdR I k f) * jac I y k i) ∧
    (∀ (y : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι), dRes (pbR I y ω) = pbR I y (dRes ω)) ∧
    (∀ (y y' : ι → RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι),
      pbR I y' (pbR I y ω) = pbR I (fun k => substA I y' (y k)) ω) ∧
    (∀ ω : Finset ι → RestrictedSeriesSubalgebra I ι, pbR I identityCoordinates ω = ω) ∧
    (∀ (y : ι → RestrictedSeriesSubalgebra I ι) (c c' : A) (ω ω' : Finset ι → RestrictedSeriesSubalgebra I ι),
      pbR I y (c • ω + c' • ω') = c • pbR I y ω + c' • pbR I y ω') ∧
    (∀ (y : ι → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I ι) (x : ι → A),
      evI I x (substA I y f) = evI I (fun k => evI I x (y k)) f) :=
  ⟨fun y f i => pdR_substA_chain_rule y f i, dRes_pbR_comm, pbR_comp, pbR_identityCoordinates,
    fun y c c' ω ω' => by rw [pbR_add, pbR_smul, pbR_smul], evI_substA⟩

end ChangeOfWeight.RestrictedSeriesDerivative
end
section

namespace ChangeOfWeight.AdicLimitSumFiniteness
open IsLocalRing ChangeOfWeight.TateRestrictedSeries

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

theorem isAdicComplete_span_singleton₂ (x : A) (hx : x ∈ maximalIdeal A) : IsAdicComplete (Ideal.span {x}) A := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸ (Ideal.span_le.2 (by simpa using hx))))
  refine { toIsHausdorff := IsHausdorff.of_isLocalRing _ _ hne, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  have hxm : ∀ m, Ideal.span {x} ^ m ≤ maximalIdeal A ^ m := fun m =>
    Ideal.pow_right_mono (Ideal.span_le.2 (by simpa using hx)) m
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal A) f (fun {m n} hmn => by
    have := hf hmn
    rw [pow_smod_iff] at this ⊢
    exact hxm m this)
  refine ⟨L, fun n => ?_⟩
  rw [pow_smod_iff, Ideal.span_singleton_pow]
  refine mem_of_forall x n _ fun k => ⟨f (max n k) - L, ?_, ?_⟩
  · exact Ideal.pow_le_pow_right (le_max_right n k) ((pow_smod_iff _ _ _ _).1 (hL (max n k)))
  · have : f n - L - (f (max n k) - L) = f n - f (max n k) := by ring
    rw [this, ← Ideal.span_singleton_pow]
    exact (pow_smod_iff _ _ _ _).1 (hf (le_max_left n k))

theorem isLimSum_mono {R J : Type} [CommRing R] {I I' : Ideal R} (h : I ≤ I') {g : J → R} {L : R}
    (hg : IsLimSum I g L) : IsLimSum I' g L := fun k => by
  obtain ⟨S, hS, hSL⟩ := hg k
  exact ⟨S, fun j hj => Ideal.pow_right_mono h k (hS j hj), Ideal.pow_right_mono h k hSL⟩

theorem mem_map_pow {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (ϖ : R) (k : ℕ) {a : R}
    (ha : a ∈ Ideal.span {ϖ} ^ k) : φ a ∈ Ideal.span {φ ϖ} ^ k := by
  have := Ideal.mem_map_of_mem φ ha
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this

theorem isLimSum_map {R B J : Type} [CommRing R] [CommRing B] (φ : R →+* B) (ϖ : R) {g : J → R} {L : R}
    (hg : IsLimSum (Ideal.span {ϖ}) g L) : IsLimSum (Ideal.span {φ ϖ}) (fun j => φ (g j)) (φ L) := fun k => by
  obtain ⟨S, hS, hSL⟩ := hg k
  refine ⟨S, fun j hj => mem_map_pow φ ϖ k (hS j hj), ?_⟩
  rw [← map_sum, ← map_sub]; exact mem_map_pow φ ϖ k hSL

theorem monomialValue_map₂ {R B ι : Type} [CommRing R] [CommRing B] (φ : R →+* B) (x : ι → R) (j : ι →₀ ℕ) :
    monomialValue₄ (fun i => φ (x i)) j = φ (monomialValue₄ x j) := by
  simp [monomialValue₄, Finsupp.prod, map_prod, map_pow]

theorem evF_map_eq_map_evF {B ι : Type} [CommRing B] [Finite ι] (φ : A →+* B) (ϖ : A) (hϖ : ϖ ∈ maximalIdeal A)
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (G : MvPowerSeries ι A) (hG : HasWeightedBound ϖ w 0 G)
    (hB : IsAdicComplete (Ideal.span {φ ϖ}) B) (x : ι → A) :
    evF (Ideal.span {φ ϖ}) (MvPowerSeries.map φ G) (fun i => φ (x i)) = φ (evF (maximalIdeal A) G x) := by
  set t : (ι →₀ ℕ) → A := fun j => MvPowerSeries.coeff j G * monomialValue₄ x j with ht
  have h1 : ∀ j, t j ∈ Ideal.span {ϖ} ^ weightedDegree w j := fun j => by
    have := hG j
    rw [Nat.sub_zero, ← Ideal.span_singleton_pow] at this
    exact Ideal.mul_mem_right _ _ this
  have hnull : IsNull (Ideal.span {ϖ}) t := fun k =>
    (ChangeOfWeight.AlgebraicCharacterApproximation.finite_setOf_wdeg_lt w hw k).subset fun j hj => by
      by_contra hk
      exact hj (Ideal.pow_le_pow_right (not_lt.1 hk) (h1 j))
  have hle : Ideal.span {ϖ} ≤ maximalIdeal A := Ideal.span_le.2 (by simpa using hϖ)
  have hnull' : IsNull (maximalIdeal A) t := fun k =>
    (hnull k).subset fun j hj hm => hj (Ideal.pow_right_mono hle k hm)
  haveI := isAdicComplete_span_singleton₂ ϖ hϖ
  obtain ⟨Lϖ, hLϖ⟩ := hnull.exists_limSum
  have hEq : evF (maximalIdeal A) G x = Lϖ := nsum_eq_of_isNull_of_isLimSum hnull' (isLimSum_mono hle hLϖ)
  rw [hEq]
  have hm := isLimSum_map φ ϖ hLϖ
  have hnB : IsNull (Ideal.span {φ ϖ}) (fun j => φ (t j)) := fun k =>
    (hnull k).subset fun j hj hm => hj (mem_map_pow φ ϖ k hm)
  have hfun : (fun j => MvPowerSeries.coeff j (MvPowerSeries.map φ G) * monomialValue₄ (fun i => φ (x i)) j) =
      fun j => φ (t j) := by
    funext j; rw [MvPowerSeries.coeff_map, monomialValue_map₂, ht, map_mul]
  unfold evF
  rw [hfun]
  exact nsum_eq_of_isNull_of_isLimSum hnB hm

end
end ChangeOfWeight.AdicLimitSumFiniteness
end
