import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib
section

open MvPolynomial
open scoped Classical

noncomputable section
namespace ChangeOfWeight.LocalizationQuotientNoetherian

section
variable {S H Tr : Type} [CommRing S] [CommRing H] [CommRing Tr] [Algebra H Tr]
  (ι : S →+* Tr) (I : Ideal Tr)

abbrev quotientCompAlgebra : Algebra S (Tr ⧸ I) := ((Ideal.Quotient.mk I).comp ι).toAlgebra

def gens : H → Tr ⧸ I := fun f => Ideal.Quotient.mk I (algebraMap H Tr f)

theorem aeval_gens (g : MvPolynomial H S) :
    (letI := quotientCompAlgebra ι I; aeval (gens (H := H) I) g) = Ideal.Quotient.mk I (eval₂Hom ι (algebraMap H Tr) g) := by
  letI := quotientCompAlgebra ι I
  rw [aeval_def, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem adjoin_eq_span (s : Finset (MvPolynomial H S))
    (hs : ∀ g : MvPolynomial H S, ∃ c : MvPolynomial H S → S,
      eval₂Hom ι (algebraMap H Tr) (g - ∑ x ∈ s, C (c x) * x) ∈ I) :
    (letI := quotientCompAlgebra ι I; Subalgebra.toSubmodule (Algebra.adjoin S (Set.range (gens (H := H) I)))) =
      (letI := quotientCompAlgebra ι I; Submodule.span S ((s.image fun x => aeval (gens (H := H) I) x : Finset (Tr ⧸ I)) :
        Set (Tr ⧸ I))) := by
  letI := quotientCompAlgebra ι I
  apply le_antisymm
  · intro y hy
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨g, rfl⟩ := hy
    obtain ⟨c, hc⟩ := hs g
    have h1 : (aeval (gens (H := H) I)) g = ∑ x ∈ s, c x • aeval (gens (H := H) I) x := by
      rw [aeval_gens, Ideal.Quotient.eq.mpr (by rwa [← map_sub])]
      simp only [map_sum, map_mul, eval₂Hom_C, aeval_gens, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        RingHom.comp_apply]
    show (aeval (gens (H := H) I)) g ∈ _
    rw [h1]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨x, rfl⟩
end
end ChangeOfWeight.LocalizationQuotientNoetherian
end
end
section

open MvPolynomial
open scoped Classical

noncomputable section
namespace ChangeOfWeight.LocalizationQuotientNoetherian

section
variable {S H Tr : Type} [CommRing S] [CommRing H] [CommRing Tr] [Algebra H Tr] (p : ℕ)
  [IsLocalization (Submonoid.powers ((p : ℕ) : H)) Tr]

theorem surjP (t : Tr) : ∃ (f : H) (N : ℕ), ((p : Tr)) ^ N * t = algebraMap H Tr f := by
  obtain ⟨⟨f, ⟨m, hm⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : H)) t
  obtain ⟨N, rfl⟩ := hm
  refine ⟨f, N, ?_⟩
  rw [← h, mul_comm]
  simp [map_pow, map_natCast]

variable (ι : S →+* Tr) (I : Ideal Tr)

theorem fgAdj (s : Finset (MvPolynomial H S))
    (hs : ∀ g : MvPolynomial H S, ∃ c : MvPolynomial H S → S,
      eval₂Hom ι (algebraMap H Tr) (g - ∑ x ∈ s, C (c x) * x) ∈ I) :
    (letI := quotientCompAlgebra ι I; (Subalgebra.toSubmodule (Algebra.adjoin S (Set.range (gens (H := H) I)))).FG) := by
  letI := quotientCompAlgebra ι I
  exact ⟨_, (adjoin_eq_span ι I s hs).symm⟩

theorem exists_isIntegralElem_mk_pow_mul₂ (s : Finset (MvPolynomial H S))
    (hs : ∀ g : MvPolynomial H S, ∃ c : MvPolynomial H S → S,
      eval₂Hom ι (algebraMap H Tr) (g - ∑ x ∈ s, C (c x) * x) ∈ I) (t : Tr) :
    ∃ N : ℕ, ((Ideal.Quotient.mk I).comp ι).IsIntegralElem (Ideal.Quotient.mk I ((p : Tr) ^ N * t)) := by
  letI := quotientCompAlgebra ι I
  obtain ⟨f, N, h⟩ := surjP (H := H) p t
  refine ⟨N, ?_⟩
  have hm : Ideal.Quotient.mk I ((p : Tr) ^ N * t) ∈ Algebra.adjoin S (Set.range (gens (H := H) I)) := by
    rw [h]; exact Algebra.subset_adjoin ⟨f, rfl⟩
  exact IsIntegral.of_mem_of_fg _ (fgAdj ι I s hs) _ hm

include p in
theorem noethQ [IsNoetherianRing S] (s : Finset (MvPolynomial H S))
    (hs : ∀ g : MvPolynomial H S, ∃ c : MvPolynomial H S → S,
      eval₂Hom ι (algebraMap H Tr) (g - ∑ x ∈ s, C (c x) * x) ∈ I) : IsNoetherianRing (Tr ⧸ I) := by
  letI := quotientCompAlgebra ι I
  have hu : IsUnit ((p : Tr)) := by
    have := IsLocalization.map_units Tr (⟨((p : ℕ) : H), Submonoid.mem_powers _⟩ : Submonoid.powers ((p : ℕ) : H))
    simpa [map_natCast] using this
  set u : Tr ⧸ I := Ideal.Quotient.mk I (↑(hu.unit⁻¹) : Tr) with hu_def
  set G : Finset (Tr ⧸ I) := insert u (s.image fun x => aeval (gens (H := H) I) x) with hG
  have hadj : Algebra.adjoin S (Set.range (gens (H := H) I)) ≤ Algebra.adjoin S (G : Set (Tr ⧸ I)) := by
    intro y hy
    have hy' : y ∈ Subalgebra.toSubmodule (Algebra.adjoin S (Set.range (gens (H := H) I))) := hy
    rw [adjoin_eq_span ι I s hs] at hy'
    refine (Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule (Algebra.adjoin S (G : Set (Tr ⧸ I)))) hy'
    intro z hz
    exact Algebra.subset_adjoin (by rw [hG, Finset.coe_insert]; exact Set.mem_insert_of_mem _ hz)
  have hft : Algebra.FiniteType S (Tr ⧸ I) := by
    refine ⟨⟨G, eq_top_iff.2 fun y _ => ?_⟩⟩
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, N, h⟩ := surjP (H := H) p t
    have ht : t = algebraMap H Tr f * (↑(hu.unit⁻¹) : Tr) ^ N := by
      rw [← h, mul_comm ((p : Tr) ^ N), mul_assoc, ← mul_pow]
      simp
    rw [ht, map_mul, map_pow]
    refine Subalgebra.mul_mem _ (hadj (Algebra.subset_adjoin ⟨f, rfl⟩)) (Subalgebra.pow_mem _ ?_ _)
    exact Algebra.subset_adjoin (by rw [hG, Finset.coe_insert]; exact Set.mem_insert _ _)
  exact Algebra.FiniteType.isNoetherianRing S (Tr ⧸ I)
end
end ChangeOfWeight.LocalizationQuotientNoetherian
end
end
section

noncomputable section

namespace ChangeOfWeight.PointSpanDualIndependence

theorem span_pts_top {L : Type*} [Field L] {X : Type*} {d : ℕ} (w : Fin d → X → L)
    (hw : LinearIndependent L w) :
    Submodule.span L (Set.range (fun x : X => fun a => w a x)) = ⊤ := by
  by_contra h
  obtain ⟨φ, hφ0, hle⟩ :=
    (Submodule.span L (Set.range (fun x : X => fun a => w a x))).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.2 h)
  apply hφ0
  have hc : ∀ a, φ (fun j => if a = j then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 hw (fun a => φ (fun j => if a = j then 1 else 0)) ?_
    funext x
    have hx := hle (Submodule.subset_span ⟨x, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ φ] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp only [smul_eq_mul] at hx
    exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans hx
  exact LinearMap.ext fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [hc]

theorem exists_dual {L : Type*} [Field L] {X : Type*} {d : ℕ} (w : Fin d → X → L)
    (hw : LinearIndependent L w) (a : Fin d) :
    ∃ μ : X →₀ L, ∀ b, ∑ x ∈ μ.support, μ x * w b x = if a = b then 1 else 0 := by
  have hmem : (fun j => if a = j then (1 : L) else 0) ∈
      LinearMap.range (Finsupp.linearCombination L (fun x : X => fun a => w a x)) := by
    rw [Finsupp.range_linearCombination, span_pts_top w hw]
    exact Submodule.mem_top
  obtain ⟨μ, hμ⟩ := hmem
  refine ⟨μ, fun b => ?_⟩
  have := congrFun hμ b
  rw [Finsupp.linearCombination_apply] at this
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

end ChangeOfWeight.PointSpanDualIndependence
end
end
section

noncomputable section

namespace ChangeOfWeight.PointSpanDualIndependence

theorem prod_ind (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → Type)
    (D : ι → ℕ) (f : ∀ i, Fin (D i) → X i → K) (hf : ∀ i, LinearIndependent K (f i)) :
    LinearIndependent K (fun (p : ∀ i, Fin (D i)) (x : ∀ i, X i) => ∏ i, f i (p i) (x i)) := by
  choose μ hμ using fun i a => exists_dual (f i) (hf i) a
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have key : ∀ x : ∀ i, X i, ∑ p, c p * ∏ i, f i (p i) (x i) = 0 := fun x => by
    have := congrFun hc x
    simpa [Finset.sum_apply] using this
  have h1 : ∑ p, c p * ∏ i, (if q i = p i then (1 : K) else 0) = c q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      obtain ⟨i, hi⟩ : ∃ i, q i ≠ p i := by
        by_contra h
        simp only [ne_eq, not_exists, not_not] at h
        exact hp (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    · simp
  rw [← h1]
  simp_rw [← hμ, Finset.prod_univ_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← mul_zero (∏ i, μ i (q i) (x i)), ← key x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

end ChangeOfWeight.PointSpanDualIndependence
end
end
section

noncomputable section

namespace ChangeOfWeight.PointSpanDualIndependence

theorem exists_pts {L : Type*} [Field L] {X : Type*} {d : ℕ} (w : Fin d → X → L)
    (hw : LinearIndependent L w) :
    ∃ pts : Fin d → X, (Matrix.of fun a b => w a (pts b)).det ≠ 0 := by
  obtain ⟨s, hsub, hspan, hli⟩ :=
    exists_linearIndependent L (Set.range (fun x : X => fun a => w a x))
  rw [span_pts_top w hw] at hspan
  let B : Module.Basis s L (Fin d → L) := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  let e : s ≃ Fin d := B.indexEquiv (Pi.basisFun L (Fin d))
  have hex : ∀ k : Fin d, ∃ x : X, (fun a => w a x) = ((e.symm k : s) : Fin d → L) :=
    fun k => hsub (e.symm k).2
  choose pts hpts using hex
  refine ⟨pts, ?_⟩
  have hrow : LinearIndependent L (fun k : Fin d => (Matrix.of fun k a => w a (pts k)) k) := by
    have h2 : (fun k : Fin d => (Matrix.of fun k a => w a (pts k)) k) =
        (fun t : s => (t : Fin d → L)) ∘ e.symm := by
      funext k
      exact hpts k
    rw [h2]
    exact hli.comp _ e.symm.injective
  replace hrow := Matrix.isUnit_iff_isUnit_det _ |>.1
    ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun k a => w a (pts k))).1 hrow)
  have ht : (Matrix.of fun a b => w a (pts b)) = Matrix.transpose (Matrix.of fun k a => w a (pts k)) := rfl
  rw [ht, Matrix.det_transpose]
  exact hrow.ne_zero

theorem ind_of_det {K : Type*} [Field K] {X : Type*} {d : ℕ} (w : Fin d → X → K) (pts : Fin d → X)
    (h : (Matrix.of fun a b => w a (pts b)).det ≠ 0) : LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv : Matrix.vecMul g (Matrix.of fun a b => w a (pts b)) = 0 := by
    funext b
    have := congrFun hg (pts b)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  have hu : IsUnit (Matrix.of fun a b => w a (pts b)).det := isUnit_iff_ne_zero.2 h
  have := congrArg (fun y => Matrix.vecMul y (Matrix.of fun a b => w a (pts b))⁻¹) hv
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one,
    Matrix.zero_vecMul] at this
  exact fun i => congrFun this i

end ChangeOfWeight.PointSpanDualIndependence
end
end
section

noncomputable section

namespace ChangeOfWeight.PointSpanDualIndependence

theorem linearIndependent_field_extension (F : Type) [Field F] (O : Subring F) (K : Type) [Field K] (j : F →+* K) (X : Type)
    (d : ℕ) (v : Fin d → X → O) (hv : LinearIndependent O v) :
    LinearIndependent K (fun i x => j (v i x : F)) := by
  let v' : Fin d → X → FractionRing O := fun i x => algebraMap O (FractionRing O) (v i x)
  have hinj := IsFractionRing.injective O (FractionRing O)
  have h1 : LinearIndependent O v' := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    apply hv g
    funext x
    apply hinj
    have := congrFun hg x
    simpa [v', Finset.sum_apply, Algebra.smul_def, map_sum] using this
  have h2 : LinearIndependent (FractionRing O) v' :=
    (LinearIndependent.iff_fractionRing O (FractionRing O)).1 h1
  obtain ⟨pts, hpts⟩ := exists_pts v' h2
  have hO : (Matrix.of fun a b => v a (pts b)).det ≠ 0 := by
    intro h0
    apply hpts
    have hm : (Matrix.of fun a b => v' a (pts b)) =
        (algebraMap O (FractionRing O)).mapMatrix (Matrix.of fun a b => v a (pts b)) := by
      ext
      rfl
    rw [hm, ← RingHom.map_det, h0, map_zero]
  apply ind_of_det _ pts
  have hm : (Matrix.of fun a b => j (v a (pts b) : F)) =
      (j.comp O.subtype).mapMatrix (Matrix.of fun a b => v a (pts b)) := by
    ext
    rfl
  rw [hm, ← RingHom.map_det]
  exact fun h0 => hO ((map_eq_zero_iff _ (fun a b hab => Subtype.val_injective (j.injective hab))).1 h0)

end ChangeOfWeight.PointSpanDualIndependence
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FlatTensorLength
open Module TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [Module.Flat R S]

omit [Module.Flat R S] in
theorem len_simple (M : Type) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    length S (S ⊗[R] M) = length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R M›
  have hI' : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI
  subst hI'
  exact ((e.baseChange R S M _).trans (Ideal.qoutMapEquivTensorQout S).symm).length_eq

theorem len_tensor (M : Type) [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    length S (S ⊗[R] M) = length R M * length S (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  induction h with
  | @of_subsingleton M' _ _ _ =>
    have h1 : length S (S ⊗[R] M') = 0 := length_eq_zero_iff.mpr inferInstance
    have h2 : length R M' = 0 := length_eq_zero_iff.mpr inferInstance
    rw [h1, h2, zero_mul]
  | @of_simple_quotient M _ _ N _ hN ih =>
    have e1 := length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N)
    have e2 := length_eq_add_of_exact (N.subtype.baseChange S) (N.mkQ.baseChange S)
      (Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype)
      (LinearMap.lTensor_surjective _ N.mkQ_surjective)
      (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_mkQ N))
    rw [e2, e1, ih, len_simple (M ⧸ N), length_eq_one_iff.mpr (inferInstance : IsSimpleModule R (M ⧸ N)),
      add_mul, one_mul]

omit [IsLocalRing R] [Module.Flat R S] in
theorem length_le_length_baseChange_of_faithfullyFlat [Module.FaithfullyFlat R S] (M : Type) [AddCommGroup M] [Module R M] :
    length R M ≤ length S (S ⊗[R] M) := by
  let F : Submodule R M → Submodule S (S ⊗[R] M) := fun N => LinearMap.range (N.subtype.baseChange S)
  have hmono : ∀ N1 N2 : Submodule R M, N1 ≤ N2 → F N1 ≤ F N2 := by
    intro N1 N2 h
    rintro _ ⟨x, rfl⟩
    refine ⟨(Submodule.inclusion h).baseChange S x, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rfl
  have hsm : StrictMono F := by
    intro N1 N2 hlt
    refine lt_of_le_of_ne (hmono _ _ hlt.le) fun heq => hlt.ne ?_
    let i := Submodule.inclusion hlt.le
    let q := (N1.comap N2.subtype).mkQ
    have hex : Function.Exact i q := by
      intro y
      simp only [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, Set.mem_range, i]
      constructor
      · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    have hsurj : Function.Surjective (i.lTensor S) := by
      intro y
      have hy : N2.subtype.baseChange S y ∈ F N1 := heq ▸ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hy
      refine ⟨x, ?_⟩
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ N2.injective_subtype
      rw [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp]
      exact hx
    have hex' := Module.Flat.lTensor_exact S hex
    have hsub : Subsingleton (S ⊗[R] (↥N2 ⧸ N1.comap N2.subtype)) := by
      refine ⟨fun z w => ?_⟩
      obtain ⟨z', rfl⟩ := LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _) z
      obtain ⟨w', rfl⟩ := LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _) w
      obtain ⟨x, rfl⟩ := hsurj z'
      obtain ⟨y, rfl⟩ := hsurj w'
      rw [hex'.apply_apply_eq_zero, hex'.apply_apply_eq_zero]
    have hq : Subsingleton (↥N2 ⧸ N1.comap N2.subtype) :=
      Module.FaithfullyFlat.lTensor_reflects_triviality R S _
    refine le_antisymm hlt.le fun v hv => ?_
    have : Submodule.Quotient.mk (p := N1.comap N2.subtype) (⟨v, hv⟩ : N2) = 0 := Subsingleton.elim _ _
    simpa using this
  have h := Order.krullDim_le_of_strictMono F hsm
  rw [← Module.coe_length, ← Module.coe_length] at h
  exact WithBot.coe_le_coe.mp h

end FlatTensorLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {A : Type} (G : Type) [CommRing A] [CommRing G] (σ : A →+* G) (N : ℕ → Type) [∀ j, AddCommGroup (N j)]
  [∀ j, Module G (N j)] (D : ℕ)

abbrev annihilatorPiFin : Ideal G := Module.annihilator G (∀ j : Fin D, N j)

abbrev AnnihilatorQuotientRing : Type := G ⧸ annihilatorPiFin G N D

theorem tors (hz : ∀ j, D ≤ j → Subsingleton (N j)) (j : ℕ) :
    Module.IsTorsionBySet G (N j) (annihilatorPiFin G N D : Set G) := by
  intro v g
  by_cases hj : j < D
  · have h1 := Module.mem_annihilator.mp g.2 (Pi.single (⟨j, hj⟩ : Fin D) v)
    have h2 := congrFun h1 ⟨j, hj⟩
    simpa using h2
  · have := hz j (by omega)
    exact Subsingleton.elim _ _

def rMod (hz : ∀ j, D ≤ j → Subsingleton (N j)) (j : ℕ) : Module (AnnihilatorQuotientRing G N D) (N j) :=
  (tors G N D hz j).module

theorem rMod_smul (hz : ∀ j, D ≤ j → Subsingleton (N j)) (j : ℕ) (g : G) (v : N j) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (rMod G N D hz j).toSMul) (Ideal.Quotient.mk (annihilatorPiFin G N D) g) v = g • v :=
  Module.IsTorsionBySet.mk_smul (tors G N D hz j) g v

def rAlg : Algebra A (AnnihilatorQuotientRing G N D) := ((Ideal.Quotient.mk (annihilatorPiFin G N D)).comp σ).toAlgebra

theorem rMod_fin (hz : ∀ j, D ≤ j → Subsingleton (N j))
    (hf : ∀ j, ∃ t : Finset (N j), ∀ v : N j, ∃ c : N j → A, v = ∑ x ∈ t, σ (c x) • x) (j : ℕ) :
    @Module.Finite (AnnihilatorQuotientRing G N D) (N j) _ _ (rMod G N D hz j) := by
  let _ := rMod G N D hz j
  obtain ⟨t, ht⟩ := hf j
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨c, rfl⟩ := ht v
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [← rMod_smul G N D hz j]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
theorem rFin [IsNoetherianRing A] (hz : ∀ j, D ≤ j → Subsingleton (N j))
    (hf : ∀ j, ∃ t : Finset (N j), ∀ v : N j, ∃ c : N j → A, v = ∑ x ∈ t, σ (c x) • x) :
    @Module.Finite A (AnnihilatorQuotientRing G N D) _ _ (rAlg G σ N D).toModule := by
  let _ := rAlg G σ N D
  let _ : ∀ j, Module A (N j) := fun j => Module.compHom (N j) σ
  let _ : ∀ j, Module (AnnihilatorQuotientRing G N D) (N j) := fun j => rMod G N D hz j
  choose t ht using hf
  let P := ∀ p : Σ j : Fin D, ↥((t j : Finset (N j)) : Set (N j)), N p.1
  have hsm : ∀ (j : ℕ) (g : G) (v : N j), (Ideal.Quotient.mk (annihilatorPiFin G N D) g) • v = g • v :=
    fun j g v => rMod_smul G N D hz j g v
  have hfin : ∀ j, Module.Finite A (N j) := fun j => by
    refine ⟨⟨t j, ?_⟩⟩
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, rfl⟩ := ht j v
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (c x) (Submodule.subset_span hx)
  let f : AnnihilatorQuotientRing G N D →ₗ[A] P :=
    { toFun := fun r p => r • (p.2 : N p.1)
      map_add' := fun r r' => funext fun p => add_smul r r' _
      map_smul' := fun a r => funext fun p => by
        show (algebraMap A (AnnihilatorQuotientRing G N D) a * r) • (p.2 : N p.1) = σ a • (r • (p.2 : N p.1))
        rw [mul_smul]
        exact hsm _ (σ a) _ }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro m
    funext j
    have hx : ∀ x ∈ t j, g • x = 0 := fun x hx => by
      have := congrFun hr ⟨j, ⟨x, hx⟩⟩
      rw [← hsm]
      exact this
    show g • m j = 0
    obtain ⟨c, hc⟩ := ht j (m j)
    rw [hc, Finset.smul_sum]
    refine Finset.sum_eq_zero fun x hxt => ?_
    rw [smul_comm, hx x hxt, smul_zero]
  exact Module.Finite.of_injective f hinj
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable {G W V : Type} [CommRing G] [AddCommGroup W] [Module G W] [AddCommGroup V] [Module G V]
  (Θ : W ≃+ (ℕ → V)) (yG : G) (Bp : G → Prop)
  (h1 : ∀ g, Bp g → ∀ w, Θ (g • w) = g • Θ w)
  (h2 : ∀ w m, Θ (yG • w) m = if m = 0 then 0 else Θ w (m - 1))

include h2 in
theorem th_pow (i : ℕ) (w : W) (m : ℕ) : Θ (yG ^ i • w) m = if i ≤ m then Θ w (m - i) else 0 := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_smul, h2]
    by_cases hm : m = 0
    · simp [hm]
    · rw [if_neg hm, ih]
      by_cases hi : i + 1 ≤ m
      · rw [if_pos (show i ≤ m - 1 by omega), if_pos hi]
        rw [Nat.sub_sub, Nat.add_comm 1 i]
      · rw [if_neg (show ¬ i ≤ m - 1 by omega), if_neg hi]

include h1 h2 in
theorem th_conv (g : G) (c : ℕ → G) (hc : ∀ i, Bp (c i))
    (hg : ∀ k, ∃ r, g = ∑ i ∈ Finset.range k, c i * yG ^ i + yG ^ k * r) (w : W) (m : ℕ) :
    Θ (g • w) m = ∑ i ∈ Finset.range (m + 1), c i • Θ w (m - i) := by
  obtain ⟨r, hr⟩ := hg (m + 1)
  rw [hr, add_smul, Finset.sum_smul, map_add, Pi.add_apply, map_sum, Finset.sum_apply, mul_smul,
    th_pow Θ yG h2, if_neg (show ¬ m + 1 ≤ m by omega), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_smul, h1 _ (hc i), Pi.smul_apply, th_pow Θ yG h2, if_pos (show i ≤ m by simp at hi; omega)]
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

open Polynomial

section
variable {K H : Type} [CommRing K] [CommRing H] [Algebra K H] (y : H)

theorem aeval_bij (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) :
    Function.Bijective (aeval y : K[X] →ₐ[K] H) := by
  refine ⟨(transcendental_iff_injective).mp ht, fun h => ?_⟩
  have hm : h ∈ Algebra.adjoin K {y} := by rw [hg]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  exact hm

def yExp (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) : H ≃ₐ[K] K[X] :=
  (AlgEquiv.ofBijective (aeval y) (aeval_bij y ht hg)).symm

theorem yExp_symm (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) (P : K[X]) :
    (yExp y ht hg).symm P = aeval y P := rfl

theorem yExp_aeval (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) (P : K[X]) :
    yExp y ht hg (aeval y P) = P := by
  rw [← yExp_symm]
  exact AlgEquiv.apply_symm_apply _ _

theorem yExp_alg (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) (k : K) :
    yExp y ht hg (algebraMap K H k) = C k := by
  rw [← yExp_aeval y ht hg (C k), aeval_C]

theorem yExp_y (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) :
    yExp y ht hg y = X := by
  rw [← yExp_aeval y ht hg X, aeval_X]

theorem yExp_split (ht : Transcendental K y) (hg : Algebra.adjoin K {y} = ⊤) (h : H) :
    ∃ r : H, h = algebraMap K H ((yExp y ht hg h).coeff 0) + y * r := by
  set P := yExp y ht hg h
  refine ⟨aeval y P.divX, ?_⟩
  have e1 : h = aeval y P := by rw [← yExp_symm]; exact (AlgEquiv.symm_apply_apply _ _).symm
  have e2 : P = P.divX * X + C (P.coeff 0) := (divX_mul_X_add P).symm
  conv_lhs => rw [e1, e2]
  rw [map_add, map_mul, aeval_X, aeval_C, add_comm, mul_comm]
end

theorem adjoin_top {B H : Type} [CommRing B] [CommRing H] [Algebra B H] (y : H) (T : Set H)
    (h : Algebra.adjoin B (insert y T) = ⊤) : Algebra.adjoin (Algebra.adjoin B T) {y} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin B (insert y T) := by rw [h]; trivial
  have hle : Algebra.adjoin B (insert y T) ≤
      (Algebra.adjoin (Algebra.adjoin B T) {y}).restrictScalars B := by
    refine Algebra.adjoin_le fun z hz => ?_
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · subst h1
      exact (Algebra.subset_adjoin (Set.mem_singleton z) :
        z ∈ Algebra.adjoin (Algebra.adjoin B T) {z})
    · exact (Subalgebra.algebraMap_mem (Algebra.adjoin (Algebra.adjoin B T) {y})
        (⟨z, Algebra.subset_adjoin h1⟩ : Algebra.adjoin B T) :)
  exact hle hx

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

open Polynomial

section
variable {H K : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (K n)] [∀ n, Algebra (K n) (H n)]
  (y : ∀ n, H n) (ht : ∀ n, Transcendental (K n) (y n)) (hg : ∀ n, Algebra.adjoin (K n) {y n} = ⊤)

def yc (i : ℕ) (g : ∀ n, H n) : ∀ n, H n :=
  fun n => algebraMap (K n) (H n) ((yExp (y n) (ht n) (hg n) (g n)).coeff i)

theorem yc_map_add (i : ℕ) (g h : ∀ n, H n) : yc y ht hg i (g + h) = yc y ht hg i g + yc y ht hg i h := by
  funext n; simp [yc]

theorem expansionCoeff_mul (k : ℕ) (g h : ∀ n, H n) : yc y ht hg k (g * h) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, yc y ht hg p.1 g * yc y ht hg p.2 h := by
  funext n
  simp [yc, coeff_mul, Finset.sum_apply]

theorem yc_one_eq_ite (k : ℕ) : yc y ht hg k 1 = if k = 0 then 1 else 0 := by
  funext n
  by_cases hk : k = 0 <;> simp [yc, coeff_one, hk]

theorem yc_map_zero (k : ℕ) : yc y ht hg k 0 = 0 := by
  funext n; simp [yc]

variable {R : Type} [CommRing R] (π : (∀ n, H n) →+* R)

def rho : (∀ n, H n) →+* PowerSeries R where
  toFun g := PowerSeries.mk fun i => π (yc y ht hg i g)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, yc_one_eq_ite, PowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' g h := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, expansionCoeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    ext k
    simp [yc_map_zero]
  map_add' g h := by
    ext k
    simp [yc_map_add]

theorem rho_coeff (g : ∀ n, H n) (i : ℕ) :
    PowerSeries.coeff i (rho y ht hg π g) = π (yc y ht hg i g) := by
  simp [rho]
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

open Polynomial

section
variable {H K : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (K n)] [∀ n, Algebra (K n) (H n)]
  (y : ∀ n, H n) (ht : ∀ n, Transcendental (K n) (y n)) (hg : ∀ n, Algebra.adjoin (K n) {y n} = ⊤)
  {R : Type} [CommRing R] (π : (∀ n, H n) →+* R)

theorem yc_algebraMap_eq_ite (g : ∀ n, H n) (k : ∀ n, K n) (hk : ∀ n, g n = algebraMap (K n) (H n) (k n)) (i : ℕ) :
    yc y ht hg i g = if i = 0 then g else 0 := by
  funext n
  simp only [yc, hk, yExp_alg, coeff_C]
  by_cases hi : i = 0 <;> simp [hi, hk]

theorem rho_C (g : ∀ n, H n) (k : ∀ n, K n) (hk : ∀ n, g n = algebraMap (K n) (H n) (k n)) :
    rho y ht hg π g = PowerSeries.C (π g) := by
  ext i
  rw [rho_coeff, yc_algebraMap_eq_ite y ht hg g k hk, PowerSeries.coeff_C]
  by_cases hi : i = 0 <;> simp [hi]

theorem rho_y : rho y ht hg π y = PowerSeries.X := by
  ext i
  have : yc y ht hg i y = if i = 1 then 1 else 0 := by
    funext n
    simp only [yc, yExp_y, coeff_X]
    by_cases hi : i = 1 <;> simp [hi, eq_comm]
  rw [rho_coeff, this, PowerSeries.coeff_X]
  by_cases hi : i = 1 <;> simp [hi]

theorem split_g (g : ∀ n, H n) : ∃ r : ∀ n, H n, g = yc y ht hg 0 g + y * r := by
  choose r hr using fun n => yExp_split (y n) (ht n) (hg n) (g n)
  exact ⟨r, funext fun n => hr n⟩

theorem map_expansionCoeff_zero (hy : π y = 0) (g : ∀ n, H n) : π (yc y ht hg 0 g) = π g := by
  obtain ⟨r, hr⟩ := split_g y ht hg g
  conv_rhs => rw [hr]
  rw [map_add, map_mul, hy, zero_mul, add_zero]

theorem rho_const (hy : π y = 0) (g : ∀ n, H n) : PowerSeries.constantCoeff (rho y ht hg π g) = π g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, rho_coeff, map_expansionCoeff_zero y ht hg π hy]

theorem rho_surj (hπ : Function.Surjective π) (hy : π y = 0) (κ : ℕ → ℕ)
    (hz : ∀ i (g : ∀ n, H n), (∀ n, i ≤ κ n → g n = 0) → π g = 0) :
    Function.Surjective (rho y ht hg π) := by
  intro F
  choose Q hQ using fun i => hπ (PowerSeries.coeff i F)
  let c : ℕ → ∀ n, K n := fun i n => (yExp (y n) (ht n) (hg n) (Q i n)).coeff 0
  let P : ∀ n, (K n)[X] := fun n => ∑ i ∈ Finset.range (κ n + 1), C (c i n) * X ^ i
  refine ⟨fun n => aeval (y n) (P n), ?_⟩
  ext i
  rw [rho_coeff, ← hQ i, ← map_expansionCoeff_zero y ht hg π hy (Q i), ← sub_eq_zero, ← map_sub]
  apply hz i
  intro n hn
  simp only [Pi.sub_apply, yc, yExp_aeval, P, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [c]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hi
    exact absurd (Finset.mem_range.mpr (by omega)) hi
end

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

open Polynomial

theorem poly_trunc {K : Type} [CommRing K] : ∀ (k : ℕ) (P : K[X]),
    P = ∑ i ∈ Finset.range k, C (P.coeff i) * X ^ i + X ^ k * (divX^[k] P)
  | 0, P => by simp
  | k + 1, P => by
    have h1 := poly_trunc k (divX P)
    have h2 : P = divX P * X + C (P.coeff 0) := (divX_mul_X_add P).symm
    conv_lhs => rw [h2, h1]
    rw [Finset.sum_range_succ', Function.iterate_succ_apply]
    simp only [coeff_divX, pow_zero, mul_one, pow_succ]
    rw [add_mul, Finset.sum_mul]
    have : ∀ i ∈ Finset.range k, C (P.coeff (i + 1)) * X ^ i * X = C (P.coeff (i + 1)) * (X ^ i * X) :=
      fun i _ => mul_assoc _ _ _
    rw [Finset.sum_congr rfl this]
    ring

section
variable {H K : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (K n)] [∀ n, Algebra (K n) (H n)]
  (y : ∀ n, H n) (ht : ∀ n, Transcendental (K n) (y n)) (hg : ∀ n, Algebra.adjoin (K n) {y n} = ⊤)

theorem trunc_g (g : ∀ n, H n) (k : ℕ) :
    ∃ r : ∀ n, H n, g = ∑ i ∈ Finset.range k, yc y ht hg i g * y ^ i + y ^ k * r := by
  refine ⟨fun n => aeval (y n) (divX^[k] (yExp (y n) (ht n) (hg n) (g n))), funext fun n => ?_⟩
  have e1 : g n = aeval (y n) (yExp (y n) (ht n) (hg n) (g n)) := by
    rw [← yExp_symm]; exact (AlgEquiv.symm_apply_apply _ _).symm
  conv_lhs => rw [e1, poly_trunc k (yExp (y n) (ht n) (hg n) (g n))]
  simp [yc, Finset.sum_apply, map_sum]
end

theorem unit_dvd {G : Type} [CommRing G] (p x : G) (hu : IsUnit (algebraMap G (Localization.Away p) x)) :
    ∃ (h : G) (k : ℕ), x * h = p ^ k := by
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  obtain ⟨⟨h, ⟨_, m, rfl⟩⟩, hh⟩ := IsLocalization.surj (Submonoid.powers p) z
  simp only at hh
  have e : algebraMap G (Localization.Away p) (x * h) = algebraMap G (Localization.Away p) (p ^ m) := by
    rw [map_mul, ← hh, ← mul_assoc, hz, one_mul]
  obtain ⟨⟨_, e', rfl⟩, he⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers p) _).mp e
  simp only at he
  exact ⟨p ^ e' * h, e' + m, by rw [pow_add, ← he]; ring⟩

end ScaledCohomologyLattices
end ChangeOfWeight
end
end
