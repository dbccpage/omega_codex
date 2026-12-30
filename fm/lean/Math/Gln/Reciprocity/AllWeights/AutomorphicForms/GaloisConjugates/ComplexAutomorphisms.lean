import Mathlib

open NumberField Polynomial
open scoped ComplexConjugate IntermediateField

namespace ReciprocityAllWeights.GaloisConjugates

def Extension : Prop := ∀ (K : Type) [Field K] [Countable K] (f g : K →+* ℂ), ∃ e : ℂ ≃+* ℂ, ∀ x, e (f x) = g x

theorem mem_of_fixed (ext : Extension) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] {x : ℂ}
    (h : ∀ γ : ℂ ≃+* ℂ, (∀ y ∈ E, γ y = y) → γ x = x) : x ∈ E := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable E⟮x⟯ := Cardinal.mk_le_aleph0_iff.1 <| (IntermediateField.cardinalMk_adjoin_le E {x}).trans <| by simp
  have key (φ : E⟮x⟯ →ₐ[E] ℂ) : φ (IntermediateField.AdjoinSimple.gen E x) = x := by
    obtain ⟨γ, e⟩ := ext E⟮x⟯ (algebraMap _ ℂ) φ
    exact (e (IntermediateField.AdjoinSimple.gen E x)).symm.trans (h γ fun y hy => (e (algebraMap E _ ⟨y, hy⟩)).trans (φ.commutes _))
  by_cases int : IsIntegral E x
  · have one : (minpoly E x).natDegree ≤ 1 := by
      have := IntermediateField.adjoin.finiteDimensional int
      rw [← IntermediateField.adjoin.finrank int, ← AlgHom.card E E⟮x⟯ ℂ]
      exact Fintype.card_le_one_iff.2 fun a b => (IntermediateField.adjoin.powerBasis int).algHom_ext ((key a).trans (key b).symm)
    obtain ⟨y, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (one.antisymm (minpoly.natDegree_pos int))
    exact y.2
  · have t : Transcendental E x := mt isAlgebraic_iff_isIntegral.1 int
    have t' : Transcendental E (x + 1) := fun a => int (by simpa using (isAlgebraic_iff_isIntegral.1 a).sub isIntegral_one)
    have := key ((IntermediateField.val _).comp ((RatFunc.algEquivOfTranscendental x t).symm.trans (RatFunc.algEquivOfTranscendental _ t')).toAlgHom)
    simp at this

def central : IntermediateField ℚ ℂ where
  carrier := {x | ∀ γ : ℂ ≃+* ℂ, γ (conj x) = conj (γ x)}
  mul_mem' a b γ := by simp [a γ, b γ]
  add_mem' a b γ := by simp [a γ, b γ]
  algebraMap_mem' q γ := by simp
  inv_mem' x a γ := by simp [a γ]

theorem mem_central {z : ℂ} {q : ℕ} (pos : 0 < q) {w : ℤ} (h : ∀ γ : ℂ ≃+* ℂ, ‖γ z‖ = (q : ℝ) ^ ((w : ℝ) / 2)) : z ∈ central := fun γ => by
  have sq (γ : ℂ ≃+* ℂ) : γ z * conj (γ z) = (q : ℂ) ^ w := by
    rw [Complex.mul_conj', h, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg]
    simp
  have ne : γ z ≠ 0 := left_ne_zero_of_mul ((sq γ).symm ▸ zpow_ne_zero _ (Nat.cast_ne_zero.2 pos.ne'))
  refine mul_left_cancel₀ ne ?_
  have := sq (.refl ℂ)
  rw [sq, ← map_mul, show z * conj z = _ from this, map_zpow₀, map_natCast]

theorem realOrCM (ext : Extension) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (le : E ≤ central) : IsTotallyReal E ∨ IsCMField E := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : NumberField E := {}
  have mem (x : E) : conj (x : ℂ) ∈ E := mem_of_fixed ext E fun γ fix => by rw [le x.2 γ, fix x x.2]
  let c₀ : E →+* E := ((starRingEnd ℂ).comp (algebraMap E ℂ)).codRestrict E mem
  let c : E ≃ₐ[ℚ] E := .ofBijective c₀.toRatAlgHom c₀.toRatAlgHom.bijective
  have hc (φ : E →+* ℂ) : ComplexEmbedding.IsConj φ c := by
    obtain ⟨γ, e⟩ := ext E (algebraMap _ ℂ) φ
    refine RingHom.ext fun x => ?_
    change conj (φ x) = φ (c x)
    rw [← e, ← e]
    exact (le x.2 γ).symm
  by_cases one : c = 1
  · refine .inl ⟨fun w => ?_⟩
    rw [← w.mk_embedding, InfinitePlace.isReal_mk_iff]
    exact by_contra fun k => (ComplexEmbedding.isConj_ne_one_iff (hc _)).2 k one
  have : IsTotallyComplex E := ⟨fun w => by
    rw [← InfinitePlace.not_isReal_iff_isComplex, ← w.mk_embedding, InfinitePlace.isReal_mk_iff]
    exact (ComplexEmbedding.isConj_ne_one_iff (hc _)).1 one⟩
  let L := IntermediateField.fixedField (Subgroup.zpowers c)
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := E)
    dsimp only
    rw [← W.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    refine RingHom.ext fun x => ((hc W.embedding).eq (x : E)).symm.trans (congrArg W.embedding (x.2 ⟨c, Subgroup.mem_zpowers c⟩))⟩
  have : Algebra.IsQuadraticExtension L E := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hc (algebraMap _ ℂ)) one]⟩
  exact .inr (.ofCMExtension L E)

theorem esymm_mem {E : IntermediateField ℚ ℂ} {Z : Multiset ℂ} (h : ∀ z ∈ Z, z ∈ E) (k : ℕ) : Z.esymm k ∈ E :=
  multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun _ ht =>
    multiset_prod_mem _ fun z hz => h z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hz))

theorem map_esymm (γ : ℂ ≃+* ℂ) (Z : Multiset ℂ) (k : ℕ) : γ (Z.esymm k) = (Z.map γ).esymm k := by
  simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map]

theorem map_eq_self_iff (γ : ℂ ≃+* ℂ) (Z : Multiset ℂ) : Z = Z.map γ ↔ ∀ k, γ (Z.esymm k) = Z.esymm k := by
  refine ⟨fun h k => by rw [map_esymm, ← h], fun h => ?_⟩
  rw [← roots_multiset_prod_X_sub_C (Z.map γ), Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.card_map]
  simp only [← map_esymm, h]
  rw [← Multiset.prod_X_sub_X_eq_sum_esymm, roots_multiset_prod_X_sub_C]

theorem roots_map (γ : ℂ ≃+* ℂ) (f : ℂ[X]) : (f.map γ.toRingHom).roots = f.roots.map γ :=
  (IsAlgClosed.splits f).roots_map γ.toRingHom

theorem roots_charpoly_smul {k : Type} [Field k] (σ : k →+* ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) k) {c : k} (ne : c ≠ 0) :
    ((c • A).charpoly.map σ).roots = (A.charpoly.map σ).roots.map (σ c * ·) := by
  have ne' : σ c ≠ 0 := (map_ne_zero σ).2 ne
  have e : (c • A).charpoly.map σ = (A.charpoly.map σ).scaleRoots (σ c) := by
    refine Polynomial.funext fun x => ?_
    obtain ⟨x, rfl⟩ := mul_left_surjective₀ ne' x
    dsimp only
    rw [scaleRoots_eval_mul, ← Matrix.charpoly_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.eval_charpoly,
      Matrix.charpoly_natDegree_eq_dim, ← Matrix.det_smul]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, mul_sub]
  rw [e, roots_scaleRoots _ ne'.isUnit]

theorem fixes_adjoin (γ : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ IntermediateField.adjoin ℚ s, γ x = x := fun x hx => by
  induction hx using IntermediateField.adjoin_induction with
  | mem x k => exact h x k
  | algebraMap q => simp
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

variable {E : Type} [Field E] [NumberField E] (ι : E →+* ℂ)

theorem finite_of_fixed (ext : Extension) {K : IntermediateField ℚ ℂ} (h : ∀ γ : ℂ ≃+* ℂ, (∀ y, γ (ι y) = ι y) → ∀ x ∈ K, γ x = x) :
    FiniteDimensional ℚ K := by
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  have le : K ≤ ι.toRatAlgHom.fieldRange := fun x hx => mem_of_fixed ext _ fun γ fix => h γ (fun y => fix _ ⟨y, rfl⟩) x hx
  exact .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)

omit [NumberField E] in
variable {ι} in
theorem eq_map_of_roots {γ : ℂ ≃+* ℂ} (fix : ∀ y, γ (ι y) = ι y) {q m : ℕ} (ne : q ≠ 0) {f : E[X]} {Z : Multiset ℂ}
    (e : (f.map ι).roots = Z.map ((q : ℂ) ^ m * ·)) : Z = Z.map γ := by
  refine Multiset.map_injective (mul_right_injective₀ (pow_ne_zero m (Nat.cast_ne_zero.2 ne))) ?_
  have := roots_map γ (f.map ι)
  rw [Polynomial.map_map, show γ.toRingHom.comp ι = ι from RingHom.ext fix, e] at this
  rw [this, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp

omit [NumberField E] in
theorem isIntegral_of_mem_roots {f : E[X]} (monic : f.Monic) (integral : ∀ n, IsIntegral ℤ (f.coeff n)) {z : ℂ} (hz : z ∈ (f.map ι).roots) :
    IsIntegral ℤ z := by
  have mem : f.map ι ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := (lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨_, (integral n).map ι.toIntAlgHom⟩, (coeff_map ..).symm⟩
  obtain ⟨g, e, -, monic'⟩ := lifts_and_natDegree_eq_and_monic mem (monic.map ι)
  refine isIntegral_trans (A := integralClosure ℤ ℂ) z ⟨g, monic', ?_⟩
  rw [← eval_map, e]
  exact (mem_roots'.1 hz).2

end ReciprocityAllWeights.GaloisConjugates
