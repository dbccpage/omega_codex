import Mathlib

noncomputable section
namespace SteinbergForms.Abelian.Reduction
open Module MvPolynomial

open IntermediateField.algebraAdjoinAdjoin in
theorem finite_algebraicClosure (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.EssFiniteType K L] : Module.Finite K (algebraicClosure K L) := by
  obtain ⟨σ, x, h⟩ := exists_isTranscendenceBasis' K L
  let F := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic F L := h.isAlgebraic_field
  have : Algebra.EssFiniteType F L := .of_comp K F L
  have : Module.Finite F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Free.chooseBasis K (algebraicClosure K L)
  have i : LinearIndependent (Algebra.adjoin K (Set.range x)) fun i => (b i).1 := linearIndependent_iff'.2 fun s g e i m => by
    choose p hp using fun i => (Algebra.adjoin_range_eq_range_aeval K x).le (g i).2
    replace hp (i) : aeval x (p i) = g i := hp i
    have z : ∑ i ∈ s, (p i).map (algebraMap K _) * C (b i) = 0 := h.1.algebraicClosure (by simpa [aeval_map_algebraMap, hp, Subalgebra.smul_def] using e)
    have : p i = 0 := MvPolynomial.ext _ _ fun d => linearIndependent_iff'.1 b.linearIndependent s (fun i => (p i).coeff d)
      (by simpa [coeff_sum, mul_comm _ (C _), coeff_map, Algebra.smul_def, mul_comm (b _)] using congr(($z).coeff d)) i m
    exact Subtype.ext (by simp [← hp, this])
  have := ((LinearIndependent.iff_fractionRing _ F).1 i).finite
  exact .of_basis b

theorem finite_of_injective {P B C : Type} [CommRing P] [IsNoetherianRing P] [CommRing B] [CommRing C] {f : P →+* B} {g : B →+* C}
    (i : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  algebraize [f, g, g.comp f]
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom P B C).toLinearMap i

variable (k : Type) [Field k] [PerfectField k]

theorem finite_frobenius (P : Type) [CommRing P] [Algebra k P] [Algebra.FiniteType k P] (p e : ℕ) [ExpChar k p] [ExpChar P p] : (iterateFrobenius P p e).Finite := by
  refine RingHom.IsIntegral.to_finite (fun x => ⟨_, Polynomial.monic_X_pow_sub_C x (expChar_pow_pos k p e).ne', by simp [iterateFrobenius_def]⟩)
    (.of_comp_finiteType (f := algebraMap k P) ?_)
  rw [← RingHom.iterateFrobenius_comm]
  exact (RingHom.finiteType_algebraMap.2 ‹_›).comp (.of_surjective _ (bijective_iterateFrobenius k p e).2)

theorem finite_normal (P K L B : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Algebra k P] [Algebra.FiniteType k P] [Field K] [Algebra P K]
    [IsFractionRing P K] [Field L] [Algebra K L] [Algebra P L] [IsScalarTower P K L] [FiniteDimensional K L] [CommRing B] [Algebra P B] [Algebra.IsIntegral P B]
    (j : B →ₐ[P] L) (i : Function.Injective j) : Module.Finite P B := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  let S := separableClosure K L
  have : ExpChar P p := expChar_of_injective_algebraMap (algebraMap k P).injective p
  have : ExpChar S p := expChar_of_injective_ringHom ((algebraMap P S).comp (algebraMap k P)).injective p
  have : IsPurelyInseparable S L := separableClosure.isPurelyInseparable K L
  have fin : Module.Finite P (integralClosure P S) := IsIntegralClosure.finite P K S _
  let φ := IsPurelyInseparable.iterateFrobenius S L p le_rfl
  have e (x) : algebraMap S L (φ x) = _ := IsPurelyInseparable.algebraMap_iterateFrobenius S p le_rfl x
  have : IsScalarTower P S L := .of_algebraMap_eq' rfl
  let g : B →+* integralClosure P S := (φ.comp j.toRingHom).codRestrict _ fun x =>
    (isIntegral_algebraMap_iff (R := P) (B := L) (x := φ (j x))).1 (e (j x) ▸ ((Algebra.IsIntegral.isIntegral (R := P) x).map j).pow _)
  refine RingHom.finite_algebraMap.1 (finite_of_injective (g := g) (fun x y h => i (φ.injective congr(($h).1))) ?_)
  convert (RingHom.finite_algebraMap.2 fin).comp (finite_frobenius k P p (IsPurelyInseparable.exponent S L))
  refine RingHom.ext fun x => Subtype.ext ((algebraMap S L).injective ((e _).trans ?_))
  simp [iterateFrobenius_def]; rfl

theorem finite_of_integral (R B L : Type) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [FaithfulSMul R B] [Algebra.IsIntegral R B] [Field L] [Algebra k L] [Algebra.EssFiniteType k L] (j : B →ₐ[k] L) (i : Function.Injective j) : Module.Finite R B := by
  have : Nontrivial R := (j.toRingHom.comp (algebraMap R B)).domain_nontrivial
  obtain ⟨s, g, gi, gf⟩ := exists_finite_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin s) k
  let f := (IsScalarTower.toAlgHom k R B).comp g
  algebraize [g.toRingHom, f.toRingHom, (j.comp f).toRingHom]
  have : IsScalarTower P R B := .of_algebraMap_eq' rfl
  have : Module.Finite P R := gf
  have : Algebra.IsIntegral P B := .trans R
  have : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective ..).2 (i.comp ((FaithfulSMul.algebraMap_injective R B).comp gi))
  let K := FractionRing P
  let : Algebra K L := FractionRing.liftAlgebra P L
  have : Algebra.EssFiniteType P L := .of_comp k P L
  have : Algebra.EssFiniteType K L := .of_comp P K L
  have := finite_algebraicClosure K L
  let j' : B →ₐ[P] L := ⟨j.toRingHom, fun _ => rfl⟩
  have := finite_normal k P K (algebraicClosure K L) B
    ⟨j.toRingHom.codRestrict _ fun x => mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := P) x).map j').tower_top, fun _ => rfl⟩
    fun x y h => i congr(($h).1)
  exact .of_restrictScalars_finite P R B

variable {k} {Ω ρ : Type} [Field Ω] [Algebra k Ω] [Fintype ρ]

def Depends {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (U : Submodule R A) (x : A) : Prop := ∃ n : ℕ, x ^ (n + 1) ∈ U * (U ⊔ R ∙ x) ^ n

theorem Depends.map {R A R' A' : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing R'] [CommRing A'] [Algebra R' A'] {U : Submodule R A} {x}
    (h : Depends U x) (f : A →+* A') (c : ∀ r, ∃ r', f (algebraMap R A r) = algebraMap R' A' r') {U' : Submodule R' A'} (l : ∀ u ∈ U, f u ∈ U') : Depends U' (f x) := by
  have m {M N : Submodule R A} {M' N' : Submodule R' A'} (a : ∀ u ∈ M, f u ∈ M') (b : ∀ u ∈ N, f u ∈ N') : ∀ u ∈ M * N, f u ∈ M' * N' := fun u h =>
    Submodule.mul_induction_on h (fun x i y j => map_mul f x y ▸ Submodule.mul_mem_mul (a x i) (b y j)) fun x y i j => map_add f x y ▸ add_mem i j
  obtain ⟨n, h⟩ := h
  refine ⟨n, map_pow f .. ▸ m l ?_ _ h⟩
  clear h
  induction n with
  | zero => simpa [Submodule.mem_one, eq_comm] using c
  | succ n ih =>
    refine pow_succ (U ⊔ _) n ▸ pow_succ (U' ⊔ _) n ▸ m ih fun u h => ?_
    obtain ⟨y, i, z, j, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 j
    obtain ⟨r', e⟩ := c r
    exact map_add f .. ▸ Submodule.add_mem_sup (l y i) (Submodule.mem_span_singleton.2 ⟨r', by simp [Algebra.smul_def, e]⟩)

theorem isIntegral_of_depends {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : A} (h : Depends (1 : Submodule R A) x) : IsIntegral R x := by
  obtain ⟨n, h⟩ := h
  have l (n : ℕ) : ∀ y ∈ (1 ⊔ R ∙ x) ^ n, ∃ p : Polynomial R, p.natDegree ≤ n ∧ p.aeval x = y := fun y h => by
    induction h using Submodule.pow_induction_on_right' with
    | algebraMap r => exact ⟨.C r, by simp, by simp⟩
    | add x y i _ _ a b =>
      obtain ⟨p, a, rfl⟩ := a
      obtain ⟨q, b, rfl⟩ := b
      exact ⟨p + q, Polynomial.natDegree_add_le_of_degree_le a b, by simp⟩
    | mul_mem i y _ a u h =>
      obtain ⟨p, a, rfl⟩ := a
      obtain ⟨y, i, z, j, rfl⟩ := Submodule.mem_sup.1 h
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 j
      obtain ⟨s, rfl⟩ := Submodule.mem_one.1 i
      exact ⟨p * (Polynomial.C s + Polynomial.C r * Polynomial.X), Polynomial.natDegree_mul_le_of_le (n := 1) a (by compute_degree), by simp [Algebra.smul_def]⟩
  obtain ⟨p, d, e⟩ := l n _ (by simpa using h)
  exact ⟨Polynomial.X ^ (n + 1) - p, Polynomial.monic_X_pow_sub ((Polynomial.degree_le_of_natDegree_le d).trans_lt (by norm_cast; omega)), by simp [← Polynomial.aeval_def, e]⟩

theorem Depends.mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {U : Submodule R A} {x} (h : Depends U x) (t : A) : Depends (U * (R ∙ t)) (x * t) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, ← Submodule.sup_mul, mul_pow, mul_mul_mul_comm, ← pow_succ', mul_pow]
  exact Submodule.mul_mem_mul h (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self t) _)

theorem fg_span_of_integral {D : Type} [CommRing D] [Algebra k D] (R : Subalgebra k D) (fg : R.FG) (j : D →ₐ[k] Ω) (i : Function.Injective j)
    {E : IntermediateField k Ω} (fe : E.FG) (l : ∀ x ∈ R, j x ∈ E) {s : Set D} (m : ∀ x ∈ s, j x ∈ E ∧ IsIntegral R x) : (Submodule.span R s).FG := by
  have := (Subalgebra.fg_iff_finiteType R).1 fg
  have := Algebra.FiniteType.isNoetherianRing k R
  have := IntermediateField.essFiniteType_iff.2 fe
  let B := Algebra.adjoin R s
  have : Algebra.IsIntegral R B := .adjoin fun x h => (m x h).2
  have b : ∀ x ∈ B, j x ∈ E := fun x h => by
    induction h using Algebra.adjoin_induction with
    | mem x h => exact (m x h).1
    | algebraMap r => exact l r r.2
    | add _ _ _ _ a b => simpa using add_mem a b
    | mul _ _ _ _ a b => simpa using mul_mem a b
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective ..).2 fun x y h => Subtype.ext congr(($h).1)
  have := finite_of_integral k R B E ((j.comp (B.val.restrictScalars k)).codRestrict E.toSubalgebra fun x => b x x.2) fun x y h => Subtype.ext (i congr(($h).1))
  exact Submodule.FG.of_le (Module.Finite.iff_fg (N := B.toSubmodule) |>.1 this) (Algebra.span_le_adjoin ..)

theorem exists_graded_le {E : IntermediateField k Ω} (fg : E.FG) (S : ρ → Submodule k Ω) (fs : ∀ j, (S j).FG) (M : (ρ →₀ ℕ) → Submodule k Ω)
    (ls : ∀ j, ∀ x ∈ S j, x ∈ E) (lm : ∀ d, ∀ x ∈ M d, x ∈ E) (mul : ∀ d j, M d * S j ≤ M (d + .single j 1))
    (int : ∀ d, ∀ x ∈ M d, Depends (∏ j, S j ^ d j) x) : ∃ c, ∀ d j, c ≤ d j → M (d + .single j 1) ≤ M d * S j := by
  classical
  choose s hs using fs
  obtain ⟨t, rfl⟩ := fg
  let D := MvPolynomial ρ Ω
  let g : Set D := ⋃ j, (fun x => C x * X j) '' s j
  let R := Algebra.adjoin k g
  let ι := IsScalarTower.toAlgHom k D (FractionRing D)
  let c := IsScalarTower.toAlgHom k Ω D
  let E := IntermediateField.adjoin k (ι.comp c '' t ∪ Set.range fun j => ι (X j))
  have eC {x} (h : x ∈ IntermediateField.adjoin k (t : Set Ω)) : ι (C x) ∈ E :=
    (IntermediateField.adjoin_le_iff (T := E.comap (ι.comp c))).2 (fun y m => IntermediateField.subset_adjoin _ _ (.inl ⟨y, m, rfl⟩)) h
  have eX (j) : ι (X j) ∈ E := IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)
  have mon (d x) : (monomial d x : D) = C x * ∏ j, X j ^ d j := by rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  let u : Set D := {y | ∃ d, ∃ x ∈ M d, monomial d x = y}
  have f : (Submodule.span R u).FG := by
    refine fg_span_of_integral R (Subalgebra.fg_def.2 ⟨g, Set.toFinite _, rfl⟩) ι (IsFractionRing.injective _ _) (E := E)
      (IntermediateField.fg_adjoin_of_finite (Set.toFinite _)) (fun x h => Algebra.adjoin_le (S := E.toSubalgebra.comap ι) ?_ h) ?_
    · rintro _ ⟨_, ⟨j, rfl⟩, x, m, rfl⟩
      exact (map_mul ι .. ▸ mul_mem (eC (ls j x (hs j ▸ Submodule.subset_span m))) (eX j) : ι (C x * X j) ∈ E)
    rintro _ ⟨d, x, m, rfl⟩
    rw [mon]
    refine ⟨by simpa using mul_mem (eC (lm d x m)) (prod_mem fun j _ => pow_mem (eX j) (d j)), isIntegral_of_depends ?_⟩
    refine (((int d x m).map c.toRingHom (fun r => ⟨r, c.commutes r⟩) (U' := Submodule.mapHom c (∏ j, S j ^ d j)) fun u h => ⟨u, h, rfl⟩).mul
      (∏ j, X j ^ d j)).map (.id D) (fun r => ⟨algebraMap k R r, rfl⟩) fun y h => Submodule.mem_one.2 ⟨⟨y, ?_⟩, rfl⟩
    let T : Submonoid (Submodule k D) := ⟨⟨{U | U ≤ R.toSubmodule}, fun a b => Submodule.mul_le.2 fun _ i _ j => R.mul_mem (a i) (b j)⟩, Submodule.one_le.2 R.one_mem⟩
    have e : Submodule.mapHom c (∏ j, S j ^ d j) * Submodule.spanSingleton k (∏ j, X j ^ d j : D) ∈ T := by
      simp only [map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
      refine prod_mem fun j _ => pow_mem ?_ _
      change (S j).map c.toLinearMap * (k ∙ X j) ≤ _
      rw [← hs, Submodule.map_span, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, m, rfl⟩, _, rfl, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, x, m, rfl⟩)
    exact e h
  obtain ⟨w, wu, hw⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 f
  refine ⟨w.sup totalDegree, fun d j l x m => ?_⟩
  let N : Submodule k D := ⨅ d, (M d).comap ((lcoeff Ω d).restrictScalars k) ⊓
    ⨅ (_ : w.sup totalDegree ≤ d j), (M d * S j).comap ((lcoeff Ω (d + .single j 1)).restrictScalars k)
  have mem (y : D) : y ∈ N ↔ ∀ d, y.coeff d ∈ M d ∧ (w.sup totalDegree ≤ d j → y.coeff (d + .single j 1) ∈ M d * S j) := by
    simp only [N, Submodule.mem_iInf, Submodule.mem_inf]; rfl
  have stable : ∀ r ∈ R, ∀ y ∈ N, y * r ∈ N := fun r h => by
    induction h using Algebra.adjoin_induction with
    | algebraMap r => exact fun y h => by rw [mul_comm, ← Algebra.smul_def]; exact N.smul_mem r h
    | add _ _ _ _ a b => exact fun y h => by rw [mul_add]; exact add_mem (a y h) (b y h)
    | mul _ _ _ _ a b => exact fun y h => by rw [← mul_assoc]; exact b _ (a y h)
    | mem r h =>
      obtain ⟨_, ⟨i, rfl⟩, z, zs, rfl⟩ := h
      replace zs : z ∈ S i := hs i ▸ Submodule.subset_span zs
      intro y h
      rw [mem] at h ⊢
      have a (d) : (y * (C z * X i) : D).coeff (d + .single i 1) = y.coeff d * z := by rw [← mul_assoc, coeff_mul_X, mul_comm, coeff_C_mul, mul_comm]
      have b (d : ρ →₀ ℕ) (e : d i = 0) : (y * (C z * X i) : D).coeff d = 0 := by rw [← mul_assoc, coeff_mul_X']; simp [e]
      have cases (d : ρ →₀ ℕ) : d i = 0 ∨ ∃ e, d = e + .single i 1 := (Nat.eq_zero_or_pos _).imp_right fun l => le_iff_exists_add'.1 (Finsupp.single_le_iff.2 l)
      refine fun d => ⟨?_, fun l => ?_⟩
      · obtain e | ⟨d, rfl⟩ := cases d
        · rw [b d e]; exact zero_mem _
        · rw [a]; exact mul d i (Submodule.mul_mem_mul (h d).1 zs)
      obtain rfl | n := eq_or_ne i j
      · rw [a]; exact Submodule.mul_mem_mul (h d).1 zs
      obtain e | ⟨d, rfl⟩ := cases d
      · rw [b _ (by simp [e, n])]; exact zero_mem _
      rw [add_right_comm, a]
      exact (mul_right_comm (M d) (S j) (S i)).trans_le (mul_le_mul' (mul d i) le_rfl) (Submodule.mul_mem_mul ((h d).2 (by simpa [n] using l)) zs)
  have all : ∀ y ∈ Submodule.span R (w : Set D), y ∈ N := fun y h => by
    induction h using Submodule.span_induction with
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul r y _ a => exact (mul_comm y r.1 ▸ stable r r.2 y a : r.1 * y ∈ N)
    | mem y h =>
      refine (mem y).2 fun d => ⟨?_, fun l => ?_⟩
      · obtain ⟨e, z, m, rfl⟩ := wu h
        rw [coeff_monomial]; split_ifs with q
        exacts [q ▸ m, zero_mem _]
      rw [MvPolynomial.notMem_support_iff.1 fun q => ?_]; · exact zero_mem _
      simpa using (monomial_le_degreeOf j q).trans ((degreeOf_le_totalDegree y j).trans ((Finset.le_sup h).trans l))
  have := ((mem _).1 (all _ (hw.le (Submodule.subset_span ⟨_, x, m, rfl⟩))) d).2 l
  rwa [coeff_monomial, ite_eq_left rfl] at this

end SteinbergForms.Abelian.Reduction
