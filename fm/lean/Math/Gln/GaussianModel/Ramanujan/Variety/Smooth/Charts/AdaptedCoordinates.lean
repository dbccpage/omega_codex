import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

noncomputable section
namespace RamanujanBound.Smoothness
open Algebra IsLocalRing RingTheory.Sequence
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {ι : Type} {p : Ideal A} [p.IsPrime] {q : Ideal B} [q.IsPrime]

theorem exists_independent [Finite ι] [EssFiniteType k A] (f : A →ₐ[k] B) (s : Function.Surjective f) (e : q.comap f = p) (h : IsSmoothAt k p)
    (h' : IsSmoothAt k q) {v : ι → A} (hv : Ideal.span (.range v) = RingHom.ker f) :
    ∃ (c : ℕ) (j : Fin c → ι), Independent k p (v ∘ j) ∧ ∀ a, f a = 0 → ∃ b ∉ p, b * a ∈ Ideal.span (.range (v ∘ j)) := by
  let P := Localization.AtPrime p
  have fg : (RingHom.ker f).FG := hv ▸ Submodule.fg_span (Set.finite_range v)
  have zero (i) : f (v i) = 0 := hv.le (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨n, j, l⟩ : ∃ (n : ℕ) (j : Fin n → ι), (RingHom.ker f).map (algebraMap A P) ≤ (Ideal.span (.range (v ∘ j))).map (algebraMap A P) := by
    obtain ⟨n, ⟨j⟩⟩ := Finite.exists_equiv_fin ι
    exact ⟨n, j.symm, by rw [j.symm.surjective.range_comp, hv]⟩
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases H : Independent k p (v ∘ j)
  · exact ⟨n, j, H, fun a ha => (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl P ..).1 (l (Ideal.mem_map_of_mem _ ha))⟩
  simp only [Independent, not_forall] at H
  obtain ⟨c, hc, i, hi⟩ := H
  obtain _ | n := n
  · exact i.elim0
  obtain ⟨b, hb, m⟩ := (criterion f s fg e h).1 h' (∑ i, c i * v (j i)) (by simp [zero]) fun D => by
    simpa [fun i => smul_eq_zero_of_mem (show v i ∈ p by simp [← e, zero])] using hc D
  refine ih n n.lt_succ_self (j ∘ i.succAbove) (Submodule.le_of_le_smul_of_le_jacobson_bot (fg.map _) (maximalIdeal_le_jacobson _) (l.trans ?_))
  rw [smul_eq_mul, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_mul, ← Ideal.map_sup, Ideal.map_le_iff_le_comap, Ideal.span_le,
    Set.range_subset_iff, Fin.forall_iff_succAbove i]
  refine ⟨(IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl P ..).2 ⟨b * c i, p.primeCompl.mul_mem hb hi, ?_⟩,
    fun i => Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))⟩
  rw [Fin.sum_univ_succAbove _ i, mul_add, ← mul_assoc] at m
  exact (Ideal.add_mem_iff_left _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩)))).1 (Ideal.mem_sup_right m)

theorem isWeaklyRegular_X {l : List ι} (h : l.Nodup) : IsWeaklyRegular (MvPolynomial ι k) (l.map (MvPolynomial.X (R := k))) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact .nil ..
  | append_singleton l i ih =>
    have n : i ∉ l := by simp [List.nodup_append] at h; grind
    rw [List.map_append, isWeaklyRegular_append_iff, List.map_singleton, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem,
      smul_eq_mul, Ideal.mul_top, show Ideal.ofList (l.map (MvPolynomial.X (R := k))) = .span (MvPolynomial.X '' {j | j ∈ l}) by simp [Ideal.ofList, Set.image]]
    simp only [MvPolynomial.mem_ideal_span_X_image]
    refine ⟨ih h.of_append_left, fun a H m hm => ?_⟩
    obtain ⟨j, hj, e⟩ := H (.single i 1 + m) (by simpa using hm)
    exact ⟨j, hj, by simpa [Finsupp.single_apply, show i ≠ j from fun e => n (e ▸ hj)] using e⟩

namespace Independent
variable [Fintype ι] {t : ι → A}

theorem exists_derivation (i : Independent k p t) (h : IsSmoothAt k p) (w : ι → Localization.AtPrime p) :
    ∃ D : Derivation k (Localization.AtPrime p) (Localization.AtPrime p), ∀ j, D (algebraMap A _ (t j)) = w j := by
  classical
  let P := Localization.AtPrime p
  let ev : Derivation k P P →ₗ[P] ι → P := ⟨⟨fun D j => D (algebraMap A P (t j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain e | ⟨N, co, le⟩ := eq_top_or_exists_le_coatom ev.range
  · exact (LinearMap.range_eq_top.1 e w).imp fun _ => congrFun
  obtain ⟨m, max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 co)
  obtain rfl := eq_maximalIdeal max
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Submodule.mkQ _) (e.toLinearMap ∘ₗ N.mkQ) (Submodule.mkQ_surjective _)
  have mem (w) : w ∈ N ↔ l w ∈ maximalIdeal P := by
    rw [← Submodule.Quotient.mk_eq_zero N, ← e.map_eq_zero_iff, ← Submodule.Quotient.mk_eq_zero (maximalIdeal P)]
    exact Iff.of_eq congr($hl.symm w = 0)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl fun j => l fun i => if j = i then 1 else 0
  choose c hc using hb
  have key (w) : w ∈ N ↔ ∑ j, c j • residue P (w j) = 0 := by
    rw [mem, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units P b), ← residue_eq_zero_iff, l.pi_apply_eq_sum_univ, Finset.mul_sum, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, ← Algebra.smul_def, ← hc, smul_eq_mul, mul_comm, map_mul, Algebra.smul_def]; rfl
  have := i c fun D => by
    obtain ⟨E, hE⟩ := Smoothness.exists_derivation P D
    obtain ⟨F, hF⟩ := Module.projective_lifting_property (Algebra.linearMap P _) E.liftKaehlerDifferential residue_surjective
    rw [← (key _).1 (le ⟨F.compDer (KaehlerDifferential.D k P), rfl⟩)]
    exact Finset.sum_congr rfl fun j _ => by rw [← hE, ← E.liftKaehlerDifferential_comp_D, ← hF]; rfl
  exact (co.1 (top_unique fun w _ => (key w).2 (Finset.sum_eq_zero fun j _ => smul_eq_zero_of_mem (this j) _))).elim

theorem isSmoothAt_polynomial (i : Independent k p t) (h : IsSmoothAt k p) [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    (e : ∀ j, algebraMap (MvPolynomial ι k) A (.X j) = t j) : IsSmoothAt (MvPolynomial ι k) p := .of_comp_surjective fun C _ _ I hI f => by
  classical
  let := ((algebraMap (MvPolynomial ι k) C).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) C := .of_algebraMap_eq' rfl
  obtain ⟨g, hg⟩ := FormallySmooth.comp_surjective k _ I hI (f.restrictScalars k)
  replace hg (a) : Ideal.Quotient.mk I (g a) = f a := congr($hg a)
  choose D hD using fun j => i.exists_derivation h (Pi.single j 1)
  simp only [← e, ← IsScalarTower.algebraMap_apply] at hD
  let δ (a) := ∑ j, g (D j a) * (algebraMap (MvPolynomial ι k) C (.X j) - g (algebraMap (MvPolynomial ι k) _ (.X j)))
  have mem (a) : δ a ∈ I := sum_mem fun j _ => I.mul_mem_left _ (Ideal.Quotient.eq.1 (by rw [hg, f.commutes]; rfl))
  have mul (a b) : δ (a * b) = g a * δ b + g b * δ a := by simp [δ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have sq (a b) : δ a * δ b = 0 := hI.le (pow_two I ▸ Ideal.mul_mem_mul (mem a) (mem b))
  let g' : Localization.AtPrime p →ₐ[k] C :=
    { toFun a := g a + δ a
      map_one' := by simp [δ]
      map_zero' := by simp [δ]
      commutes' := by simp [δ]
      map_add' a b := by simp only [δ, map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' a b := by rw [mul, map_mul]; linear_combination -sq a b }
  have : g'.comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) _) = IsScalarTower.toAlgHom .. := MvPolynomial.algHom_ext fun j => by
    simp [g', δ, hD, Pi.single_apply]
  exact ⟨⟨g', DFunLike.congr_fun this⟩, AlgHom.ext fun a => (Ideal.Quotient.eq.2 (by simpa [g'] using mem a)).trans (hg a)⟩

theorem flat [FinitePresentation k A] (i : Independent k p t) (h : IsSmoothAt k p) [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    (e : ∀ j, algebraMap (MvPolynomial ι k) A (.X j) = t j) : Module.Flat (MvPolynomial ι k) (Localization.AtPrime p) := by
  have := i.isSmoothAt_polynomial h e
  have := FinitePresentation.of_restrict_scalars_finitePresentation k (MvPolynomial ι k) A
  obtain ⟨a, n, _⟩ := IsSmoothAt.exists_notMem_smooth (MvPolynomial ι k) p
  have u := IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨a, n⟩
  let : Algebra (Localization.Away a) (Localization.AtPrime p) := (IsLocalization.Away.lift a u).toAlgebra
  have : IsScalarTower A (Localization.Away a) (Localization.AtPrime p) := .of_algebraMap_eq fun b => (IsLocalization.Away.lift_eq a u b).symm
  have : IsScalarTower (MvPolynomial ι k) (Localization.Away a) (Localization.AtPrime p) := .to₁₃₄ _ A _ _
  have : Module.Flat (Localization.Away a) (Localization.AtPrime p) := (Module.flat_iff_of_isLocalization _ (.powers a) _).2 inferInstance
  exact .trans _ (Localization.Away a) _

theorem isWeaklyRegular [FinitePresentation k A] (i : Independent k p t) (h : IsSmoothAt k p) {l : List ι} (n : l.Nodup) :
    IsWeaklyRegular (Localization.AtPrime p) (l.map t) := by
  let := (MvPolynomial.aeval (R := k) t).toAlgebra
  have := IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) t)
  have e (j) : algebraMap (MvPolynomial ι k) A (.X j) = t j := MvPolynomial.aeval_X ..
  have := i.flat h e
  rw [← isWeaklyRegular_map_algebraMap_iff (Localization.AtPrime p)]
  simpa [Function.comp_def, IsScalarTower.algebraMap_apply (MvPolynomial ι k) A (Localization.AtPrime p), e] using
    (isWeaklyRegular_X (k := k) n).of_flat (S := Localization.AtPrime p)

end Independent
end Smoothness

namespace Variety
variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {J : Ideal X.A} [X.Homog J]

theorem exists_independent {y : (X.cut J).Point} {x : X.Point} (e : (X.cutMap J).pt y = x) (h : Algebra.IsSmoothAt k x.ideal)
    (h' : Algebra.IsSmoothAt k y.ideal) : ∃ (c : ℕ) (t : Fin c → X.Form), (Smoothness.Independent k x.ideal fun i => (t i).val) ∧ x.Equations J (.ofFn t) := by
  obtain ⟨n, v, hv⟩ := exists_forms (IsNoetherian.noetherian J)
  obtain ⟨c, j, i, span⟩ := Smoothness.exists_independent (q := y.ideal) (X.cutMap J).alg Ideal.Quotient.mk_surjective (y.comap_mkₐ.trans (congrArg _ e)) h h'
    (hv.trans Ideal.mk_ker.symm)
  refine ⟨c, v ∘ j, i, List.forall_mem_ofFn_iff.2 fun i => hv.le (Ideal.subset_span ⟨j i, rfl⟩), ?_, fun a m => ?_⟩
  · simpa [List.ofFn_eq_map, Function.comp_def] using i.isWeaklyRegular h (List.nodup_finRange c)
  · simpa [Ideal.ofList, Set.range] using span a (Ideal.Quotient.eq_zero_iff_mem.2 m)

theorem SmoothAlong.exists_independent (h : (X.cut J).SmoothAlong ⊥) {x : X.Point} (hx : J ≤ x.ideal) (s : Algebra.IsSmoothAt k x.ideal) :
    ∃ (c : ℕ) (t : Fin c → X.Form), (Smoothness.Independent k x.ideal fun i => (t i).val) ∧ x.Equations J (.ofFn t) := by
  have e : (x.ideal.map (X.cutMap J).ring).comap (X.cutMap J).ring = x.ideal := Ideal.comap_map_mk hx
  have : (x.ideal.map (X.cutMap J).ring).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hx
  let y : (X.cut J).Point := ⟨x.ideal.map (X.cutMap J).ring, fun l => x.relevant (e ▸ Ideal.map_le_iff_le_comap.1 l)⟩
  exact Variety.exists_independent (Point.ext (y.comap_mkₐ.symm.trans e)) s (h y (by simp))

theorem SmoothAlong.isLocalCompleteIntersection_of_smoothAlong (h : X.SmoothAlong J) (h' : (X.cut J).SmoothAlong ⊥) : X.IsLocalCompleteIntersection J := fun x hx =>
  have ⟨_, _, _, e⟩ := h'.exists_independent hx (h x hx)
  ⟨_, e⟩

end RamanujanBound.Variety
